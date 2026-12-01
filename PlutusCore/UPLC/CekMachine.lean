import PlutusCore.Default
import PlutusCore.UPLC.Builtins
import PlutusCore.UPLC.BuiltinFunctions.Unlifting
import PlutusCore.UPLC.BuiltinFunctions.Evaluate
import PlutusCore.UPLC.CekValue
import PlutusCore.UPLC.Term
import PlutusCore.UPLC.ExBudget
import PlutusCore.UPLC.CostModels

namespace PlutusCore.UPLC.CekMachine

open PlutusCore.Default
open PlutusCore.UPLC.CekValue
open PlutusCore.UPLC.Builtins
open PlutusCore.UPLC.BuiltinFunctions.Unlifting (argumentsReadable)
open PlutusCore.UPLC.BuiltinFunctions.Evaluate
open PlutusCore.UPLC.Term
open PlutusCore.UPLC.ExBudget
open PlutusCore.UPLC.CostModels

set_option linter.unusedVariables false
-- setting this option to avoid warning on marco rules format and unused variables

-- Define Frame
inductive Frame where
  | ForceFrame              : Frame
  | LeftApplicationToTerm   : Term → Environment → Frame
  | LeftApplicationToValue  : CekValue → Frame
  | RightApplicationOfValue : CekValue → Frame
  | ConstructorArgument     : Nat → List CekValue → List Term → Environment → Frame
  | CaseScrutinee           : List Term → Environment → Frame
deriving Repr

-- Define Stack
abbrev Stack := List Frame

-- Define State
inductive State where
  | Eval            : Stack → Environment → Term → State
  | Return          : Stack → CekValue → State
  | Error           : State
  | BudgetExhausted : State
  | Halt            : CekValue → State
deriving Repr

-- Result type for budget aware execution
inductive EvaluationResult where
    | Success : CekValue → ExBudget → EvaluationResult
    | BudgetExhausted : ExBudget → EvaluationResult
    | EvaluationError : EvaluationResult
deriving Repr


def evalBuiltin (semanticsVariant : BuiltinSemanticsVariant) (s : Stack) (b : BuiltinFun) (Vs : List CekValue) : State :=
  match evaluateBuiltinFunction semanticsVariant b Vs with
  | some V => State.Return s V
  | none => State.Error

open UPLC.Builtins
open ExpectedBuiltinArgs
open BuiltinNotations

def step (semanticsVariant : BuiltinSemanticsVariant) (protocolVer : ProtocolVersion) (Sigma : State) : State :=
  match Sigma with
  | State.Eval s ρ Tr =>
      match Tr with
      | Term.Var i =>
           match List.get?Internal ρ i with
           | some V => State.Return s V
           | none => State.Error
      | Term.Term.Const c => State.Return s (CekValue.VCon c)
      | Term.Lam M => State.Return s (CekValue.VLam M ρ)
      | Term.Delay M => State.Return s (CekValue.VDelay M ρ)
      | Term.Force M => State.Eval (Frame.ForceFrame :: s) ρ M
      | Term.Apply M N => State.Eval (Frame.LeftApplicationToTerm N ρ :: s) ρ M
      | Term.Constr i Ts =>
           match Ts with
           | M :: Ms => State.Eval (Frame.ConstructorArgument i [] Ms ρ :: s) ρ M
           | [] => State.Return s (CekValue.VConstr i [])
      | Term.Case N Ms => State.Eval (Frame.CaseScrutinee Ms ρ :: s) ρ N
      | Term.Builtin b => State.Return s (CekValue.VBuiltin b [] (α(b)))
      | Term.Error => State.Error

  | State.Return [] Vr => State.Halt Vr
  | State.Return (x :: s) Vr =>
         match x with
         | Frame.LeftApplicationToTerm M ρ =>
                State.Eval (Frame.RightApplicationOfValue Vr :: s) ρ M

         | Frame.LeftApplicationToValue V =>
             match Vr with
             | CekValue.VLam M ρ =>
                  State.Eval s (V :: ρ) M
             | CekValue.VBuiltin b Vs (ExpectedBuiltinArg.ArgV ⊙ η) =>
                  State.Return s (CekValue.VBuiltin b (V :: Vs) η)
             | CekValue.VBuiltin b Vs (a[ExpectedBuiltinArg.ArgV]) =>
                  evalBuiltin semanticsVariant s b (V :: Vs) -- considering args reversal when calling builtin
             | _ => State.Error

         | Frame.RightApplicationOfValue Va =>
             match Va with
             | CekValue.VLam M ρ =>
                   State.Eval s (Vr :: ρ) M
             | CekValue.VBuiltin b Vs (ExpectedBuiltinArg.ArgV ⊙ η) =>
                   State.Return s (CekValue.VBuiltin b (Vr :: Vs) η)
             | CekValue.VBuiltin b Vs (a[ExpectedBuiltinArg.ArgV]) =>
                   evalBuiltin semanticsVariant s b (Vr :: Vs) -- considering args reversal when calling builtin
             | _ => State.Error

         | Frame.ForceFrame =>
             match Vr with
             | CekValue.VDelay M ρ =>
                   State.Eval s ρ M
             | CekValue.VBuiltin b Vs (ExpectedBuiltinArg.ArgQ ⊙ η) =>
                   State.Return s (CekValue.VBuiltin b Vs η)
             | CekValue.VBuiltin b Vs (a[ExpectedBuiltinArg.ArgQ]) =>
                   evalBuiltin semanticsVariant s b Vs
             | _ => State.Error

         | Frame.ConstructorArgument i Vs Ts ρ =>
             match Ts with
             | M :: Ms => State.Eval (Frame.ConstructorArgument i (Vr :: Vs) Ms ρ :: s) ρ M
             | [] => State.Return s (CekValue.VConstr i (List.reverse (Vr :: Vs)))

         | Frame.CaseScrutinee Ms ρ =>
             match Vr with
             | CekValue.VConstr i Vs =>
                  match List.get?Internal Ms i with
                  | some mi => State.Eval (folding Vs s) ρ mi
                  | none => State.Error

             -- `case` on anything other than a `constr` value (a plain
             -- constant) is only available from the Van Rossem hard fork
             -- onward; earlier protocol versions must reject it outright.
             | _ =>
                 if ¬ protocolVer.supportsCaseOnConstants then State.Error
                 else
                   match Vr with
                   | CekValue.VCon (Const.Integer n) =>
                        if 0 ≤ n && n.toNat < Ms.length then
                          match Ms[n.toNat]? with
                          | some mi => State.Eval s ρ mi
                          | none => State.Error
                        else State.Error

                   -- Match the Bool constructor once so symbolic payloads reduce.
                   | CekValue.VCon (Const.Bool b) =>
                        if b then
                          if Ms.length == 2 then
                            match List.get?Internal Ms 1 with
                            | some mi => State.Eval s ρ mi
                            | none => State.Error
                          else State.Error
                        else
                          if Ms.length == 1 || Ms.length == 2 then
                            match List.get?Internal Ms 0 with
                            | some mi => State.Eval s ρ mi
                            | none => State.Error
                          else State.Error

                   | CekValue.VCon Const.Unit =>
                         if Ms.length == 1 then
                           match Ms[0]? with
                           | some mi => State.Eval s ρ mi
                           | none => State.Error
                         else State.Error

                   | CekValue.VCon (Const.Pair p) =>
                         if Ms.length == 1 then
                           let Vs := [CekValue.VCon p.1, CekValue.VCon p.2]
                           match List.get?Internal Ms 0 with
                           | some mi => State.Eval (folding Vs s) ρ mi
                           | none => State.Error
                         else State.Error

                   | CekValue.VCon (Const.PairData p) =>
                         if Ms.length == 1 then
                           let Vs := [CekValue.VCon (Const.Data p.1), CekValue.VCon (Const.Data p.2)]
                           match List.get?Internal Ms 0 with
                           | some mi => State.Eval (folding Vs s) ρ mi
                           | none => State.Error
                         else State.Error

                   | CekValue.VCon (Const.ConstList t (c :: cs)) =>
                         if Ms.length == 1 || Ms.length == 2 then
                           let Vs := [CekValue.VCon c, CekValue.VCon (Const.ConstList t cs)]
                           match List.get?Internal Ms 0 with
                           | some mi => State.Eval (folding Vs s) ρ mi
                           | none => State.Error
                         else State.Error

                   | CekValue.VCon (Const.ConstList _ []) =>
                         if Ms.length == 2 then
                           match List.get?Internal Ms 1 with
                           | some mi => State.Eval s ρ mi
                           | none => State.Error
                         else State.Error

                   | CekValue.VCon (Const.ConstDataList (c :: cs)) =>
                         if Ms.length == 1 || Ms.length == 2 then
                           let Vs := [CekValue.VCon (.Data c), CekValue.VCon (Const.ConstDataList cs)]
                           match Ms[0]? with
                           | some mi => State.Eval (folding Vs s) ρ mi
                           | none => State.Error
                         else State.Error

                   | CekValue.VCon (Const.ConstDataList []) =>
                         if Ms.length == 2 then
                           match List.get?Internal Ms 1 with
                           | some mi => State.Eval s ρ mi
                           | none => State.Error
                         else State.Error

                   | CekValue.VCon (Const.ConstPairDataList (c :: cs)) =>
                         if Ms.length == 1 || Ms.length == 2 then
                           let Vs := [CekValue.VCon (.PairData c), CekValue.VCon (Const.ConstPairDataList cs)]
                           match List.get?Internal Ms 0 with
                           | some mi => State.Eval (folding Vs s) ρ mi
                           | none => State.Error
                         else State.Error

                   | CekValue.VCon (Const.ConstPairDataList []) =>
                         if Ms.length == 2 then
                           match List.get?Internal Ms 1 with
                           | some mi => State.Eval s ρ mi
                           | none => State.Error
                         else State.Error

                   | _ => State.Error

  | State.Halt V => State.Halt V
  | State.Error => State.Error
  | State.BudgetExhausted => State.BudgetExhausted

  where
    folding (xs : List CekValue) (init : Stack) : Stack :=
      match xs with
      | [] => init
      | x :: xs' => Frame.LeftApplicationToValue x :: (folding xs' init)

-- Define Run Steps
def runSteps (semanticsVariant : BuiltinSemanticsVariant) (protocolVer : ProtocolVersion) (Sigma : State) (n : Nat) : State :=
  match n, Sigma with
  | _, State.Halt V => Sigma
  | _, State.Error => Sigma
  | _, State.BudgetExhausted => Sigma
  | 0, _ => State.BudgetExhausted
  | Nat.succ n, _ => runSteps semanticsVariant protocolVer (step semanticsVariant protocolVer Sigma) n

/-- Similar to runSteps but retain state when script budget exhausted -/
def runStepsPreservingState (semanticsVariant : BuiltinSemanticsVariant) (protocolVer : ProtocolVersion)
    (state : State) (n : Nat) : State :=
  match n, state with
  | _, .Halt _ | _, .Error | _, .BudgetExhausted => state
  | 0, _ => state
  | n + 1, _ => runStepsPreservingState semanticsVariant protocolVer (step semanticsVariant protocolVer state) n

-- Define Apply Params
def applyParams (body : Term) (params : List Term) : Term :=
  match params with
  | h :: t => applyParams (Term.Apply body h) t
  | [] => body

-- Define Initial State
def initialState (t : Term) : State :=
  State.Eval [] [] t

def cekExecuteProgramWithSemanticVariant
    (semanticVariant : BuiltinSemanticsVariant) (protocolVer : ProtocolVersion)
    (p : Program) (params : List Term) (n : Nat) : State :=
  match p with
  | Program.Program _ body =>
      runSteps semanticVariant protocolVer (initialState (applyParams body params)) n

def cekExecuteStateRetention
    (semanticVariant : BuiltinSemanticsVariant) (protocolVer : ProtocolVersion)
    (p : Program) (params : List Term) (n : Nat) : State :=
  match p with
  | Program.Program _ body =>
      runStepsPreservingState semanticVariant protocolVer (initialState (applyParams body params)) n

-- Define CEK Execution
def cekExecuteProgram : Program → List Term →  Nat → State := cekExecuteProgramWithSemanticVariant default default


-- Budget aware CEK execution
-- Calculate the cost of a single CEK machine step based on the current state
def calculateStepCostr (costs : CekMachineCosts) (Sigma : State) : ExBudget :=
  match Sigma with
    | State.Eval _ _ (Term.Var _)           => costs.stepCostVar
    | State.Eval _ _ (Term.Term.Const _)    => costs.stepCostConst
    | State.Eval _ _ (Term.Lam _)           => costs.stepCostLam
    | State.Eval _ _ (Term.Delay _)         => costs.stepCostDelay
    | State.Eval _ _ (Term.Force _)         => costs.stepCostForce
    | State.Eval _ _ (Term.Apply _ _)       => costs.stepCostApply
    | State.Eval _ _ (Term.Builtin _)       => costs.stepCostBuiltin
    | State.Eval _ _ (Term.Constr _ _)      => costs.stepCostConstr
    | State.Eval _ _ (Term.Case _ _)        => costs.stepCostCase
    | State.Eval _ _ Term.Error             => ExBudget.zero
    | State.Return _ _                      => ExBudget.zero
    | State.Error                           => ExBudget.zero
    | State.BudgetExhausted                 => ExBudget.zero
    | State.Halt _                          => ExBudget.zero

/-- The cost of calling builtin `b` on `args` (last argument first).

    A call with an argument that 1.64 cannot read costs nothing, e.g. one of the
    wrong type or, under variants D and E, one out of bounds: 1.64 reads the
    arguments before it costs the call (`builtinRuntimeFailure` with an empty
    cost, `Builtin/Meaning.hs`). `evaluateBuiltinFunction` then fails the step.
    A builtin that fails after reading its arguments is charged in full. -/
def builtinCallCost (semVar : BuiltinSemanticsVariant) (b : BuiltinFun) (args : List CekValue) : ExBudget :=
    if argumentsReadable semVar b args then builtinCostSelected semVar b args else ExBudget.zero

def getBuiltinCostIfExecuted (semVar : BuiltinSemanticsVariant) (Sigma : State) : ExBudget :=
    match Sigma with
    -- Check Return states that will call evalBuiltin with final argument.
    -- Pass args in the same order evalBuiltin sees them (V :: Vs) — last-applied
    -- first, matching what the cost-model formulas in CostModels.lean assume.
    | State.Return (Frame.RightApplicationOfValue (CekValue.VBuiltin b Vs (a[_])) :: _) V =>
        builtinCallCost semVar b (V :: Vs)
    | State.Return (Frame.LeftApplicationToValue V :: _) (CekValue.VBuiltin b Vs (a[_])) =>
        builtinCallCost semVar b (V :: Vs)
    | State.Return (Frame.ForceFrame :: _) (CekValue.VBuiltin b Vs (a[_])) =>
        builtinCallCost semVar b Vs
    | _ => ExBudget.zero

def stepWithBudget
    (semanticsVariant : BuiltinSemanticsVariant)
    (protocolVer : ProtocolVersion)
    (costs : CekMachineCosts)
    (Sigma : State)
    (budget : ExBudget) : Option (State × ExBudget) :=
    let stepCost := calculateStepCostr costs Sigma
    let builtinCost := getBuiltinCostIfExecuted semanticsVariant Sigma
    let totalCost := stepCost + builtinCost
    if budget.canAfford totalCost then
        some (step semanticsVariant protocolVer Sigma, budget - totalCost)
    else
        none

def runStepsWithBudget
    (semanticsVariant : BuiltinSemanticsVariant)
    (protocolVer : ProtocolVersion)
    (costs : CekMachineCosts)
    (Sigma : State)
    (budget : ExBudget)
    (initialBudget : ExBudget) : EvaluationResult :=
    match Sigma with
    | State.Halt V  => EvaluationResult.Success V (initialBudget - budget)
    | State.Error   => EvaluationResult.EvaluationError
    | State.BudgetExhausted => EvaluationResult.BudgetExhausted ExBudget.zero
    | _ =>
        match stepWithBudget semanticsVariant protocolVer costs Sigma budget with
        | none => EvaluationResult.BudgetExhausted budget
        | some (newState, newBudget) => runStepsWithBudget semanticsVariant protocolVer costs newState newBudget initialBudget
    termination_by budget.exBudgetCPU.unExCPU + budget.exBudgetMemory.unExMemory
    decreasing_by
        sorry

-- Map semantics variant to the corresponding CEK machine step costs.
-- See: https://github.com/IntersectMBO/plutus/blob/1.64.0.0/plutus-ledger-api/src/PlutusLedgerApi/MachineParameters.hs
--   PlutusV1/V2, PV 5–8   → VariantA (defaultCekMachineCostsA)
--   PlutusV1/V2, PV 9–10  → VariantB (defaultCekMachineCostsB, same step costs as C)
--   PlutusV1/V2, PV ≥ 11  → VariantD (defaultCekMachineCostsD, same step costs as C)
--   PlutusV3,    PV 9–10  → VariantC (defaultCekMachineCostsC)
--   PlutusV3,    PV ≥ 11  → VariantE (defaultCekMachineCostsE, same step costs as C)
def semVarToCosts : BuiltinSemanticsVariant → CekMachineCosts
  | .defaultFunSemanticsVariantA => defaultCekMachineCostsA
  | .defaultFunSemanticsVariantB => defaultCekMachineCostsB
  | .defaultFunSemanticsVariantC => defaultCekMachineCostsC
  | .defaultFunSemanticsVariantD => defaultCekMachineCostsD
  | .defaultFunSemanticsVariantE => defaultCekMachineCostsE

def cekExecuteProgramWithBudget
    (p : Program)
    (plutusVer : PlutusVersion)
    (protocolVer : ProtocolVersion)
    (params : List Term)
    (budget : ExBudget) : EvaluationResult :=
    match p with
    | Program.Program _ body =>
        let semVar := PlutusVersion.toSemanticsVariant plutusVer protocolVer
        let costs  := semVarToCosts semVar
        -- Startup cost is charged once up front, matching the Plutus reference
        if budget.canAfford costs.startupCost then
            runStepsWithBudget semVar protocolVer costs (initialState (applyParams body params))
                (budget - costs.startupCost) budget
        else
            EvaluationResult.BudgetExhausted budget

end PlutusCore.UPLC.CekMachine
