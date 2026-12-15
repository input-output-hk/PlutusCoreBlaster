import PlutusCore.Data
import PlutusCore.Default
import PlutusCore.UPLC.CekMachine
import PlutusCore.UPLC.CostModels
import PlutusCore.UPLC.ExBudget
import PlutusCore.UPLC.LedgerEvaluation.ParamName
import PlutusCore.UPLC.Term
import PlutusCore.UPLC.Utils

namespace PlutusCore.UPLC.LedgerEvaluation

open PlutusCore.Data (Data)
open PlutusCore.Default
open PlutusCore.UPLC.CekMachine
open PlutusCore.UPLC.CostModels
open PlutusCore.UPLC.ExBudget (ExBudget)
open PlutusCore.UPLC.Term
open PlutusCore.UPLC.Utils (validReturnValue)

/-! # Evaluating a script as the ledger does

Before the ledger runs a decoded script it checks the script's Plutus Core version and
that the script, applied to its arguments, has no free variables outside `constr` and
`case`. It runs the script with the costs of an evaluation context, which it builds from
the cost model parameters in the protocol parameters. After running it, it checks the
value a PlutusV3 script returns. This follows `mkTermToEvaluate`,
`evaluateScriptRestricting` and `processLogsAndErrors` in 1.64's
`PlutusLedgerApi/Common/Eval.hs`, and `mkEvaluationContext` in its
`PlutusLedgerApi/V*/EvaluationContext.hs`. Decoding the script, with its own checks, is
`ScriptEncoding.deserialiseScript`.

Upstream, this is part of `plutus-ledger-api`, not `plutus-core`, so this module may
move to CardanoLedgerApiBlaster, the Lean model of that API. So may `ParamName`,
`Utils.validReturnValue`, `Utils.isSuccessfulFor` and `Default.plcVersionAvailableIn`.
`firstFreeIndex` and `CostModels.applyCostModelParams` would stay here: upstream's
`checkScope` and `applyCostModelParams` are in `plutus-core`. -/

/-- Why the ledger fails a script that it evaluates. This is a phase-2 failure: the
    transaction's collateral is taken (`EvaluationError` in 1.64's `Eval.hs`). -/
inductive EvaluationError
  /-- The script's Plutus Core version `v` is not available to its ledger language at
      protocol version `pv` (`PlutusCoreLanguageNotAvailableError`). -/
  | plutusCoreVersionNotAvailable (v : Version) (lang : PlutusVersion) (pv : MajorProtocolVersion)
  /-- The script, applied to its arguments, has a free variable outside `constr` and
      `case`, even one that evaluation would never reach (`DeBruijnError (FreeIndex
      index)`). `index` is the first one's de Bruijn index as Flat writes it
      (`firstFreeIndex`). -/
  | freeVariable (index : Nat)
  /-- Evaluation failed: it reached `error`, or a builtin failed (`CekError`). -/
  | cekError
  /-- Evaluation ran out of budget. 1.64 reports this as a `CekError` too. -/
  | budgetExhausted
  /-- A PlutusV3 script returned something other than `unit` (`InvalidReturnValue`). -/
  | invalidReturnValue
deriving BEq, Repr

instance : ToString EvaluationError where
  toString
    | .plutusCoreVersionNotAvailable v lang pv =>
        let since := match plcVersionIntroducedIn lang v with
          | some intro => s!"only from {intro}"
          | none       => "at no protocol version"
        s!"Plutus Core {v} is not available to {lang.name} at protocol version {pv}, {since}"
    | .freeVariable _     => "the script has a free variable"
    | .cekError           => "evaluation failed"
    | .budgetExhausted    => "evaluation ran out of budget"
    | .invalidReturnValue => "the script returned something other than unit"

/-- The first variable of `t`, in the order 1.64's `checkScope` visits them, that refers
    to neither a binder in `t` nor one of the `depth` binders around it, if there is
    one: its de Bruijn index as Flat writes it, counting from 1 modulo 2 ^ 64, so that
    Flat's index 0 (`Var (2 ^ 64 - 1)` here, see `decodeVar`) gives 0.

    Like `checkScope`, this looks inside neither `constr` nor `case`, not even at the
    scrutinee: a free variable there fails the script only if evaluation reaches it,
    and then as a `cekError` (`OpenTermEvaluatedMachineError`). -/
def firstFreeIndex (depth : Nat) : Term → Option Nat
  | .Var i                => if i < depth then none else some ((i + 1) % 2 ^ 64)
  | .Lam t                => firstFreeIndex (depth + 1) t
  | .Delay t | .Force t   => firstFreeIndex depth t
  | .Apply t u            => firstFreeIndex depth t <|> firstFreeIndex depth u
  | .Constr _ _ | .Case _ _ | .Const _ | .Builtin _ | .Error => none

/-- The term the ledger evaluates for program `p`, a script of ledger language `lang`,
    at major protocol version `pv`: `p`'s body applied to the `Data` arguments `args`
    (`mkTermToEvaluate` in 1.64's `Eval.hs`). The checks, in order:

    1. the program's Plutus Core version is available to `lang` at `pv`
       (`plcVersionAvailableIn`);
    2. the applied term has no free variables outside `constr` and `case`
       (`firstFreeIndex`). -/
def mkTermToEvaluate (lang : PlutusVersion) (pv : MajorProtocolVersion) (p : Program)
    (args : List Data) : Except EvaluationError Term := do
  let .Program version body := p
  unless plcVersionAvailableIn lang pv version do
    throw (.plutusCoreVersionNotAvailable version lang pv)
  let t := applyParams body (args.map fun d => .Const (.Data d))
  if let some i := firstFreeIndex 0 t then throw (.freeVariable i)
  pure t

/-! ## Evaluation contexts -/

/-- The largest `Int64`, which 1.64 gives every cost model parameter the ledger does not
    pass a value for. -/
def int64Max : Int := 9223372036854775807

/-- The names of ledger language `lang`'s cost model parameters, in the order in which the
    ledger lists their values (`ParamName`). -/
def paramNames : PlutusVersion → List String
  | .plutusV1 => paramNamesV1
  | .plutusV2 => paramNamesV2
  | .plutusV3 => paramNamesV3

/-- A warning about the number of cost model parameter values (`CostModelApplyWarn` in
    1.64). -/
inductive CostModelApplyWarn
  /-- More values than names (`CMTooManyParamsWarn`). -/
  | tooManyParams (expected actual : Nat)
  /-- Fewer values than names (`CMTooFewParamsWarn`). -/
  | tooFewParams (expected actual : Nat)
deriving Repr, BEq

/-- The ledger's cost model parameter values `params` for ledger language `lang`, named
    in order (`tagWithParamNames` in 1.64's `Common/ParamName.hs`), and a warning if
    their number is not that of the names. Values past the last name are dropped. Names
    past the last value get `int64Max`, so that what they cost is out of reach. -/
def tagWithParamNames (lang : PlutusVersion) (params : List Int) : CostModelParams × List CostModelApplyWarn :=
  let names    := paramNames lang
  let expected := names.length
  let actual   := params.length
  if expected < actual
    then (names.zip params, [.tooManyParams expected actual])
    else if actual < expected
      then (names.zip (params ++ List.replicate (expected - actual) int64Max), [.tooFewParams expected actual])
      else (names.zip params, [])

/-- The semantics variants ledger language `lang` has, one per range of protocol
    versions (see `PlutusVersion.toSemanticsVariant`). -/
def semanticsVariants : PlutusVersion → List BuiltinSemanticsVariant
  | .plutusV1 | .plutusV2 => [.defaultFunSemanticsVariantA, .defaultFunSemanticsVariantB, .defaultFunSemanticsVariantD]
  | .plutusV3             => [.defaultFunSemanticsVariantC, .defaultFunSemanticsVariantE]

/-- What the ledger needs to run the scripts of one ledger language: the cost model of
    each of the language's semantics variants (`EvaluationContext` in 1.64's `Eval.hs`).
    The ledger builds it from the cost model parameters in the protocol parameters
    (`mkEvaluationContext`), again whenever they change. -/
structure EvaluationContext where
  /-- The ledger language (`_evalCtxLedgerLang`). -/
  lang : PlutusVersion
  /-- The cost model of each of `semanticsVariants lang` (`_evalCtxMachParsCache`). -/
  costModels : List (BuiltinSemanticsVariant × CostModel)

/-- The evaluation context of ledger language `lang` for the ledger's cost model
    parameter values `params`, in the order of `paramNames lang` (`mkEvaluationContext`
    in 1.64's `V1/EvaluationContext.hs` … `V3/EvaluationContext.hs`). The parameters go to
    the default cost model of each of `lang`'s semantics variants
    (`applyCostModelParams`), which fails if one lacks a parameter. Warnings about the
    number of values are left out: they are `tagWithParamNames`'. -/
def mkEvaluationContext (lang : PlutusVersion) (params : List Int) : Except CostModelApplyError EvaluationContext := do
  let (named, _) := tagWithParamNames lang params
  let costModels ← (semanticsVariants lang).mapM (fun v => do
    pure (v, ← applyCostModelParams (defaultCostModel v) named)
  )
  pure ⟨lang, costModels⟩

/-- The evaluation context of ledger language `lang` with each semantics variant's default
    cost model: the costs `cekExecuteProgramWithBudget` charges. The ledger never builds
    this one, as it always applies the protocol parameters (`mkEvaluationContext`). -/
def defaultEvaluationContext (lang : PlutusVersion) : EvaluationContext :=
  ⟨lang, (semanticsVariants lang).map fun v => (v, defaultCostModel v)⟩

/-- The semantics variant of the context's ledger language at major protocol version
    `pv`, and its cost model (`toMachineParameters` in 1.64's `Eval.hs`). A context from
    `mkEvaluationContext` has a cost model for every variant; for any other, 1.64 fails
    where the variant's default stands in here. -/
def EvaluationContext.machineParameters (ctx : EvaluationContext) (pv : MajorProtocolVersion) : BuiltinSemanticsVariant × CostModel :=
  let v := ctx.lang.toSemanticsVariant pv.toProtocolVersion
  (v, ((ctx.costModels.find? (·.1 = v)).map (·.2)).getD (defaultCostModel v))

/-! ## Evaluating scripts -/

/-- Evaluates program `p`, a script of ledger language `lang`, at major protocol
    version `pv` as the ledger does (`evaluateScriptRestricting` in 1.64's `Eval.hs`):
    applied to the `Data` arguments `args`, within `budget`, with the semantics and costs
    that evaluation context `ctx` has for `pv` (`EvaluationContext.machineParameters`).
    Returns the budget spent. The checks, in order:

    1. those of `mkTermToEvaluate`: the Plutus Core version is available, and there are
       no free variables outside `constr` and `case`;
    2. evaluation succeeds within `budget`;
    3. a PlutusV3 script returns `unit` (`validReturnValue`). -/
def evaluateScriptRestricting (lang : PlutusVersion) (pv : MajorProtocolVersion) (ctx : EvaluationContext) (budget : ExBudget) (p : Program) (args : List Data) : Except EvaluationError ExBudget := do
  let t               ← mkTermToEvaluate lang pv p args
  let ⟨version, _⟩    := p
  let (semVar, costs) := ctx.machineParameters pv
  match cekExecuteProgramWithCostModel (.Program version t) semVar pv.toProtocolVersion costs [] budget with
  | .Success result spent => if validReturnValue lang result then pure spent else throw .invalidReturnValue
  | .EvaluationError      => throw .cekError
  | .BudgetExhausted _    => throw .budgetExhausted

end PlutusCore.UPLC.LedgerEvaluation
