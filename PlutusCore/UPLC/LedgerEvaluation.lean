import PlutusCore.Data
import PlutusCore.Default
import PlutusCore.UPLC.CekMachine
import PlutusCore.UPLC.ExBudget
import PlutusCore.UPLC.Term
import PlutusCore.UPLC.Utils

namespace PlutusCore.UPLC.LedgerEvaluation

open PlutusCore.Data (Data)
open PlutusCore.Default (MajorProtocolVersion PlutusVersion plcVersionAvailableIn)
open PlutusCore.UPLC.CekMachine
open PlutusCore.UPLC.ExBudget (ExBudget)
open PlutusCore.UPLC.Term
open PlutusCore.UPLC.Utils (validReturnValue)

/-! # Evaluating a script as the ledger does

Before the ledger runs a decoded script it checks the script's Plutus Core version and
that the script, applied to its arguments, has no free variables outside `constr` and
`case`. After running it, it checks the value a PlutusV3 script returns. This follows
`mkTermToEvaluate`, `evaluateScriptRestricting` and `processLogsAndErrors` in 1.64's
`PlutusLedgerApi/Common/Eval.hs`. Decoding the script, with its own checks, is
`ScriptEncoding.deserialiseScript`.

Upstream, this is part of `plutus-ledger-api`, not `plutus-core`, so this module may
move to CardanoLedgerApiBlaster, the Lean model of that API. So may
`Utils.validReturnValue`, `Utils.isSuccessfulFor` and `Default.plcVersionAvailableIn`.
`firstFreeIndex` would stay here: upstream's `checkScope` is in `plutus-core`. -/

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

/-- Evaluates program `p`, a script of ledger language `lang`, at major protocol
    version `pv` as the ledger does (`evaluateScriptRestricting` in 1.64's `Eval.hs`):
    applied to the `Data` arguments `args`, within `budget`. Returns the budget spent.
    The checks, in order:

    1. those of `mkTermToEvaluate`: the Plutus Core version is available, and there are
       no free variables outside `constr` and `case`;
    2. evaluation succeeds within `budget`;
    3. a PlutusV3 script returns `unit` (`validReturnValue`). -/
def evaluateScriptRestricting (lang : PlutusVersion) (pv : MajorProtocolVersion) (budget : ExBudget)
    (p : Program) (args : List Data) : Except EvaluationError ExBudget := do
  let t ← mkTermToEvaluate lang pv p args
  let .Program version _ := p
  match cekExecuteProgramWithBudget (.Program version t) lang pv.toProtocolVersion [] budget with
  | .Success result spent => if validReturnValue lang result then pure spent else throw .invalidReturnValue
  | .EvaluationError      => throw .cekError
  | .BudgetExhausted _    => throw .budgetExhausted

end PlutusCore.UPLC.LedgerEvaluation
