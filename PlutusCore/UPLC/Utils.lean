import PlutusCore.Default
import PlutusCore.UPLC.CekMachine
import PlutusCore.UPLC.CekValue
import PlutusCore.UPLC.Term

namespace PlutusCore.UPLC.Utils

open PlutusCore.Default (PlutusVersion)
open PlutusCore.Integer (Integer)
open CekMachine
open CekValue (CekValue)
open Term

/-! Helpers and Predicates -/

/-- Return CekValue from in Halt State, if any -/
def fromHaltState (s : State) : Option CekValue :=
  match s with
  | .Halt cv => some cv
  | _ => none

/-- Return Integer from Halt State, if any -/
def fromFrameToInt (s : State): Option Integer :=
  match s with
  | .Halt (.VCon (Const.Integer x)) => some x
  | _ => none

def isErrorState : State -> Prop
 | State.Error => True
 | _ => False

def isHaltState : State -> Prop
 | .Halt _ => True
 | _ => False

/-- An unfinished execution at the verification step limit. This is not rejection. -/
def isExhausted : State → Prop
 | .BudgetExhausted => True
 | _ => False

def isSuccessful := isHaltState

/-- Whether a script of ledger language `lang` may return the value `v`: a PlutusV3
    script must return `unit`, and a PlutusV1 or PlutusV2 script may return anything
    (`processLogsAndErrors` in 1.64's `PlutusLedgerApi/Common/Eval.hs`). -/
def validReturnValue : PlutusVersion → CekValue → Bool
  | .plutusV3, .VCon .Unit => true
  | .plutusV3, _           => false
  | _        , _           => true

/-- Execution succeeds as the ledger counts it for a script of ledger language `lang`:
    it halts with a value that `validReturnValue` accepts. `isSuccessful` accepts any
    halted state, so a proof that a PlutusV3 validator succeeds should use this
    instead. Like `validReturnValue`, this is ledger behaviour and may move to
    CardanoLedgerApiBlaster (see `LedgerEvaluation`). -/
def isSuccessfulFor (lang : PlutusVersion) : State → Prop
  | .Halt v => validReturnValue lang v = true
  | _       => False

/-- Execution is considered as unsuccessful when evaluation ends with either Error or BudgetExhausted -/
def isUnsuccessful : State → Prop
 | .Error
 | .BudgetExhausted => True
 | _ => False

end PlutusCore.UPLC.Utils
