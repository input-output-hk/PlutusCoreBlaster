import Blaster
import PlutusCore.UPLC

-- https://github.com/input-output-hk/PlutusCoreBlaster/issues/90
--
-- Plutus 1.64 reads `sliceByteString`'s start and length as `Int`, a 64-bit
-- integer, in every semantics variant (`sliceByteStringD :: Int -> Int -> ...`
-- in `Builtins.hs`). Reading an integer outside [-2^63, 2^63 - 1] fails, so the
-- call is an evaluation failure, and the builtin is not costed. Inside that
-- range, a start or length past either end of the bytestring is clamped
-- (`take n (drop start bs)`).
--
-- Every expected outcome below is what Plutus 1.64.0.0's
-- `uplc evaluate -S <variant>` gives for the same call.
namespace Tests.Issue90

open PlutusCore.Default (BuiltinSemanticsVariant PlutusVersion ProtocolVersion)
open PlutusCore.ByteString (ByteString)
open PlutusCore.UPLC.BuiltinFunctions.Evaluate (evaluateBuiltinFunction)
open PlutusCore.UPLC.CekMachine
open PlutusCore.UPLC.CekValue
open PlutusCore.UPLC.ExBudget (ExBudget)
open PlutusCore.UPLC.Term (BuiltinFun Const Program Term)
open PlutusCore.UPLC.Utils (isSuccessful)

/-! ## Arguments -/

/-- 2^63. -/
private def bound : Int := 9223372036854775808

private def maxInt   : Int := bound - 1
private def minInt   : Int := -bound
private def aboveMax : Int := bound
private def belowMin : Int := -bound - 1
/-- The value in the issue's report. -/
private def twoTo64  : Int := 18446744073709551616

private def bytes (s : String) : Const := .ByteString ⟨s⟩

/-! ## Calling the builtin under each variant -/

private def variants : List (Char × BuiltinSemanticsVariant) :=
  [ ('A', .defaultFunSemanticsVariantA)
  , ('B', .defaultFunSemanticsVariantB)
  , ('C', .defaultFunSemanticsVariantC)
  , ('D', .defaultFunSemanticsVariantD)
  , ('E', .defaultFunSemanticsVariantE)
  ]

/-- The arguments as the CEK machine passes them: last argument first. -/
private def stack (args : List Const) : List CekValue := (CekValue.VCon <$> args).reverse

private structure Case where
  start    : Int
  length   : Int
  input    : String
  /-- The result in every variant, or `none` if the call fails. -/
  expected : Option String

/-- The variants under which `sliceByteString start length input` does not give
    the expected result, with what it gives. -/
private def mismatches (cases : List Case) : List String :=
  cases.flatMap fun c =>
    variants.filterMap fun (letter, v) =>
      let got := evaluateBuiltinFunction v .SliceByteString
        (stack [.Integer c.start, .Integer c.length, bytes c.input])
      let expected := c.expected.map fun s => CekValue.VCon (bytes s)
      if got == expected
        then none
        else some s!"{letter}: sliceByteString {c.start} {c.length} {repr c.input}"

private def cases : List Case :=
  [ -- The start at each end of the range, and just outside it.
    ⟨maxInt,   1, "ab", some ""⟩
  , ⟨minInt,   1, "ab", some "a"⟩
  , ⟨aboveMax, 1, "ab", none⟩
  , ⟨belowMin, 1, "ab", none⟩
  , ⟨twoTo64,  1, "ab", none⟩
    -- The length at each end of the range, and just outside it.
  , ⟨0, maxInt,   "ab", some "ab"⟩
  , ⟨0, minInt,   "ab", some ""⟩
  , ⟨0, aboveMax, "ab", none⟩
  , ⟨0, belowMin, "ab", none⟩
  , ⟨0, twoTo64,  "ab", none⟩
  , ⟨1, maxInt,  "abc", some "bc"⟩
    -- Both out of range, and on an empty bytestring.
  , ⟨aboveMax, aboveMax, "ab", none⟩
  , ⟨belowMin, 0, "", none⟩ ]

/-- info: [] -/
#guard_msgs in #eval mismatches cases

/-! ## Through the CEK machine -/

/-- `[(builtin sliceByteString) (con integer start) (con integer length) (con bytestring input)]` -/
private def slice (start length : Int) (input : Const) : Program :=
  .Program (.Version 1 1 0)
    (.Apply (.Apply (.Apply (.Builtin .SliceByteString) (.Const (.Integer start)))
      (.Const (.Integer length))) (.Const input))

private def errors : State → Bool
  | .Error => true
  | _      => false

-- The issue's report. `cekExecuteProgram` runs variant E.
#guard errors (cekExecuteProgram (slice twoTo64 1 (bytes "ab")) [] 20)
#guard errors (cekExecuteProgram (slice 0 twoTo64 (bytes "ab")) [] 20)
#guard cekExecuteProgram (slice maxInt 1 (bytes "ab")) [] 20 = .Halt (.VCon (bytes ""))
#guard cekExecuteProgram (slice 0 maxInt (bytes "ab")) [] 20 = .Halt (.VCon (bytes "ab"))

/-- A ledger language and protocol version for each variant: V1/V2 run A before
    protocol version 9, B up to 10 and D from 11; V3 runs C up to 10 and E from
    11. -/
private def languages : List (Char × PlutusVersion × ProtocolVersion) :=
  [ ('A', .plutusV1, .preConway)
  , ('B', .plutusV2, .postConwayPreVanRossem)
  , ('C', .plutusV3, .postConwayPreVanRossem)
  , ('D', .plutusV1, .postVanRossem)
  , ('E', .plutusV3, .postVanRossem) ]

/-- What `uplc evaluate -c` spends on `slice _ _ #6162` with both integers in
    range. -/
private def cost : Char → Nat × Nat
  | 'A' => (426418, 804)
  | _   => (132568, 804)

private def budget : ExBudget := ⟨⟨10_000_000_000⟩, ⟨100_000_000⟩⟩

/-- `budget` covers the run; `justShort` is one CPU unit short of it, so the run
    can pay for the machine steps but not for the builtin. -/
private def justShort (c : Char) : ExBudget := ⟨⟨(cost c).1 - 1⟩, ⟨(cost c).2⟩⟩

private def outcome : EvaluationResult → String
  | .Success (.VCon (.ByteString b)) spent =>
      s!"{repr b.data} {spent.exBudgetCPU.unExCPU} {spent.exBudgetMemory.unExMemory}"
  | .Success        .. => "other result"
  | .EvaluationError   => "error"
  | .BudgetExhausted _ => "exhausted"

/-- The variants where the run's outcome differs from `expected c`. -/
private def runMismatches (p : Program) (b : Char → ExBudget) (expected : Char → String) : List String :=
  languages.filterMap fun (c, lang, pv) =>
    let got := outcome (cekExecuteProgramWithBudget p lang pv [] (b c))
    if got == expected c then none else some s!"{c}: expected {expected c}, got {got}"

private def spends (s : String) (c : Char) : String := s!"{repr s} {(cost c).1} {(cost c).2}"

-- `#eval!`: the budgeted machine's termination proof is `sorry`.
/-- info: [] -/
#guard_msgs in #eval!
  runMismatches (slice maxInt 1 (bytes "ab")) (fun _ => budget) (spends "") ++
  runMismatches (slice minInt 1 (bytes "ab")) (fun _ => budget) (spends "a") ++
  runMismatches (slice 0 maxInt (bytes "ab")) (fun _ => budget) (spends "ab") ++
  runMismatches (slice 0 minInt (bytes "ab")) (fun _ => budget) (spends "") ++
  runMismatches (slice aboveMax 1 (bytes "ab")) (fun _ => budget) (fun _ => "error") ++
  runMismatches (slice 0 belowMin (bytes "ab")) (fun _ => budget) (fun _ => "error")

/-! An integer out of range fails the call before the builtin is costed, as
`uplc evaluate -R` shows. So with `justShort` the call fails, where the same
call in range runs out of budget. -/

/-- info: [] -/
#guard_msgs in #eval!
  runMismatches (slice maxInt 1 (bytes "ab")) justShort (fun _ => "exhausted") ++
  runMismatches (slice 0 maxInt (bytes "ab")) justShort (fun _ => "exhausted") ++
  runMismatches (slice aboveMax 1 (bytes "ab")) justShort (fun _ => "error") ++
  runMismatches (slice belowMin 1 (bytes "ab")) justShort (fun _ => "error") ++
  runMismatches (slice 0 aboveMax (bytes "ab")) justShort (fun _ => "error") ++
  runMismatches (slice 0 belowMin (bytes "ab")) justShort (fun _ => "error")

/-! ## Symbolic arguments

The range is a precondition of success, and Blaster can use it. -/

example : ∀ s n : Int, -bound ≤ s → s < bound → -bound ≤ n → n < bound →
  isSuccessful (cekExecuteProgram (slice s n (bytes "ab")) [] 20) := by blaster

example : ∀ s n : Int, s < -bound ∨ bound ≤ s →
  cekExecuteProgram (slice s n (bytes "ab")) [] 20 = .Error := by blaster

example : ∀ s n : Int, n < -bound ∨ bound ≤ n →
  cekExecuteProgram (slice s n (bytes "ab")) [] 20 = .Error := by blaster

end Tests.Issue90
