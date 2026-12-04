import Blaster
import PlutusCore.UPLC

-- https://github.com/input-output-hk/PlutusCoreBlaster/issues/89
--
-- Under semantics variants D and E, which the ledger uses from protocol version
-- 11, Plutus 1.64 changes three more builtins (`Default/Builtins.hs`):
--
-- - `bls12_381_G1_scalarMul` and `bls12_381_G2_scalarMul` fail unless the scalar
--   is in [-2^4095, 2^4095 - 1] (`scalarMulE` in `Crypto/BLS12_381/G1.hs`);
-- - `writeBits` fails on a bytestring longer than 4,096 bytes;
-- - `shiftByteString` and `rotateByteString` read the amount as an `Int`, so an
--   amount outside [-2^63, 2^63 - 1] cannot be read.
--
-- Variants A–C have none of these limits.
--
-- Every expected outcome below is what Plutus 1.64.0.0's
-- `uplc evaluate -S <variant>` gives for the same program.
namespace Tests.Issue89

open PlutusCore.ByteString (ByteString)
open PlutusCore.Crypto.BLS12_381.G1 (BLS12_381_G1_Element)
open PlutusCore.Default (BuiltinSemanticsVariant PlutusVersion ProtocolVersion)
open PlutusCore.UPLC.BuiltinFunctions.Bitwise (writeBits)
open PlutusCore.UPLC.BuiltinFunctions.Crypto (bls12381G1ScalarMul)
open PlutusCore.UPLC.CekMachine
open PlutusCore.UPLC.CekValue
open PlutusCore.UPLC.ExBudget (ExBudget)
open PlutusCore.UPLC.TextEncoding (programFromString?)
open PlutusCore.UPLC.Term

set_option warn.sorry false

private abbrev A := BuiltinSemanticsVariant.defaultFunSemanticsVariantA
private abbrev C := BuiltinSemanticsVariant.defaultFunSemanticsVariantC
private abbrev D := BuiltinSemanticsVariant.defaultFunSemanticsVariantD
private abbrev E := BuiltinSemanticsVariant.defaultFunSemanticsVariantE

/-! ## Arguments -/

/-- 2^4095: the scalar bound. -/
private def scalarBound : Int := 2 ^ 4095
/-- 2^63: the `Int` bound. -/
private def intBound : Int := 2 ^ 63

/-- `n` zero bytes, in hex. -/
private def zeros (n : Nat) : String := String.mk (List.replicate (2 * n) '0')

/-- The identity points of G1 and G2, compressed. Any multiple of one is the
    identity, which keeps these tests fast: the interpreter takes about 6 s to
    multiply another point by a 4,096-bit scalar. -/
private def g1Zero : String := "0xc" ++ String.mk (List.replicate 95 '0')
private def g2Zero : String := "0xc" ++ String.mk (List.replicate 191 '0')
/-- The generator of G1, compressed. -/
private def g1Gen : String :=
  "0x97f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb"

private def writeBitsTerm (bytes : Nat) (ixs : String) : String :=
  s!"[(builtin writeBits) (con bytestring #{zeros bytes}) (con (list integer) [{ixs}]) (con bool True)]"
private def g1ScalarMul (n : Int) (p : String := g1Zero) : String :=
  s!"[(builtin bls12_381_G1_scalarMul) (con integer {n}) (con bls12_381_G1_element {p})]"
private def g2ScalarMul (n : Int) : String :=
  s!"[(builtin bls12_381_G2_scalarMul) (con integer {n}) (con bls12_381_G2_element {g2Zero})]"
private def shift (bytes : String) (n : Int) : String :=
  s!"[(builtin shiftByteString) (con bytestring #{bytes}) (con integer {n})]"
private def rotate (bytes : String) (n : Int) : String :=
  s!"[(builtin rotateByteString) (con bytestring #{bytes}) (con integer {n})]"

/-! ## Programs -/

private structure Case where
  variants : List BuiltinSemanticsVariant
  /-- The body of a `(program 1.1.0 _)`. -/
  term     : String
  /-- The result, as `uplc` prints it, or `none` if evaluation fails. -/
  expected : Option String

private def cases : List Case :=
  [ -- `writeBits`: at most 4,096 bytes under D and E, also when no bit is written.
    ⟨[A, C, D, E], writeBitsTerm 4096 "0", some s!"(con bytestring #{zeros 4095}01)"⟩
  , ⟨[A, C], writeBitsTerm 4097 "0", some s!"(con bytestring #{zeros 4096}01)"⟩
  , ⟨[D, E], writeBitsTerm 4097 "0", none⟩
  , ⟨[A, C], writeBitsTerm 4097 "", some s!"(con bytestring #{zeros 4097})"⟩
  , ⟨[D, E], writeBitsTerm 4097 "", none⟩
    -- `scalarMul`: the scalar is in [-2^4095, 2^4095 - 1] under D and E.
  , ⟨[A, C, D, E], g1ScalarMul (scalarBound - 1), some s!"(con bls12_381_G1_element {g1Zero})"⟩
  , ⟨[A, C, D, E], g1ScalarMul (-scalarBound), some s!"(con bls12_381_G1_element {g1Zero})"⟩
  , ⟨[A, C], g1ScalarMul scalarBound, some s!"(con bls12_381_G1_element {g1Zero})"⟩
  , ⟨[D, E], g1ScalarMul scalarBound, none⟩
  , ⟨[A, C], g1ScalarMul (-scalarBound - 1), some s!"(con bls12_381_G1_element {g1Zero})"⟩
  , ⟨[D, E], g1ScalarMul (-scalarBound - 1), none⟩
  , ⟨[A, C, D, E], g2ScalarMul (scalarBound - 1), some s!"(con bls12_381_G2_element {g2Zero})"⟩
  , ⟨[A, C, D, E], g2ScalarMul (-scalarBound), some s!"(con bls12_381_G2_element {g2Zero})"⟩
  , ⟨[A, C], g2ScalarMul scalarBound, some s!"(con bls12_381_G2_element {g2Zero})"⟩
  , ⟨[D, E], g2ScalarMul scalarBound, none⟩
  , ⟨[A, C], g2ScalarMul (-scalarBound - 1), some s!"(con bls12_381_G2_element {g2Zero})"⟩
  , ⟨[D, E], g2ScalarMul (-scalarBound - 1), none⟩
    -- Past the bound, C multiplies as usual.
  , ⟨[C], g1ScalarMul scalarBound g1Gen, some ("(con bls12_381_G1_element " ++
      "0x92021779526966ee3dac91e2425cfaaea8f2345d33d7d09ccf6373138b4776d546f6bc11ac87f8e24bbe858eb41b192f)")⟩
    -- `shiftByteString` and `rotateByteString`: the amount is an `Int` under D and
    -- E, any integer under A–C.
  , ⟨[A, C, D, E], shift "ff" (intBound - 1), some "(con bytestring #00)"⟩
  , ⟨[A, C, D, E], shift "ff" (-intBound), some "(con bytestring #00)"⟩
  , ⟨[A, C], shift "ff" intBound, some "(con bytestring #00)"⟩
  , ⟨[D, E], shift "ff" intBound, none⟩
  , ⟨[A, C], shift "ff" (-intBound - 1), some "(con bytestring #00)"⟩
  , ⟨[D, E], shift "ff" (-intBound - 1), none⟩
  , ⟨[A, C], shift "ff" (2 ^ 64), some "(con bytestring #00)"⟩
  , ⟨[D, E], shift "ff" (2 ^ 64), none⟩
  , ⟨[A, C, D, E], rotate "01" (intBound - 1), some "(con bytestring #80)"⟩
  , ⟨[A, C, D, E], rotate "01" (-intBound), some "(con bytestring #01)"⟩
  , ⟨[A, C], rotate "01" intBound, some "(con bytestring #01)"⟩
  , ⟨[D, E], rotate "01" intBound, none⟩
  , ⟨[A, C], rotate "01" (-intBound - 1), some "(con bytestring #80)"⟩
  , ⟨[D, E], rotate "01" (-intBound - 1), none⟩
  , ⟨[A, C], rotate "01" (2 ^ 64 + 1), some "(con bytestring #02)"⟩
  , ⟨[D, E], rotate "01" (2 ^ 64 + 1), none⟩
  , ⟨[A, C], rotate "01" (-2 ^ 64 - 1), some "(con bytestring #80)"⟩
  , ⟨[D, E], rotate "01" (-2 ^ 64 - 1), none⟩ ]

private def program (term : String) : Option Program :=
  programFromString? s!"(program 1.1.0 {term})"

/-- The variant's letter, for messages. -/
private def letter : BuiltinSemanticsVariant → String
  | .defaultFunSemanticsVariantA => "A"
  | .defaultFunSemanticsVariantB => "B"
  | .defaultFunSemanticsVariantC => "C"
  | .defaultFunSemanticsVariantD => "D"
  | .defaultFunSemanticsVariantE => "E"

/-- The cases whose result differs from 1.64's, with the variant. Results are
    compared with `BEq Const`. -/
private def mismatches : List String :=
  cases.flatMap fun c => c.variants.filterMap fun v =>
    let got := (program c.term).map (cekExecuteProgramWithSemanticVariant v default · [] 20)
    let ok := match got, c.expected.map program with
      | some .Error, none => true
      | some (.Halt (.VCon r)), some (some (.Program _ (.Const e))) => r == e
      | _, _ => false
    if ok then none else some s!"{letter v}: {c.term.take 60}"

/-- info: [] -/
#guard_msgs in #eval mismatches

/-! ## Budgets

A call that succeeds under A–C past a D/E limit costs what it costs within the
limit. The budgets are `uplc evaluate -c -S <variant>`'s. -/

private def maxBudget : ExBudget :=
  { exBudgetCPU    := { unExCPU    := 10_000_000_000 }
  , exBudgetMemory := { unExMemory := 10_000_000_000 } }

/-- The budget a successful run spends, under the variant that the ledger uses
    for `lv` at `pv`. -/
private def spent (term : String) (lv : PlutusVersion) (pv : ProtocolVersion) : Option (Nat × Nat) :=
  match (program term).map (cekExecuteProgramWithBudget · lv pv [] maxBudget) with
  | some (.Success _ b) => some (b.exBudgetCPU.unExCPU, b.exBudgetMemory.unExMemory)
  | _ => none

-- V3 at protocol version 9–10 uses C, and at 11 uses E.
#guard spent (g1ScalarMul scalarBound) .plutusV3 .postConwayPreVanRossem == some (77080658, 618)
#guard spent (g1ScalarMul (scalarBound - 1)) .plutusV3 .postVanRossem == some (77080658, 618)
#guard spent (g2ScalarMul (-scalarBound - 1)) .plutusV3 .postConwayPreVanRossem == some (160000550, 636)
#guard spent (g2ScalarMul (scalarBound - 1)) .plutusV3 .postVanRossem == some (160000550, 636)
#guard spent (writeBitsTerm 4097 "0") .plutusV3 .postConwayPreVanRossem == some (412093, 1313)
#guard spent (writeBitsTerm 4096 "0") .plutusV3 .postVanRossem == some (412093, 1312)
#guard spent (shift "ff" (2 ^ 64)) .plutusV3 .postConwayPreVanRossem == some (247561, 601)
#guard spent (rotate "01" (2 ^ 64 + 1)) .plutusV3 .postConwayPreVanRossem == some (248291, 601)
#guard spent (rotate "01" (intBound - 1)) .plutusV3 .postVanRossem == some (248291, 601)

/-! ## Symbolic arguments

The CEK machine passes the arguments last first. -/

example : ∀ (s : ByteString) (t : BuiltinType) (ixs : List Const) (x : Bool), 4096 < s.length →
    writeBits E [.VCon (.Bool x), .VCon (.ConstList t ixs), .VCon (.ByteString s)] = none := by
  blaster

example : ∀ (n : Int) (p : BLS12_381_G1_Element), 2 ^ 4095 ≤ n →
    bls12381G1ScalarMul E [.VCon (.Bls12_381_G1_element p), .VCon (.Integer n)] = none := by
  blaster

end Tests.Issue89
