import Blaster
import PlutusCore.UPLC

-- https://github.com/input-output-hk/PlutusCoreBlaster/issues/92
--
-- In Plutus 1.64 a list's element type is part of its type, even when the list
-- is empty, and `mkCons` fails unless the element has exactly that type
-- (`mkCons` in `Default/Builtins.hs`). So `Const.ConstList` and
-- `Const.ConstArray` record their element type: the text parser and the Flat
-- decoder fill it in, and the builtins and `case` keep it.
--
-- Every expected outcome below is what Plutus 1.64.0.0's `uplc evaluate` gives
-- for the same program.
namespace Tests.Issue92

open PlutusCore.UPLC.BuiltinFunctions.List (mkCons)
open PlutusCore.UPLC.CekMachine
open PlutusCore.UPLC.CekValue
open PlutusCore.UPLC.FlatEncoding (decodeProgramFromHexString)
open PlutusCore.UPLC.TextEncoding (programFromString?)
open PlutusCore.UPLC.Term

/-! ## Programs -/

private structure Case where
  /-- The body of a `(program 1.1.0 _)`. -/
  term     : String
  /-- The result, as `uplc` prints it, or `none` if evaluation fails. -/
  expected : Option String

private def cases : List Case :=
  [ -- The issue's examples.
    ⟨"[(force (builtin mkCons)) (con bool True) (con (list integer) [])]", none⟩
  , ⟨"[(force (builtin mkCons)) (con (list bool) []) (con (list (list integer)) [[]])]", none⟩
  , ⟨"[(force (builtin mkCons)) (con integer 3) (con (list integer) [])]",
      some "(con (list integer) [3])"⟩
  , ⟨"[(force (builtin mkCons)) (con (list integer) []) (con (list (list integer)) [[]])]",
      some "(con (list (list integer)) [[], []])"⟩
    -- Array and pair element types.
  , ⟨"[(force (builtin mkCons)) (con (array bool) []) (con (list (array integer)) [])]", none⟩
  , ⟨"[(force (builtin mkCons)) (con (array integer) []) (con (list (array integer)) [])]",
      some "(con (list (array integer)) [[]])"⟩
  , ⟨"[(force (builtin mkCons)) (con (pair integer (list bool)) (1, [])) (con (list (pair integer (list integer))) [])]",
      none⟩
  , ⟨"[(force (builtin mkCons)) (con (pair integer (list integer)) (1, [])) (con (list (pair integer (list integer))) [])]",
      some "(con (list (pair integer (list integer))) [(1, [])])"⟩
    -- `tailList`, `dropList`, `listToArray` and `case` keep the element type.
  , ⟨"[(force (builtin mkCons)) (con bool True) [(force (builtin tailList)) (con (list integer) [1])]]", none⟩
  , ⟨"[(force (builtin mkCons)) (con bool True) [(force (builtin dropList)) (con integer 5) (con (list integer) [1])]]",
      none⟩
  , ⟨"[(force (builtin mkCons)) [(force (builtin listToArray)) (con (list bool) [])] (con (list (array integer)) [])]",
      none⟩
  , ⟨"[(force (builtin mkCons)) [(force (builtin listToArray)) (con (list integer) [])] (con (list (array integer)) [])]",
      some "(con (list (array integer)) [[]])"⟩
  , ⟨"[(force (builtin mkCons)) [(force (builtin listToArray)) [(builtin mkNilData) (con unit ())]] (con (list (array data)) [])]",
      some "(con (list (array data)) [[]])"⟩
  , ⟨"(case (con (list integer) [1]) (lam h (lam t [(force (builtin mkCons)) (con bool True) t])))", none⟩
  , ⟨"(case (con (list integer) [1]) (lam h (lam t [(force (builtin mkCons)) (con integer 2) t])))",
      some "(con (list integer) [2])"⟩
    -- Lists of data and of pairs of data.
  , ⟨"[(force (builtin mkCons)) (con integer 1) [(builtin mkNilData) (con unit ())]]", none⟩
  , ⟨"[(force (builtin mkCons)) [(builtin mkPairData) (con data (I 1)) (con data (I 2))] [(builtin mkNilPairData) (con unit ())]]",
      some "(con (list (pair data data)) [(I 1, I 2)])"⟩
    -- Builtins that take a list of one element type check it too, here at no cost
    -- (see `Tests/UPLC/BuiltinUnlifting.lean`).
  , ⟨"[(builtin writeBits) (con bytestring #00) (con (list bool) []) (con bool True)]", none⟩
  , ⟨"[(builtin writeBits) (con bytestring #00) (con (list integer) []) (con bool True)]",
      some "(con bytestring #00)"⟩
  , ⟨"[(builtin bls12_381_G1_multiScalarMul) (con (list integer) []) (con (list integer) [])]", none⟩
  , ⟨"[(builtin bls12_381_G1_multiScalarMul) (con (list integer) []) (con (list bls12_381_G1_element) [])]",
      some "(con bls12_381_G1_element 0xc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)"⟩ ]

private def program (term : String) : Option Program :=
  programFromString? s!"(program 1.1.0 {term})"

/-- The cases whose result differs from 1.64's. Results are compared with
    `BEq Const`, which compares element types too. -/
private def mismatches : List String :=
  cases.filterMap fun c =>
    let got := (program c.term).map (cekExecuteProgram · [] 100)
    let ok := match got, c.expected.map program with
      | some .Error, none => true
      | some (.Halt (.VCon v)), some (some (.Program _ (.Const e))) => v == e
      | _, _ => false
    if ok then none else some c.term

/-- info: [] -/
#guard_msgs in #eval mismatches

/-! ## Decoding fills in the element type -/

#guard program "(con (list integer) [])" ==
  some (.Program (.Version 1 1 0) (.Const (.ConstList (.AtomicType .TypeInteger) [])))
#guard program "(con (list (list integer)) [[]])" ==
  some (.Program (.Version 1 1 0) (.Const (.ConstList (.TypeOperator (.TypeList (.AtomicType .TypeInteger)))
    [.ConstList (.AtomicType .TypeInteger) []])))
#guard program "(con (array bool) [])" ==
  some (.Program (.Version 1 1 0) (.Const (.ConstArray (.AtomicType .TypeBool) [])))
-- The element type is part of the constant, so these differ.
#guard program "(con (list integer) [])" != program "(con (list bool) [])"

-- The issue's examples as Flat, from `uplc convert --of flat`.
#guard (decodeProgramFromHexString "0101003357409452f581").map (cekExecuteProgram · [] 20) == some .Error
#guard (decodeProgramFromHexString "01010033574097ad04bd6f5821").map (cekExecuteProgram · [] 20) == some .Error
#guard decodeProgramFromHexString "0101003357409452f581" == program
  "[(force (builtin mkCons)) (con bool True) (con (list integer) [])]"
#guard decodeProgramFromHexString "01010033574097ad04bd6f5821" == program
  "[(force (builtin mkCons)) (con (list bool) []) (con (list (list integer)) [[]])]"

/-! ## Symbolic elements

`mkCons` takes its arguments last first. -/

example : ∀ (t : BuiltinType) (x : Const), x.type ≠ t →
    mkCons [.VCon (.ConstList t []), .VCon x] = none := by
  blaster

example : ∀ (t : BuiltinType) (x : Const) (xs : List Const), x.type = t →
    mkCons [.VCon (.ConstList t xs), .VCon x] = some (.VCon (.ConstList t (x :: xs))) := by
  blaster

end Tests.Issue92
