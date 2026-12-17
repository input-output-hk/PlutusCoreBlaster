import PlutusCore.UPLC.CostModels
import Blaster

open PlutusCore.UPLC.CostModels

example : integerSize 0 = 1 := by decide
#blaster [integerSize 1001 = 1]
#blaster [dataSize (.I 1001) = 5]
#blaster [minArgSize [.VCon (.Data (.I 1001)), .VCon (.Data (.I 1001))] = 5]

-- Both optional lookups preserve the previous proof-indexed definitions.
example (args : List PlutusCore.UPLC.CekValue.CekValue) (i : Nat) :
    argSize args i = (if h : i < args.length then cekValueSize (args.get ⟨i, h⟩) else 1) := by
  unfold argSize
  by_cases h : i < args.length
  · simp [h, List.get_eq_getElem]
  · simp [h]

example (args : List PlutusCore.UPLC.CekValue.CekValue) (i : Nat) :
    argListLen args i = (if h : i < args.length then
      match args.get ⟨i, h⟩ with
      | .VCon (.ConstList _ cs) => cs.length
      | _ => 0
    else 0) := by
  unfold argListLen
  by_cases h : i < args.length
  · simp only [List.getElem?_eq_getElem h, dif_pos h, List.get_eq_getElem]
    cases args[i] <;> rfl
  · simp [h]

#blaster [∀ n : Int, argSize [.VCon (.Integer n)] 0 = integerSize n]
#blaster [∀ n : Int, minArgSize [.VCon (.Integer n), .VCon (.Integer 0)] = 1]
#blaster [∀ (t : PlutusCore.UPLC.Term.BuiltinType) (cs : List PlutusCore.UPLC.Term.Const),
  argListLen [.VCon (.ConstList t cs)] 0 = cs.length]
#blaster [∀ n : Int, argSize [.VCon (.Integer n)] 1 = 1]
#blaster [∀ (t : PlutusCore.UPLC.Term.BuiltinType) (cs : List PlutusCore.UPLC.Term.Const),
  argListLen [.VCon (.ConstList t cs)] 1 = 0]

-- Lists are measured by length (`ExMemoryUsage [a]`), whatever their elements, so
-- `listToArray` costs the same for every list form of the same length.
#blaster [∀ (t : PlutusCore.UPLC.Term.BuiltinType) (cs : List PlutusCore.UPLC.Term.Const),
  argSize [.VCon (.ConstList t cs)] 0 = cs.length]
#blaster [∀ (t : PlutusCore.UPLC.Term.BuiltinType) (cs : List PlutusCore.UPLC.Term.Const),
  builtinCostSelected .defaultFunSemanticsVariantE .ListToArray [.VCon (.ConstList t cs)] = ⟨⟨1000 + 24838 * cs.length⟩, ⟨7 + cs.length⟩⟩]
#blaster [∀ ds : List PlutusCore.Data.Data,
  builtinCostSelected .defaultFunSemanticsVariantE .ListToArray [.VCon (.ConstDataList ds)] = ⟨⟨1000 + 24838 * ds.length⟩, ⟨7 + ds.length⟩⟩]
#blaster [∀ ps : List (PlutusCore.Data.Data × PlutusCore.Data.Data),
  builtinCostSelected .defaultFunSemanticsVariantE .ListToArray [.VCon (.ConstPairDataList ps)] = ⟨⟨1000 + 24838 * ps.length⟩, ⟨7 + ps.length⟩⟩]
