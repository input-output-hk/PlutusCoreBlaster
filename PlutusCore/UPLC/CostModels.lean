/- Cost model for UPLC CEK Machine evaluation -/
import PlutusCore.UPLC.Term
import PlutusCore.UPLC.ExBudget
import PlutusCore.UPLC.CekValue
import PlutusCore.Integer
import PlutusCore.ByteString
import PlutusCore.Default

namespace PlutusCore.UPLC.CostModels

open PlutusCore.UPLC.Term
open PlutusCore.UPLC.ExBudget
open PlutusCore.UPLC.CekValue
open PlutusCore.Integer
open PlutusCore.Data
open PlutusCore.ByteString
open PlutusCore.Default
structure CekMachineCosts where
  -- startup cost
  startupCost : ExBudget
  -- basic cek steps
  stepCostVar : ExBudget
  stepCostConst : ExBudget
  stepCostLam : ExBudget
  stepCostDelay : ExBudget
  stepCostForce : ExBudget
  stepCostApply : ExBudget
  stepCostBuiltin : ExBudget
  stepCostConstr : ExBudget
  stepCostCase : ExBudget
deriving Repr, Inhabited

-- Default CEK machine costs
-- https://github.com/IntersectMBO/plutus/tree/master/plutus-core/cost-model/data
def defaultCekMachineCostsA : CekMachineCosts :=
  { startupCost     := { exBudgetCPU := ⟨100⟩   , exBudgetMemory := ⟨100⟩},
    stepCostVar     := { exBudgetCPU := ⟨23000⟩ , exBudgetMemory := ⟨100⟩},
    stepCostConst   := { exBudgetCPU := ⟨23000⟩ , exBudgetMemory := ⟨100⟩},
    stepCostLam     := { exBudgetCPU := ⟨23000⟩ , exBudgetMemory := ⟨100⟩},
    stepCostDelay   := { exBudgetCPU := ⟨23000⟩ , exBudgetMemory := ⟨100⟩},
    stepCostForce   := { exBudgetCPU := ⟨23000⟩ , exBudgetMemory := ⟨100⟩},
    stepCostApply   := { exBudgetCPU := ⟨23000⟩ , exBudgetMemory := ⟨100⟩},
    stepCostBuiltin := { exBudgetCPU := ⟨23000⟩ , exBudgetMemory := ⟨100⟩},
    stepCostConstr  := { exBudgetCPU := ⟨23000⟩ , exBudgetMemory := ⟨100⟩},
    stepCostCase    := { exBudgetCPU := ⟨23000⟩ , exBudgetMemory := ⟨100⟩},
  }

def defaultCekMachineCostsB : CekMachineCosts :=
  { startupCost     := { exBudgetCPU := ⟨100⟩   , exBudgetMemory := ⟨100⟩},
    stepCostVar     := { exBudgetCPU := ⟨16000⟩ , exBudgetMemory := ⟨100⟩},
    stepCostConst   := { exBudgetCPU := ⟨16000⟩ , exBudgetMemory := ⟨100⟩},
    stepCostLam     := { exBudgetCPU := ⟨16000⟩ , exBudgetMemory := ⟨100⟩},
    stepCostDelay   := { exBudgetCPU := ⟨16000⟩ , exBudgetMemory := ⟨100⟩},
    stepCostForce   := { exBudgetCPU := ⟨16000⟩ , exBudgetMemory := ⟨100⟩},
    stepCostApply   := { exBudgetCPU := ⟨16000⟩ , exBudgetMemory := ⟨100⟩},
    stepCostBuiltin := { exBudgetCPU := ⟨16000⟩ , exBudgetMemory := ⟨100⟩},
    stepCostConstr  := { exBudgetCPU := ⟨16000⟩ , exBudgetMemory := ⟨100⟩},
    stepCostCase    := { exBudgetCPU := ⟨16000⟩ , exBudgetMemory := ⟨100⟩},
  }

def defaultCekMachineCostsC : CekMachineCosts :=
  { startupCost     := { exBudgetCPU := ⟨100⟩   , exBudgetMemory := ⟨100⟩},
    stepCostVar     := { exBudgetCPU := ⟨16000⟩ , exBudgetMemory := ⟨100⟩},
    stepCostConst   := { exBudgetCPU := ⟨16000⟩ , exBudgetMemory := ⟨100⟩},
    stepCostLam     := { exBudgetCPU := ⟨16000⟩ , exBudgetMemory := ⟨100⟩},
    stepCostDelay   := { exBudgetCPU := ⟨16000⟩ , exBudgetMemory := ⟨100⟩},
    stepCostForce   := { exBudgetCPU := ⟨16000⟩ , exBudgetMemory := ⟨100⟩},
    stepCostApply   := { exBudgetCPU := ⟨16000⟩ , exBudgetMemory := ⟨100⟩},
    stepCostBuiltin := { exBudgetCPU := ⟨16000⟩ , exBudgetMemory := ⟨100⟩},
    stepCostConstr  := { exBudgetCPU := ⟨16000⟩ , exBudgetMemory := ⟨100⟩},
    stepCostCase    := { exBudgetCPU := ⟨16000⟩ , exBudgetMemory := ⟨100⟩},
  }

def defaultCekMachineCostsD : CekMachineCosts := defaultCekMachineCostsC
def defaultCekMachineCostsE : CekMachineCosts := defaultCekMachineCostsC

-- Helpers

/-- Recursive logarithm for symbolic costing. Lean's native `Nat.log2` logical
    model uses a higher-order recursor which Blaster cannot translate. -/
def costingLog2 (n : Nat) : Nat :=
  if h : 2 ≤ n then costingLog2 (n / 2) + 1 else 0
termination_by n
decreasing_by exact Nat.log2_terminates _ ‹_›

theorem costingLog2_eq_log2 (n : Nat) : costingLog2 n = n.log2 := by
  induction n using costingLog2.induct with
  | case1 n h ih => rw [costingLog2, Nat.log2_def, dif_pos h, if_pos h, ih]
  | case2 n h    => rw [costingLog2, Nat.log2_def, dif_neg h, if_neg h]

@[csimp] theorem costingLog2_eq_log2' : @costingLog2 = @Nat.log2 := funext costingLog2_eq_log2

/-- Integer size in 64-bit words, with a one-word minimum. -/
def integerSize (i : Integer) : Nat :=
  let n := i.natAbs
  if n == 0 then 1
  else costingLog2 n / 64 + 1


/-- Calculate the size of a bytestring in 8-byte words (minimum 1).
    Matches Haskell's `((n-1) `quot` 8) + 1` — empty bytestring has size 1. -/
def byteStringSize (bs : ByteString) : Nat :=
  let n := bs.data.length
  (n - 1) / 8 + 1  -- saturating subtraction: n=0 gives (0/8)+1 = 1


mutual
  def dataSize (d : Data) : Nat :=
    match d with
    | Data.Constr _ ds => 4 + dataSizeList ds
    | Data.Map kvs => 4 + dataSizeMap kvs
    | Data.List ds => 4 + dataSizeList ds
    | Data.I i => 4 + integerSize i
    | Data.B bs => 4 + byteStringSize bs

  def dataSizeList : List Data → Nat
    | [] => 0
    | d :: ds => dataSize d + dataSizeList ds

  def dataSizeMap : List (Data × Data) → Nat
    | [] => 0
    | (k, v) :: kvs => dataSize k + dataSize v + dataSizeMap kvs
end

-- Count of constructor nodes in a `Data` tree. Matches Haskell's
-- `DataNodeCount` wrapper used to cost `unValueData`.
mutual
  def dataNodeCount (d : Data) : Nat :=
    match d with
    | Data.Constr _ ds => 1 + dataNodeCountList ds
    | Data.Map kvs     => 1 + dataNodeCountMap kvs
    | Data.List ds     => 1 + dataNodeCountList ds
    | Data.I _         => 1
    | Data.B _         => 1

  def dataNodeCountList : List Data → Nat
    | [] => 0
    | d :: ds => dataNodeCount d + dataNodeCountList ds

  def dataNodeCountMap : List (Data × Data) → Nat
    | [] => 0
    | (k, v) :: kvs => dataNodeCount k + dataNodeCount v + dataNodeCountMap kvs
end

/-- Look up `args[i]`, return `dataNodeCount` for `Const.Data`; 0 otherwise. -/
def dataNodeCountArg (args : List CekValue) (i : Nat) : Nat :=
  match args[i]? with
  | some (.VCon (.Data d)) => dataNodeCount d
  | _                      => 0

/-- Size of a const value-/
def constSize (c : Const) : Nat :=
  match c with
  | Const.Integer i => integerSize i
  | Const.ByteString bs => byteStringSize bs
  -- The number of characters (`ExMemoryUsage Text`). Variants D and E cost the
  -- string arguments of `appendString`, `equalsString` and `encodeUtf8`
  -- differently (`textArgSize`).
  | Const.String s => s.length
  | Const.Unit => 0
  | Const.Bool _ => 1
  -- Haskell measures lists and arrays by their length, not their contents
  -- (`ExMemoryUsage [a]` and `ExMemoryUsage (Vector a)`).
  | Const.ConstList _ cs => cs.length
  | Const.ConstDataList ds => ds.length
  | Const.ConstPairDataList ps => ps.length
  | Const.ConstArray _ cs => cs.length
  | Const.Pair (c1, c2) => constSize c1 + constSize c2
  | Const.PairData (d1, d2) => dataSize d1 + dataSize d2
  | Const.Data d => dataSize d
  -- Sizes are in 8-byte words of blst's in-memory representation, matching
  -- ExMemoryUsage.hs (`memSizeBytes / 8`): G1 = 144 bytes = 18 words, G2 = 288
  -- bytes = 36 words, MlResult = 576 bytes = 72 words. Not the compressed
  -- serialization lengths (48/96 bytes for G1/G2).
  | Const.Bls12_381_G1_element _ => 18
  | Const.Bls12_381_G2_element _ => 36
  | Const.Bls12_381_MlResult _ => 72
  -- Cost-model size for `value` is `totalSize` (sum of inner-map sizes),
  -- matching the Haskell `MemUsage Value` instance.
  | Const.Value v => PlutusCore.Value.totalSize v

def cekValueSize (v : CekValue) : Nat :=
  match v with
    | CekValue.VCon c => constSize c
    | _ => 1

def argSize (args : List CekValue) (i : Nat) : Nat :=
  match args[i]? with
  | some arg => cekValueSize arg
  | none => 1

/-- The size of a string under semantics variants D and E: its UTF-8 length in
    bytes divided by 4, rounded down (`ExMemoryUsage TextCostedByByteLength` in
    1.64's `ExMemoryUsage.hs`). -/
def textByteLengthSize (s : String) : Nat :=
  s.utf8ByteSize / 4

/-- `argSize` for the string arguments of `appendString`, `equalsString` and
    `encodeUtf8` under variants D and E, where their 1.64 denotations take
    `TextCostedByByteLength`: a string is measured by `textByteLengthSize`.
    Under A–C they take `Text`, measured by `constSize`. An argument that is
    not a string is measured as by `argSize`; the builtin fails on it. -/
def textArgSize (args : List CekValue) (i : Nat) : Nat :=
  match args[i]? with
  | some (.VCon (.String s)) => textByteLengthSize s
  | _ => argSize args i

/-- Length of the list constant at position i in the CEK args. -/
def argListLen (args : List CekValue) (i : Nat) : Nat :=
  match args[i]? with
  | some arg =>
    match arg with
    | .VCon (.ConstList _ cs) => cs.length
    | _ => 0
  | none => 0

def maxArgSize (args : List CekValue) : Nat :=
  match args.map cekValueSize with
  | [] => 1 -- 1?
  | sizes => sizes.foldl max 1

def minArgSize (args : List CekValue) : Nat :=
  match args.map cekValueSize with
  | [] => 1 -- 1?
  | sizes => sizes.foldl min (sizes.head!)

/-- `ValueMaxDepth` size from Haskell: `floor(log2 outerSize) + 1` plus
    `floor(log2 maxInnerSize) + 1`, with each clamped to 0 when the
    corresponding size is 0. Used to cost `lookupCoin` and `insertCoin`. -/
def valueMaxDepth (args : List CekValue) (i : Nat) : Nat :=
  match args[i]? with
  | some (.VCon (.Value v)) =>
      let outerSize := v.length
      let innerSize := PlutusCore.Value.maxInnerSize v
      let logOuter := if outerSize == 0 then 0 else Nat.log2 outerSize + 1
      let logInner := if innerSize == 0 then 0 else Nat.log2 innerSize + 1
      logOuter + logInner
  | _ => 0

def addedArgSize (args : List CekValue) : Nat :=
  args.foldl (fun acc arg => acc + cekValueSize arg) 0

-- BuiltinCosts
-- Auto-generated by scripts/gen_builtin_costs.py from builtinCostModelA.json
-- Source: https://github.com/IntersectMBO/plutus/tree/master/plutus-core/cost-model/data/
def builtinCostsA (b : BuiltinFun) (args : List CekValue) : ExBudget :=
  match b with
  | BuiltinFun.AddInteger =>
    ⟨⟨205665 + 812 * maxArgSize args⟩, ⟨1 + 1 * maxArgSize args⟩⟩
  | BuiltinFun.AppendByteString =>
    ⟨⟨1000 + 571 * addedArgSize args⟩, ⟨addedArgSize args⟩⟩
  | BuiltinFun.AppendString =>
    ⟨⟨1000 + 24177 * addedArgSize args⟩, ⟨4 + 1 * addedArgSize args⟩⟩
  | BuiltinFun.BData =>
    ⟨⟨1000⟩, ⟨32⟩⟩
  | BuiltinFun.Blake2b_224 =>
    ⟨⟨207616 + 8310 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.Blake2b_256 =>
    ⟨⟨117366 + 10475 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.Bls12_381_G1_add =>
    ⟨⟨962335⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G1_compress =>
    ⟨⟨2780678⟩, ⟨6⟩⟩
  | BuiltinFun.Bls12_381_G1_equal =>
    ⟨⟨442008⟩, ⟨1⟩⟩
  | BuiltinFun.Bls12_381_G1_hashToGroup =>
    -- Source: bls12_381_G1_hashToGroup msg dst; CEK args = [dst, msg].
    -- CPU: linear_in_x → slope * size(msg) = argSize args 1.
    ⟨⟨52538055 + 3756 * argSize args 1⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G1_neg =>
    ⟨⟨267929⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G1_scalarMul =>
    -- Source: bls12_381_G1_scalarMul z x (z=scalar, x=point); CEK args = [point, scalar].
    -- CPU: linear_in_x → slope * size(scalar) = argSize args 1.
    ⟨⟨76433006 + 8868 * argSize args 1⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G1_uncompress =>
    ⟨⟨52948122⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G2_add =>
    ⟨⟨1995836⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_G2_compress =>
    ⟨⟨3227919⟩, ⟨12⟩⟩
  | BuiltinFun.Bls12_381_G2_equal =>
    ⟨⟨901022⟩, ⟨1⟩⟩
  | BuiltinFun.Bls12_381_G2_hashToGroup =>
    -- Source: bls12_381_G2_hashToGroup msg dst; CEK args = [dst, msg].
    -- CPU: linear_in_x → slope * size(msg) = argSize args 1.
    ⟨⟨166917843 + 4307 * argSize args 1⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_G2_neg =>
    ⟨⟨284546⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_G2_scalarMul =>
    -- Source: bls12_381_G2_scalarMul z x (z=scalar, x=point); CEK args = [point, scalar].
    -- CPU: linear_in_x → slope * size(scalar) = argSize args 1.
    ⟨⟨158221314 + 26549 * argSize args 1⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_G2_uncompress =>
    ⟨⟨74698472⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_finalVerify =>
    ⟨⟨333849714⟩, ⟨1⟩⟩
  | BuiltinFun.Bls12_381_G1_multiScalarMul =>
    -- Source: bls12_381_G1_multiScalarMul scalars points; CEK args = [points, scalars].
    -- CPU: linear_in_x → slope * length(scalars) = argListLen args 1.
    ⟨⟨321837444 + 25087669 * argListLen args 1⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G2_multiScalarMul =>
    -- Source: bls12_381_G2_multiScalarMul scalars points; CEK args = [points, scalars].
    ⟨⟨617887431 + 67302824 * argListLen args 1⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_millerLoop =>
    ⟨⟨254006273⟩, ⟨72⟩⟩
  | BuiltinFun.Bls12_381_mulMlResult =>
    ⟨⟨2174038⟩, ⟨72⟩⟩
  | BuiltinFun.ByteStringToInteger =>
    -- Source: byteStringToInteger endian bs; CEK args = [bs, endian].
    -- CPU: quadratic_in_y → c0 + c1*size(bs) + c2*size(bs)^2; size(bs) = argSize args 0.
    -- Memory: linear_in_y (intercept 0, slope 1) → size(bs) = argSize args 0.
    ⟨⟨1006041 + 43623 * argSize args 0 + 251 * (argSize args 0)^2⟩, ⟨argSize args 0⟩⟩
  | BuiltinFun.ChooseData =>
    ⟨⟨19537⟩, ⟨32⟩⟩
  | BuiltinFun.ChooseList =>
    ⟨⟨175354⟩, ⟨32⟩⟩
  | BuiltinFun.ChooseUnit =>
    ⟨⟨46417⟩, ⟨4⟩⟩
  | BuiltinFun.ConsByteString =>
    -- Source: consByteString x bs; CEK args = [bs, x].
    -- CPU: linear_in_y → slope * size(bs) = argSize args 0.
    -- Memory: added_sizes (size(x) + size(bs)) = addedArgSize.
    ⟨⟨221973 + 511 * argSize args 0⟩, ⟨addedArgSize args⟩⟩
  | BuiltinFun.ConstrData =>
    ⟨⟨89141⟩, ⟨32⟩⟩
  | BuiltinFun.DecodeUtf8 =>
    ⟨⟨497525 + 14068 * argSize args 0⟩, ⟨4 + 2 * argSize args 0⟩⟩
  | BuiltinFun.DivideInteger =>
    -- Source: divideInteger num denom; CEK args = [denom, num].
    -- CPU: const_above_diagonal — minimum if size(denom) > size(num).
    ⟨⟨if argSize args 0 > argSize args 1 then 196500 else 453240 + 220 * argSize args 0 * argSize args 1⟩, ⟨max 1 (argSize args 1 - argSize args 0)⟩⟩
  | BuiltinFun.EncodeUtf8 =>
    ⟨⟨1000 + 28662 * argSize args 0⟩, ⟨4 + 2 * argSize args 0⟩⟩
  | BuiltinFun.EqualsByteString =>
    ⟨⟨if argSize args 0 == argSize args 1 then 216773 + 62 * argSize args 0 else 245000⟩, ⟨1⟩⟩
  | BuiltinFun.EqualsData =>
    ⟨⟨1060367 + 12586 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.EqualsInteger =>
    ⟨⟨208512 + 421 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.EqualsString =>
    ⟨⟨if argSize args 0 == argSize args 1 then 1000 + 52998 * argSize args 0 else 187000⟩, ⟨1⟩⟩
  | BuiltinFun.FstPair =>
    ⟨⟨80436⟩, ⟨32⟩⟩
  | BuiltinFun.HeadList =>
    ⟨⟨43249⟩, ⟨32⟩⟩
  | BuiltinFun.IData =>
    ⟨⟨1000⟩, ⟨32⟩⟩
  | BuiltinFun.IfThenElse =>
    ⟨⟨80556⟩, ⟨1⟩⟩
  | BuiltinFun.IndexByteString =>
    ⟨⟨57667⟩, ⟨4⟩⟩
  | BuiltinFun.Keccak_256 =>
    ⟨⟨2261318 + 64571 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.LengthOfByteString =>
    ⟨⟨1000⟩, ⟨10⟩⟩
  | BuiltinFun.LessThanByteString =>
    ⟨⟨197145 + 156 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.LessThanEqualsByteString =>
    ⟨⟨197145 + 156 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.LessThanEqualsInteger =>
    ⟨⟨204924 + 473 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.LessThanInteger =>
    ⟨⟨208896 + 511 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.ListData =>
    ⟨⟨52467⟩, ⟨32⟩⟩
  | BuiltinFun.MapData =>
    ⟨⟨64832⟩, ⟨32⟩⟩
  | BuiltinFun.MkCons =>
    ⟨⟨65493⟩, ⟨32⟩⟩
  | BuiltinFun.MkNilData =>
    ⟨⟨22558⟩, ⟨32⟩⟩
  | BuiltinFun.MkNilPairData =>
    ⟨⟨16563⟩, ⟨32⟩⟩
  | BuiltinFun.MkPairData =>
    ⟨⟨76511⟩, ⟨32⟩⟩
  | BuiltinFun.ModInteger =>
    -- Source: modInteger num denom; CEK args = [denom, num].
    ⟨⟨if argSize args 0 > argSize args 1 then 196500 else 453240 + 220 * argSize args 0 * argSize args 1⟩, ⟨max 1 (argSize args 1 - argSize args 0)⟩⟩
  | BuiltinFun.MultiplyInteger =>
    ⟨⟨69522 + 11687 * addedArgSize args⟩, ⟨addedArgSize args⟩⟩
  | BuiltinFun.NullList =>
    ⟨⟨60091⟩, ⟨32⟩⟩
  | BuiltinFun.QuotientInteger =>
    -- Source: quotientInteger num denom; CEK args = [denom, num].
    ⟨⟨if argSize args 0 > argSize args 1 then 196500 else 453240 + 220 * argSize args 0 * argSize args 1⟩, ⟨max 1 (argSize args 1 - argSize args 0)⟩⟩
  | BuiltinFun.RemainderInteger =>
    -- Source: remainderInteger num denom; CEK args = [denom, num].
    ⟨⟨if argSize args 0 > argSize args 1 then 196500 else 453240 + 220 * argSize args 0 * argSize args 1⟩, ⟨max 1 (argSize args 1 - argSize args 0)⟩⟩
  | BuiltinFun.SerializeData =>
    ⟨⟨1159724 + 392670 * argSize args 0⟩, ⟨2 * argSize args 0⟩⟩
  | BuiltinFun.Sha2_256 =>
    ⟨⟨806990 + 30482 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.Sha3_256 =>
    ⟨⟨1927926 + 82523 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.SliceByteString =>
    ⟨⟨265318⟩, ⟨4⟩⟩
  | BuiltinFun.SndPair =>
    ⟨⟨85931⟩, ⟨32⟩⟩
  | BuiltinFun.SubtractInteger =>
    ⟨⟨205665 + 812 * maxArgSize args⟩, ⟨1 + 1 * maxArgSize args⟩⟩
  | BuiltinFun.TailList =>
    ⟨⟨41182⟩, ⟨32⟩⟩
  | BuiltinFun.Trace =>
    ⟨⟨212342⟩, ⟨32⟩⟩
  | BuiltinFun.UnBData =>
    ⟨⟨31220⟩, ⟨32⟩⟩
  | BuiltinFun.UnConstrData =>
    ⟨⟨32696⟩, ⟨32⟩⟩
  | BuiltinFun.UnIData =>
    ⟨⟨43357⟩, ⟨32⟩⟩
  | BuiltinFun.UnListData =>
    ⟨⟨32247⟩, ⟨32⟩⟩
  | BuiltinFun.UnMapData =>
    ⟨⟨38314⟩, ⟨32⟩⟩
  | BuiltinFun.VerifyEcdsaSecp256k1Signature =>
    ⟨⟨35190005⟩, ⟨10⟩⟩
  | BuiltinFun.VerifyEd25519Signature =>
    -- Source: verifyEd25519Signature pk msg sig; CEK args = [sig, msg, pk].
    -- Model: linear_in_z → slope * size(sig) = argSize args 0.
    ⟨⟨57996947 + 18975 * argSize args 0⟩, ⟨10⟩⟩
  | BuiltinFun.VerifySchnorrSecp256k1Signature =>
    -- Source: verifySchnorrSecp256k1Signature pk msg sig; CEK args = [sig, msg, pk].
    -- Model: linear_in_y → slope * size(msg) = argSize args 1.
    ⟨⟨39121781 + 32260 * argSize args 1⟩, ⟨10⟩⟩
  | BuiltinFun.AndByteString =>
    -- Source: andByteString endian op1 op2; CEK args = [op2, op1, endian].
    -- CPU: linear_in_y_and_z = slope1*size(op1) + slope2*size(op2)
    --                       = 726*argSize args 1 + 719*argSize args 0.
    -- Memory: linear_in_max_yz (intercept 0, slope 1) = max(size(op1), size(op2)).
    ⟨⟨100181 + 726 * argSize args 1 + 719 * argSize args 0⟩, ⟨max (argSize args 0) (argSize args 1)⟩⟩
  | BuiltinFun.OrByteString =>
    ⟨⟨100181 + 726 * argSize args 1 + 719 * argSize args 0⟩, ⟨max (argSize args 0) (argSize args 1)⟩⟩
  | BuiltinFun.XorByteString =>
    ⟨⟨100181 + 726 * argSize args 1 + 719 * argSize args 0⟩, ⟨max (argSize args 0) (argSize args 1)⟩⟩
  | BuiltinFun.ComplementByteString =>
    ⟨⟨107878 + 680 * argSize args 0⟩, ⟨argSize args 0⟩⟩
  | BuiltinFun.ReadBit =>
    ⟨⟨95336⟩, ⟨1⟩⟩
  | BuiltinFun.WriteBits =>
    -- Source: writeBits s idxs flag; CEK args = [flag, idxs, s].
    -- CPU: linear_in_y → slope * size(idxs) = argSize args 1.
    -- Memory: linear_in_x (slope 1) → size(s) = argSize args 2.
    ⟨⟨281145 + 18848 * argSize args 1⟩, ⟨argSize args 2⟩⟩
  | BuiltinFun.ReplicateByte =>
    -- Source: replicateByte n byte; CEK args = [byte, n].
    -- x = NumBytesCostedAsNumWords(n) where n = args[1]: 0 for n ≤ 0, else (n-1)/8+1.
    let x := match (args[1]? : Option CekValue) with
      | some (CekValue.VCon (Const.Integer n)) =>
          if n ≤ 0 then 0 else (n.toNat - 1) / 8 + 1
      | _ => 0
    ⟨⟨180194 + 159 * x⟩, ⟨1 + 1 * x⟩⟩
  | BuiltinFun.ShiftByteString =>
    -- Source: shiftByteString s n; CEK args = [n, s]; size(s) = argSize args 1.
    ⟨⟨158519 + 8942 * argSize args 1⟩, ⟨argSize args 1⟩⟩
  | BuiltinFun.RotateByteString =>
    -- Source: rotateByteString s n; CEK args = [n, s]; size(s) = argSize args 1.
    ⟨⟨159378 + 8813 * argSize args 1⟩, ⟨argSize args 1⟩⟩
  | BuiltinFun.CountSetBits =>
    ⟨⟨107490 + 3298 * argSize args 0⟩, ⟨1⟩⟩
  | BuiltinFun.FindFirstSetBit =>
    ⟨⟨106057 + 655 * argSize args 0⟩, ⟨1⟩⟩
  | BuiltinFun.Ripemd_160 =>
    ⟨⟨1964219 + 24520 * argSize args 0⟩, ⟨3⟩⟩
  | BuiltinFun.ExpModInteger =>
    -- Source: expModInteger b e m; CEK args = [m, e, b].
    -- Model: exp_mod_cost; aa=size(b)=args[2], ee=size(e)=args[1], mm=size(m)=args[0].
    -- cost0 = c00 + c11*ee*mm + c12*ee*mm^2; if aa > mm: cost0 + cost0/2 (50% penalty).
    -- Memory: linear_in_z (intercept 0, slope 1) = size(m) = argSize args 0.
    let mm := argSize args 0
    let ee := argSize args 1
    let aa := argSize args 2
    let cost0 := 607153 + 231697 * ee * mm + 53144 * ee * mm^2
    ⟨⟨if aa > mm then cost0 + cost0 / 2 else cost0⟩, ⟨mm⟩⟩
  | BuiltinFun.DropList =>
    -- Source: dropList n xs; after force, CEK args = [xs, n].
    -- Model: linear_in_x where x = IntegerCostedLiterally(n) = |n|; n = args[1].
    let x := match (args[1]? : Option CekValue) with
      | some (CekValue.VCon (Const.Integer n)) => n.natAbs
      | _ => 0
    ⟨⟨116711 + 1957 * x⟩, ⟨4⟩⟩
  | BuiltinFun.IntegerToByteString =>
    -- Source: integerToByteString endian width n; CEK args = [n, width, endian].
    -- CPU: quadratic_in_z = c0 + c1*size(n) + c2*size(n)^2; size(n) = argSize args 0.
    -- Memory: literal_in_y_or_linear_in_z;
    --   if width > 0: NumBytesCostedAsNumWords(width) = (width-1)/8+1 (width at args[1]),
    --   else (width=0, unbounded): linear_in_z (slope 1) = size(n) = argSize args 0.
    let memSize := match args[1]? with
      | some (CekValue.VCon (Const.Integer n)) =>
          if n > 0 then (n.toNat - 1) / 8 + 1 else argSize args 0
      | _ => argSize args 0
    ⟨⟨1293828 + 28716 * argSize args 0 + 63 * (argSize args 0)^2⟩, ⟨memSize⟩⟩
  | BuiltinFun.LengthOfArray =>
    ⟨⟨231883⟩, ⟨10⟩⟩
  | BuiltinFun.ListToArray =>
    let n := argSize args 0 -- the list's length (see `constSize`)
    ⟨⟨1000 + 24838 * n⟩, ⟨7 + n⟩⟩
  | BuiltinFun.IndexArray =>
    ⟨⟨232010⟩, ⟨32⟩⟩
  -- Value builtins (Batch 6) — cost models match Haskell `builtinCostModel*`.
  -- CEK args arrive in reverse order, so the Haskell "x" (1st arg) is Lean's
  -- args[N-1], "y" is args[N-2], ..., "u" is args[N-4].
  | BuiltinFun.LookupCoin =>
    -- Source: lookupCoin cur tok v; CEK args = [v, tok, cur].
    -- Cost uses `ValueMaxDepth(v)` = logOuter + logInner.
    ⟨⟨219951 + 9444 * valueMaxDepth args 0⟩, ⟨1⟩⟩
  | BuiltinFun.ValueContains =>
    -- Source: valueContains a b; CEK args = [b, a].
    -- x = size(a) = argSize args 1, y = size(b) = argSize args 0.
    let x := argSize args 1
    let y := argSize args 0
    let cpu : Nat := if x < y then 213283 else 618401 + 1998 * x + 28258 * y
    ⟨⟨cpu⟩, ⟨1⟩⟩
  | BuiltinFun.ValueData =>
    -- Source: valueData v; CEK args = [v]. linear_in_x → size(v) = argSize args 0.
    let x := argSize args 0
    ⟨⟨1000 + 38159 * x⟩, ⟨2 + 22 * x⟩⟩
  | BuiltinFun.UnValueData =>
    -- Source: unValueData d; CEK args = [d].
    -- Cost uses `DataNodeCount(d)` (number of constructor nodes).
    let x := dataNodeCountArg args 0
    ⟨⟨1000 + 95933 * x + x * x⟩, ⟨1 + 11 * x⟩⟩
  | BuiltinFun.InsertCoin =>
    -- Source: insertCoin cur tok amt v; CEK args = [v, amt, tok, cur].
    -- Cost uses `ValueMaxDepth(v)` = logOuter + logInner.
    let u := valueMaxDepth args 0
    ⟨⟨356924 + 18413 * u⟩, ⟨45 + 21 * u⟩⟩
  | BuiltinFun.UnionValue =>
    -- Source: unionValue a b; CEK args = [b, a].
    -- with_interaction_in_x_and_y → x = size(a) = argSize args 1, y = size(b) = argSize args 0.
    let x := argSize args 1
    let y := argSize args 0
    ⟨⟨1000 + 172116 * x + 183150 * y + 6 * x * y⟩, ⟨24 + 21 * (x + y)⟩⟩
  | BuiltinFun.ScaleValue =>
    -- Source: scaleValue c v; CEK args = [v, c]. linear_in_y → size(v) = argSize args 0.
    let y := argSize args 0
    ⟨⟨1000 + 277577 * y⟩, ⟨12 + 21 * y⟩⟩

def builtinCostsB (b : BuiltinFun) (args : List CekValue) : ExBudget :=
  match b with
  | BuiltinFun.AddInteger =>
    ⟨⟨100788 + 420 * maxArgSize args⟩, ⟨1 + 1 * maxArgSize args⟩⟩
  | BuiltinFun.AppendByteString =>
    ⟨⟨1000 + 173 * addedArgSize args⟩, ⟨addedArgSize args⟩⟩
  | BuiltinFun.AppendString =>
    ⟨⟨1000 + 59957 * addedArgSize args⟩, ⟨4 + 1 * addedArgSize args⟩⟩
  | BuiltinFun.BData =>
    ⟨⟨11183⟩, ⟨32⟩⟩
  | BuiltinFun.Blake2b_224 =>
    ⟨⟨207616 + 8310 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.Blake2b_256 =>
    ⟨⟨201305 + 8356 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.Bls12_381_G1_add =>
    ⟨⟨962335⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G1_compress =>
    ⟨⟨2780678⟩, ⟨6⟩⟩
  | BuiltinFun.Bls12_381_G1_equal =>
    ⟨⟨442008⟩, ⟨1⟩⟩
  | BuiltinFun.Bls12_381_G1_hashToGroup =>
    -- Source: bls12_381_G1_hashToGroup msg dst; CEK args = [dst, msg].
    -- CPU: linear_in_x → slope * size(msg) = argSize args 1.
    ⟨⟨52538055 + 3756 * argSize args 1⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G1_neg =>
    ⟨⟨267929⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G1_scalarMul =>
    -- Source: bls12_381_G1_scalarMul z x (z=scalar, x=point); CEK args = [point, scalar].
    -- CPU: linear_in_x → slope * size(scalar) = argSize args 1.
    ⟨⟨76433006 + 8868 * argSize args 1⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G1_uncompress =>
    ⟨⟨52948122⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G2_add =>
    ⟨⟨1995836⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_G2_compress =>
    ⟨⟨3227919⟩, ⟨12⟩⟩
  | BuiltinFun.Bls12_381_G2_equal =>
    ⟨⟨901022⟩, ⟨1⟩⟩
  | BuiltinFun.Bls12_381_G2_hashToGroup =>
    -- Source: bls12_381_G2_hashToGroup msg dst; CEK args = [dst, msg].
    -- CPU: linear_in_x → slope * size(msg) = argSize args 1.
    ⟨⟨166917843 + 4307 * argSize args 1⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_G2_neg =>
    ⟨⟨284546⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_G2_scalarMul =>
    -- Source: bls12_381_G2_scalarMul z x (z=scalar, x=point); CEK args = [point, scalar].
    -- CPU: linear_in_x → slope * size(scalar) = argSize args 1.
    ⟨⟨158221314 + 26549 * argSize args 1⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_G2_uncompress =>
    ⟨⟨74698472⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_G1_multiScalarMul =>
    -- Source: bls12_381_G1_multiScalarMul scalars points; CEK args = [points, scalars].
    -- CPU: linear_in_x → slope * length(scalars) = argListLen args 1.
    ⟨⟨321837444 + 25087669 * argListLen args 1⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G2_multiScalarMul =>
    -- Source: bls12_381_G2_multiScalarMul scalars points; CEK args = [points, scalars].
    ⟨⟨617887431 + 67302824 * argListLen args 1⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_finalVerify =>
    ⟨⟨333849714⟩, ⟨1⟩⟩
  | BuiltinFun.Bls12_381_millerLoop =>
    ⟨⟨254006273⟩, ⟨72⟩⟩
  | BuiltinFun.Bls12_381_mulMlResult =>
    ⟨⟨2174038⟩, ⟨72⟩⟩
  | BuiltinFun.ByteStringToInteger =>
    -- Source: byteStringToInteger endian bs; CEK args = [bs, endian].
    -- CPU: quadratic_in_y → c0 + c1*size(bs) + c2*size(bs)^2; size(bs) = argSize args 0.
    -- Memory: linear_in_y (intercept 0, slope 1) → size(bs) = argSize args 0.
    ⟨⟨1006041 + 43623 * argSize args 0 + 251 * (argSize args 0)^2⟩, ⟨argSize args 0⟩⟩
  | BuiltinFun.ChooseData =>
    ⟨⟨94375⟩, ⟨32⟩⟩
  | BuiltinFun.ChooseList =>
    ⟨⟨132994⟩, ⟨32⟩⟩
  | BuiltinFun.ChooseUnit =>
    ⟨⟨61462⟩, ⟨4⟩⟩
  | BuiltinFun.ConsByteString =>
    -- Source: consByteString x bs; CEK args = [bs, x].
    -- CPU: linear_in_y → slope * size(bs) = argSize args 0.
    -- Memory: added_sizes (size(x) + size(bs)) = addedArgSize.
    ⟨⟨72010 + 178 * argSize args 0⟩, ⟨addedArgSize args⟩⟩
  | BuiltinFun.ConstrData =>
    ⟨⟨22151⟩, ⟨32⟩⟩
  | BuiltinFun.DecodeUtf8 =>
    ⟨⟨91189 + 769 * argSize args 0⟩, ⟨4 + 2 * argSize args 0⟩⟩
  | BuiltinFun.DivideInteger =>
    -- Source: divideInteger num denom; CEK args = [denom, num].
    ⟨⟨if argSize args 0 > argSize args 1 then 85848 else 228465 + 122 * argSize args 0 * argSize args 1⟩, ⟨max 1 (argSize args 1 - argSize args 0)⟩⟩
  | BuiltinFun.EncodeUtf8 =>
    ⟨⟨1000 + 42921 * argSize args 0⟩, ⟨4 + 2 * argSize args 0⟩⟩
  | BuiltinFun.EqualsByteString =>
    ⟨⟨if argSize args 0 == argSize args 1 then 29498 + 38 * argSize args 0 else 24548⟩, ⟨1⟩⟩
  | BuiltinFun.EqualsData =>
    ⟨⟨898148 + 27279 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.EqualsInteger =>
    ⟨⟨51775 + 558 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.EqualsString =>
    ⟨⟨if argSize args 0 == argSize args 1 then 1000 + 60594 * argSize args 0 else 39184⟩, ⟨1⟩⟩
  | BuiltinFun.FstPair =>
    ⟨⟨141895⟩, ⟨32⟩⟩
  | BuiltinFun.HeadList =>
    ⟨⟨83150⟩, ⟨32⟩⟩
  | BuiltinFun.IData =>
    ⟨⟨15299⟩, ⟨32⟩⟩
  | BuiltinFun.IfThenElse =>
    ⟨⟨76049⟩, ⟨1⟩⟩
  | BuiltinFun.IndexByteString =>
    ⟨⟨13169⟩, ⟨4⟩⟩
  | BuiltinFun.IntegerToByteString =>
    -- Source: integerToByteString endian width n; CEK args = [n, width, endian].
    -- CPU: quadratic_in_z = c0 + c1*size(n) + c2*size(n)^2; size(n) = argSize args 0.
    -- Memory: literal_in_y_or_linear_in_z;
    --   if width > 0: NumBytesCostedAsNumWords(width) = (width-1)/8+1 (width at args[1]),
    --   else (width=0, unbounded): linear_in_z (slope 1) = size(n) = argSize args 0.
    let memSize := match args[1]? with
      | some (CekValue.VCon (Const.Integer n)) =>
          if n > 0 then (n.toNat - 1) / 8 + 1 else argSize args 0
      | _ => argSize args 0
    ⟨⟨1293828 + 28716 * argSize args 0 + 63 * (argSize args 0)^2⟩, ⟨memSize⟩⟩
  | BuiltinFun.Keccak_256 =>
    ⟨⟨2261318 + 64571 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.LengthOfByteString =>
    ⟨⟨22100⟩, ⟨10⟩⟩
  | BuiltinFun.LessThanByteString =>
    ⟨⟨28999 + 74 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.LessThanEqualsByteString =>
    ⟨⟨28999 + 74 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.LessThanEqualsInteger =>
    ⟨⟨43285 + 552 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.LessThanInteger =>
    ⟨⟨44749 + 541 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.ListData =>
    ⟨⟨33852⟩, ⟨32⟩⟩
  | BuiltinFun.MapData =>
    ⟨⟨68246⟩, ⟨32⟩⟩
  | BuiltinFun.MkCons =>
    ⟨⟨72362⟩, ⟨32⟩⟩
  | BuiltinFun.MkNilData =>
    ⟨⟨7243⟩, ⟨32⟩⟩
  | BuiltinFun.MkNilPairData =>
    ⟨⟨7391⟩, ⟨32⟩⟩
  | BuiltinFun.MkPairData =>
    ⟨⟨11546⟩, ⟨32⟩⟩
  | BuiltinFun.ModInteger =>
    -- Source: modInteger num denom; CEK args = [denom, num].
    ⟨⟨if argSize args 0 > argSize args 1 then 85848 else 228465 + 122 * argSize args 0 * argSize args 1⟩, ⟨max 1 (argSize args 1 - argSize args 0)⟩⟩
  | BuiltinFun.MultiplyInteger =>
    ⟨⟨90434 + 519 * argSize args 0 * argSize args 1⟩, ⟨addedArgSize args⟩⟩
  | BuiltinFun.NullList =>
    ⟨⟨74433⟩, ⟨32⟩⟩
  | BuiltinFun.QuotientInteger =>
    -- Source: quotientInteger num denom; CEK args = [denom, num].
    ⟨⟨if argSize args 0 > argSize args 1 then 85848 else 228465 + 122 * argSize args 0 * argSize args 1⟩, ⟨max 1 (argSize args 1 - argSize args 0)⟩⟩
  | BuiltinFun.RemainderInteger =>
    -- Source: remainderInteger num denom; CEK args = [denom, num].
    ⟨⟨if argSize args 0 > argSize args 1 then 85848 else 228465 + 122 * argSize args 0 * argSize args 1⟩, ⟨max 1 (argSize args 1 - argSize args 0)⟩⟩
  | BuiltinFun.SerializeData =>
    ⟨⟨955506 + 213312 * argSize args 0⟩, ⟨2 * argSize args 0⟩⟩
  | BuiltinFun.Sha2_256 =>
    ⟨⟨270652 + 22588 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.Sha3_256 =>
    ⟨⟨1457325 + 64566 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.SliceByteString =>
    -- Source: sliceByteString s k bs; CEK args = [bs, k, s].
    -- CPU: linear_in_z → slope * size(bs) = argSize args 0.
    -- Memory: linear_in_z (intercept 4, slope 0) → constant 4.
    ⟨⟨20467 + 1 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.SndPair =>
    ⟨⟨141992⟩, ⟨32⟩⟩
  | BuiltinFun.SubtractInteger =>
    ⟨⟨100788 + 420 * maxArgSize args⟩, ⟨1 + 1 * maxArgSize args⟩⟩
  | BuiltinFun.TailList =>
    ⟨⟨81663⟩, ⟨32⟩⟩
  | BuiltinFun.Trace =>
    ⟨⟨59498⟩, ⟨32⟩⟩
  | BuiltinFun.UnBData =>
    ⟨⟨20142⟩, ⟨32⟩⟩
  | BuiltinFun.UnConstrData =>
    ⟨⟨24588⟩, ⟨32⟩⟩
  | BuiltinFun.UnIData =>
    ⟨⟨20744⟩, ⟨32⟩⟩
  | BuiltinFun.UnListData =>
    ⟨⟨25933⟩, ⟨32⟩⟩
  | BuiltinFun.UnMapData =>
    ⟨⟨24623⟩, ⟨32⟩⟩
  | BuiltinFun.VerifyEcdsaSecp256k1Signature =>
    ⟨⟨43053543⟩, ⟨10⟩⟩
  | BuiltinFun.VerifyEd25519Signature =>
    -- Source: verifyEd25519Signature pk msg sig; CEK args = [sig, msg, pk].
    -- Model: linear_in_y → slope * size(msg) = argSize args 1.
    ⟨⟨53384111 + 14333 * argSize args 1⟩, ⟨10⟩⟩
  | BuiltinFun.VerifySchnorrSecp256k1Signature =>
    -- Source: verifySchnorrSecp256k1Signature pk msg sig; CEK args = [sig, msg, pk].
    -- Model: linear_in_y → slope * size(msg) = argSize args 1.
    ⟨⟨43574283 + 26308 * argSize args 1⟩, ⟨10⟩⟩
  | BuiltinFun.AndByteString =>
    -- Source: andByteString endian op1 op2; CEK args = [op2, op1, endian].
    -- CPU: linear_in_y_and_z = slope1*size(op1) + slope2*size(op2).
    -- Memory: linear_in_max_yz (intercept 0, slope 1) = max(size(op1), size(op2)).
    ⟨⟨100181 + 726 * argSize args 1 + 719 * argSize args 0⟩, ⟨max (argSize args 0) (argSize args 1)⟩⟩
  | BuiltinFun.OrByteString =>
    ⟨⟨100181 + 726 * argSize args 1 + 719 * argSize args 0⟩, ⟨max (argSize args 0) (argSize args 1)⟩⟩
  | BuiltinFun.XorByteString =>
    ⟨⟨100181 + 726 * argSize args 1 + 719 * argSize args 0⟩, ⟨max (argSize args 0) (argSize args 1)⟩⟩
  | BuiltinFun.ComplementByteString =>
    ⟨⟨107878 + 680 * argSize args 0⟩, ⟨argSize args 0⟩⟩
  | BuiltinFun.ReadBit =>
    ⟨⟨95336⟩, ⟨1⟩⟩
  | BuiltinFun.WriteBits =>
    -- Source: writeBits s idxs flag; CEK args = [flag, idxs, s].
    -- CPU: linear_in_y → slope * size(idxs) = argSize args 1.
    -- Memory: linear_in_x (slope 1) → size(s) = argSize args 2.
    ⟨⟨281145 + 18848 * argSize args 1⟩, ⟨argSize args 2⟩⟩
  | BuiltinFun.ReplicateByte =>
    -- Source: replicateByte n byte; CEK args = [byte, n].
    -- x = NumBytesCostedAsNumWords(n) where n = args[1]: 0 for n ≤ 0, else (n-1)/8+1.
    let x := match (args[1]? : Option CekValue) with
      | some (CekValue.VCon (Const.Integer n)) =>
          if n ≤ 0 then 0 else (n.toNat - 1) / 8 + 1
      | _ => 0
    ⟨⟨180194 + 159 * x⟩, ⟨1 + 1 * x⟩⟩
  | BuiltinFun.ShiftByteString =>
    -- Source: shiftByteString s n; CEK args = [n, s]; size(s) = argSize args 1.
    ⟨⟨158519 + 8942 * argSize args 1⟩, ⟨argSize args 1⟩⟩
  | BuiltinFun.RotateByteString =>
    -- Source: rotateByteString s n; CEK args = [n, s]; size(s) = argSize args 1.
    ⟨⟨159378 + 8813 * argSize args 1⟩, ⟨argSize args 1⟩⟩
  | BuiltinFun.CountSetBits =>
    ⟨⟨107490 + 3298 * argSize args 0⟩, ⟨1⟩⟩
  | BuiltinFun.FindFirstSetBit =>
    ⟨⟨106057 + 655 * argSize args 0⟩, ⟨1⟩⟩
  | BuiltinFun.Ripemd_160 =>
    ⟨⟨1964219 + 24520 * argSize args 0⟩, ⟨3⟩⟩
  | BuiltinFun.ExpModInteger =>
    -- Source: expModInteger b e m; CEK args = [m, e, b].
    -- CPU: exp_mod_cost; aa=size(b)=args[2], ee=size(e)=args[1], mm=size(m)=args[0].
    -- cost0 = c00 + c11*ee*mm + c12*ee*mm^2; if aa > mm: cost0 + cost0/2.
    -- Memory: linear_in_z (intercept 0, slope 1) = size(m) = argSize args 0.
    let mm := argSize args 0
    let ee := argSize args 1
    let aa := argSize args 2
    let cost0 := 607153 + 231697 * ee * mm + 53144 * ee * mm^2
    ⟨⟨if aa > mm then cost0 + cost0 / 2 else cost0⟩, ⟨mm⟩⟩
  | BuiltinFun.DropList =>
    -- Source: dropList n xs; after force, CEK args = [xs, n].
    -- Model: linear_in_x where x = IntegerCostedLiterally(n) = |n|; n = args[1].
    let x := match (args[1]? : Option CekValue) with
      | some (CekValue.VCon (Const.Integer n)) => n.natAbs
      | _ => 0
    ⟨⟨116711 + 1957 * x⟩, ⟨4⟩⟩
  | BuiltinFun.LengthOfArray =>
    ⟨⟨231883⟩, ⟨10⟩⟩
  | BuiltinFun.ListToArray =>
    let n := argSize args 0 -- the list's length (see `constSize`)
    ⟨⟨1000 + 24838 * n⟩, ⟨7 + n⟩⟩
  | BuiltinFun.IndexArray =>
    ⟨⟨232010⟩, ⟨32⟩⟩
  -- Value builtins (Batch 6) — cost models match Haskell `builtinCostModel*`.
  -- CEK args arrive in reverse order, so the Haskell "x" (1st arg) is Lean's
  -- args[N-1], "y" is args[N-2], ..., "u" is args[N-4].
  | BuiltinFun.LookupCoin =>
    -- Source: lookupCoin cur tok v; CEK args = [v, tok, cur].
    -- Cost uses `ValueMaxDepth(v)` = logOuter + logInner.
    ⟨⟨219951 + 9444 * valueMaxDepth args 0⟩, ⟨1⟩⟩
  | BuiltinFun.ValueContains =>
    -- Source: valueContains a b; CEK args = [b, a].
    -- x = size(a) = argSize args 1, y = size(b) = argSize args 0.
    let x := argSize args 1
    let y := argSize args 0
    let cpu : Nat := if x < y then 213283 else 618401 + 1998 * x + 28258 * y
    ⟨⟨cpu⟩, ⟨1⟩⟩
  | BuiltinFun.ValueData =>
    -- Source: valueData v; CEK args = [v]. linear_in_x → size(v) = argSize args 0.
    let x := argSize args 0
    ⟨⟨1000 + 38159 * x⟩, ⟨2 + 22 * x⟩⟩
  | BuiltinFun.UnValueData =>
    -- Source: unValueData d; CEK args = [d].
    -- Cost uses `DataNodeCount(d)` (number of constructor nodes).
    let x := dataNodeCountArg args 0
    ⟨⟨1000 + 95933 * x + x * x⟩, ⟨1 + 11 * x⟩⟩
  | BuiltinFun.InsertCoin =>
    -- Source: insertCoin cur tok amt v; CEK args = [v, amt, tok, cur].
    -- Cost uses `ValueMaxDepth(v)` = logOuter + logInner.
    let u := valueMaxDepth args 0
    ⟨⟨356924 + 18413 * u⟩, ⟨45 + 21 * u⟩⟩
  | BuiltinFun.UnionValue =>
    -- Source: unionValue a b; CEK args = [b, a].
    -- with_interaction_in_x_and_y → x = size(a) = argSize args 1, y = size(b) = argSize args 0.
    let x := argSize args 1
    let y := argSize args 0
    ⟨⟨1000 + 172116 * x + 183150 * y + 6 * x * y⟩, ⟨24 + 21 * (x + y)⟩⟩
  | BuiltinFun.ScaleValue =>
    -- Source: scaleValue c v; CEK args = [v, c]. linear_in_y → size(v) = argSize args 0.
    let y := argSize args 0
    ⟨⟨1000 + 277577 * y⟩, ⟨12 + 21 * y⟩⟩


def builtinCostsC (b : BuiltinFun) (args : List CekValue) : ExBudget :=
  match b with
  | BuiltinFun.AddInteger =>
    ⟨⟨100788 + 420 * maxArgSize args⟩, ⟨1 + 1 * maxArgSize args⟩⟩
  | BuiltinFun.AppendByteString =>
    ⟨⟨1000 + 173 * addedArgSize args⟩, ⟨addedArgSize args⟩⟩
  | BuiltinFun.AppendString =>
    ⟨⟨1000 + 59957 * addedArgSize args⟩, ⟨4 + 1 * addedArgSize args⟩⟩
  | BuiltinFun.BData =>
    ⟨⟨11183⟩, ⟨32⟩⟩
  | BuiltinFun.Blake2b_224 =>
    ⟨⟨207616 + 8310 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.Blake2b_256 =>
    ⟨⟨201305 + 8356 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.Bls12_381_G1_add =>
    ⟨⟨962335⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G1_compress =>
    ⟨⟨2780678⟩, ⟨6⟩⟩
  | BuiltinFun.Bls12_381_G1_equal =>
    ⟨⟨442008⟩, ⟨1⟩⟩
  | BuiltinFun.Bls12_381_G1_hashToGroup =>
    -- Source: bls12_381_G1_hashToGroup msg dst; CEK args = [dst, msg].
    -- CPU: linear_in_x → slope * size(msg) = argSize args 1.
    ⟨⟨52538055 + 3756 * argSize args 1⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G1_neg =>
    ⟨⟨267929⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G1_scalarMul =>
    -- Source: bls12_381_G1_scalarMul z x (z=scalar, x=point); CEK args = [point, scalar].
    -- CPU: linear_in_x → slope * size(scalar) = argSize args 1.
    ⟨⟨76433006 + 8868 * argSize args 1⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G1_uncompress =>
    ⟨⟨52948122⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G2_add =>
    ⟨⟨1995836⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_G2_compress =>
    ⟨⟨3227919⟩, ⟨12⟩⟩
  | BuiltinFun.Bls12_381_G2_equal =>
    ⟨⟨901022⟩, ⟨1⟩⟩
  | BuiltinFun.Bls12_381_G2_hashToGroup =>
    -- Source: bls12_381_G2_hashToGroup msg dst; CEK args = [dst, msg].
    -- CPU: linear_in_x → slope * size(msg) = argSize args 1.
    ⟨⟨166917843 + 4307 * argSize args 1⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_G2_neg =>
    ⟨⟨284546⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_G2_scalarMul =>
    -- Source: bls12_381_G2_scalarMul z x (z=scalar, x=point); CEK args = [point, scalar].
    -- CPU: linear_in_x → slope * size(scalar) = argSize args 1.
    ⟨⟨158221314 + 26549 * argSize args 1⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_G2_uncompress =>
    ⟨⟨74698472⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_G1_multiScalarMul =>
    -- Source: bls12_381_G1_multiScalarMul scalars points; CEK args = [points, scalars].
    -- CPU: linear_in_x → slope * length(scalars) = argListLen args 1.
    ⟨⟨321837444 + 25087669 * argListLen args 1⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G2_multiScalarMul =>
    -- Source: bls12_381_G2_multiScalarMul scalars points; CEK args = [points, scalars].
    ⟨⟨617887431 + 67302824 * argListLen args 1⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_finalVerify =>
    ⟨⟨333849714⟩, ⟨1⟩⟩
  | BuiltinFun.Bls12_381_millerLoop =>
    ⟨⟨254006273⟩, ⟨72⟩⟩
  | BuiltinFun.Bls12_381_mulMlResult =>
    ⟨⟨2174038⟩, ⟨72⟩⟩
  | BuiltinFun.ByteStringToInteger =>
    -- Source: byteStringToInteger endian bs; CEK args = [bs, endian].
    -- CPU: quadratic_in_y → c0 + c1*size(bs) + c2*size(bs)^2; size(bs) = argSize args 0.
    -- Memory: linear_in_y (intercept 0, slope 1) → size(bs) = argSize args 0.
    ⟨⟨1006041 + 43623 * argSize args 0 + 251 * (argSize args 0)^2⟩, ⟨argSize args 0⟩⟩
  | BuiltinFun.ChooseData =>
    ⟨⟨94375⟩, ⟨32⟩⟩
  | BuiltinFun.ChooseList =>
    ⟨⟨132994⟩, ⟨32⟩⟩
  | BuiltinFun.ChooseUnit =>
    ⟨⟨61462⟩, ⟨4⟩⟩
  | BuiltinFun.ConsByteString =>
    -- Source: consByteString x bs; CEK args = [bs, x].
    -- CPU: linear_in_y → slope * size(bs) = argSize args 0.
    -- Memory: added_sizes (size(x) + size(bs)) = addedArgSize.
    ⟨⟨72010 + 178 * argSize args 0⟩, ⟨addedArgSize args⟩⟩
  | BuiltinFun.ConstrData =>
    ⟨⟨22151⟩, ⟨32⟩⟩
  | BuiltinFun.DecodeUtf8 =>
    ⟨⟨91189 + 769 * argSize args 0⟩, ⟨4 + 2 * argSize args 0⟩⟩
  | BuiltinFun.DivideInteger =>
    -- Source: divideInteger num denom; CEK args = [denom, num].
    -- size(num)=argSize args 1, size(denom)=argSize args 0.
    ⟨⟨if argSize args 0 > argSize args 1 then 85848 else Int.toNat (max 85848 (123203 + 1716 * ↑(argSize args 1) + 7305 * ↑(argSize args 0) + 57 * ↑(argSize args 1)^2 + 549 * ↑(argSize args 0) * ↑(argSize args 1) - 900 * ↑(argSize args 0)^2))⟩, ⟨max 1 (argSize args 1 - argSize args 0)⟩⟩
  | BuiltinFun.EncodeUtf8 =>
    ⟨⟨1000 + 42921 * argSize args 0⟩, ⟨4 + 2 * argSize args 0⟩⟩
  | BuiltinFun.EqualsByteString =>
    ⟨⟨if argSize args 0 == argSize args 1 then 29498 + 38 * argSize args 0 else 24548⟩, ⟨1⟩⟩
  | BuiltinFun.EqualsData =>
    ⟨⟨898148 + 27279 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.EqualsInteger =>
    ⟨⟨51775 + 558 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.EqualsString =>
    ⟨⟨if argSize args 0 == argSize args 1 then 1000 + 60594 * argSize args 0 else 39184⟩, ⟨1⟩⟩
  | BuiltinFun.FstPair =>
    ⟨⟨141895⟩, ⟨32⟩⟩
  | BuiltinFun.HeadList =>
    ⟨⟨83150⟩, ⟨32⟩⟩
  | BuiltinFun.IData =>
    ⟨⟨15299⟩, ⟨32⟩⟩
  | BuiltinFun.IfThenElse =>
    ⟨⟨76049⟩, ⟨1⟩⟩
  | BuiltinFun.IndexByteString =>
    ⟨⟨13169⟩, ⟨4⟩⟩
  | BuiltinFun.IntegerToByteString =>
    -- Source: integerToByteString endian width n; CEK args = [n, width, endian].
    -- CPU: quadratic_in_z = c0 + c1*size(n) + c2*size(n)^2; size(n) = argSize args 0.
    -- Memory: literal_in_y_or_linear_in_z;
    --   if width > 0: NumBytesCostedAsNumWords(width) = (width-1)/8+1 (width at args[1]),
    --   else (width=0, unbounded): linear_in_z (slope 1) = size(n) = argSize args 0.
    let memSize := match args[1]? with
      | some (CekValue.VCon (Const.Integer n)) =>
          if n > 0 then (n.toNat - 1) / 8 + 1 else argSize args 0
      | _ => argSize args 0
    ⟨⟨1293828 + 28716 * argSize args 0 + 63 * (argSize args 0)^2⟩, ⟨memSize⟩⟩
  | BuiltinFun.Keccak_256 =>
    ⟨⟨2261318 + 64571 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.LengthOfByteString =>
    ⟨⟨22100⟩, ⟨10⟩⟩
  | BuiltinFun.LessThanByteString =>
    ⟨⟨28999 + 74 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.LessThanEqualsByteString =>
    ⟨⟨28999 + 74 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.LessThanEqualsInteger =>
    ⟨⟨43285 + 552 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.LessThanInteger =>
    ⟨⟨44749 + 541 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.ListData =>
    ⟨⟨33852⟩, ⟨32⟩⟩
  | BuiltinFun.MapData =>
    ⟨⟨68246⟩, ⟨32⟩⟩
  | BuiltinFun.MkCons =>
    ⟨⟨72362⟩, ⟨32⟩⟩
  | BuiltinFun.MkNilData =>
    ⟨⟨7243⟩, ⟨32⟩⟩
  | BuiltinFun.MkNilPairData =>
    ⟨⟨7391⟩, ⟨32⟩⟩
  | BuiltinFun.MkPairData =>
    ⟨⟨11546⟩, ⟨32⟩⟩
  | BuiltinFun.ModInteger =>
    -- Source: modInteger num denom; CEK args = [denom, num].
    -- size(num)=argSize args 1, size(denom)=argSize args 0; mem = linear_in_y = size(denom).
    ⟨⟨if argSize args 0 > argSize args 1 then 85848 else Int.toNat (max 85848 (123203 + 1716 * ↑(argSize args 1) + 7305 * ↑(argSize args 0) + 57 * ↑(argSize args 1)^2 + 549 * ↑(argSize args 0) * ↑(argSize args 1) - 900 * ↑(argSize args 0)^2))⟩, ⟨argSize args 0⟩⟩
  | BuiltinFun.MultiplyInteger =>
    ⟨⟨90434 + 519 * argSize args 0 * argSize args 1⟩, ⟨addedArgSize args⟩⟩
  | BuiltinFun.NullList =>
    ⟨⟨74433⟩, ⟨32⟩⟩
  | BuiltinFun.QuotientInteger =>
    -- Source: quotientInteger num denom; CEK args = [denom, num].
    ⟨⟨if argSize args 0 > argSize args 1 then 85848 else Int.toNat (max 85848 (123203 + 1716 * ↑(argSize args 1) + 7305 * ↑(argSize args 0) + 57 * ↑(argSize args 1)^2 + 549 * ↑(argSize args 0) * ↑(argSize args 1) - 900 * ↑(argSize args 0)^2))⟩, ⟨max 1 (argSize args 1 - argSize args 0)⟩⟩
  | BuiltinFun.RemainderInteger =>
    -- Source: remainderInteger num denom; CEK args = [denom, num].
    -- mem = linear_in_y = size(denom) = argSize args 0.
    ⟨⟨if argSize args 0 > argSize args 1 then 85848 else Int.toNat (max 85848 (123203 + 1716 * ↑(argSize args 1) + 7305 * ↑(argSize args 0) + 57 * ↑(argSize args 1)^2 + 549 * ↑(argSize args 0) * ↑(argSize args 1) - 900 * ↑(argSize args 0)^2))⟩, ⟨argSize args 0⟩⟩
  | BuiltinFun.SerializeData =>
    ⟨⟨955506 + 213312 * argSize args 0⟩, ⟨2 * argSize args 0⟩⟩
  | BuiltinFun.Sha2_256 =>
    ⟨⟨270652 + 22588 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.Sha3_256 =>
    ⟨⟨1457325 + 64566 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.SliceByteString =>
    -- Source: sliceByteString s k bs; CEK args = [bs, k, s].
    -- CPU: linear_in_z → slope * size(bs) = argSize args 0.
    -- Memory: linear_in_z (intercept 4, slope 0) → constant 4.
    ⟨⟨20467 + 1 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.SndPair =>
    ⟨⟨141992⟩, ⟨32⟩⟩
  | BuiltinFun.SubtractInteger =>
    ⟨⟨100788 + 420 * maxArgSize args⟩, ⟨1 + 1 * maxArgSize args⟩⟩
  | BuiltinFun.TailList =>
    ⟨⟨81663⟩, ⟨32⟩⟩
  | BuiltinFun.Trace =>
    ⟨⟨59498⟩, ⟨32⟩⟩
  | BuiltinFun.UnBData =>
    ⟨⟨20142⟩, ⟨32⟩⟩
  | BuiltinFun.UnConstrData =>
    ⟨⟨24588⟩, ⟨32⟩⟩
  | BuiltinFun.UnIData =>
    ⟨⟨20744⟩, ⟨32⟩⟩
  | BuiltinFun.UnListData =>
    ⟨⟨25933⟩, ⟨32⟩⟩
  | BuiltinFun.UnMapData =>
    ⟨⟨24623⟩, ⟨32⟩⟩
  | BuiltinFun.VerifyEcdsaSecp256k1Signature =>
    ⟨⟨43053543⟩, ⟨10⟩⟩
  | BuiltinFun.VerifyEd25519Signature =>
    -- Source: verifyEd25519Signature pk msg sig; CEK args = [sig, msg, pk].
    -- Model: linear_in_y → slope * size(msg) = argSize args 1.
    ⟨⟨53384111 + 14333 * argSize args 1⟩, ⟨10⟩⟩
  | BuiltinFun.VerifySchnorrSecp256k1Signature =>
    -- Source: verifySchnorrSecp256k1Signature pk msg sig; CEK args = [sig, msg, pk].
    -- Model: linear_in_y → slope * size(msg) = argSize args 1.
    ⟨⟨43574283 + 26308 * argSize args 1⟩, ⟨10⟩⟩
  | BuiltinFun.AndByteString =>
    -- Source: andByteString endian op1 op2; CEK args = [op2, op1, endian].
    -- CPU: linear_in_y_and_z = slope1*size(op1) + slope2*size(op2).
    -- Memory: linear_in_max_yz (intercept 0, slope 1) = max(size(op1), size(op2)).
    ⟨⟨100181 + 726 * argSize args 1 + 719 * argSize args 0⟩, ⟨max (argSize args 0) (argSize args 1)⟩⟩
  | BuiltinFun.OrByteString =>
    ⟨⟨100181 + 726 * argSize args 1 + 719 * argSize args 0⟩, ⟨max (argSize args 0) (argSize args 1)⟩⟩
  | BuiltinFun.XorByteString =>
    ⟨⟨100181 + 726 * argSize args 1 + 719 * argSize args 0⟩, ⟨max (argSize args 0) (argSize args 1)⟩⟩
  | BuiltinFun.ComplementByteString =>
    ⟨⟨107878 + 680 * argSize args 0⟩, ⟨argSize args 0⟩⟩
  | BuiltinFun.ReadBit =>
    ⟨⟨95336⟩, ⟨1⟩⟩
  | BuiltinFun.WriteBits =>
    -- Source: writeBits s idxs flag; CEK args = [flag, idxs, s].
    -- CPU: linear_in_y → slope * size(idxs) = argSize args 1.
    -- Memory: linear_in_x (slope 1) → size(s) = argSize args 2.
    ⟨⟨281145 + 18848 * argSize args 1⟩, ⟨argSize args 2⟩⟩
  | BuiltinFun.ReplicateByte =>
    -- Source: replicateByte n byte; CEK args = [byte, n].
    -- x = NumBytesCostedAsNumWords(n) where n = args[1]: 0 for n ≤ 0, else (n-1)/8+1.
    let x := match (args[1]? : Option CekValue) with
      | some (CekValue.VCon (Const.Integer n)) =>
          if n ≤ 0 then 0 else (n.toNat - 1) / 8 + 1
      | _ => 0
    ⟨⟨180194 + 159 * x⟩, ⟨1 + 1 * x⟩⟩
  | BuiltinFun.ShiftByteString =>
    -- Source: shiftByteString s n; CEK args = [n, s]; size(s) = argSize args 1.
    ⟨⟨158519 + 8942 * argSize args 1⟩, ⟨argSize args 1⟩⟩
  | BuiltinFun.RotateByteString =>
    -- Source: rotateByteString s n; CEK args = [n, s]; size(s) = argSize args 1.
    ⟨⟨159378 + 8813 * argSize args 1⟩, ⟨argSize args 1⟩⟩
  | BuiltinFun.CountSetBits =>
    ⟨⟨107490 + 3298 * argSize args 0⟩, ⟨1⟩⟩
  | BuiltinFun.FindFirstSetBit =>
    ⟨⟨106057 + 655 * argSize args 0⟩, ⟨1⟩⟩
  | BuiltinFun.Ripemd_160 =>
    ⟨⟨1964219 + 24520 * argSize args 0⟩, ⟨3⟩⟩
  | BuiltinFun.ExpModInteger =>
    -- Source: expModInteger b e m; CEK args = [m, e, b].
    -- CPU: exp_mod_cost; aa=size(b)=args[2], ee=size(e)=args[1], mm=size(m)=args[0].
    -- cost0 = c00 + c11*ee*mm + c12*ee*mm^2; if aa > mm: cost0 + cost0/2.
    -- Memory: linear_in_z (intercept 0, slope 1) = size(m) = argSize args 0.
    let mm := argSize args 0
    let ee := argSize args 1
    let aa := argSize args 2
    let cost0 := 607153 + 231697 * ee * mm + 53144 * ee * mm^2
    ⟨⟨if aa > mm then cost0 + cost0 / 2 else cost0⟩, ⟨mm⟩⟩
  | BuiltinFun.DropList =>
    -- Source: dropList n xs; after force, CEK args = [xs, n].
    -- Model: linear_in_x where x = IntegerCostedLiterally(n) = |n|; n = args[1].
    let x := match (args[1]? : Option CekValue) with
      | some (CekValue.VCon (Const.Integer n)) => n.natAbs
      | _ => 0
    ⟨⟨116711 + 1957 * x⟩, ⟨4⟩⟩
  | BuiltinFun.LengthOfArray =>
    ⟨⟨231883⟩, ⟨10⟩⟩
  | BuiltinFun.ListToArray =>
    let n := argSize args 0 -- the list's length (see `constSize`)
    ⟨⟨1000 + 24838 * n⟩, ⟨7 + n⟩⟩
  | BuiltinFun.IndexArray =>
    ⟨⟨232010⟩, ⟨32⟩⟩
  -- Value builtins (Batch 6) — cost models match Haskell `builtinCostModel*`.
  -- CEK args arrive in reverse order, so the Haskell "x" (1st arg) is Lean's
  -- args[N-1], "y" is args[N-2], ..., "u" is args[N-4].
  | BuiltinFun.LookupCoin =>
    -- Source: lookupCoin cur tok v; CEK args = [v, tok, cur].
    -- Cost uses `ValueMaxDepth(v)` = logOuter + logInner.
    ⟨⟨219951 + 9444 * valueMaxDepth args 0⟩, ⟨1⟩⟩
  | BuiltinFun.ValueContains =>
    -- Source: valueContains a b; CEK args = [b, a].
    -- x = size(a) = argSize args 1, y = size(b) = argSize args 0.
    let x := argSize args 1
    let y := argSize args 0
    let cpu : Nat := if x < y then 213283 else 618401 + 1998 * x + 28258 * y
    ⟨⟨cpu⟩, ⟨1⟩⟩
  | BuiltinFun.ValueData =>
    -- Source: valueData v; CEK args = [v]. linear_in_x → size(v) = argSize args 0.
    let x := argSize args 0
    ⟨⟨1000 + 38159 * x⟩, ⟨2 + 22 * x⟩⟩
  | BuiltinFun.UnValueData =>
    -- Source: unValueData d; CEK args = [d].
    -- Cost uses `DataNodeCount(d)` (number of constructor nodes).
    let x := dataNodeCountArg args 0
    ⟨⟨1000 + 95933 * x + x * x⟩, ⟨1 + 11 * x⟩⟩
  | BuiltinFun.InsertCoin =>
    -- Source: insertCoin cur tok amt v; CEK args = [v, amt, tok, cur].
    -- Cost uses `ValueMaxDepth(v)` = logOuter + logInner.
    let u := valueMaxDepth args 0
    ⟨⟨356924 + 18413 * u⟩, ⟨45 + 21 * u⟩⟩
  | BuiltinFun.UnionValue =>
    -- Source: unionValue a b; CEK args = [b, a].
    -- with_interaction_in_x_and_y → x = size(a) = argSize args 1, y = size(b) = argSize args 0.
    let x := argSize args 1
    let y := argSize args 0
    ⟨⟨1000 + 172116 * x + 183150 * y + 6 * x * y⟩, ⟨24 + 21 * (x + y)⟩⟩
  | BuiltinFun.ScaleValue =>
    -- Source: scaleValue c v; CEK args = [v, c]. linear_in_y → size(v) = argSize args 0.
    let y := argSize args 0
    ⟨⟨1000 + 277577 * y⟩, ⟨12 + 21 * y⟩⟩

-- BuiltinCostsD
-- Based on builtinCostModelD.json (plutus 1.64.0.0 / Van Rossem era, PlutusV1/V2 from protocol version 11).
-- Differences from B:
--   equalsByteString: intercept 28755, slope 75, constant 30623
--   divideInteger: above_and_below_diagonal (always formula with x=max(sizes), y=min(sizes))
--   modInteger: above_and_below_diagonal (same), memory linear_in_y2 (= argSize args 0)
--   remainderInteger: memory linear_in_y2 (= argSize args 0)
def builtinCostsD (b : BuiltinFun) (args : List CekValue) : ExBudget :=
  match b with
  | BuiltinFun.AddInteger =>
    ⟨⟨100788 + 420 * maxArgSize args⟩, ⟨1 + 1 * maxArgSize args⟩⟩
  | BuiltinFun.AppendByteString =>
    ⟨⟨1000 + 173 * addedArgSize args⟩, ⟨addedArgSize args⟩⟩
  | BuiltinFun.AppendString =>
    ⟨⟨1000 + 59957 * (textArgSize args 0 + textArgSize args 1)⟩, ⟨4 + 1 * (textArgSize args 0 + textArgSize args 1)⟩⟩
  | BuiltinFun.BData =>
    ⟨⟨11183⟩, ⟨32⟩⟩
  | BuiltinFun.Blake2b_224 =>
    ⟨⟨207616 + 8310 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.Blake2b_256 =>
    ⟨⟨201305 + 8356 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.Bls12_381_G1_add =>
    ⟨⟨962335⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G1_compress =>
    ⟨⟨2780678⟩, ⟨6⟩⟩
  | BuiltinFun.Bls12_381_G1_equal =>
    ⟨⟨442008⟩, ⟨1⟩⟩
  | BuiltinFun.Bls12_381_G1_hashToGroup =>
    ⟨⟨52538055 + 3756 * argSize args 1⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G1_neg =>
    ⟨⟨267929⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G1_scalarMul =>
    ⟨⟨76433006 + 8868 * argSize args 1⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G1_uncompress =>
    ⟨⟨52948122⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G2_add =>
    ⟨⟨1995836⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_G2_compress =>
    ⟨⟨3227919⟩, ⟨12⟩⟩
  | BuiltinFun.Bls12_381_G2_equal =>
    ⟨⟨901022⟩, ⟨1⟩⟩
  | BuiltinFun.Bls12_381_G2_hashToGroup =>
    ⟨⟨166917843 + 4307 * argSize args 1⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_G2_neg =>
    ⟨⟨284546⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_G2_scalarMul =>
    ⟨⟨158221314 + 26549 * argSize args 1⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_G2_uncompress =>
    ⟨⟨74698472⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_G1_multiScalarMul =>
    ⟨⟨321837444 + 25087669 * argListLen args 1⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G2_multiScalarMul =>
    ⟨⟨617887431 + 67302824 * argListLen args 1⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_finalVerify =>
    ⟨⟨333849714⟩, ⟨1⟩⟩
  | BuiltinFun.Bls12_381_millerLoop =>
    ⟨⟨254006273⟩, ⟨72⟩⟩
  | BuiltinFun.Bls12_381_mulMlResult =>
    ⟨⟨2174038⟩, ⟨72⟩⟩
  | BuiltinFun.ByteStringToInteger =>
    ⟨⟨1006041 + 43623 * argSize args 0 + 251 * (argSize args 0)^2⟩, ⟨argSize args 0⟩⟩
  | BuiltinFun.ChooseData =>
    ⟨⟨94375⟩, ⟨32⟩⟩
  | BuiltinFun.ChooseList =>
    ⟨⟨132994⟩, ⟨32⟩⟩
  | BuiltinFun.ChooseUnit =>
    ⟨⟨61462⟩, ⟨4⟩⟩
  | BuiltinFun.ConsByteString =>
    ⟨⟨72010 + 178 * argSize args 0⟩, ⟨addedArgSize args⟩⟩
  | BuiltinFun.ConstrData =>
    ⟨⟨22151⟩, ⟨32⟩⟩
  | BuiltinFun.DecodeUtf8 =>
    ⟨⟨91189 + 769 * argSize args 0⟩, ⟨4 + 2 * argSize args 0⟩⟩
  | BuiltinFun.DivideInteger =>
    -- above_and_below_diagonal: same multiplied_sizes model on both sides; symmetric so x*y suffices.
    -- JSON constant: 85848 is a floor; since 228465 + 122*1*1 ≥ 85848 it never triggers, but we keep
    -- the `max` to mirror JSON semantics literally.
    ⟨⟨max 85848 (228465 + 122 * argSize args 0 * argSize args 1)⟩, ⟨max 1 (argSize args 1 - argSize args 0)⟩⟩
  | BuiltinFun.EncodeUtf8 =>
    ⟨⟨1000 + 42921 * textArgSize args 0⟩, ⟨4 + 2 * textArgSize args 0⟩⟩
  | BuiltinFun.EqualsByteString =>
    ⟨⟨if argSize args 0 == argSize args 1 then 28755 + 75 * argSize args 0 else 30623⟩, ⟨1⟩⟩
  | BuiltinFun.EqualsData =>
    ⟨⟨898148 + 27279 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.EqualsInteger =>
    ⟨⟨51775 + 558 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.EqualsString =>
    ⟨⟨if textArgSize args 0 == textArgSize args 1 then 1000 + 60594 * textArgSize args 0 else 39184⟩, ⟨1⟩⟩
  | BuiltinFun.FstPair =>
    ⟨⟨141895⟩, ⟨32⟩⟩
  | BuiltinFun.HeadList =>
    ⟨⟨83150⟩, ⟨32⟩⟩
  | BuiltinFun.IData =>
    ⟨⟨15299⟩, ⟨32⟩⟩
  | BuiltinFun.IfThenElse =>
    ⟨⟨76049⟩, ⟨1⟩⟩
  | BuiltinFun.IndexByteString =>
    ⟨⟨13169⟩, ⟨4⟩⟩
  | BuiltinFun.IntegerToByteString =>
    let memSize := match args[1]? with
      | some (CekValue.VCon (Const.Integer n)) =>
          if n > 0 then (n.toNat - 1) / 8 + 1 else argSize args 0
      | _ => argSize args 0
    ⟨⟨1293828 + 28716 * argSize args 0 + 63 * (argSize args 0)^2⟩, ⟨memSize⟩⟩
  | BuiltinFun.Keccak_256 =>
    ⟨⟨2261318 + 64571 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.LengthOfByteString =>
    ⟨⟨22100⟩, ⟨10⟩⟩
  | BuiltinFun.LessThanByteString =>
    ⟨⟨28999 + 74 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.LessThanEqualsByteString =>
    ⟨⟨28999 + 74 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.LessThanEqualsInteger =>
    ⟨⟨43285 + 552 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.LessThanInteger =>
    ⟨⟨44749 + 541 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.ListData =>
    ⟨⟨33852⟩, ⟨32⟩⟩
  | BuiltinFun.MapData =>
    ⟨⟨68246⟩, ⟨32⟩⟩
  | BuiltinFun.MkCons =>
    ⟨⟨72362⟩, ⟨32⟩⟩
  | BuiltinFun.MkNilData =>
    ⟨⟨7243⟩, ⟨32⟩⟩
  | BuiltinFun.MkNilPairData =>
    ⟨⟨7391⟩, ⟨32⟩⟩
  | BuiltinFun.MkPairData =>
    ⟨⟨11546⟩, ⟨32⟩⟩
  | BuiltinFun.ModInteger =>
    -- above_and_below_diagonal: same multiplied_sizes model on both sides; symmetric so x*y suffices.
    -- JSON constant: 85848 is a floor; since 228465 + 122*1*1 ≥ 85848 it never triggers, but we keep
    -- the `max` to mirror JSON semantics literally.
    -- memory: linear_in_y2 = argSize args 0 (denom size).
    ⟨⟨max 85848 (228465 + 122 * argSize args 0 * argSize args 1)⟩, ⟨argSize args 0⟩⟩
  | BuiltinFun.MultiplyInteger =>
    ⟨⟨90434 + 519 * argSize args 0 * argSize args 1⟩, ⟨addedArgSize args⟩⟩
  | BuiltinFun.NullList =>
    ⟨⟨74433⟩, ⟨32⟩⟩
  | BuiltinFun.QuotientInteger =>
    ⟨⟨if argSize args 0 > argSize args 1 then 85848 else 228465 + 122 * argSize args 0 * argSize args 1⟩, ⟨max 1 (argSize args 1 - argSize args 0)⟩⟩
  | BuiltinFun.RemainderInteger =>
    -- memory: linear_in_y2 = argSize args 0 (denom size).
    ⟨⟨if argSize args 0 > argSize args 1 then 85848 else 228465 + 122 * argSize args 0 * argSize args 1⟩, ⟨argSize args 0⟩⟩
  | BuiltinFun.SerializeData =>
    ⟨⟨955506 + 213312 * argSize args 0⟩, ⟨2 * argSize args 0⟩⟩
  | BuiltinFun.Sha2_256 =>
    ⟨⟨270652 + 22588 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.Sha3_256 =>
    ⟨⟨1457325 + 64566 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.SliceByteString =>
    ⟨⟨20467 + 1 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.SndPair =>
    ⟨⟨141992⟩, ⟨32⟩⟩
  | BuiltinFun.SubtractInteger =>
    ⟨⟨100788 + 420 * maxArgSize args⟩, ⟨1 + 1 * maxArgSize args⟩⟩
  | BuiltinFun.TailList =>
    ⟨⟨81663⟩, ⟨32⟩⟩
  | BuiltinFun.Trace =>
    ⟨⟨59498⟩, ⟨32⟩⟩
  | BuiltinFun.UnBData =>
    ⟨⟨20142⟩, ⟨32⟩⟩
  | BuiltinFun.UnConstrData =>
    ⟨⟨24588⟩, ⟨32⟩⟩
  | BuiltinFun.UnIData =>
    ⟨⟨20744⟩, ⟨32⟩⟩
  | BuiltinFun.UnListData =>
    ⟨⟨25933⟩, ⟨32⟩⟩
  | BuiltinFun.UnMapData =>
    ⟨⟨24623⟩, ⟨32⟩⟩
  | BuiltinFun.VerifyEcdsaSecp256k1Signature =>
    ⟨⟨43053543⟩, ⟨10⟩⟩
  | BuiltinFun.VerifyEd25519Signature =>
    ⟨⟨53384111 + 14333 * argSize args 1⟩, ⟨10⟩⟩
  | BuiltinFun.VerifySchnorrSecp256k1Signature =>
    ⟨⟨43574283 + 26308 * argSize args 1⟩, ⟨10⟩⟩
  | BuiltinFun.AndByteString =>
    ⟨⟨100181 + 726 * argSize args 1 + 719 * argSize args 0⟩, ⟨max (argSize args 0) (argSize args 1)⟩⟩
  | BuiltinFun.OrByteString =>
    ⟨⟨100181 + 726 * argSize args 1 + 719 * argSize args 0⟩, ⟨max (argSize args 0) (argSize args 1)⟩⟩
  | BuiltinFun.XorByteString =>
    ⟨⟨100181 + 726 * argSize args 1 + 719 * argSize args 0⟩, ⟨max (argSize args 0) (argSize args 1)⟩⟩
  | BuiltinFun.ComplementByteString =>
    ⟨⟨107878 + 680 * argSize args 0⟩, ⟨argSize args 0⟩⟩
  | BuiltinFun.ReadBit =>
    ⟨⟨95336⟩, ⟨1⟩⟩
  | BuiltinFun.WriteBits =>
    ⟨⟨281145 + 18848 * argSize args 1⟩, ⟨argSize args 2⟩⟩
  | BuiltinFun.ReplicateByte =>
    let x := match (args[1]? : Option CekValue) with
      | some (CekValue.VCon (Const.Integer n)) =>
          if n ≤ 0 then 0 else (n.toNat - 1) / 8 + 1
      | _ => 0
    ⟨⟨180194 + 159 * x⟩, ⟨1 + 1 * x⟩⟩
  | BuiltinFun.ShiftByteString =>
    ⟨⟨158519 + 8942 * argSize args 1⟩, ⟨argSize args 1⟩⟩
  | BuiltinFun.RotateByteString =>
    ⟨⟨159378 + 8813 * argSize args 1⟩, ⟨argSize args 1⟩⟩
  | BuiltinFun.CountSetBits =>
    ⟨⟨107490 + 3298 * argSize args 0⟩, ⟨1⟩⟩
  | BuiltinFun.FindFirstSetBit =>
    ⟨⟨106057 + 655 * argSize args 0⟩, ⟨1⟩⟩
  | BuiltinFun.Ripemd_160 =>
    ⟨⟨1964219 + 24520 * argSize args 0⟩, ⟨3⟩⟩
  | BuiltinFun.ExpModInteger =>
    let mm := argSize args 0
    let ee := argSize args 1
    let aa := argSize args 2
    let cost0 := 607153 + 231697 * ee * mm + 53144 * ee * mm^2
    ⟨⟨if aa > mm then cost0 + cost0 / 2 else cost0⟩, ⟨mm⟩⟩
  | BuiltinFun.DropList =>
    let x := match (args[1]? : Option CekValue) with
      | some (CekValue.VCon (Const.Integer n)) => n.natAbs
      | _ => 0
    ⟨⟨116711 + 1957 * x⟩, ⟨4⟩⟩
  | BuiltinFun.LengthOfArray =>
    ⟨⟨231883⟩, ⟨10⟩⟩
  | BuiltinFun.ListToArray =>
    let n := argSize args 0 -- the list's length (see `constSize`)
    ⟨⟨1000 + 24838 * n⟩, ⟨7 + n⟩⟩
  | BuiltinFun.IndexArray =>
    ⟨⟨232010⟩, ⟨32⟩⟩
  -- Value builtins (Batch 6) — cost models match Haskell `builtinCostModel*`.
  -- CEK args arrive in reverse order, so the Haskell "x" (1st arg) is Lean's
  -- args[N-1], "y" is args[N-2], ..., "u" is args[N-4].
  | BuiltinFun.LookupCoin =>
    -- Source: lookupCoin cur tok v; CEK args = [v, tok, cur].
    -- Cost uses `ValueMaxDepth(v)` = logOuter + logInner.
    ⟨⟨219951 + 9444 * valueMaxDepth args 0⟩, ⟨1⟩⟩
  | BuiltinFun.ValueContains =>
    -- Source: valueContains a b; CEK args = [b, a].
    -- x = size(a) = argSize args 1, y = size(b) = argSize args 0.
    let x := argSize args 1
    let y := argSize args 0
    let cpu : Nat := if x < y then 213283 else 618401 + 1998 * x + 28258 * y
    ⟨⟨cpu⟩, ⟨1⟩⟩
  | BuiltinFun.ValueData =>
    -- Source: valueData v; CEK args = [v]. linear_in_x → size(v) = argSize args 0.
    let x := argSize args 0
    ⟨⟨1000 + 38159 * x⟩, ⟨2 + 22 * x⟩⟩
  | BuiltinFun.UnValueData =>
    -- Source: unValueData d; CEK args = [d].
    -- Cost uses `DataNodeCount(d)` (number of constructor nodes).
    let x := dataNodeCountArg args 0
    ⟨⟨1000 + 95933 * x + x * x⟩, ⟨1 + 11 * x⟩⟩
  | BuiltinFun.InsertCoin =>
    -- Source: insertCoin cur tok amt v; CEK args = [v, amt, tok, cur].
    -- Cost uses `ValueMaxDepth(v)` = logOuter + logInner.
    let u := valueMaxDepth args 0
    ⟨⟨356924 + 18413 * u⟩, ⟨45 + 21 * u⟩⟩
  | BuiltinFun.UnionValue =>
    -- Source: unionValue a b; CEK args = [b, a].
    -- with_interaction_in_x_and_y → x = size(a) = argSize args 1, y = size(b) = argSize args 0.
    let x := argSize args 1
    let y := argSize args 0
    ⟨⟨1000 + 172116 * x + 183150 * y + 6 * x * y⟩, ⟨24 + 21 * (x + y)⟩⟩
  | BuiltinFun.ScaleValue =>
    -- Source: scaleValue c v; CEK args = [v, c]. linear_in_y → size(v) = argSize args 0.
    let y := argSize args 0
    ⟨⟨1000 + 277577 * y⟩, ⟨12 + 21 * y⟩⟩

-- BuiltinCostsE
-- Based on builtinCostModelE.json (plutus 1.64.0.0 / Van Rossem era, PlutusV3 from protocol version 11).
-- Differences from C:
--   equalsByteString: intercept 28755, slope 75, constant 30623
--   remainderInteger: c11 549 → 960
--   quotientInteger: c11 549 → 960
--   divideInteger: above_and_below_diagonal (always quadratic with x=max(sizes), y=min(sizes)), c11 549 → 960
--   modInteger: above_and_below_diagonal (same), c11 549 → 960
def builtinCostsE (b : BuiltinFun) (args : List CekValue) : ExBudget :=
  match b with
  | BuiltinFun.AddInteger =>
    ⟨⟨100788 + 420 * maxArgSize args⟩, ⟨1 + 1 * maxArgSize args⟩⟩
  | BuiltinFun.AppendByteString =>
    ⟨⟨1000 + 173 * addedArgSize args⟩, ⟨addedArgSize args⟩⟩
  | BuiltinFun.AppendString =>
    ⟨⟨1000 + 59957 * (textArgSize args 0 + textArgSize args 1)⟩, ⟨4 + 1 * (textArgSize args 0 + textArgSize args 1)⟩⟩
  | BuiltinFun.BData =>
    ⟨⟨11183⟩, ⟨32⟩⟩
  | BuiltinFun.Blake2b_224 =>
    ⟨⟨207616 + 8310 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.Blake2b_256 =>
    ⟨⟨201305 + 8356 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.Bls12_381_G1_add =>
    ⟨⟨962335⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G1_compress =>
    ⟨⟨2780678⟩, ⟨6⟩⟩
  | BuiltinFun.Bls12_381_G1_equal =>
    ⟨⟨442008⟩, ⟨1⟩⟩
  | BuiltinFun.Bls12_381_G1_hashToGroup =>
    ⟨⟨52538055 + 3756 * argSize args 1⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G1_neg =>
    ⟨⟨267929⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G1_scalarMul =>
    ⟨⟨76433006 + 8868 * argSize args 1⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G1_uncompress =>
    ⟨⟨52948122⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G2_add =>
    ⟨⟨1995836⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_G2_compress =>
    ⟨⟨3227919⟩, ⟨12⟩⟩
  | BuiltinFun.Bls12_381_G2_equal =>
    ⟨⟨901022⟩, ⟨1⟩⟩
  | BuiltinFun.Bls12_381_G2_hashToGroup =>
    ⟨⟨166917843 + 4307 * argSize args 1⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_G2_neg =>
    ⟨⟨284546⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_G2_scalarMul =>
    ⟨⟨158221314 + 26549 * argSize args 1⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_G2_uncompress =>
    ⟨⟨74698472⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_G1_multiScalarMul =>
    ⟨⟨321837444 + 25087669 * argListLen args 1⟩, ⟨18⟩⟩
  | BuiltinFun.Bls12_381_G2_multiScalarMul =>
    ⟨⟨617887431 + 67302824 * argListLen args 1⟩, ⟨36⟩⟩
  | BuiltinFun.Bls12_381_finalVerify =>
    ⟨⟨333849714⟩, ⟨1⟩⟩
  | BuiltinFun.Bls12_381_millerLoop =>
    ⟨⟨254006273⟩, ⟨72⟩⟩
  | BuiltinFun.Bls12_381_mulMlResult =>
    ⟨⟨2174038⟩, ⟨72⟩⟩
  | BuiltinFun.ByteStringToInteger =>
    ⟨⟨1006041 + 43623 * argSize args 0 + 251 * (argSize args 0)^2⟩, ⟨argSize args 0⟩⟩
  | BuiltinFun.ChooseData =>
    ⟨⟨94375⟩, ⟨32⟩⟩
  | BuiltinFun.ChooseList =>
    ⟨⟨132994⟩, ⟨32⟩⟩
  | BuiltinFun.ChooseUnit =>
    ⟨⟨61462⟩, ⟨4⟩⟩
  | BuiltinFun.ConsByteString =>
    ⟨⟨72010 + 178 * argSize args 0⟩, ⟨addedArgSize args⟩⟩
  | BuiltinFun.ConstrData =>
    ⟨⟨22151⟩, ⟨32⟩⟩
  | BuiltinFun.DecodeUtf8 =>
    ⟨⟨91189 + 769 * argSize args 0⟩, ⟨4 + 2 * argSize args 0⟩⟩
  | BuiltinFun.DivideInteger =>
    -- above_and_below_diagonal: always quadratic formula with x=max(sizes), y=min(sizes).
    -- CEK args are reversed: args[0]=denom=size2, args[1]=num=size1.
    let xE := max (argSize args 1) (argSize args 0)
    let yE := min (argSize args 1) (argSize args 0)
    ⟨⟨Int.toNat (max 85848 (123203 + 1716 * ↑xE + 7305 * ↑yE + 57 * ↑xE^2 + 960 * ↑xE * ↑yE - 900 * ↑yE^2))⟩, ⟨max 1 (argSize args 1 - argSize args 0)⟩⟩
  | BuiltinFun.EncodeUtf8 =>
    ⟨⟨1000 + 42921 * textArgSize args 0⟩, ⟨4 + 2 * textArgSize args 0⟩⟩
  | BuiltinFun.EqualsByteString =>
    ⟨⟨if argSize args 0 == argSize args 1 then 28755 + 75 * argSize args 0 else 30623⟩, ⟨1⟩⟩
  | BuiltinFun.EqualsData =>
    ⟨⟨898148 + 27279 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.EqualsInteger =>
    ⟨⟨51775 + 558 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.EqualsString =>
    ⟨⟨if textArgSize args 0 == textArgSize args 1 then 1000 + 60594 * textArgSize args 0 else 39184⟩, ⟨1⟩⟩
  | BuiltinFun.FstPair =>
    ⟨⟨141895⟩, ⟨32⟩⟩
  | BuiltinFun.HeadList =>
    ⟨⟨83150⟩, ⟨32⟩⟩
  | BuiltinFun.IData =>
    ⟨⟨15299⟩, ⟨32⟩⟩
  | BuiltinFun.IfThenElse =>
    ⟨⟨76049⟩, ⟨1⟩⟩
  | BuiltinFun.IndexByteString =>
    ⟨⟨13169⟩, ⟨4⟩⟩
  | BuiltinFun.IntegerToByteString =>
    let memSize := match args[1]? with
      | some (CekValue.VCon (Const.Integer n)) =>
          if n > 0 then (n.toNat - 1) / 8 + 1 else argSize args 0
      | _ => argSize args 0
    ⟨⟨1293828 + 28716 * argSize args 0 + 63 * (argSize args 0)^2⟩, ⟨memSize⟩⟩
  | BuiltinFun.Keccak_256 =>
    ⟨⟨2261318 + 64571 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.LengthOfByteString =>
    ⟨⟨22100⟩, ⟨10⟩⟩
  | BuiltinFun.LessThanByteString =>
    ⟨⟨28999 + 74 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.LessThanEqualsByteString =>
    ⟨⟨28999 + 74 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.LessThanEqualsInteger =>
    ⟨⟨43285 + 552 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.LessThanInteger =>
    ⟨⟨44749 + 541 * minArgSize args⟩, ⟨1⟩⟩
  | BuiltinFun.ListData =>
    ⟨⟨33852⟩, ⟨32⟩⟩
  | BuiltinFun.MapData =>
    ⟨⟨68246⟩, ⟨32⟩⟩
  | BuiltinFun.MkCons =>
    ⟨⟨72362⟩, ⟨32⟩⟩
  | BuiltinFun.MkNilData =>
    ⟨⟨7243⟩, ⟨32⟩⟩
  | BuiltinFun.MkNilPairData =>
    ⟨⟨7391⟩, ⟨32⟩⟩
  | BuiltinFun.MkPairData =>
    ⟨⟨11546⟩, ⟨32⟩⟩
  | BuiltinFun.ModInteger =>
    -- above_and_below_diagonal: always quadratic formula with x=max(sizes), y=min(sizes).
    -- CEK args are reversed: args[0]=denom=size2, args[1]=num=size1.
    -- memory: linear_in_y = argSize args 0 (denom size = size2).
    let xE := max (argSize args 1) (argSize args 0)
    let yE := min (argSize args 1) (argSize args 0)
    ⟨⟨Int.toNat (max 85848 (123203 + 1716 * ↑xE + 7305 * ↑yE + 57 * ↑xE^2 + 960 * ↑xE * ↑yE - 900 * ↑yE^2))⟩, ⟨argSize args 0⟩⟩
  | BuiltinFun.MultiplyInteger =>
    ⟨⟨90434 + 519 * argSize args 0 * argSize args 1⟩, ⟨addedArgSize args⟩⟩
  | BuiltinFun.NullList =>
    ⟨⟨74433⟩, ⟨32⟩⟩
  | BuiltinFun.QuotientInteger =>
    ⟨⟨if argSize args 0 > argSize args 1 then 85848 else Int.toNat (max 85848 (123203 + 1716 * ↑(argSize args 1) + 7305 * ↑(argSize args 0) + 57 * ↑(argSize args 1)^2 + 960 * ↑(argSize args 0) * ↑(argSize args 1) - 900 * ↑(argSize args 0)^2))⟩, ⟨max 1 (argSize args 1 - argSize args 0)⟩⟩
  | BuiltinFun.RemainderInteger =>
    -- mem = linear_in_y = size(denom) = argSize args 0.
    ⟨⟨if argSize args 0 > argSize args 1 then 85848 else Int.toNat (max 85848 (123203 + 1716 * ↑(argSize args 1) + 7305 * ↑(argSize args 0) + 57 * ↑(argSize args 1)^2 + 960 * ↑(argSize args 0) * ↑(argSize args 1) - 900 * ↑(argSize args 0)^2))⟩, ⟨argSize args 0⟩⟩
  | BuiltinFun.SerializeData =>
    ⟨⟨955506 + 213312 * argSize args 0⟩, ⟨2 * argSize args 0⟩⟩
  | BuiltinFun.Sha2_256 =>
    ⟨⟨270652 + 22588 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.Sha3_256 =>
    ⟨⟨1457325 + 64566 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.SliceByteString =>
    ⟨⟨20467 + 1 * argSize args 0⟩, ⟨4⟩⟩
  | BuiltinFun.SndPair =>
    ⟨⟨141992⟩, ⟨32⟩⟩
  | BuiltinFun.SubtractInteger =>
    ⟨⟨100788 + 420 * maxArgSize args⟩, ⟨1 + 1 * maxArgSize args⟩⟩
  | BuiltinFun.TailList =>
    ⟨⟨81663⟩, ⟨32⟩⟩
  | BuiltinFun.Trace =>
    ⟨⟨59498⟩, ⟨32⟩⟩
  | BuiltinFun.UnBData =>
    ⟨⟨20142⟩, ⟨32⟩⟩
  | BuiltinFun.UnConstrData =>
    ⟨⟨24588⟩, ⟨32⟩⟩
  | BuiltinFun.UnIData =>
    ⟨⟨20744⟩, ⟨32⟩⟩
  | BuiltinFun.UnListData =>
    ⟨⟨25933⟩, ⟨32⟩⟩
  | BuiltinFun.UnMapData =>
    ⟨⟨24623⟩, ⟨32⟩⟩
  | BuiltinFun.VerifyEcdsaSecp256k1Signature =>
    ⟨⟨43053543⟩, ⟨10⟩⟩
  | BuiltinFun.VerifyEd25519Signature =>
    ⟨⟨53384111 + 14333 * argSize args 1⟩, ⟨10⟩⟩
  | BuiltinFun.VerifySchnorrSecp256k1Signature =>
    ⟨⟨43574283 + 26308 * argSize args 1⟩, ⟨10⟩⟩
  | BuiltinFun.AndByteString =>
    ⟨⟨100181 + 726 * argSize args 1 + 719 * argSize args 0⟩, ⟨max (argSize args 0) (argSize args 1)⟩⟩
  | BuiltinFun.OrByteString =>
    ⟨⟨100181 + 726 * argSize args 1 + 719 * argSize args 0⟩, ⟨max (argSize args 0) (argSize args 1)⟩⟩
  | BuiltinFun.XorByteString =>
    ⟨⟨100181 + 726 * argSize args 1 + 719 * argSize args 0⟩, ⟨max (argSize args 0) (argSize args 1)⟩⟩
  | BuiltinFun.ComplementByteString =>
    ⟨⟨107878 + 680 * argSize args 0⟩, ⟨argSize args 0⟩⟩
  | BuiltinFun.ReadBit =>
    ⟨⟨95336⟩, ⟨1⟩⟩
  | BuiltinFun.WriteBits =>
    ⟨⟨281145 + 18848 * argSize args 1⟩, ⟨argSize args 2⟩⟩
  | BuiltinFun.ReplicateByte =>
    let x := match (args[1]? : Option CekValue) with
      | some (CekValue.VCon (Const.Integer n)) =>
          if n ≤ 0 then 0 else (n.toNat - 1) / 8 + 1
      | _ => 0
    ⟨⟨180194 + 159 * x⟩, ⟨1 + 1 * x⟩⟩
  | BuiltinFun.ShiftByteString =>
    ⟨⟨158519 + 8942 * argSize args 1⟩, ⟨argSize args 1⟩⟩
  | BuiltinFun.RotateByteString =>
    ⟨⟨159378 + 8813 * argSize args 1⟩, ⟨argSize args 1⟩⟩
  | BuiltinFun.CountSetBits =>
    ⟨⟨107490 + 3298 * argSize args 0⟩, ⟨1⟩⟩
  | BuiltinFun.FindFirstSetBit =>
    ⟨⟨106057 + 655 * argSize args 0⟩, ⟨1⟩⟩
  | BuiltinFun.Ripemd_160 =>
    ⟨⟨1964219 + 24520 * argSize args 0⟩, ⟨3⟩⟩
  | BuiltinFun.ExpModInteger =>
    let mm := argSize args 0
    let ee := argSize args 1
    let aa := argSize args 2
    let cost0 := 607153 + 231697 * ee * mm + 53144 * ee * mm^2
    ⟨⟨if aa > mm then cost0 + cost0 / 2 else cost0⟩, ⟨mm⟩⟩
  | BuiltinFun.DropList =>
    let x := match (args[1]? : Option CekValue) with
      | some (CekValue.VCon (Const.Integer n)) => n.natAbs
      | _ => 0
    ⟨⟨116711 + 1957 * x⟩, ⟨4⟩⟩
  | BuiltinFun.LengthOfArray =>
    ⟨⟨231883⟩, ⟨10⟩⟩
  | BuiltinFun.ListToArray =>
    let n := argSize args 0 -- the list's length (see `constSize`)
    ⟨⟨1000 + 24838 * n⟩, ⟨7 + n⟩⟩
  | BuiltinFun.IndexArray =>
    ⟨⟨232010⟩, ⟨32⟩⟩
  -- Value builtins (Batch 6) — cost models match Haskell `builtinCostModel*`.
  -- CEK args arrive in reverse order, so the Haskell "x" (1st arg) is Lean's
  -- args[N-1], "y" is args[N-2], ..., "u" is args[N-4].
  | BuiltinFun.LookupCoin =>
    -- Source: lookupCoin cur tok v; CEK args = [v, tok, cur].
    -- Cost uses `ValueMaxDepth(v)` = logOuter + logInner.
    ⟨⟨219951 + 9444 * valueMaxDepth args 0⟩, ⟨1⟩⟩
  | BuiltinFun.ValueContains =>
    -- Source: valueContains a b; CEK args = [b, a].
    -- x = size(a) = argSize args 1, y = size(b) = argSize args 0.
    let x := argSize args 1
    let y := argSize args 0
    let cpu : Nat := if x < y then 213283 else 618401 + 1998 * x + 28258 * y
    ⟨⟨cpu⟩, ⟨1⟩⟩
  | BuiltinFun.ValueData =>
    -- Source: valueData v; CEK args = [v]. linear_in_x → size(v) = argSize args 0.
    let x := argSize args 0
    ⟨⟨1000 + 38159 * x⟩, ⟨2 + 22 * x⟩⟩
  | BuiltinFun.UnValueData =>
    -- Source: unValueData d; CEK args = [d].
    -- Cost uses `DataNodeCount(d)` (number of constructor nodes).
    let x := dataNodeCountArg args 0
    ⟨⟨1000 + 95933 * x + x * x⟩, ⟨1 + 11 * x⟩⟩
  | BuiltinFun.InsertCoin =>
    -- Source: insertCoin cur tok amt v; CEK args = [v, amt, tok, cur].
    -- Cost uses `ValueMaxDepth(v)` = logOuter + logInner.
    let u := valueMaxDepth args 0
    ⟨⟨356924 + 18413 * u⟩, ⟨45 + 21 * u⟩⟩
  | BuiltinFun.UnionValue =>
    -- Source: unionValue a b; CEK args = [b, a].
    -- with_interaction_in_x_and_y → x = size(a) = argSize args 1, y = size(b) = argSize args 0.
    let x := argSize args 1
    let y := argSize args 0
    ⟨⟨1000 + 172116 * x + 183150 * y + 6 * x * y⟩, ⟨24 + 21 * (x + y)⟩⟩
  | BuiltinFun.ScaleValue =>
    -- Source: scaleValue c v; CEK args = [v, c]. linear_in_y → size(v) = argSize args 0.
    let y := argSize args 0
    ⟨⟨1000 + 277577 * y⟩, ⟨12 + 21 * y⟩⟩

def builtinCostSelected (semVar: BuiltinSemanticsVariant) (b : BuiltinFun) (args : List CekValue) : ExBudget :=
  match semVar with
  | .defaultFunSemanticsVariantA => builtinCostsA b args
  | .defaultFunSemanticsVariantB => builtinCostsB b args
  | .defaultFunSemanticsVariantC => builtinCostsC b args
  | .defaultFunSemanticsVariantD => builtinCostsD b args
  | .defaultFunSemanticsVariantE => builtinCostsE b args

end PlutusCore.UPLC.CostModels
