/- Cost model for UPLC CEK Machine evaluation -/
import PlutusCore.UPLC.Term
import PlutusCore.UPLC.ExBudget
import PlutusCore.UPLC.CekValue
import PlutusCore.UPLC.CostModel.CostingFun
import PlutusCore.UPLC.CostModel.Defaults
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

/-! # Costing builtin calls

A builtin call costs what the builtin's costing function (`CostModel/CostingFun.lean`)
gives for the sizes of its arguments (`builtinArgSize`). The costing functions come from
a cost model: the semantics variant's default (`defaultCostModel`, from
`CostModel/Defaults.lean`), or that with the ledger's parameters applied
(`applyCostModelParams`). -/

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

/-! ## Sizes of builtin arguments -/

/-- The size of an integer that counts bytes, in 8-byte words: `(|n| - 1) / 8 + 1`,
    which is 0 for 0 (`ExMemoryUsage NumBytesCostedAsNumWords` in 1.64). -/
def numBytesCostedAsNumWords (n : Int) : Nat :=
  if n = 0
    then 0
    else (n.natAbs - 1) / 8 + 1

/-- The size of an integer by its absolute value (`ExMemoryUsage IntegerCostedLiterally`
    in 1.64). -/
def integerCostedLiterally (n : Int) : Nat := n.natAbs

/-- The size of argument `i`, counting from 0 in the order of the builtin's own
    arguments, of a call of builtin `b` on `args`, which the CEK machine passes last
    argument first. This is the argument's `ExMemoryUsage` (`argSize`), except where the
    builtin's denotation in 1.64's `Default/Builtins.hs` wraps it, for semantics variant
    `semVar`. -/
def builtinArgSize (semVar : BuiltinSemanticsVariant) (b : BuiltinFun) (args : List CekValue) (i : Nat) : Nat :=
  let k := args.length - 1 - i
  let integerArg (size : Int → Nat) : Nat :=
    match args[k]? with
    | some (.VCon (.Integer n)) => size n
    | _ => argSize args k
  match b, i with
  -- `TextCostedByByteLength` under variants D and E, `Text` before.
  | .AppendString, _ | .EqualsString, _ | .EncodeUtf8, _ =>
      match semVar with
      | .defaultFunSemanticsVariantD | .defaultFunSemanticsVariantE => textArgSize args k
      | _ => argSize args k
  | .IntegerToByteString, 1 | .ReplicateByte, 0 => integerArg numBytesCostedAsNumWords
  | .ShiftByteString, 1 | .RotateByteString, 1 | .DropList, 0 => integerArg integerCostedLiterally
  | .LookupCoin, 2 | .InsertCoin, 3 => valueMaxDepth args k
  | .UnValueData, 0 => dataNodeCountArg args k
  | _, _ => argSize args k

/-! ## Cost models -/

/-- The cost of calling builtin `b` on `args` (last argument first) under semantics
    variant `semVar`, with costing functions `bcm`. -/
def builtinCost (bcm : BuiltinCostModel) (semVar : BuiltinSemanticsVariant) (b : BuiltinFun) (args : List CekValue) : ExBudget :=
  (bcm b).cost (builtinArgSize semVar b args)

/-- The CEK machine costs of semantics variant `semVar` by default. -/
def defaultCekMachineCosts : BuiltinSemanticsVariant → CekMachineCosts
  | .defaultFunSemanticsVariantA => defaultCekMachineCostsA
  | .defaultFunSemanticsVariantB => defaultCekMachineCostsB
  | .defaultFunSemanticsVariantC => defaultCekMachineCostsC
  | .defaultFunSemanticsVariantD => defaultCekMachineCostsD
  | .defaultFunSemanticsVariantE => defaultCekMachineCostsE

/-- The builtin costing functions of semantics variant `semVar` by default. -/
def defaultBuiltinCostModel : BuiltinSemanticsVariant → BuiltinCostModel
  | .defaultFunSemanticsVariantA => defaultBuiltinCostModelA
  | .defaultFunSemanticsVariantB => defaultBuiltinCostModelB
  | .defaultFunSemanticsVariantC => defaultBuiltinCostModelC
  | .defaultFunSemanticsVariantD => defaultBuiltinCostModelD
  | .defaultFunSemanticsVariantE => defaultBuiltinCostModelE

/-- The cost model of semantics variant `semVar` by default (`cekCostModelForVariant` in
    1.64). -/
def defaultCostModel (semVar : BuiltinSemanticsVariant) : CostModel :=
  ⟨defaultCekMachineCosts semVar, defaultBuiltinCostModel semVar⟩

/-- The cost of calling builtin `b` on `args` (last argument first) under semantics
    variant `semVar`'s default cost model. -/
def builtinCostSelected (semVar : BuiltinSemanticsVariant) (b : BuiltinFun) (args : List CekValue) : ExBudget :=
  builtinCost (defaultBuiltinCostModel semVar) semVar b args

/-! ## Cost model parameters -/

/-- The parameters of cost model `cm` by name, as 1.64's JSON flattens it
    (`extractCostModelParams`): the machine costs', then each builtin's. -/
def CostModel.params (cm : CostModel) : CostModelParams :=
  cm.machineCosts.params ++ allBuiltinFuns.flatMap (fun b =>
    let f    := cm.builtinCosts b
    let name := costModelName b
    f.cpu.params.map (fun (n, v) => (s!"{name}-cpu-{n}", v))
    ++ f.memory.params.map (fun (n, v) => (s!"{name}-memory-{n}", v))
  )

/-- The names in `params` that `known` rejects, in name order: 1.64 reports the first. -/
private def unknownParams (params : CostModelParams) (known : String → Int → Bool) : List String :=
  params
    |> List.filter (fun (n, v) => !known n v)
    |> List.map Prod.fst
    |> List.mergeSort

/-- The builtin that the builtin parameter `name` belongs to, with its costing function
    in `bcm` once `name` is set to `v`; `none` if there is no such parameter. The name is
    the builtin's (`costModelName`), `cpu` or `memory`, and the model's parameter, joined
    by `-`. -/
private def setBuiltinParam (bcm : BuiltinCostModel) (name : String) (v : Int) : Option (BuiltinFun × CostingFun) := do
  let builtin :: kind :: path@(_ :: _) := name.splitOn "-" | none
  let b    ← builtinOfCostModelName? builtin
  let f    := bcm b
  let path := "-".intercalate path
  match kind with
  | "cpu"    => (   f.cpu.set path v).map fun m => (b, { f with cpu    := m })
  | "memory" => (f.memory.set path v).map fun m => (b, { f with memory := m })
  | _        => none

/-- Cost model `cm` with the ledger's parameters `params` applied (`applyCostModelParams`
    in 1.64): each replaces the number of that name, and the others stay. The shapes of
    the costing functions stay too. A name that `cm` does not have is an error: the
    first, in name order, of the machine costs' (names starting with `cek`), else of the
    builtins'. If a name appears twice, the later value wins. -/
def applyCostModelParams (cm : CostModel) (params : CostModelParams) : Except CostModelApplyError CostModel := do
  let (machine, builtin) := params.partition (fun (n, _) => n.startsWith "cek")
  if let n :: _ := unknownParams machine (fun n v => (cm.machineCosts.set             n v).isSome) then throw (.unknownParam n)
  if let n :: _ := unknownParams builtin (fun n v => (setBuiltinParam cm.builtinCosts n v).isSome) then throw (.unknownParam n)
  let machineCosts := machine.foldl (fun c (n, v) => (c.set n v).getD c) cm.machineCosts
  -- One costing function per builtin, by `ctorIdx`, so that lookups stay cheap.
  let mut table : Array CostingFun :=
    (List.range allBuiltinFuns.length).toArray.map (fun i => cm.builtinCosts (BuiltinFun.ofNat i))
  for (n, v) in builtin do
    if let some (b, f) := setBuiltinParam (fun b => table[b.ctorIdx]!) n v
      then table := table.set! b.ctorIdx f
  let final := table
  pure ⟨machineCosts, fun b => final[b.ctorIdx]!⟩

end PlutusCore.UPLC.CostModels
