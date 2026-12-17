import Lean.Data.Json

/-!
Cost model generator.

Writes two Lean modules from 1.64's cost model data:

* `PlutusCore/UPLC/CostModel/Defaults.lean`: the default cost model of each semantics
  variant, from `PlutusCore/UPLC/CostModel/data/{builtinCostModel,cekMachineCosts}{A..E}.json`
  (copies of `plutus-core/cost-model/data` in Plutus 1.64.0.0), and the builtins' names in
  those files, from the `builtinFunOfName?` table in
  `PlutusCore/UPLC/TextEncoding/Basic.lean`;
* `PlutusCore/UPLC/LedgerEvaluation/ParamName.lean`: the names of each ledger language's
  cost model parameters, in the ledger's order, from
  `plutus-ledger-api/src/PlutusLedgerApi/V{1,2,3}/ParamName.hs` in a Plutus checkout.

Usage, from the repository root:

  lake env lean --run scripts/GenCostModels.lean <plutus-checkout>

e.g. `<plutus-checkout>` = `.plutus-conformance`, at tag 1.64.0.0. `make gen_cost_models`
runs it with `PLUTUS_ROOT` (default: `.plutus-conformance`) as the checkout.
-/

open Lean

namespace GenCostModels

def dataDir       : System.FilePath := "PlutusCore/UPLC/CostModel/data"
def textEncoding  : System.FilePath := "PlutusCore/UPLC/TextEncoding/Basic.lean"
def defaultsOut   : System.FilePath := "PlutusCore/UPLC/CostModel/Defaults.lean"
def paramNamesOut : System.FilePath := "PlutusCore/UPLC/LedgerEvaluation/ParamName.lean"
def variants      : List String     := ["A", "B", "C", "D", "E"]

/-- The keys of a JSON object, in order. -/
def keys (j : Json) : Except String (List String) :=
  match j with
  | .obj kvs => pure (kvs.foldl (fun acc k _ => acc.push k) #[]).toList
  | _        => throw s!"not an object: {j.compress}"

/-- An integer literal, parenthesised if negative. -/
def lit (n : Int) : String := if n < 0 then s!"({n})" else toString n

/-- The Lean term for the costing model `j`, a JSON object with `type` and `arguments`. -/
partial def model (j : Json) : Except String String := do
  let ty ← j.getObjValAs? String "type"
  let a  ← j.getObjVal? "arguments"
  -- The model's numbers, in order: every key of `arguments` must be one of `ks`.
  let nums (ks : List String) : Except String String := do
    let present ← keys a
    unless present.all (ks.contains ·) && ks.all (present.contains ·) do
      throw s!"{ty}: expected arguments {ks}, got {present}"
    let vs ← ks.mapM fun k => a.getObjValAs? Int k
    pure (" ".intercalate (vs.map lit))
  let nested (ctor : String) : Except String String := do
    let present ← keys a
    unless present.length == 2 do throw s!"{ty}: expected constant and model, got {present}"
    pure s!".{ctor} {lit (← a.getObjValAs? Int "constant")} ({← model (← a.getObjVal? "model")})"
  let simple (ctor : String) (ks : List String) : Except String String := do
    pure s!".{ctor} {← nums ks}"
  match ty with
  | "constant_cost"               => pure s!".constantCost {lit (← fromJson? (α := Int) a)}"
  | "linear_in_x"                 => simple "linearInX" ["intercept", "slope"]
  | "linear_in_y"                 => simple "linearInY" ["intercept", "slope"]
  | "linear_in_z"                 => simple "linearInZ" ["intercept", "slope"]
  | "linear_in_u"                 => simple "linearInU" ["intercept", "slope"]
  | "linear_in_y2"                => simple "linearInY2" ["intercept", "slope", "minimum"]
  | "linear_in_x_and_y"           => simple "linearInXAndY" ["intercept", "slope1", "slope2"]
  | "linear_in_y_and_z"           => simple "linearInYAndZ" ["intercept", "slope1", "slope2"]
  | "linear_in_max_yz"            => simple "linearInMaxYZ" ["intercept", "slope"]
  | "literal_in_y_or_linear_in_z" => simple "literalInYOrLinearInZ" ["intercept", "slope"]
  | "added_sizes"                 => simple "addedSizes" ["intercept", "slope"]
  | "subtracted_sizes"            => simple "subtractedSizes" ["intercept", "slope", "minimum"]
  | "multiplied_sizes"            => simple "multipliedSizes" ["intercept", "slope"]
  | "min_size"                    => simple "minSize" ["intercept", "slope"]
  | "max_size"                    => simple "maxSize" ["intercept", "slope"]
  | "linear_on_diagonal"          => simple "linearOnDiagonal" ["constant", "intercept", "slope"]
  | "const_off_diagonal"          => nested "constOffDiagonal"
  | "const_above_diagonal"        => nested "constAboveDiagonal"
  | "const_below_diagonal"        => nested "constBelowDiagonal"
  | "above_and_below_diagonal"    => nested "aboveAndBelowDiagonal"
  | "quadratic_in_x"              => simple "quadraticInX" ["c0", "c1", "c2"]
  | "quadratic_in_y"              => simple "quadraticInY" ["c0", "c1", "c2"]
  | "quadratic_in_z"              => simple "quadraticInZ" ["c0", "c1", "c2"]
  | "quadratic_in_x_and_y"        => simple "quadraticInXAndY" ["minimum", "c00", "c10", "c01", "c20", "c11", "c02"]
  | "quadratic_in_y_and_z"        => simple "quadraticInYAndZ" ["minimum", "c00", "c10", "c01", "c20", "c11", "c02"]
  | "with_interaction_in_x_and_y" => simple "withInteractionInXAndY" ["c00", "c10", "c01", "c11"]
  | "exp_mod_cost"                => simple "expModCost" ["coefficient00", "coefficient11", "coefficient12"]
  | _                             => throw s!"unknown model type {ty}"

/-- The builtins' names and Lean constructors, from `builtinFunOfName?`. -/
def builtinNames : IO (List (String × String)) := do
  let src       ← IO.FS.readFile textEncoding
  let some body := (src.splitOn "def builtinFunOfName?")[1]? | throw (IO.userError "no builtinFunOfName?")
  let body      := (body.splitOn "| _")[0]!
  pure <| (body.splitOn "\n").filterMap fun line =>
    match line.trim.splitOn "\"" with
    | [bar, name, rest] =>
        if bar.trim != "|" then none else
        match rest.splitOn "some ." with
        | [_, ctor] => some (name, ctor.trim)
        | _         => none
    | _ => none

def readJson (path : System.FilePath) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path))

/-- The CEK machine cost names, in 1.64's JSON, and `CekMachineCosts`' fields. -/
def machineFields : List (String × String) :=
  [ ("cekStartupCost", "startupCost"    )
  , ("cekVarCost"    , "stepCostVar"    )
  , ("cekConstCost"  , "stepCostConst"  )
  , ("cekLamCost"    , "stepCostLam"    )
  , ("cekDelayCost"  , "stepCostDelay"  )
  , ("cekForceCost"  , "stepCostForce"  )
  , ("cekApplyCost"  , "stepCostApply"  )
  , ("cekBuiltinCost", "stepCostBuiltin")
  , ("cekConstrCost" , "stepCostConstr" )
  , ("cekCaseCost"   , "stepCostCase"   )
  ]

def machineCosts (v : String) : IO String := do
  let j       ← readJson (dataDir / s!"cekMachineCosts{v}.json")
  let present ← IO.ofExcept (keys j)
  unless present.length == machineFields.length && machineFields.all (present.contains ·.1) do
    throw (IO.userError s!"cekMachineCosts{v}.json: unexpected keys {present}")
  let fields ← machineFields.mapM fun (k, field) => do
    let c   ← IO.ofExcept (j.getObjVal? k)
    let cpu ← IO.ofExcept (c.getObjValAs? Nat "exBudgetCPU")
    let mem ← IO.ofExcept (c.getObjValAs? Nat "exBudgetMemory")
    pure s!"{field} := ⟨⟨{cpu}⟩, ⟨{mem}⟩⟩"
  pure s!"/-- Variant {v}'s CEK machine costs (`cekMachineCosts{v}.json`). -/
def defaultCekMachineCosts{v} : CekMachineCosts :=
  \{ {",\n    ".intercalate fields} }"

def builtinCosts (names : List (String × String)) (v : String) : IO String := do
  let j    ← readJson (dataDir / s!"builtinCostModel{v}.json")
  let bs   ← IO.ofExcept (keys j)
  let arms ← bs.mapM fun b => do
    let some ctor := names.lookup b | throw (IO.userError s!"no Lean builtin named {b}")
    let f         ← IO.ofExcept (j.getObjVal? b)
    let present   ← IO.ofExcept (keys f)
    unless present.length == 2 do throw (IO.userError s!"{b}: expected cpu and memory, got {present}")
    let cpu ← IO.ofExcept (model (← IO.ofExcept (f.getObjVal? "cpu")))
    let mem ← IO.ofExcept (model (← IO.ofExcept (f.getObjVal? "memory")))
    pure s!"  | .{ctor} =>\n    \{ cpu := {cpu},\n      memory := {mem} }"
  pure s!"/-- Variant {v}'s builtin costing functions (`builtinCostModel{v}.json`). -/
def defaultBuiltinCostModel{v} : BuiltinFun → CostingFun
{"\n".intercalate arms}"

def genDefaults : IO Unit := do
  let names ← builtinNames
  let bs    ← IO.ofExcept (keys (← readJson (dataDir / "builtinCostModelA.json")))
  for v in variants do
    let bv ← IO.ofExcept (keys (← readJson (dataDir / s!"builtinCostModel{v}.json")))
    unless bv == bs do throw (IO.userError s!"builtinCostModel{v}.json has other builtins than A")
  let ctor (b : String) : IO String := do
    let some c := names.lookup b | throw (IO.userError s!"no Lean builtin named {b}")
    pure c
  let nameArms   ← bs.mapM fun b => do pure s!"  | .{← ctor b} => \"{b}\""
  let ofNameArms ← bs.mapM fun b => do pure s!"  | \"{b}\" => some .{← ctor b}"
  let ctors      ← bs.mapM ctor
  let ctorList   := ", ".intercalate (ctors.map ("." ++ ·))
  let machine    ← variants.mapM machineCosts
  let builtin    ← variants.mapM (builtinCosts names)
  let out        := s!"-- Generated by scripts/GenCostModels.lean from PlutusCore/UPLC/CostModel/data.
-- Do not edit: change the generator or the data, and run it again.
import PlutusCore.UPLC.CostModel.CostingFun

namespace PlutusCore.UPLC.CostModels

open PlutusCore.UPLC.ExBudget
open PlutusCore.UPLC.Term (BuiltinFun)

/-! # Default cost models

The default cost model of each semantics variant: 1.64's
`plutus-core/cost-model/data/\{builtinCostModel,cekMachineCosts}\{A..E}.json`. -/

/-- The name of builtin `b` in 1.64's cost model files and cost model parameters. -/
def costModelName : BuiltinFun → String
{"\n".intercalate nameArms}

/-- The builtin named `name` in 1.64's cost model files (see `costModelName`). -/
def builtinOfCostModelName? : String → Option BuiltinFun
{"\n".intercalate ofNameArms}
  | _ => none

/-- Every builtin, in the order of 1.64's cost model files. -/
def allBuiltinFuns : List BuiltinFun :=
  [{ctorList}]

{"\n\n".intercalate machine}

{"\n\n".intercalate builtin}

end PlutusCore.UPLC.CostModels
"
  IO.FS.writeFile defaultsOut out

/-- The constructors of `data ParamName` in a `ParamName.hs`, in order. -/
def paramNameCtors (src : String) : Except String (List String) := do
  let noComments := "\n".intercalate ((src.splitOn "\n").map fun l => (l.splitOn "--")[0]!)
  let some decl  := (noComments.splitOn "data ParamName")[1]? | throw "no data ParamName"
  let decl       := (decl.splitOn "deriving")[0]!
  let ctors      := (decl.split fun c => c == '=' || c == '|').map String.trim |>.filter (· ≠ "")
  unless ctors.all fun c => c.all fun ch => ch.isAlphanum || ch == '_' || ch == '\'' do
    throw s!"unexpected ParamName constructors {ctors}"
  pure ctors

/-- `showParamName`: the first letter lowered, and `'` as `-`. -/
def lowerKebab (ctor : String) : String :=
  match ctor.toList with
  | c :: cs => String.mk (c.toLower :: cs.map fun ch => if ch == '\'' then '-' else ch)
  | [] => ""

def genParamNames (plutus : System.FilePath) : IO Unit := do
  let defs ← ["V1", "V2", "V3"].mapM fun (lang : String) => do
    let src   ← IO.FS.readFile (plutus / s!"plutus-ledger-api/src/PlutusLedgerApi/{lang}/ParamName.hs")
    let names := (← IO.ofExcept (paramNameCtors src)).map lowerKebab
    let lines := names.map fun n => s!"  \"{n}\""
    pure s!"/-- The names of Plutus{lang}'s cost model parameters, in the order in which the ledger
    lists their values (`PlutusLedgerApi.{lang}.ParamName` in 1.64): {names.length} names. -/
def paramNames{lang} : List String := [
{",\n".intercalate lines}
]"
  let out := s!"-- Generated by scripts/GenCostModels.lean from Plutus 1.64's
-- plutus-ledger-api/src/PlutusLedgerApi/V*/ParamName.hs. Do not edit.

namespace PlutusCore.UPLC.LedgerEvaluation

{"\n\n".intercalate defs}

end PlutusCore.UPLC.LedgerEvaluation
"
  if let some dir := paramNamesOut.parent then IO.FS.createDirAll dir
  IO.FS.writeFile paramNamesOut out

end GenCostModels

def main (args : List String) : IO Unit := do
  let [plutus] := args | throw (IO.userError "usage: GenCostModels <plutus-checkout>")
  GenCostModels.genDefaults
  GenCostModels.genParamNames plutus
  IO.println s!"wrote {GenCostModels.defaultsOut} and {GenCostModels.paramNamesOut}"
