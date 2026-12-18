import PlutusCore.UPLC.BlueprintEncoding.Assurance

-- https://github.com/input-output-hk/PlutusCoreBlaster/issues/108
--
-- `#import_uplc`, `#import_blueprints` and `#verify_blueprint` reject a script that the
-- ledger would reject whatever its arguments, at mainnet's protocol version (11) or at
-- the one `(protocolVersion := n)` gives:
--
-- - the decoding checks of `deserialiseScript` (#87): the ledger language is available;
--   the script is a definite-length CBOR bytestring; its builtins are available to its
--   language; from protocol version 11, no constant's type has more than 32 nodes and no
--   `constr` more than 1,024 fields; for PlutusV3, no bytes follow the bytestring. The
--   CBOR checks apply to the formats that have CBOR;
-- - the Plutus Core version (`plcVersionAvailableIn`, #91);
-- - free variables outside `constr` and `case` (`firstFreeIndex`, #91).
--
-- `set_option plutusCore.ledgerChecks false` turns the checks off.
--
-- The fixtures in `Issue108/` are what 1.64's `uplc convert` writes for the `.uplc`
-- programs next to them, except the free-variable ones, which 1.64's `uplc convert`
-- refuses to write: `free-var.flat_hex` is `(program 1.1.0 (lam ctx (var 2)))` in de Bruijn
-- indices from 1, which 1.64's `uplc convert --if flat` reads and reports as
-- `FreeIndex 2`, and `free-var.uplc` is the same program with a name for the variable. The
-- `big-constr` programs, whose `constr`s have 1,025 `(con unit ())` fields, are
-- described where they are used rather than written out.
namespace Tests.Issue108

open Lean Elab Command
open PlutusCore.Default
open PlutusCore.UPLC.BlueprintEncoding.Internal (checkingProtocolVersion)
open PlutusCore.UPLC.ScriptEncoding
open PlutusCore.UPLC.Term

/-! ## `#import_uplc` -/

/-! ### Scripts the ledger accepts, in every format -/

/-- info: Successfully decoded single CBOR hex 'Tests/Issues/Issue108/unit.cbor_hex' -/
#guard_msgs in
#import_uplc unitCbor PlutusV3 single_cbor_hex "Tests/Issues/Issue108/unit.cbor_hex"

/-- info: Successfully decoded double CBOR hex 'Tests/Issues/Issue108/unit.double_cbor_hex' -/
#guard_msgs in
#import_uplc unitDoubleCbor PlutusV3 double_cbor_hex "Tests/Issues/Issue108/unit.double_cbor_hex"

/-- info: Successfully decoded flat hex 'Tests/Issues/Issue108/unit.flat_hex' -/
#guard_msgs in
#import_uplc unitFlatHex PlutusV3 flat_hex "Tests/Issues/Issue108/unit.flat_hex"

/-- info: Successfully decoded textual 'Tests/Issues/Issue108/unit.uplc' -/
#guard_msgs in
#import_uplc unitTextual PlutusV3 textual "Tests/Issues/Issue108/unit.uplc"

-- The ledger language is `PlutusVersion`, the type the checks and `isSuccessfulFor` take.
#guard unitCbor.lang == .plutusV3
#guard [unitDoubleCbor, unitFlatHex, unitTextual].all (reprStr ·.script == reprStr unitCbor.script)

/-! ### Check 1: the ledger language

PlutusV3 is available from protocol version 9. The ledger checks this before it decodes
the script, so the import does too, whatever the format. -/

/--
error: 'Tests/Issues/Issue108/unit.cbor_hex' is not a PlutusV3 script that the ledger accepts at protocol version 8: PlutusV3 is not available at protocol version 8, only from 9
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in
#import_uplc unitV3At8 PlutusV3 single_cbor_hex "Tests/Issues/Issue108/unit.cbor_hex" (protocolVersion := 8)

/--
error: 'Tests/Issues/Issue108/unit.uplc' is not a PlutusV3 script that the ledger accepts at protocol version 8: PlutusV3 is not available at protocol version 8, only from 9
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in
#import_uplc unitTextualV3At8 PlutusV3 textual "Tests/Issues/Issue108/unit.uplc" (protocolVersion := 8)

/-- info: Successfully decoded single CBOR hex 'Tests/Issues/Issue108/unit.cbor_hex' -/
#guard_msgs in
#import_uplc unitV3At9 PlutusV3 single_cbor_hex "Tests/Issues/Issue108/unit.cbor_hex" (protocolVersion := 9)

/-! ### Check 2: a definite-length CBOR bytestring

1.64 reads the script with cborg's `decodeBytes`, which rejects an indefinite-length
bytestring. -/

/--
error: Decoding error in 'Tests/Issues/Issue108/unit-indefinite.cbor_hex': expected a definite-length CBOR bytestring
-/
#guard_msgs in
#import_uplc unitIndefinite PlutusV3 single_cbor_hex "Tests/Issues/Issue108/unit-indefinite.cbor_hex"

/-- info: Successfully decoded single CBOR hex 'Tests/Issues/Issue108/unit-indefinite.cbor_hex' -/
#guard_msgs in
set_option plutusCore.ledgerChecks false in
#import_uplc unitIndefiniteUnchecked PlutusV3 single_cbor_hex "Tests/Issues/Issue108/unit-indefinite.cbor_hex"

/-! ### Check 3: builtins

`serialiseData` is in batch 2, which PlutusV2 has from protocol version 7 but PlutusV1
only from 11. -/

/--
error: 'Tests/Issues/Issue108/serialise-data.cbor_hex' is not a PlutusV1 script that the ledger accepts at protocol version 10: the builtin SerializeData is not available to PlutusV1 at protocol version 10, only from 11
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in
#import_uplc serialiseDataV1At10 PlutusV1 single_cbor_hex "Tests/Issues/Issue108/serialise-data.cbor_hex" (protocolVersion := 10)

/-- info: Successfully decoded single CBOR hex 'Tests/Issues/Issue108/serialise-data.cbor_hex' -/
#guard_msgs in
#import_uplc serialiseDataV2At10 PlutusV2 single_cbor_hex "Tests/Issues/Issue108/serialise-data.cbor_hex" (protocolVersion := 10)

/-- info: Successfully decoded single CBOR hex 'Tests/Issues/Issue108/serialise-data.cbor_hex' -/
#guard_msgs in
#import_uplc serialiseDataV1 PlutusV1 single_cbor_hex "Tests/Issues/Issue108/serialise-data.cbor_hex"

/-! ### Check 3: the size of constants' types and of `constr`s

From protocol version 11, a constant's type may have at most 32 nodes, and a `constr` at
most 1,024 fields. `big-type.uplc` has a constant of type `(list (list ... integer))`
with 16 lists, 33 nodes, and `big-constr.flat_hex` a `constr` with 1,025 fields. The
checks apply to every format, not only to those with CBOR. -/

/--
error: 'Tests/Issues/Issue108/big-type.uplc' is not a PlutusV3 script that the ledger accepts at protocol version 11: the type of a constant has 33 nodes, more than the 32 that protocol version 11 allows
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in
#import_uplc bigType PlutusV3 textual "Tests/Issues/Issue108/big-type.uplc"

/-- info: Successfully decoded textual 'Tests/Issues/Issue108/big-type.uplc' -/
#guard_msgs in
#import_uplc bigTypeAt10 PlutusV3 textual "Tests/Issues/Issue108/big-type.uplc" (protocolVersion := 10)

/--
error: 'Tests/Issues/Issue108/big-constr.flat_hex' is not a PlutusV3 script that the ledger accepts at protocol version 11: a constr has 1025 fields, more than the 1024 that protocol version 11 allows
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in
#import_uplc bigConstr PlutusV3 flat_hex "Tests/Issues/Issue108/big-constr.flat_hex"

/-- info: Successfully decoded flat hex 'Tests/Issues/Issue108/big-constr.flat_hex' -/
#guard_msgs in
#import_uplc bigConstrAt10 PlutusV3 flat_hex "Tests/Issues/Issue108/big-constr.flat_hex" (protocolVersion := 10)

/-! ### Check 4: bytes after the CBOR bytestring

PlutusV3 rejects them, and PlutusV1 and PlutusV2 ignore them. -/

/--
error: 'Tests/Issues/Issue108/unit-remainder.cbor_hex' is not a PlutusV3 script that the ledger accepts at protocol version 11: 1 byte follows the script's CBOR bytestring, which PlutusV3 does not allow
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in
#import_uplc unitRemainderV3 PlutusV3 single_cbor_hex "Tests/Issues/Issue108/unit-remainder.cbor_hex"

/-- info: Successfully decoded single CBOR hex 'Tests/Issues/Issue108/unit-remainder.cbor_hex' -/
#guard_msgs in
#import_uplc unitRemainderV2 PlutusV2 single_cbor_hex "Tests/Issues/Issue108/unit-remainder.cbor_hex"

/-! ### The Plutus Core version

`unit` is in Plutus Core 1.1.0, which PlutusV2 has only from protocol version 11. -/

/--
error: 'Tests/Issues/Issue108/unit.cbor_hex' is not a PlutusV2 script that the ledger accepts at protocol version 10: Plutus Core 1.1.0 is not available to PlutusV2 at protocol version 10, only from 11
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in
#import_uplc unitV2At10 PlutusV2 single_cbor_hex "Tests/Issues/Issue108/unit.cbor_hex" (protocolVersion := 10)

/-- info: Successfully decoded single CBOR hex 'Tests/Issues/Issue108/unit.cbor_hex' -/
#guard_msgs in
#import_uplc unitV2 PlutusV2 single_cbor_hex "Tests/Issues/Issue108/unit.cbor_hex"

/-! ### Free variables -/

/--
error: 'Tests/Issues/Issue108/free-var.flat_hex' is not a PlutusV3 script that the ledger accepts at protocol version 11: the script has a free variable
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in
#import_uplc freeVarFlatHex PlutusV3 flat_hex "Tests/Issues/Issue108/free-var.flat_hex"

/--
error: 'Tests/Issues/Issue108/free-var.cbor_hex' is not a PlutusV3 script that the ledger accepts at protocol version 11: the script has a free variable
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in
#import_uplc freeVarCbor PlutusV3 single_cbor_hex "Tests/Issues/Issue108/free-var.cbor_hex"

-- The `flat` format reads its file as text, so this one is in it: its bytes are ASCII.
/--
error: 'Tests/Issues/Issue108/free-var.flat' is not a PlutusV3 script that the ledger accepts at protocol version 11: the script has a free variable
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in
#import_uplc freeVarFlat PlutusV3 flat "Tests/Issues/Issue108/free-var.flat"

/-- info: Successfully decoded flat hex 'Tests/Issues/Issue108/free-var.flat_hex' -/
#guard_msgs in
set_option plutusCore.ledgerChecks false in
#import_uplc freeVarUnchecked PlutusV3 flat_hex "Tests/Issues/Issue108/free-var.flat_hex"

#guard freeVarUnchecked.script matches .Program (.Version 1 1 0) (.Lam (.Var 1))

-- A textual program names its variables, and the parser rejects a name that no binder
-- binds. Without the ledger's checks, that name is a free variable, as in the other
-- formats: `free-var.uplc` is the program of `free-var.flat_hex`.
/--
error: Decoding error in 'Tests/Issues/Issue108/free-var.uplc': parse error at byte 25: unbound variable y
-/
#guard_msgs in
#import_uplc freeVarTextual PlutusV3 textual "Tests/Issues/Issue108/free-var.uplc"

/-- info: Successfully decoded textual 'Tests/Issues/Issue108/free-var.uplc' -/
#guard_msgs in
set_option plutusCore.ledgerChecks false in
#import_uplc freeVarTextualUnchecked PlutusV3 textual "Tests/Issues/Issue108/free-var.uplc"

#guard reprStr freeVarTextualUnchecked.script == reprStr freeVarUnchecked.script

/-! ## `#import_blueprints`

`blueprint.json` has one PlutusV2 validator in Plutus Core 1.1.0. -/

#guard_msgs in
#import_blueprints Issue108Bp "Tests/Issues/Issue108/blueprint.json"

#guard Issue108Bp.unit.lang == .plutusV2

/--
error: Blueprint: validator 'unit' is not a PlutusV2 script that the ledger accepts at protocol version 10: Plutus Core 1.1.0 is not available to PlutusV2 at protocol version 10, only from 11
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in
#import_blueprints Issue108BpAt10 "Tests/Issues/Issue108/blueprint.json" (protocolVersion := 10)

#guard_msgs in
set_option plutusCore.ledgerChecks false in
#import_blueprints Issue108BpAt10Unchecked "Tests/Issues/Issue108/blueprint.json" (protocolVersion := 10)

/-- Writes a blueprint of ledger language `version` (`v1`, `v2` or `v3`) with one
    validator, `test`, whose `compiledCode` is `code` and whose `budget` is `budget`, and
    imports it with `#import_blueprints`, followed by `args`. -/
def importBlueprint (version code : String) (budget : Option Json := none) (args : String := "") :
    CommandElabM Unit := do
  let validator := Json.mkObj <|
    [("title", toJson "test"), ("redeemer", Json.mkObj [("schema", Json.mkObj [])]),
     ("compiledCode", toJson code)] ++ (budget.map fun b => [("budget", b)]).getD []
  let doc := Json.mkObj [
    ("preamble", Json.mkObj [("title", toJson "Issue 108"), ("version", toJson "1"),
      ("plutusVersion", toJson version)]),
    ("validators", toJson [validator])]
  let (handle, path) ← IO.FS.createTempFile
  try
    handle.putStr doc.compress
    handle.flush
    -- Each import gets its own namespace, named after the file.
    let ns := "Tests.Issue108.Generated." ++ (path.fileName.getD "bp").map fun c => if c.isAlphanum then c else '_'
    elabCommand (← PlutusCore.UPLC.BlueprintEncoding.Internal.parseCommand
      s!"#import_blueprints {ns} {path.toString.quote} {args}")
  finally IO.FS.removeFile path

/-- A legacy budget with a semantics variant. -/
def semantics (sem : String) : Option Json :=
  some (Json.mkObj [("steps", toJson (100 : Nat)), ("semantics", toJson sem)])

/-- The serialised scripts of the fixtures. -/
def unitScript          : String := "450101002499"
def serialiseDataScript : String := "4701000023766003"
def bigTypeScript       : String := "58190100004bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5801"
def bigConstrScript     : String := "590587" ++ (include_str "Issue108/big-constr.flat_hex").trim
def freeVarScript       : String := "46010100200201"

#guard_msgs in run_cmd importBlueprint "v3" unitScript

/-! ### Decoding checks -/

/--
error: Blueprint: validator 'test' is not a PlutusV3 script that the ledger accepts at protocol version 8: PlutusV3 is not available at protocol version 8, only from 9
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in run_cmd importBlueprint "v3" unitScript (args := "(protocolVersion := 8)")

/-- error: Blueprint: failed to decode 'test': expected a definite-length CBOR bytestring -/
#guard_msgs in run_cmd importBlueprint "v3" ("5f" ++ unitScript ++ "ff")

/--
error: Blueprint: validator 'test' is not a PlutusV1 script that the ledger accepts at protocol version 10: the builtin SerializeData is not available to PlutusV1 at protocol version 10, only from 11
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in run_cmd importBlueprint "v1" serialiseDataScript (args := "(protocolVersion := 10)")

/--
error: Blueprint: validator 'test' is not a PlutusV3 script that the ledger accepts at protocol version 11: the type of a constant has 33 nodes, more than the 32 that protocol version 11 allows
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in run_cmd importBlueprint "v3" bigTypeScript

/--
error: Blueprint: validator 'test' is not a PlutusV3 script that the ledger accepts at protocol version 11: a constr has 1025 fields, more than the 1024 that protocol version 11 allows
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in run_cmd importBlueprint "v3" bigConstrScript

/--
error: Blueprint: validator 'test' is not a PlutusV3 script that the ledger accepts at protocol version 11: 1 byte follows the script's CBOR bytestring, which PlutusV3 does not allow
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in run_cmd importBlueprint "v3" (unitScript ++ "00")

#guard_msgs in run_cmd importBlueprint "v2" (unitScript ++ "00")

/-! ### The Plutus Core version and free variables -/

/--
error: Blueprint: validator 'test' is not a PlutusV2 script that the ledger accepts at protocol version 10: Plutus Core 1.1.0 is not available to PlutusV2 at protocol version 10, only from 11
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in run_cmd importBlueprint "v2" unitScript (args := "(protocolVersion := 10)")

/--
error: Blueprint: validator 'test' is not a PlutusV3 script that the ledger accepts at protocol version 11: the script has a free variable
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in run_cmd importBlueprint "v3" freeVarScript

#guard_msgs in
set_option plutusCore.ledgerChecks false in
run_cmd importBlueprint "v3" freeVarScript

/-! ### Semantics variants

A validator's semantics variant narrows the protocol version: the ledger uses A for
PlutusV1 and PlutusV2 at protocol versions 5 to 8, B (and C for PlutusV3) at 9 and 10,
and D (and E) from 11. Without `(protocolVersion := n)`, the checks are made at the
latest protocol version of the variant. With it, the variant must be the one the ledger
uses there. -/

/--
error: Blueprint: validator 'test' is not a PlutusV2 script that the ledger accepts at protocol version 10: Plutus Core 1.1.0 is not available to PlutusV2 at protocol version 10, only from 11
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in run_cmd importBlueprint "v2" unitScript (semantics "B")

#guard_msgs in run_cmd importBlueprint "v2" unitScript (semantics "D")

/--
error: Blueprint: validator 'test' is not a PlutusV2 script that the ledger accepts at protocol version 8: Plutus Core 1.1.0 is not available to PlutusV2 at protocol version 8, only from 11
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in run_cmd importBlueprint "v2" unitScript (semantics "A")

/--
error: Blueprint: validator 'test': semantics variant 'B' is not the one the ledger uses for PlutusV2 at protocol version 11, which is 'D'
-/
#guard_msgs in run_cmd importBlueprint "v2" unitScript (semantics "B") (args := "(protocolVersion := 11)")

-- `serialiseData` is available to PlutusV1 from 11, so at 10 under B it is not.
#guard_msgs in run_cmd importBlueprint "v1" serialiseDataScript (semantics "D")

#guard checkingProtocolVersion .plutusV3 (some "C") none matches .ok 10
#guard checkingProtocolVersion .plutusV3 (some "C") (some 9) matches .ok 9
#guard checkingProtocolVersion .plutusV3 (some "E") none matches .ok 11
#guard checkingProtocolVersion .plutusV3 none (some 12) matches .ok 12
#guard checkingProtocolVersion .plutusV1 (some "A") none matches .ok 8
#guard checkingProtocolVersion .plutusV1 (some "A") (some 9) matches .error _

/-! ## `#verify_blueprint`

`assurance.json` is about `blueprint.json`. Its one property is in natural language, so
it is not checked, but the validator is imported. -/

/--
warning: Blueprint document binding is unverified (no blueprint.hash)
---
info: Property 'imports': not checked (natural-language only)
---
info: Assurance 'Issue 108': 0 checked, 1 not checked, 0 failed/inconclusive
-/
#guard_msgs in
#verify_blueprint Issue108Verify "Tests/Issues/Issue108/assurance.json"

/--
warning: Blueprint document binding is unverified (no blueprint.hash)
---
error: Blueprint: validator 'unit' is not a PlutusV2 script that the ledger accepts at protocol version 10: Plutus Core 1.1.0 is not available to PlutusV2 at protocol version 10, only from 11
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in
#verify_blueprint Issue108VerifyAt10 "Tests/Issues/Issue108/assurance.json" (protocolVersion := 10)

/-! ## `#verify_blueprint` on applied validators

In the compiled-interface dialect, a checking context can apply a validator to its
parameters. The applied script is what goes on chain, so it gets the ledger's checks, at
the protocol version given to `#verify_blueprint`, or else the context's, or else the
latest of the context's semantics variant.

`verifyApplied` writes the documents into a temporary directory and runs
`#verify_blueprint` on them. They hold digests of the loaded modules (the checking
environment), so they can't be fixtures. The validator has one `Data` parameter,
applied to `(con data (I 7))`, and the property is that it halts on every context. -/

open PlutusCore.UPLC.BlueprintEncoding.Assurance (captureCheckingEnvironment)
open PlutusCore.UPLC.BlueprintEncoding.Assurance.Internal (sha256File)
open PlutusCore.UPLC.BlueprintEncoding.Internal (actualScriptHash interfaceSchemaUri parseCommand)

/-- An applied validator to verify. -/
structure Applied where
  /-- The blueprint's `plutusVersion`. -/
  version : String
  /-- The validator's `compiledCode`, which takes one parameter. -/
  template : String
  /-- The serialised applied script, in hexadecimal. -/
  applied : String
  /-- The context's semantics variant. -/
  semantics : String
  /-- The context's protocol version, if it has one. -/
  protocolVersion : Option Nat := none
  /-- What follows the path in `#verify_blueprint`. -/
  args : String := ""
  /-- Whether to capture the checking environment, which takes a while. `#verify_blueprint`
      reads it only after it has checked the applied scripts, so a case that fails a
      check does not need it. -/
  captureEnvironment : Bool := false

/-- The bytes of a string of hexadecimal digits. -/
def hexBytes (s : String) : ByteArray :=
  ⟨((PlutusCore.UPLC.ScriptEncoding.Internal.hexStringToString s.data []).getD []).toArray.map
    (UInt8.ofNat ·.toNat)⟩

/-- Writes `bytes` into `dir / name` and returns the artifact that refers to it. The
    digest is `sha256File`'s, as `#verify_blueprint` computes it: the checking environment
    is too large to hash with the interpreted `sha256Hex`. -/
def artifact (dir : System.FilePath) (name : String) (bytes : ByteArray) : IO Json := do
  IO.FS.writeBinFile (dir / name) bytes
  return Json.mkObj [("uri", toJson name),
    ("hash", Json.mkObj [("alg", toJson "sha256"), ("digest", toJson (← sha256File (dir / name)))])]

/-- Writes a JSON document into `dir / name` and returns the artifact that refers to it. -/
def jsonArtifact (dir : System.FilePath) (name : String) (j : Json) : IO Json :=
  artifact dir name j.pretty.toUTF8

/-- Writes the blueprint, checking context and assurance document of `a`, and runs
    `#verify_blueprint` on them. -/
def verifyApplied (a : Applied) : CommandElabM Unit := do
  let dir ← IO.FS.createTempDir
  try
    let v3 := a.version == "v3"
    let purpose := if v3 then "spend" else "mint"
    let runtime := if v3 then [Json.mkObj [("role", toJson "context")]]
      else [Json.mkObj [("role", toJson "redeemer"), ("source", toJson "/redeemer")],
            Json.mkObj [("role", toJson "context")]]
    let validator := Json.mkObj [
      ("id", toJson "applied"), ("title", toJson "applied"),
      ("redeemer", Json.mkObj [("schema", Json.mkObj [])]),
      ("parameters", toJson [Json.mkObj [("title", toJson "p"), ("schema", Json.mkObj [])]]),
      ("interface", Json.mkObj [
        ("callingConvention", toJson ("ledger-" ++ a.version)),
        ("invocations", toJson [Json.mkObj [("purpose", toJson purpose), ("arguments", toJson (
          Json.mkObj [("role", toJson "parameter"), ("source", toJson "/parameters/0")] :: runtime))]])]),
      ("compiledCode", toJson a.template),
      ("hash", toJson (← ofExcept (actualScriptHash a.version a.template)))]
    let blueprint ← jsonArtifact dir "plutus.json" <| Json.mkObj [
      ("$schema", toJson interfaceSchemaUri),
      ("$vocabulary", Json.mkObj [
        ("https://cips.cardano.org/cips/cip57", toJson true),
        ("https://cips.cardano.org/cips/cip57/extensions/compiled-interface/v1/vocabulary", toJson true)]),
      ("preamble", Json.mkObj [("title", toJson "Issue 108"), ("version", toJson "1.0.0"),
        ("plutusVersion", toJson a.version)]),
      ("validators", toJson [validator])]
    let environment ← jsonArtifact dir "environment.json"
      (← if a.captureEnvironment then captureCheckingEnvironment else pure (Json.mkObj []))
    let parameter ← artifact dir "parameter.flat" (hexBytes "4c0101070001")
    let script ← artifact dir "applied.cbor" (hexBytes a.applied)
    let execution := Json.mkObj <|
      [("semanticsVariant", toJson a.semantics),
       ("budget", Json.mkObj [("kind", toJson "cek-steps"), ("steps", toJson (100 : Nat))]),
       ("acceptance", toJson "evaluation")] ++
      (a.protocolVersion.map fun pv =>
        [("protocolVersion", Json.mkObj [("major", toJson pv), ("minor", toJson (0 : Nat))])]).getD []
    let context ← jsonArtifact dir "checking.json" <| Json.mkObj [
      ("$schema", toJson "https://cips.cardano.org/cips/cipXXXX/schemas/checking-context.json"),
      ("profile", toJson "https://cips.cardano.org/cips/cipXXXX/profiles/uplc-step-check/v1"),
      ("environment", environment),
      ("execution", execution),
      ("targets", toJson [Json.mkObj [
        ("validator", toJson "applied"), ("purpose", toJson purpose),
        ("parameters", Json.mkObj [
          ("mode", toJson "applied"),
          ("values", toJson [Json.mkObj [("parameter", toJson "/parameters/0"), ("term", parameter)]]),
          ("appliedScriptHash", toJson (← ofExcept (actualScriptHash a.version a.applied))),
          ("appliedScript", script)])]])]
    let claim := if v3 then "∀ ctx : Data, isHaltState (applied ctx)"
      else "∀ r ctx : Data, isHaltState (applied r ctx)"
    discard <| jsonArtifact dir "assurance.json" <| Json.mkObj [
      ("$schema", toJson "https://cips.cardano.org/cips/cipXXXX/schemas/assurance-v2.json"),
      ("preamble", Json.mkObj [("title", toJson "Issue 108"),
        ("authors", toJson ["PlutusCoreBlaster test suite"]), ("created", toJson "2026-12-15")]),
      ("blueprint", Json.mkObj [("uri", toJson "plutus.json"), ("hash", (← ofExcept (blueprint.getObjVal? "hash")))]),
      ("languages", Json.mkObj [("ual", Json.mkObj [("name", toJson "UAL"), ("version", toJson "1.0")])]),
      ("checkingContexts", Json.mkObj [("context", context)]),
      ("properties", toJson [Json.mkObj [
        ("id", toJson "halts"),
        ("scope", Json.mkObj [("validators", toJson ["applied"])]),
        ("checkingContext", toJson "context"),
        ("statement", Json.mkObj [("text", toJson "The applied validator halts."),
          ("formal", Json.mkObj [("language", toJson "ual"), ("source", toJson claim)])])]])]
    elabCommand (← parseCommand
      s!"#verify_blueprint Issue108Applied {(dir / "assurance.json").toString.quote} {a.args}")
  finally IO.FS.removeDirAll dir

/-- `(program 1.1.0 (lam p (lam ctx (con unit ()))))`, and applied to `(con data (I 7))`. -/
def unitTemplateV3 : String := "46010100224981"
def unitAppliedV3  : String := "4c010100322499300101070001"
/-- `(program 1.1.0 (lam p (lam r (lam ctx (con unit ())))))`, and applied. -/
def unitTemplateV2 : String := "46010100222499"
def unitAppliedV2  : String := "4c010100322249930101070001"
/-- `(program 1.1.0 (lam p (lam ctx (var 3))))`, with a free variable, and applied. -/
def freeVarTemplateV3 : String := "46010100220031"
def freeVarAppliedV3  : String := "4c0101003220034c0101070001"

/--
info: Property 'halts': checking fresh proposition
---
info: ✅ Valid
---
info: Property 'halts': verified (Blaster SMT; no reconstructed Lean proof)
---
info: Assurance 'Issue 108': 1 checked, 0 not checked, 0 failed/inconclusive
-/
#guard_msgs in
run_cmd verifyApplied { version := "v3", template := unitTemplateV3, applied := unitAppliedV3, semantics := "E",
                        captureEnvironment := true }

/--
error: applied script of 'applied' is not a PlutusV3 script that the ledger accepts at protocol version 11: the script has a free variable
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in
run_cmd verifyApplied { version := "v3", template := freeVarTemplateV3, applied := freeVarAppliedV3, semantics := "E" }

-- PlutusV3 rejects bytes after the CBOR bytestring. They change the applied script's
-- hash, but not the program, so the script is still the template applied.
/--
error: applied script of 'applied' is not a PlutusV3 script that the ledger accepts at protocol version 11: 1 byte follows the script's CBOR bytestring, which PlutusV3 does not allow
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in
run_cmd verifyApplied { version := "v3", template := unitTemplateV3, applied := unitAppliedV3 ++ "00", semantics := "E" }

-- Under semantics variant B, the checks are made at protocol version 10, the latest at
-- which the ledger uses B, where PlutusV2 doesn't have Plutus Core 1.1.0.
/--
error: applied script of 'applied' is not a PlutusV2 script that the ledger accepts at protocol version 10: Plutus Core 1.1.0 is not available to PlutusV2 at protocol version 10, only from 11
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in
run_cmd verifyApplied { version := "v2", template := unitTemplateV2, applied := unitAppliedV2, semantics := "B" }

-- A checking context's protocol version is used if `#verify_blueprint` is given none.
/--
error: applied script of 'applied' is not a PlutusV2 script that the ledger accepts at protocol version 9: Plutus Core 1.1.0 is not available to PlutusV2 at protocol version 9, only from 11
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in
run_cmd verifyApplied { version := "v2", template := unitTemplateV2, applied := unitAppliedV2, semantics := "B",
                        protocolVersion := some 9 }

/-- error: protocol version 11 given, but the checking context runs at 9 -/
#guard_msgs in
run_cmd verifyApplied { version := "v2", template := unitTemplateV2, applied := unitAppliedV2, semantics := "B",
                        protocolVersion := some 9, args := "(protocolVersion := 11)" }

/--
error: semantics variant 'B' is not the one the ledger uses for PlutusV2 at protocol version 11, which is 'D'
-/
#guard_msgs in
run_cmd verifyApplied { version := "v2", template := unitTemplateV2, applied := unitAppliedV2, semantics := "B",
                        args := "(protocolVersion := 11)" }

/-! ### The other checks on applied validators

The cases above fail on free variables, on bytes after the bytestring and on the Plutus
Core version. These fail on the other checks, in the order `#import_uplc`'s cases take
them. -/

/-- `(program 1.0.0 (lam p (lam r (lam ctx [(builtin serialiseData) p]))))`, and applied. -/
def serialiseDataTemplateV1 : String := "480100002223766007"
def serialiseDataAppliedV1  : String := "4e0100003222376600698101070001"
/-- `(program 1.1.0 (lam p (lam ctx (con (list (list ... integer)) []))))`, with the 16
    lists, 33 nodes, of `big-type.uplc`, and applied. -/
def bigTypeTemplateV3 : String := "581a010100224bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5801"
def bigTypeAppliedV3  : String := "58200101003224bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f580980101070001"
/-- `(program 1.1.0 (lam p (lam ctx (constr 0 (con unit ()) ... (con unit ())))))`, with
    1,025 fields, and applied. -/
def bigConstrTemplateV3 : String := (include_str "Issue108/big-constr-template.cbor_hex").trim
def bigConstrAppliedV3  : String := (include_str "Issue108/big-constr-applied.cbor_hex" ).trim

-- PlutusV3 is available from protocol version 9. The ledger uses semantics variant C for
-- PlutusV3 at every protocol version before 11, so `(protocolVersion := 8)` is allowed
-- with it, and the checks are made at 8.
/--
error: applied script of 'applied' is not a PlutusV3 script that the ledger accepts at protocol version 8: PlutusV3 is not available at protocol version 8, only from 9
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in
run_cmd verifyApplied { version := "v3", template := unitTemplateV3, applied := unitAppliedV3, semantics := "C",
                        args := "(protocolVersion := 8)" }

-- An indefinite-length bytestring, which 1.64 does not read as a script.
/-- error: applied script: expected a definite-length CBOR bytestring -/
#guard_msgs in
run_cmd verifyApplied { version := "v3", template := unitTemplateV3, applied := "5f" ++ unitAppliedV3 ++ "ff",
                        semantics := "E" }

-- `serialiseData` is available to PlutusV1 only from protocol version 11, so not at 10, the
-- latest at which the ledger uses semantics variant B.
/--
error: applied script of 'applied' is not a PlutusV1 script that the ledger accepts at protocol version 10: the builtin SerializeData is not available to PlutusV1 at protocol version 10, only from 11
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in
run_cmd verifyApplied { version := "v1", template := serialiseDataTemplateV1, applied := serialiseDataAppliedV1,
                        semantics := "B" }

/--
error: applied script of 'applied' is not a PlutusV3 script that the ledger accepts at protocol version 11: the type of a constant has 33 nodes, more than the 32 that protocol version 11 allows
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in
run_cmd verifyApplied { version := "v3", template := bigTypeTemplateV3, applied := bigTypeAppliedV3, semantics := "E" }

/--
error: applied script of 'applied' is not a PlutusV3 script that the ledger accepts at protocol version 11: a constr has 1025 fields, more than the 1024 that protocol version 11 allows
(`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)
-/
#guard_msgs in
run_cmd verifyApplied { version := "v3", template := bigConstrTemplateV3, applied := bigConstrAppliedV3,
                        semantics := "E" }

-- With the checks off, the applied script with a free variable is decoded without them.
-- `#verify_blueprint` gets as far as the checking environment, which is empty here.
/-- error: checking environment does not match loaded modules, Lean, solver or options -/
#guard_msgs in
set_option plutusCore.ledgerChecks false in
run_cmd verifyApplied { version := "v3", template := freeVarTemplateV3, applied := freeVarAppliedV3, semantics := "E" }

end Tests.Issue108
