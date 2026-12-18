import Lean

import PlutusCore.Cbor
import PlutusCore.Default
import PlutusCore.UPLC.FlatEncoding
import PlutusCore.UPLC.LedgerEvaluation
import PlutusCore.UPLC.PlutusScript
import PlutusCore.UPLC.Term
import PlutusCore.UPLC.TextEncoding

namespace PlutusCore.UPLC.ScriptEncoding

open FlatEncoding (decodeProgramFromByteString)
open PlutusCore.Cbor (decodeDefiniteBytestring decodeLargeBytestring)
open PlutusCore.Default (MajorProtocolVersion PlutusVersion functionIntroducedIn mainnetPV maxBoundsByPV)
open PlutusCore.UPLC.LedgerEvaluation (EvaluationError mkTermToEvaluate)
open PlutusCore.UPLC.TextEncoding (programFromString)
open PlutusScript
open Term

/-- Whether `#import_uplc`, `#import_blueprints` and `#verify_blueprint` reject a script
    that the ledger would reject whatever its arguments (see `checkProgram`). On by
    default. Turn it off, with `set_option plutusCore.ledgerChecks false in`, to import
    a UPLC program that is not a ledger script. -/
register_option plutusCore.ledgerChecks : Bool := {
  defValue := true
  descr := "whether #import_uplc, #import_blueprints and #verify_blueprint reject a script \
    that the ledger would reject"
}

namespace Internal

open Lean Elab Command Term Meta

/-- Converts a single hexadecimal "digit" to its decimal value. -/
def hexDigitValue : Char → Option Nat
  | '0'       => .some  0
  | '1'       => .some  1
  | '2'       => .some  2
  | '3'       => .some  3
  | '4'       => .some  4
  | '5'       => .some  5
  | '6'       => .some  6
  | '7'       => .some  7
  | '8'       => .some  8
  | '9'       => .some  9
  | 'a' | 'A' => .some 10
  | 'b' | 'B' => .some 11
  | 'c' | 'C' => .some 12
  | 'd' | 'D' => .some 13
  | 'e' | 'E' => .some 14
  | 'f' | 'F' => .some 15
  | _   => .none

/-- Convert a sequence of hexadecimal digits to their base 256 representation (bytestring). -/
partial def hexStringToString : List Char -> List Char → Option (List Char)
  | h₁ :: h₂ :: t, acc =>
      match hexDigitValue h₁, hexDigitValue h₂ with
      | .some h, .some l => hexStringToString t (Char.ofNat (16 * h + l) :: acc)
      | _      , _       => .none
  | []           , acc => .some (List.reverse acc)
  | _            , _   => .none

/-- Helper function to simplify adding error messages to computations resulting in `Option` values. -/
def Option.toExcept {ε α : Type} (a : Option α) (e : ε) : Except ε α := Option.getD (Option.map .ok a) (.error e)

/-- Helper function to simplify handling of errors in a compile-time context. -/
def Except.orDie! {α : Type} [Inhabited α] : Except String α → α
  | .ok    a => a
  | .error e => panic! e

/-- Helper function that encapsulates the generic macro versions of decoding a string. -/
def fromStringTermElaborator {α} [ToExpr α] (fn : String → Except String α) : TermElab := fun stx _ => do
  let input  := stx[1]
  let some s := input.isStrLit? | throwErrorAt input m!"string literal expected as input"
  match fn s with
  | .ok    r   => pure (toExpr r)
  | .error msg => throwErrorAt input msg

/-- Decodes an UPLC program from it's single-cbor-encoded hexadecimal representation.
    It makes none of the ledger's checks; `deserialiseScriptFromSingleCborHex` does. -/
def singleCborEncodedScriptFromHex? (s : String) : Except String Program := do
  let hexDecoded       ← Option.toExcept (hexStringToString s.data [])             "Could not hexdecode input!"
  let (remaining, decodedCbor) ← Option.toExcept (decodeLargeBytestring ⟨hexDecoded⟩) "Could not cbor decode input!"
  unless remaining.isEmpty do throw "Trailing CBOR script bytes"
  let program          ← Option.toExcept (decodeProgramFromByteString decodedCbor) "Could not decode program!"
  return program

/-- Decodes an UPLC program from it's single-cbor-encoded hexadecimal representation.
    Panics if the script cannot be decoded. -/
def singleCborEncodedScriptFromHex! (s : String) : Program := Except.orDie! (singleCborEncodedScriptFromHex? s)

/-- Macro version of singleCborEncodedScriptFromHex.
    Implemented as a term elaborator, generates the program as a Lean term. -/
syntax (name := singleCborEncodedScriptFromHexMacro) "singleCborEncodedScriptFromHexM" str : term

@[term_elab singleCborEncodedScriptFromHexMacro]
def elabSingleCborEncodedScriptFromHexM : TermElab := fromStringTermElaborator singleCborEncodedScriptFromHex?

/-- Decodes an UPLC program from it's double-cbor-encoded hexadecimal representation.
    It makes none of the ledger's checks; `deserialiseScriptFromDoubleCborHex` does. -/
def doubleCborEncodedScriptFromHex? (s : String) : Except String Program := do
  let hexDecoded        ← Option.toExcept (hexStringToString s.data [])              "Could not hexdecode input!"
  let (_, decodedCbor₁) ← Option.toExcept (decodeLargeBytestring ⟨hexDecoded⟩)       "Could not cbor decode input (first pass)!"
  let (_, decodedCbor₂) ← Option.toExcept (decodeLargeBytestring decodedCbor₁)       "Could not cbor decode input (second pass)!"
  let program           ← Option.toExcept (decodeProgramFromByteString decodedCbor₂) "Could not decode program!"
  return program

/-- Decodes an UPLC program from it's double-cbor-encoded hexadecimal representation.
    Panics if the script cannot be decoded. -/
def doubleCborEncodedScriptFromHex! (s : String) : Program := Except.orDie! (doubleCborEncodedScriptFromHex? s)

/-- Macro version of doubleCborEncodedScriptFromHex.
    Implemented as a term elaborator, generates the program as a Lean term. -/
syntax (name := doubleCborEncodedScriptFromHexMacro) "doubleCborEncodedScriptFromHexM" str : term

@[term_elab doubleCborEncodedScriptFromHexMacro]
def elabDoubleCborEncodedScriptFromHexM : TermElab := fromStringTermElaborator doubleCborEncodedScriptFromHex?

/-- Decodes an UPLC program from it's raw flat representation. -/
def flatEncodedScriptFromBytestring? (b : String) : Except String Program :=
  Option.toExcept (decodeProgramFromByteString b) "Could not decode program!"

/-- Decodes an UPLC program from it's raw flat representation.
    Panics if the script cannot be decoded. -/
def flatEncodedScriptFromBytestring! (b : String) : Program := Except.orDie! (flatEncodedScriptFromBytestring? b)

/-- Macro version of flatEncodedScriptFromByteString.
    Implemented as a term elaborator, generates the program as a Lean term. -/
syntax (name := flatEncodedScriptFromBytestringMacro) "flatEncodedScriptFromBytestringM" str : term

@[term_elab flatEncodedScriptFromBytestringMacro]
def elabFlatEncodedScriptFromBytestringM : TermElab := fromStringTermElaborator flatEncodedScriptFromBytestring?

/-- Decodes an UPLC program from it's flat hexadecimal representation. -/
def flatEncodedScriptFromHex? (s : String) : Except String Program := do
  let hexDecoded ← Option.toExcept (hexStringToString s.data [])              "Could not hexdecode input!"
  let program    ← Option.toExcept (decodeProgramFromByteString ⟨hexDecoded⟩) "Could not decode program!"
  return program

/-- Decodes an UPLC program from it's flat hexadecimal representation.
    Panics if the script cannot be decoded. -/
def flatEncodedScriptFromHex! (s : String) : Program := Except.orDie! (flatEncodedScriptFromHex? s)

/-- Macro version of flatEncodedScriptFromHex.
    Implemented as a term elaborator, generates the program as a Lean term. -/
syntax (name := flatEncodedScriptFromHexMacro) "flatEncodedScriptFromHexM" str : term

@[term_elab flatEncodedScriptFromHexMacro]
def elabFlatEncodedScriptFromHexM : TermElab := fromStringTermElaborator flatEncodedScriptFromHex?

/-! ### Decoding a script as the ledger does -/

/-- Why the ledger rejects a script when it decodes it, before running it. This is a
    phase-1 failure: the transaction is invalid and no collateral is taken
    (`ScriptDecodeError` in 1.64's `SerialisedScript.hs`, where the builtin, constant
    and `constr` checks fail the Flat decoder). -/
inductive ScriptDecodeError
  /-- The ledger language is only available from protocol version `introducedIn`. -/
  | ledgerLanguageNotAvailable (lang : PlutusVersion) (introducedIn pv : MajorProtocolVersion)
  /-- The input is not a script: not hexadecimal, not a definite-length CBOR bytestring, or not a Flat-encoded program. -/
  | malformed (reason : String)
  /-- The script uses a builtin that its ledger language does not have at `pv`. -/
  | builtinNotAvailable (b : BuiltinFun) (lang : PlutusVersion) (pv : MajorProtocolVersion)
  /-- The type of a constant has more nodes than `pv` allows. -/
  | constantTypeTooLarge (t : BuiltinType) (pv : MajorProtocolVersion)
  /-- A `constr` has more fields than `pv` allows. -/
  | constrTooManyFields (fields : Nat) (pv : MajorProtocolVersion)
  /-- These bytes follow the script's CBOR bytestring. Only PlutusV3 rejects them. -/
  | remainder (bytes : String)
deriving BEq, Repr

mutual
  /-- The first builtin, constant or `constr` in `t` that the ledger rejects in a
      script of ledger language `lang` at protocol version `pv`, in the order the Flat
      decoder reads them (`checkBuiltin`, `checkConstant` and `checkConstr` in
      `scriptCBORDecoder`). A `constr`'s fields are read before their number is
      checked. -/
  def termDecodeError (lang : PlutusVersion) (pv : MajorProtocolVersion) : Term.Term → Option ScriptDecodeError
    | .Var _ | .Error => none
    | .Builtin b =>
        if functionIntroducedIn b lang ≤ pv then none else some (.builtinNotAvailable b lang pv)
    | .Const c =>
        if (maxBoundsByPV pv).constantTypeSize.any (· < c.type.size)
          then some (.constantTypeTooLarge c.type pv)
          else none
    | .Lam t | .Delay t | .Force t => termDecodeError lang pv t
    | .Apply t u => termDecodeError lang pv t <|> termDecodeError lang pv u
    | .Constr _ ts =>
        termsDecodeError lang pv ts <|>
          if (maxBoundsByPV pv).constrFields.any (· < ts.length)
            then some (.constrTooManyFields ts.length pv)
            else none
    | .Case t ts => termDecodeError lang pv t <|> termsDecodeError lang pv ts

  /-- The first part of the terms `ts` that `termDecodeError` rejects. -/
  def termsDecodeError (lang : PlutusVersion) (pv : MajorProtocolVersion) : List Term.Term → Option ScriptDecodeError
    | []      => none
    | t :: ts => termDecodeError lang pv t <|> termsDecodeError lang pv ts
end

/-- Decodes a script of ledger language `lang` as the ledger does when the script is
    submitted at major protocol version `pv` (`deserialiseScript` in 1.64's
    `SerialisedScript.hs`). `script` holds the serialised script, one byte per
    character: a CBOR bytestring holding the Flat-encoded program. The checks, in
    order:

    1. `lang` is available at `pv`;
    2. `script` starts with a definite-length CBOR bytestring that holds a
       Flat-encoded program. 1.64 reads the bytestring with cborg's `decodeBytes`,
       which rejects an indefinite-length one. A variable that no binder binds, even
       one with de Bruijn index 0, passes: 1.64 rejects it only when it is about to
       evaluate the script, in phase 2;
    3. the program passes `termDecodeError`: it uses only builtins that `lang` has at
       `pv` and, from van Rossem, its constants' types and its `constr`s are not too
       large;
    4. for PlutusV3, no bytes follow the CBOR bytestring. PlutusV1 and PlutusV2
       ignore them.

    1.64 makes check 3 while it decodes. When a program fails check 3 and also fails
    to decode further on, 1.64 reports check 3 and this reports check 2. -/
def deserialiseScript (lang : PlutusVersion) (pv : MajorProtocolVersion) (script : String) : Except ScriptDecodeError Program := do
  unless lang.introducedIn ≤ pv do
    throw (.ledgerLanguageNotAvailable lang lang.introducedIn pv)
  let some (rest, flat) := decodeDefiniteBytestring script
    | throw (.malformed "expected a definite-length CBOR bytestring")
  let some program := decodeProgramFromByteString flat
    | throw (.malformed "the CBOR bytestring does not hold a Flat-encoded program")
  let .Program _ t := program
  if let some e := termDecodeError lang pv t then throw e
  if lang = .plutusV3 && !rest.isEmpty then throw (.remainder rest)
  return program

/-- `deserialiseScript` on a serialised script in hexadecimal: a CBOR bytestring
    holding the Flat-encoded program, as `singleCborEncodedScriptFromHex?` takes and
    as a blueprint's `compiledCode` is. -/
def deserialiseScriptFromSingleCborHex (lang : PlutusVersion) (pv : MajorProtocolVersion) (s : String) : Except ScriptDecodeError Program := do
  let some bytes := hexStringToString s.data [] | throw (.malformed "expected hexadecimal digits")
  deserialiseScript lang pv ⟨bytes⟩

/-- `deserialiseScript` on a serialised script wrapped in one more CBOR bytestring, in
    hexadecimal, as `doubleCborEncodedScriptFromHex?` takes and as a text envelope's
    `cborHex` is. The outer bytestring is read as `doubleCborEncodedScriptFromHex?`
    reads it, but nothing may follow it. -/
def deserialiseScriptFromDoubleCborHex (lang : PlutusVersion) (pv : MajorProtocolVersion) (s : String) : Except ScriptDecodeError Program := do
  let some bytes := hexStringToString s.data [] | throw (.malformed "expected hexadecimal digits")
  let some (rest, script) := decodeLargeBytestring ⟨bytes⟩
    | throw (.malformed "expected an outer CBOR bytestring")
  unless rest.isEmpty do throw (.malformed "bytes follow the outer CBOR bytestring")
  deserialiseScript lang pv script

/-- The name of a builtin's constructor: `SerializeData`. -/
private def builtinName (b : BuiltinFun) : String :=
  ((toString (repr b)).splitOn ".").getLast!

instance : ToString ScriptDecodeError where
  toString
    | .ledgerLanguageNotAvailable lang introducedIn pv =>
        s!"{lang.name} is not available at protocol version {pv}, only from {introducedIn}"
    | .malformed reason => reason
    | .builtinNotAvailable b lang pv =>
        s!"the builtin {builtinName b} is not available to {lang.name} at protocol version {pv}, \
          only from {functionIntroducedIn b lang}"
    | .constantTypeTooLarge t pv =>
        s!"the type of a constant has {t.size} nodes, more than the \
          {((maxBoundsByPV pv).constantTypeSize.getD 0)} that protocol version {pv} allows"
    | .constrTooManyFields fields pv =>
        s!"a constr has {fields} fields, more than the \
          {((maxBoundsByPV pv).constrFields.getD 0)} that protocol version {pv} allows"
    | .remainder bytes =>
        let follow := if bytes.length == 1 then "1 byte follows" else s!"{bytes.length} bytes follow"
        s!"{follow} the script's CBOR bytestring, which PlutusV3 does not allow"

/-! ### Importing a script as the ledger checks it -/

/-- Why the ledger rejects a script whatever its arguments: a check it makes when it
    decodes the script (phase 1), or one it makes before it evaluates it (phase 2). -/
inductive LedgerScriptError
  /-- A check of `deserialiseScript`. -/
  | decode (e : ScriptDecodeError)
  /-- A check of `mkTermToEvaluate`: the Plutus Core version, or free variables. -/
  | evaluation (e : EvaluationError)
deriving BEq, Repr

instance : ToString LedgerScriptError where
  toString
    | .decode e     => toString e
    | .evaluation e => toString e

/-- The checks the ledger makes on program `p`, a script of ledger language `lang`,
    before it evaluates it at major protocol version `pv`: `mkTermToEvaluate` on no
    arguments. The ledger applies a script to closed `Data` constants, so the applied
    script has a free variable exactly when the script has one. -/
def checkForEvaluation (lang : PlutusVersion) (pv : MajorProtocolVersion) (p : Program) : Except LedgerScriptError Unit :=
  match mkTermToEvaluate lang pv p [] with
  | .ok _    => pure ()
  | .error e => throw (.evaluation e)

/-- The checks the ledger makes on program `p`, a script of ledger language `lang`, at
    major protocol version `pv`, whatever its arguments, except those on how the script
    is serialised. In the ledger's order:

    1. `lang` is available at `pv`;
    2. `termDecodeError`: the builtins are available to `lang` at `pv` and, from van
       Rossem, the constants' types and the `constr`s are not too large;
    3. the Plutus Core version is available to `lang` at `pv`;
    4. there are no free variables.

    The ledger makes 1 and 2 when it decodes the script, and 3 and 4 before it evaluates
    it. `checkedScriptFromSingleCborHex` also makes the checks on the CBOR. The others
    are about a run: a PlutusV3 script must return `unit` (`isSuccessfulFor`), within
    the budget. -/
def checkProgram (lang : PlutusVersion) (pv : MajorProtocolVersion) (p : Program) : Except LedgerScriptError Unit := do
  unless lang.introducedIn ≤ pv do
    throw (.decode (.ledgerLanguageNotAvailable lang lang.introducedIn pv))
  let .Program _ t := p
  if let some e := termDecodeError lang pv t then throw (.decode e)
  checkForEvaluation lang pv p

/-- Decodes a serialised script in hexadecimal, as `deserialiseScriptFromSingleCborHex`
    does, and makes the checks the ledger makes before it evaluates the script
    (`checkForEvaluation`). These are all of `checkProgram`'s, and those on the CBOR. -/
def checkedScriptFromSingleCborHex (lang : PlutusVersion) (pv : MajorProtocolVersion) (s : String) : Except LedgerScriptError Program := do
  let p ← (deserialiseScriptFromSingleCborHex lang pv s).mapError .decode
  checkForEvaluation lang pv p
  return p

/-- `checkedScriptFromSingleCborHex` for a script wrapped in one more CBOR bytestring,
    as `deserialiseScriptFromDoubleCborHex` reads it. -/
def checkedScriptFromDoubleCborHex (lang : PlutusVersion) (pv : MajorProtocolVersion) (s : String) : Except LedgerScriptError Program := do
  let p ← (deserialiseScriptFromDoubleCborHex lang pv s).mapError .decode
  checkForEvaluation lang pv p
  return p

/-- `(protocolVersion := n)`: the major protocol version at which a command that imports
    scripts makes the ledger's checks. -/
syntax protocolVersionArg := " (" &"protocolVersion" " := " num ")"

/-- The protocol version of an optional `protocolVersionArg`, if it is there. -/
def protocolVersionArg? (stx : Syntax) : Option MajorProtocolVersion :=
  stx.getOptional?.bind (·[3].isNatLit?)

/-- Whether the ledger's checks are on (`plutusCore.ledgerChecks`). -/
def ledgerChecksEnabled [Monad m] [MonadOptions m] : m Bool :=
  return plutusCore.ledgerChecks.get (← getOptions)

/-- The message for a script that fails the ledger's checks. -/
def ledgerCheckMessage (what : String) (lang : PlutusVersion) (pv : MajorProtocolVersion) (e : LedgerScriptError) : String :=
  s!"{what} is not a {lang.name} script that the ledger accepts at protocol version {pv}: {e}\n\
    (`set_option plutusCore.ledgerChecks false in` imports it without the ledger's checks.)"

/-- The ledger language and protocol version at which an import makes the ledger's
    checks, or `none` if it makes none. -/
abbrev ImportCheck := Option (PlutusVersion × MajorProtocolVersion)

/--
Imports a UPLC program from a file at compile time and returns a `PlutusScript` instance

Syntax: `#import_uplc <identifier> <lang> <format> <filepath> [(protocolVersion := <n>)]`

Supported formats: `textual`, `flat`, `flat_hex`, `single_cbor_hex`, `double_cbor_hex`
Supported plutus ledger language: `PlutusV1`, `PlutusV2`, `PlutusV3`

The program must be a script that the ledger accepts in language `<lang>` at major protocol
version `<n>`, mainnet's (`mainnetPV`) when it is not given, whatever its arguments: see
`checkProgram`. For `single_cbor_hex` and `double_cbor_hex`, its CBOR must also be what the
ledger accepts (`deserialiseScript`). `set_option plutusCore.ledgerChecks false in` turns
these checks off. Then a `textual` program, like one in any other format, may have free
variables: a name that no binder binds is one (see `programFromString`).

Example:
```lean4
#import_uplc myValidator PlutusV2 flat "scripts/validator.flat"
#import_uplc oldValidator PlutusV2 single_cbor_hex "scripts/old.cbor_hex" (protocolVersion := 10)
```
-/
syntax (name := import_uplc) "#import_uplc" ident ident ident str (protocolVersionArg)? : command

/-- Elaboration for the #import_uplc command -/
@[command_elab import_uplc]
def importUplcImp : CommandElab := fun stx => do
  let decl ← withoutModifyingEnv $ runTermElabM fun _ => do
    let progExpr ← parseUplcFile stx
    let t        ← inferType progExpr
    return Declaration.defnDecl {
             name        := ← validVariableName stx[1],
             levelParams := [],
             type        := t,
             value       := progExpr,
             hints       := .abbrev,
             safety      := .safe
           }
  liftCoreM <| addAndCompile <| decl

 where
  /-- Extracts a valid variable name from syntax -/
  validVariableName (stx : Syntax) : TermElabM Name := do
    return stx.getId

  /-- Extracts the format identifier from syntax -/
  getFormat (stx : Syntax) : TermElabM Name := do
    return stx.getId

  /-- Extracts the plutus language from syntax -/
  validLang (stx : Syntax) : TermElabM PlutusVersion := do
   match stx.getId with
   | `PlutusV1 => pure .plutusV1
   | `PlutusV2 => pure .plutusV2
   | `PlutusV3 => pure .plutusV3
   | n => throwErrorAt stx s!"Unsupported plutus ledeger language {n}"

  /-- Extracts a filename string from syntax -/
  validFilename (f : Syntax) : TermElabM String := do
    let some s := f.isStrLit? | throwErrorAt f m!"string literal expected for filename"
    return s

  /-- Tries to decode content with all formats and returns the first one that succeeds.
      Hex-based formats are checked against the trimmed content to mirror the
      real decoders (which call `String.trim` before decoding). -/
  findWorkingFormat (content : String) : Option Name :=
    let trimmed := String.trim content
    -- Try textual
    if (programFromString content).isOk then
      some `textual
    -- Try flat
    else if (decodeProgramFromByteString content).isSome then
      some `flat
    -- Try flat_hex
    else if (flatEncodedScriptFromHex? trimmed).isOk then
      some `flat_hex
    -- Try single_cbor_hex
    else if (singleCborEncodedScriptFromHex? trimmed).isOk then
      some `single_cbor_hex
    -- Try double_cbor_hex
    else if (doubleCborEncodedScriptFromHex? trimmed).isOk then
      some `double_cbor_hex
    else
      none

  /-- Formats a format name as a suggestion string -/
  formatSuggestion (format : Name) : String :=
    let formatName := format.toString (escape := false)
    s!"Did you mean '{formatName}'?"

  /-- Creates an error message with format suggestions for decoding failures -/
  decodingErrorWithSuggestion (content : String) (excludeFormat : Name) (filename : String) (errorMsg? : Option String := none) : String :=
    let suggestion := match findWorkingFormat content with
      | some fmt => if fmt != excludeFormat then formatSuggestion fmt else ""
      | none => ""
    let baseMsg := match errorMsg? with
      | some msg => s!"Decoding error in '{filename}': {msg}"
      | none => s!"Decoding error in '{filename}'"
    if suggestion.isEmpty then baseMsg else s!"{baseMsg}. {suggestion}"

  /-- Reads file at path `filename` contents as text. -/
  readFileContents (filename : String) : TermElabM String :=
    liftM $ do
      let path := System.FilePath.mk filename
      IO.FS.readFile path

  /-- Makes `checkProgram` on a program decoded from `filename` without the ledger's
      checks, if `check` says so. -/
  checkDecoded (filename : String) (check : ImportCheck) (p : Program) : TermElabM Unit := do
    if let some (lang, pv) := check then
      if let .error e := checkProgram lang pv p then
        throwError (ledgerCheckMessage s!"'{filename}'" lang pv e)

  /-- Decodes a CBOR-wrapped script from `filename`: with `checked`, which makes the
      ledger's checks, if `check` says so, and with `unchecked` otherwise. A script that
      is not well formed is reported with `decodingErrorWithSuggestion`, as `format`. -/
  decodeCbor (filename content : String) (format : Name) (check : ImportCheck)
      (checked : PlutusVersion → MajorProtocolVersion → String → Except LedgerScriptError Program)
      (unchecked : String → Except String Program) : TermElabM Program := do
    match check with
    | none =>
      match unchecked content with
      | .ok p      => return p
      | .error msg => throwError (decodingErrorWithSuggestion content format filename (some msg))
    | some (lang, pv) =>
      match checked lang pv content with
      | .ok p                              => return p
      | .error (.decode (.malformed msg)) => throwError (decodingErrorWithSuggestion content format filename (some msg))
      | .error e                           => throwError (ledgerCheckMessage s!"'{filename}'" lang pv e)

  /-- Parses a textual UPLC file and returns the resulting expression -/
  parseTextualUplc (filename : String) (check : ImportCheck) : TermElabM Expr := do
    let content ← readFileContents filename
    -- Free variables are one of the ledger's checks, so without them a name that no
    -- binder binds is a free variable, as a free index is in the other formats.
    match programFromString content (allowFreeVariables := check.isNone) with
    | .ok p =>
        checkDecoded filename check p
        logInfo s!"Successfully decoded textual '{filename}'"
        return (toExpr p)
    | .error msg =>
        throwError (decodingErrorWithSuggestion content `textual filename (some msg))

  /-- Parses a flat-encoded UPLC file and returns the resulting expression -/
  parseFlatUplc (filename : String) (check : ImportCheck) : TermElabM Expr := do
    let content ← readFileContents filename
    match decodeProgramFromByteString content with
    | .some p =>
        checkDecoded filename check p
        logInfo s!"Successfully decoded flat '{filename}'"
        return (toExpr p)
    | .none =>
        throwError (decodingErrorWithSuggestion content `flat filename)

  /-- Parses a flat hex-encoded UPLC file and returns the resulting expression -/
  parseFlatHexUplc (filename : String) (check : ImportCheck) : TermElabM Expr := do
    let content ← liftM $ do
      let path := System.FilePath.mk filename
      IO.FS.readFile path
    let content' := String.trim content
    match flatEncodedScriptFromHex? content' with
    | .ok p =>
        checkDecoded filename check p
        logInfo s!"Successfully decoded flat hex '{filename}'"
        return (toExpr p)
    | .error msg =>
        throwError (decodingErrorWithSuggestion content' `flat_hex filename (some msg))

  /-- Parses a single CBOR hex-encoded UPLC file and returns the resulting expression -/
  parseSingleCborHexUplc (filename : String) (check : ImportCheck) : TermElabM Expr := do
    let content ← liftM $ do
      let path := System.FilePath.mk filename
      IO.FS.readFile path
    let p ← decodeCbor filename (String.trim content) `single_cbor_hex check
      checkedScriptFromSingleCborHex singleCborEncodedScriptFromHex?
    logInfo s!"Successfully decoded single CBOR hex '{filename}'"
    return (toExpr p)

  /-- Parses a double CBOR hex-encoded UPLC file and returns the resulting expression -/
  parseDoubleCborHexUplc (filename : String) (check : ImportCheck) : TermElabM Expr := do
    let content ← liftM $ do
      let path := System.FilePath.mk filename
      IO.FS.readFile path
    let p ← decodeCbor filename (String.trim content) `double_cbor_hex check
      checkedScriptFromDoubleCborHex doubleCborEncodedScriptFromHex?
    logInfo s!"Successfully decoded double CBOR hex '{filename}'"
    return (toExpr p)

  /-- Parses a UPLC file and returns the resulting expression based on format. With
      `plutusCore.ledgerChecks` on, it first checks that the ledger language is
      available at the protocol version, as the ledger does before it decodes a
      script. -/
  parseUplcFile (stx : Syntax) : TermElabM Expr := do
    let lang ← validLang stx[2]
    let format ← getFormat stx[3]
    let filename ← validFilename stx[4]
    let pv := (protocolVersionArg? stx[5]).getD mainnetPV
    let check : ImportCheck := if ← ledgerChecksEnabled then some (lang, pv) else none
    if check.isSome && !(lang.introducedIn ≤ pv) then
      throwError (ledgerCheckMessage s!"'{filename}'" lang pv
        (.decode (.ledgerLanguageNotAvailable lang lang.introducedIn pv)))
    let uplc ←
      match format with
      | `textual         => parseTextualUplc filename check
      | `flat            => parseFlatUplc filename check
      | `flat_hex        => parseFlatHexUplc filename check
      | `single_cbor_hex => parseSingleCborHexUplc filename check
      | `double_cbor_hex => parseDoubleCborHexUplc filename check
      | _                => throwErrorAt stx[3] m!"unsupported format '{format}', expected 'textual', 'flat', 'flat_hex', 'single_cbor_hex', or 'double_cbor_hex'"
    return mkApp2 (mkConst ``PlutusScript.mk) (toExpr lang) uplc


end Internal

export Internal
  ( singleCborEncodedScriptFromHex?
    singleCborEncodedScriptFromHex!
    checkForEvaluation
    checkProgram
    checkedScriptFromDoubleCborHex
    checkedScriptFromSingleCborHex
    deserialiseScript
    deserialiseScriptFromDoubleCborHex
    deserialiseScriptFromSingleCborHex
    doubleCborEncodedScriptFromHex?
    doubleCborEncodedScriptFromHex!
    flatEncodedScriptFromBytestring?
    flatEncodedScriptFromBytestring!
    flatEncodedScriptFromHex?
    flatEncodedScriptFromHex!
    LedgerScriptError
    ScriptDecodeError
    termDecodeError
    termsDecodeError
  )

end PlutusCore.UPLC.ScriptEncoding
