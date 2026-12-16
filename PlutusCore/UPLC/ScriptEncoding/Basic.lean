import Lean

import PlutusCore.Cbor
import PlutusCore.Default
import PlutusCore.UPLC.FlatEncoding
import PlutusCore.UPLC.PlutusScript
import PlutusCore.UPLC.Term
import PlutusCore.UPLC.TextEncoding

namespace PlutusCore.UPLC.ScriptEncoding

open FlatEncoding (decodeProgramFromByteString)
open PlutusCore.Cbor (decodeDefiniteBytestring decodeLargeBytestring)
open PlutusCore.Default (MajorProtocolVersion PlutusVersion functionIntroducedIn maxBoundsByPV)
open PlutusCore.UPLC.TextEncoding (programFromString)
open PlutusScript
open Term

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

/--
Imports a UPLC program from a file at compile time and returns a `PlutusScript` instance

Syntax: `#import_uplc <identifier> <lang> <format> <filepath>`

Supported formats: `textual`, `flat`, `flat_hex`, `single_cbor_hex`, `double_cbor_hex`
Supported plutus ledger language: `PlutusV1`, `PlutusV2`, `PlutusV3`

Example:
```lean4
#import_uplc myValidator PlutusV2 flat "scripts/validator.flat"
```
-/
syntax (name := import_uplc) "#import_uplc" ident ident ident str : command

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
  validLang (stx : Syntax) : TermElabM Expr := do
   match stx.getId with
   | `PlutusV1 => mkConst ``PlutusLanguage.PlutusV1
   | `PlutusV2 => mkConst ``PlutusLanguage.PlutusV2
   | `PlutusV3 => mkConst ``PlutusLanguage.PlutusV3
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

  /-- Parses a textual UPLC file and returns the resulting expression -/
  parseTextualUplc (filename : String) : TermElabM Expr := do
    let content ← readFileContents filename
    match programFromString content with
    | .ok p =>
        logInfo s!"Successfully decoded textual '{filename}'"
        return (toExpr p)
    | .error msg =>
        throwError (decodingErrorWithSuggestion content `textual filename (some msg))

  /-- Parses a flat-encoded UPLC file and returns the resulting expression -/
  parseFlatUplc (filename : String) : TermElabM Expr := do
    let content ← readFileContents filename
    match decodeProgramFromByteString content with
    | .some p =>
        logInfo s!"Successfully decoded flat '{filename}'"
        return (toExpr p)
    | .none =>
        throwError (decodingErrorWithSuggestion content `flat filename)

  /-- Parses a flat hex-encoded UPLC file and returns the resulting expression -/
  parseFlatHexUplc (filename : String) : TermElabM Expr := do
    let content ← liftM $ do
      let path := System.FilePath.mk filename
      IO.FS.readFile path
    let content' := String.trim content
    match flatEncodedScriptFromHex? content' with
    | .ok p =>
        logInfo s!"Successfully decoded flat hex '{filename}'"
        return (toExpr p)
    | .error msg =>
        throwError (decodingErrorWithSuggestion content' `flat_hex filename (some msg))

  /-- Parses a single CBOR hex-encoded UPLC file and returns the resulting expression -/
  parseSingleCborHexUplc (filename : String) : TermElabM Expr := do
    let content ← liftM $ do
      let path := System.FilePath.mk filename
      IO.FS.readFile path
    let content' := String.trim content
    match singleCborEncodedScriptFromHex? content' with
    | .ok p =>
        logInfo s!"Successfully decoded single CBOR hex '{filename}'"
        return (toExpr p)
    | .error msg =>
        throwError (decodingErrorWithSuggestion content' `single_cbor_hex filename (some msg))

  /-- Parses a double CBOR hex-encoded UPLC file and returns the resulting expression -/
  parseDoubleCborHexUplc (filename : String) : TermElabM Expr := do
    let content ← liftM $ do
      let path := System.FilePath.mk filename
      IO.FS.readFile path
    let content' := String.trim content
    match doubleCborEncodedScriptFromHex? content' with
    | .ok p =>
        logInfo s!"Successfully decoded double CBOR hex '{filename}'"
        return (toExpr p)
    | .error msg =>
        throwError (decodingErrorWithSuggestion content' `double_cbor_hex filename (some msg))

  /-- Parses a UPLC file and returns the resulting expression based on format -/
  parseUplcFile (stx : Syntax) : TermElabM Expr := do
    let lang ← validLang stx[2]
    let format ← getFormat stx[3]
    let filename ← validFilename stx[4]
    let uplc ←
      match format with
      | `textual         => parseTextualUplc filename
      | `flat            => parseFlatUplc filename
      | `flat_hex        => parseFlatHexUplc filename
      | `single_cbor_hex => parseSingleCborHexUplc filename
      | `double_cbor_hex => parseDoubleCborHexUplc filename
      | _                => throwErrorAt stx[3] m!"unsupported format '{format}', expected 'textual', 'flat', 'flat_hex', 'single_cbor_hex', or 'double_cbor_hex'"
    return mkApp2 (mkConst ``PlutusScript.mk) lang uplc


end Internal

export Internal
  ( singleCborEncodedScriptFromHex?
    singleCborEncodedScriptFromHex!
    deserialiseScript
    deserialiseScriptFromDoubleCborHex
    deserialiseScriptFromSingleCborHex
    doubleCborEncodedScriptFromHex?
    doubleCborEncodedScriptFromHex!
    flatEncodedScriptFromBytestring?
    flatEncodedScriptFromBytestring!
    flatEncodedScriptFromHex?
    flatEncodedScriptFromHex!
    ScriptDecodeError
    termDecodeError
    termsDecodeError
  )

end PlutusCore.UPLC.ScriptEncoding
