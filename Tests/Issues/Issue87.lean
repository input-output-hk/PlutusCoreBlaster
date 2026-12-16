import PlutusCore.Default
import PlutusCore.UPLC.ScriptEncoding

-- https://github.com/input-output-hk/PlutusCoreBlaster/issues/87
--
-- When the ledger decodes a script it checks, as a phase-1 failure (`deserialiseScript`
-- in 1.64's `PlutusLedgerApi/Common/SerialisedScript.hs`, and `Versions.hs`):
--
-- 1. that the ledger language is available at the protocol version;
-- 2. that the script is a definite-length CBOR bytestring holding a Flat program;
-- 3. that the program uses only builtins its ledger language has at the protocol
--    version and, from van Rossem (protocol version 11), that no constant's type has
--    more than 32 nodes and no `constr` has more than 1,024 fields;
-- 4. for PlutusV3, that no bytes follow the CBOR bytestring.
--
-- The cases for checks 1, 3 (builtins) and 4 are those of 1.64's
-- `plutus-ledger-api/test/Spec/Versions.hs`. The scripts in hexadecimal are what 1.64's
-- `uplc convert --of hex` writes; the ones built below with `flat` are byte for byte
-- what it writes for the same programs.
namespace Tests.Issue87

open PlutusCore.Default
open PlutusCore.UPLC.ScriptEncoding
open PlutusCore.UPLC.Term

/-! ## Building scripts -/

/-- The bytes of a bit sequence whose length is a multiple of 8. -/
private def bitsToBytes : List Bool → List Char
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      Char.ofNat ([b0, b1, b2, b3, b4, b5, b6, b7].foldl (fun n b => 2 * n + b.toNat) 0) :: bitsToBytes rest
  | _ => []

/-- `n` in `width` bits, most significant first. -/
private def natBits (width n : Nat) : List Bool :=
  (List.range width).reverse.map fun i => n / 2 ^ i % 2 == 1

/-- The Flat encoding of a program with the given version and term bits, padded. -/
private def flat (major minor patch : Nat) (term : List Bool) : String :=
  let bits := natBits 8 major ++ natBits 8 minor ++ natBits 8 patch ++ term
  ⟨bitsToBytes (bits ++ List.replicate (7 - bits.length % 8) false ++ [true])⟩

/-- A definite-length CBOR bytestring holding `s`. -/
private def cborBytes (s : String) : String :=
  let n := s.length
  let header :=
    if n < 24 then [Char.ofNat (0x40 + n)]
    else if n < 256 then ['\x58', Char.ofNat n]
    else ['\x59', Char.ofNat (n / 256), Char.ofNat (n % 256)]
  ⟨header⟩ ++ s

/-- The bits of `(error)`. -/
private def errorBits : List Bool := [false, true, true, false]

/-- The bits of the builtin with Flat tag `tag`. -/
private def builtinBits (tag : Nat) : List Bool := [false, true, true, true] ++ natBits 7 tag

/-- The bits of `(constr 0 ...)`. -/
private def constrBits (fields : List (List Bool)) : List Bool :=
  [true, false, false, false] ++ natBits 8 0 ++ fields.flatMap (true :: ·) ++ [false]

/-- The bits of an empty list constant of type `(list (list ... integer))`, with
    `depth` lists: a type of `2 * depth + 1` nodes. -/
private def emptyNestedListBits (depth : Nat) : List Bool :=
  let tags := (List.replicate depth [7, 5]).flatten ++ [0]
  [false, true, false, false] ++ tags.flatMap (fun t => true :: natBits 4 t) ++ [false, false]

/-- `(program 1.0.0 (error))`, serialised: `errorScript` in `Spec/Versions.hs`. -/
private def errorScript : String := cborBytes (flat 1 0 0 errorBits)

#guard errorScript == "\x44\x01\x00\x00\x61"

/-- `(program 1.0.0 (builtin b))`, serialised, for the builtin with Flat tag `tag`. -/
private def builtinScript (tag : Nat) : String := cborBytes (flat 1 0 0 (builtinBits tag))

/-- `(program 1.1.0 (constr 0 (error) ... (error)))` with `n` fields, serialised. -/
private def constrScript (n : Nat) : String :=
  cborBytes (flat 1 1 0 (constrBits (List.replicate n errorBits)))

/-- The term of a decoded program. -/
private def termOf : Except ScriptDecodeError Program → Option Term
  | .ok (.Program _ t) => some t
  | .error _           => none

/-- The error of a failed decoding. -/
private def errorOf : Except ScriptDecodeError Program → Option ScriptDecodeError
  | .ok _    => none
  | .error e => some e

private def langs : List PlutusVersion := [.plutusV1, .plutusV2, .plutusV3]

/-- Protocol versions 2 (Shelley) to 12. -/
private def pvs : List MajorProtocolVersion := (List.range 11).map (· + 2)

/-! ## Check 1: ledger languages

PlutusV1 is available from protocol version 5, PlutusV2 from 7 and PlutusV3 from 9. -/

#guard ([(.plutusV1, 5), (.plutusV2, 7), (.plutusV3, 9)] : List (PlutusVersion × Nat)).all fun (lang, intro) =>
  pvs.all fun pv =>
    match deserialiseScript lang pv errorScript with
    | .ok _    => intro ≤ pv
    | .error e => pv < intro && e == .ledgerLanguageNotAvailable lang intro pv

-- The language is checked first, so even bytes that are not a script fail with it.
#guard errorOf (deserialiseScript .plutusV3 8 "not a script") ==
  some (.ledgerLanguageNotAvailable .plutusV3 9 8)

/-! ## Check 2: the encoding -/

-- An indefinite-length CBOR bytestring, which 1.64's `uplc convert --if hex` also
-- rejects ("expected bytes"). The decoder that makes no checks accepts it.
#guard (deserialiseScriptFromSingleCborHex .plutusV3 11 "5f4401000061ff" matches .error (.malformed _))
#guard (singleCborEncodedScriptFromHex? "5f4401000061ff").isOk

#guard (deserialiseScriptFromSingleCborHex .plutusV3 11 "zz" matches .error (.malformed _))
#guard (deserialiseScriptFromSingleCborHex .plutusV3 11 "4401000060" matches .error (.malformed _))

-- `constr` and `case` need Plutus Core 1.1.0, in every ledger language and protocol
-- version (`badConstrScript` and `badCaseScript` in `Spec/Versions.hs`).
#guard langs.all fun lang => pvs.all fun pv =>
  pv < lang.introducedIn ||
    (deserialiseScript lang pv (cborBytes (flat 1 0 0 (constrBits []))) matches .error (.malformed _)) &&
    (deserialiseScript lang pv (cborBytes (flat 1 0 0 ([true, false, false, true] ++ errorBits ++ [false])))
      matches .error (.malformed _))

-- The Flat program is read as 1.64 reads it (see `Tests/UPLC/FlatEncoding/Tests.lean`):
-- padding may be longer than a byte, but a bytestring's chunks must start on a byte
-- boundary. A variable that no binder binds passes, even with de Bruijn index 0: 1.64
-- rejects it only when it is about to evaluate the script, a phase-2 failure.
-- `(program 1.0.0 (error))` padded with 16 bits, `(program 1.0.0 (con bytestring #))`
-- with its chunks 3 bits past a byte boundary, and `(program 1.0.0 i0)`.
#guard langs.all fun lang =>
  termOf (deserialiseScriptFromSingleCborHex lang 11 "450100006001") == some .Error &&
  (deserialiseScriptFromSingleCborHex lang 11 "4601000048a001" matches .error (.malformed _)) &&
  termOf (deserialiseScriptFromSingleCborHex lang 11 "450100000001") == some (.Var (2 ^ 64 - 1))

-- A script that passes decodes to what the decoder that makes no checks gives.
#guard langs.all fun lang =>
  termOf (deserialiseScriptFromSingleCborHex lang 11 "480100002221200101") ==
    (match singleCborEncodedScriptFromHex? "480100002221200101" with
     | .ok (.Program _ t) => some t
     | .error _           => none)

/-! ## Check 3: builtins

The batches as `Versions.hs` lists them. -/

private def batch1 : List BuiltinFun :=
  [ .AddInteger, .SubtractInteger, .MultiplyInteger, .DivideInteger, .QuotientInteger
  , .RemainderInteger, .ModInteger, .EqualsInteger, .LessThanInteger, .LessThanEqualsInteger
  , .AppendByteString, .ConsByteString, .SliceByteString, .LengthOfByteString, .IndexByteString
  , .EqualsByteString, .LessThanByteString, .LessThanEqualsByteString, .Sha2_256, .Sha3_256
  , .Blake2b_256, .VerifyEd25519Signature, .AppendString, .EqualsString, .EncodeUtf8, .DecodeUtf8
  , .IfThenElse, .ChooseUnit, .Trace, .FstPair, .SndPair, .ChooseList, .MkCons, .HeadList
  , .TailList, .NullList, .ChooseData, .ConstrData, .MapData, .ListData, .IData, .BData
  , .UnConstrData, .UnMapData, .UnListData, .UnIData, .UnBData, .EqualsData, .MkPairData
  , .MkNilData, .MkNilPairData ]
private def batch2 : List BuiltinFun := [.SerializeData]
private def batch3 : List BuiltinFun := [.VerifyEcdsaSecp256k1Signature, .VerifySchnorrSecp256k1Signature]
private def batch4a : List BuiltinFun :=
  [ .Bls12_381_G1_add, .Bls12_381_G1_neg, .Bls12_381_G1_scalarMul, .Bls12_381_G1_equal
  , .Bls12_381_G1_hashToGroup, .Bls12_381_G1_compress, .Bls12_381_G1_uncompress
  , .Bls12_381_G2_add, .Bls12_381_G2_neg, .Bls12_381_G2_scalarMul, .Bls12_381_G2_equal
  , .Bls12_381_G2_hashToGroup, .Bls12_381_G2_compress, .Bls12_381_G2_uncompress
  , .Bls12_381_millerLoop, .Bls12_381_mulMlResult, .Bls12_381_finalVerify, .Keccak_256
  , .Blake2b_224 ]
private def batch4b : List BuiltinFun := [.IntegerToByteString, .ByteStringToInteger]
private def batch5 : List BuiltinFun :=
  [ .AndByteString, .OrByteString, .XorByteString, .ComplementByteString, .ReadBit, .WriteBits
  , .ReplicateByte, .ShiftByteString, .RotateByteString, .CountSetBits, .FindFirstSetBit
  , .Ripemd_160 ]
private def batch6 : List BuiltinFun :=
  [ .ExpModInteger, .DropList, .LengthOfArray, .ListToArray, .IndexArray
  , .Bls12_381_G1_multiScalarMul, .Bls12_381_G2_multiScalarMul, .InsertCoin, .LookupCoin
  , .UnionValue, .ValueContains, .ValueData, .UnValueData, .ScaleValue ]

private def allBuiltins : List BuiltinFun :=
  batch1 ++ batch2 ++ batch3 ++ batch4a ++ batch4b ++ batch5 ++ batch6

/-- The 101 builtins of 1.64, by Flat tag. -/
private def builtinTags : List (Nat × BuiltinFun) := PlutusCore.UPLC.FlatEncoding.Internal.builtinTable

-- The batches hold every builtin once.
#guard allBuiltins.length == 101 && builtinTags.length == 101 &&
  builtinTags.all fun (_, b) => allBuiltins.count b == 1

/-- The builtins that `testPermittedBuiltins` in `Spec/Versions.hs` expects a script
    of the language to be able to use at the protocol version. -/
private def permitted : PlutusVersion → MajorProtocolVersion → List BuiltinFun
  | .plutusV1, pv =>
      if pv < 5 then [] else if pv < 11 then batch1 else allBuiltins
  | .plutusV2, pv =>
      if pv < 7 then []
      else if pv < 8 then batch1 ++ batch2
      else if pv < 10 then batch1 ++ batch2 ++ batch3
      else if pv < 11 then batch1 ++ batch2 ++ batch3 ++ batch4b
      else allBuiltins
  | .plutusV3, pv =>
      if pv < 9 then []
      else if pv < 10 then batch1 ++ batch2 ++ batch3 ++ batch4a ++ batch4b
      else if pv < 11 then batch1 ++ batch2 ++ batch3 ++ batch4a ++ batch4b ++ batch5
      else allBuiltins

/-- The `(language, protocol version, builtin)` triples where decoding a script that
    is just the builtin does not give what `testPermittedBuiltins` expects. -/
private def builtinMismatches : List (PlutusVersion × MajorProtocolVersion × BuiltinFun) :=
  langs.flatMap fun lang => pvs.flatMap fun pv => builtinTags.filterMap fun (tag, b) =>
    let ok : Bool := match deserialiseScript lang pv (builtinScript tag) with
      | .ok (.Program _ t) => (permitted lang pv).contains b && t == .Builtin b
      | .error e =>
          !(permitted lang pv).contains b &&
            (pv < lang.introducedIn || e == .builtinNotAvailable b lang pv)
    if ok then none else some (lang, pv, b)

/-- info: [] -/
#guard_msgs in #eval builtinMismatches

-- A builtin deep inside the program counts:
-- `(program 1.1.0 (case (error) (lam x (force (delay [(error) (builtin expModInteger)])))))`.
#guard errorOf (deserialiseScriptFromSingleCborHex .plutusV3 10 "49010100969289b3d701") ==
  some (.builtinNotAvailable .ExpModInteger .plutusV3 10)
#guard (deserialiseScriptFromSingleCborHex .plutusV3 11 "49010100969289b3d701").isOk

-- The first one in the program is reported:
-- `(program 1.0.0 [(builtin expModInteger) (builtin serialiseData)])`.
#guard errorOf (deserialiseScriptFromSingleCborHex .plutusV1 10 "4701000037aeecc1") ==
  some (.builtinNotAvailable .ExpModInteger .plutusV1 10)

-- From van Rossem, every ledger language has every builtin.
example (b : BuiltinFun) (lang : PlutusVersion) : functionIntroducedIn b lang ≤ vanRossemPV := by
  cases b <;> cases lang <;> decide

/-! ## Check 3: constant types

A type has one node per tag in its Flat encoding, and always an odd number of them, so
from van Rossem 31 nodes pass and 33 fail. -/

#guard (BuiltinType.TypeOperator (.TypeList (.AtomicType .TypeInteger))).size == 3
#guard (BuiltinType.TypeOperator (.TypePair (.AtomicType .TypeInteger) (.AtomicType .TypeBool))).size == 5

/-- Programs `(program 1.0.0 (con t v))`, serialised, with the number of nodes of `t`. -/
private def constantScripts : List (String × Nat) :=
  [ -- 15 and 16 nested lists of integers
    ("58180100004bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6001", 31)
  , ("58190100004bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5801", 33)
    -- a pair of 7 and 6, and of 7 and 7, nested lists of integers
  , ("58180100004bded7adeb7adeb7adeb7ac2f5bd6f5bd6f5bd6001", 31)
  , ("58190100004bded7adeb7adeb7adeb7ac2f5bd6f5bd6f5bd6f5801", 33)
    -- an array of 14 and 15 nested lists of integers
  , ("58180100004bf2f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6001", 31)
  , ("58190100004bf2f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5801", 33)
    -- 15 nested lists of data, and 16 of BLS12-381 G1 elements
  , ("58180100004bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd7001", 31)
  , ("58190100004bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5c81", 33) ]

-- Before van Rossem there is no bound.
#guard constantScripts.all fun (hex, _) =>
  (deserialiseScriptFromSingleCborHex .plutusV3 10 hex).isOk &&
  (deserialiseScriptFromSingleCborHex .plutusV1 10 hex).isOk

#guard constantScripts.all fun (hex, nodes) => langs.all fun lang =>
  match deserialiseScriptFromSingleCborHex lang 11 hex with
  | .ok _    => nodes ≤ 31
  | .error e => 33 ≤ nodes && match e with
      | .constantTypeTooLarge t 11 => t.size == nodes
      | _                          => false

/-! ## Check 3: `constr` fields -/

#guard langs.all fun lang =>
  (deserialiseScript lang 11 (constrScript 1024)).isOk &&
  errorOf (deserialiseScript lang 11 (constrScript 1025)) == some (.constrTooManyFields 1025 11) &&
  (deserialiseScript lang 10 (constrScript 1025)).isOk

-- The fields are checked before their number.
#guard errorOf (deserialiseScript .plutusV3 11
    (cborBytes (flat 1 1 0 (constrBits (emptyNestedListBits 16 :: List.replicate 1024 errorBits))))) matches
  some (.constantTypeTooLarge _ 11)

/-! ## Check 4: bytes after the script -/

-- `testRmdr` in `Spec/Versions.hs`.
#guard (deserialiseScript .plutusV1 8 (errorScript ++ "remdr1")).isOk
#guard (deserialiseScript .plutusV2 8 (errorScript ++ "remdr2")).isOk
#guard (deserialiseScript .plutusV1 9 (errorScript ++ "remdr1")).isOk
#guard (deserialiseScript .plutusV2 9 (errorScript ++ "remdr2")).isOk
#guard errorOf (deserialiseScript .plutusV3 9 (errorScript ++ "remdr3")) == some (.remainder "remdr3")
#guard errorOf (deserialiseScript .plutusV3 11 (errorScript ++ "\x00")) == some (.remainder "\x00")

-- A builtin that is not available yet is reported before the remainder.
#guard errorOf (deserialiseScript .plutusV3 9 (builtinScript 87 ++ "remdr3")) ==
  some (.builtinNotAvailable .ExpModInteger .plutusV3 9)

-- In double CBOR, bytes may follow the script inside the outer bytestring, as above,
-- but not the outer bytestring itself.
#guard (deserialiseScriptFromDoubleCborHex .plutusV3 9 "454401000061").isOk
#guard errorOf (deserialiseScriptFromDoubleCborHex .plutusV3 9 "46440100006100") == some (.remainder "\x00")
#guard (deserialiseScriptFromDoubleCborHex .plutusV2 9 "46440100006100").isOk
#guard (deserialiseScriptFromDoubleCborHex .plutusV2 9 "45440100006100" matches .error (.malformed _))

/-! ## Protocol version ranges -/

#guard [2, 5, 8].all fun pv => MajorProtocolVersion.toProtocolVersion pv matches .preConway
#guard [9, 10].all fun pv => MajorProtocolVersion.toProtocolVersion pv matches .postConwayPreVanRossem
#guard [11, 12].all fun pv => MajorProtocolVersion.toProtocolVersion pv matches .postVanRossem

end Tests.Issue87
