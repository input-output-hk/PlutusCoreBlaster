import PlutusCore.ByteString
import PlutusCore.Cbor
import PlutusCore.Data
import PlutusCore.Integer
import PlutusCore.String
import PlutusCore.Value

import PlutusCore.UPLC.Term

namespace PlutusCore.UPLC.FlatEncoding

open PlutusCore.ByteString (ByteString)
open PlutusCore.Cbor (decodeData)
open PlutusCore.Data (Data)
open PlutusCore.Integer (Integer)
open PlutusCore.String (decodeUtf8)

open PlutusCore.UPLC.Term

-- Spec from herein refers to the Formal Specification of the Plutus Core Language
-- found at https://plutus.cardano.intersectmbo.org/resources/plutus-core-spec.pdf

namespace Internal

/- Removes padding from the bit sequence: any number of `0` bits, then a `1` (the
   `Filler` of 1.64's Flat, read by `dFiller`). An encoder pads to the next byte
   boundary, with at most eight bits, but 1.64 reads a longer filler too. -/
-- Spec C.1.1. Padding
def unpad : List Bool → Option (List Bool)
  | false :: s => unpad s
  | true  :: s => .some s
  | []         => .none

/- Decodes a fixed with natural number. -/
-- Spec C.2.1. Fixed-width natural numbers
def decodeFixedNat : Nat → List Bool → Option (List Bool × Nat)
  | .zero  ,          s => .some (s, 0)
  | .succ p, false :: s => decodeFixedNat p s
  | .succ p, true  :: s => Prod.map id (2 ^ p + ·) <$> decodeFixedNat p s
  | _      , _          => .none

/- Decodes a list. -/
-- Spec C.2.2. Lists
partial def decodeList {α : Type} (f : List Bool → Option (List Bool × α)) : List Bool -> Option (List Bool × List α)
  | false :: s => .some (s, [])
  | true  :: s => do
      let (s' , x) ← f s
      let (s'', l) ← decodeList f s'
      .some (s'', x :: l)
  | _ => .none

/- Decodes a variable width natural number. -/
-- Spec C.2.3. Natural numbers
def decodeNat (s : List Bool) : Option (List Bool × Nat) := do
  let (s' , ks) ← decodeList (decodeFixedNat 7) s
  let (s'', l)  ← decodeFixedNat 7 s'
  let series    := List.mapIdx (λ i ki => ki * 2 ^ (7 * i)) (ks ++ [l])
  .some (s'', List.sum series)

/- Decodes the rest of a 64-bit natural number whose chunks so far add up to `acc`,
   when this chunk is worth `2 ^ shift` and at most `left` more may follow it
   (`wordStep` and `lastStep` in 1.64's `Decoder/Strict.hs`). -/
def decodeWord64From (acc shift : Nat) : Nat → List Bool → Option (List Bool × Nat)
  | 0, more :: s => do
      -- The tenth chunk holds bit 63 only, and ends the number.
      let (s', w) ← decodeFixedNat 7 s
      if more || 1 < w then .none else .some (s', acc + w * 2 ^ shift)
  | left + 1, more :: s => do
      let (s', w) ← decodeFixedNat 7 s
      if more
        then decodeWord64From (acc + w * 2 ^ shift) (shift + 7) left s'
        else .some (s', acc + w * 2 ^ shift)
  | _, [] => .none

/- Decodes a natural number below 2 ^ 64, encoded as by `decodeNat` but in at most ten
   chunks, as 1.64 decodes a `Word64` (`dWord64`). 1.64 rejects a longer encoding even
   of a smaller number ("Unexpected extra byte in unsigned integer"). -/
def decodeWord64 (s : List Bool) : Option (List Bool × Nat) :=
  decodeWord64From 0 0 9 s

/- Decodes an integer. -/
-- Spec C.2.4. Integers
def decodeInt (s : List Bool) : Option (List Bool × Integer) := do
  let (s', n) ← decodeNat s
  if n % 2 = 0
    then .some (s',              n      / 2)
    else .some (s', - (Int.ofNat n + 1) / 2)

-- Spec C.2.5. Bytestrings
-- D_C^(n)
def decodeChunk : Nat → List Bool → List Char  → Option (List Bool × List Char)
  | .zero  , s, l => .some (s, List.reverse l)
  | .succ p, s, l => do
      let (s', x) ← decodeFixedNat 8 s
      decodeChunk p s' ((Char.ofNat x) :: l)

-- D_C
def decodeChunks (s : List Bool) : Option (List Bool × List Char) := do
  let (s', n) ← decodeFixedNat 8 s
  decodeChunk n s' []

-- D_C*
partial def decodeCStar (s : List Bool) : Option (List Bool × List Char) := do
  let (s', x) ← decodeChunks s
  match x with
  | [] => .some (s', [])
  | x  =>
      let (s'', l) ← decodeCStar s'
      .some (s'', x ++ l)

/- Decodes a Bytestring. Its chunks must start on a byte boundary: 1.64 checks it after
   the padding (`getChunksInfo`, "usedBits /= 0"). The bit sequence being decoded is
   whole bytes (`decodeProgramFromBits`), so a bit starts a byte when the number of
   bits from it to the end is a multiple of 8. -/
def decodeBytestring (s : List Bool) : Option (List Bool × String) := do
  let unpadded ← unpad s
  guard (unpadded.length % 8 = 0)
  let (s', r)  ← decodeCStar unpadded
  .some (s', ⟨r⟩)

/- Decodes a unicode string. -/
-- Spec C.2.6. Strings
def decodeUnicode (s : List Bool) : Option (List Bool × String) := do
  let (s', b) ← decodeBytestring s
  let u       ← Except.toOption (decodeUtf8 b)
  .some (s', u)

/- Decodes a Bool value. -/
def decodeBool : List Bool → Option (List Bool × Bool)
  | b :: s => .some (s, b)
  | _      => .none

partial def decodeConstType : List Nat → Option (List Nat × BuiltinType)
  | 0           :: l => .some (l, .AtomicType .TypeInteger)
  | 1           :: l => .some (l, .AtomicType .TypeByteString)
  | 2           :: l => .some (l, .AtomicType .TypeString)
  | 3           :: l => .some (l, .AtomicType .TypeUnit)
  | 4           :: l => .some (l, .AtomicType .TypeBool)
  | 7 :: 5      :: l => do
      let (l', t) ← decodeConstType l
      .some (l', .TypeOperator (.TypeList t))
  | 7 :: 12     :: l => do
      let (l', t) ← decodeConstType l
      .some (l', .TypeOperator (.TypeArray t))
  | 7 :: 7 :: 6 :: l => do
      let (l₁, t₁) ← decodeConstType l
      let (l₂, t₂) ← decodeConstType l₁
      .some (l₂, .TypeOperator (.TypePair t₁ t₂))
  | 8           :: l => .some (l, .AtomicType .TypeData)
  -- Plutus recognizes these BLS type tags even though their Flat value
  -- decoders reject serialized BLS elements. Empty containers need no element.
  | 9           :: l => .some (l, .AtomicType .TypeBls12_381_G1_element)
  | 10          :: l => .some (l, .AtomicType .TypeBls12_381_G2_element)
  | 11          :: l => .some (l, .AtomicType .TypeBls12_381_MlResult)
  | 13          :: l => .some (l, .AtomicType .TypeValue)
  | _      => .none

/- Decodes one `(token, quantity)` entry of a `value` constant. -/
def decodeValueToken (s : List Bool) : Option (List Bool × (ByteString × Integer)) := do
  let (s₁, tok) ← decodeBytestring s
  let (s₂, q)   ← decodeInt s₁
  .some (s₂, (ByteString.mk tok, q))

/- Decodes one `(currency, [(token, quantity)])` entry of a `value` constant. -/
def decodeValueEntry (s : List Bool) : Option (List Bool × (ByteString × List (ByteString × Integer))) := do
  let (s₁, cur)  ← decodeBytestring s
  let (s₂, toks) ← decodeList decodeValueToken s₁
  .some (s₂, (ByteString.mk cur, toks))

/- Decodes a `value` constant: a list of currency entries, each holding a list of
   token entries (Haskell's `instance Flat Value`). The decoder is strict, unlike
   the text parser: keys must be at most 32 bytes and strictly ascending,
   quantities non-zero and within the signed 128-bit range, and inner maps
   non-empty (`buildValueWith`). -/
def decodeValue (s : List Bool) : Option (List Bool × Const) := do
  let (s', entries) ← decodeList decodeValueEntry s
  let v ← (PlutusCore.Value.fromCanonicalList entries).toOption
  .some (s', .Value v)

partial def decodeConstValue (s : List Bool) : BuiltinType → Option (List Bool × Const)
  | .AtomicType .TypeInteger        => Prod.map id .Integer                      <$> decodeInt s
  | .AtomicType .TypeByteString     => Prod.map id (.ByteString ∘ ByteString.mk) <$> decodeBytestring s
  | .AtomicType .TypeString         => Prod.map id .String                       <$> decodeUnicode s
  | .AtomicType .TypeUnit           => .some (s, .Unit)
  | .AtomicType .TypeBool           => Prod.map id .Bool                         <$> decodeBool s
  | .AtomicType .TypeData           => do
      let (s', t) ← decodeBytestring s
      let (remaining, d) ← decodeData t
      guard remaining.isEmpty
      .some (s', .Data d)
  | .TypeOperator (.TypeList t)     =>
       match t with
       | .AtomicType .TypeData =>
             let decodeConstData (xs : List Bool) : Option (List Bool × Data) :=
               match decodeConstValue xs t with
               | some (xs', Const.Data d) => some (xs', d)
               | _ => none -- don't produce anything on type mismatched
             Prod.map id Const.ConstDataList <$> decodeList decodeConstData s
       | .TypeOperator (.TypePair (.AtomicType .TypeData) (.AtomicType .TypeData)) =>
             let decodeConstPairData (xs : List Bool) : Option (List Bool × (Data × Data)) :=
               match decodeConstValue xs t with
               | some (xs', Const.PairData p) => some (xs', p)
               | _ => none -- don't produce anything on type mismatched
             Prod.map id .ConstPairDataList <$> decodeList decodeConstPairData s
       | _ => Prod.map id (Const.ConstList t) <$> decodeList (flip decodeConstValue t) s
  | .TypeOperator (.TypeArray t)    =>
      Prod.map id (.ConstArray t) <$> decodeList (flip decodeConstValue t) s
  | .TypeOperator (.TypePair t₁ t₂) => do
      let (s₁, c₁) ← decodeConstValue s  t₁
      let (s₂, c₂) ← decodeConstValue s₁ t₂
      match t₁, t₂ with
      | .AtomicType .TypeData, .AtomicType .TypeData =>
          match c₁, c₂ with
          | Const.Data d₁, Const.Data d₂ => some (s₂, Const.PairData (d₁, d₂))
          | _, _ => none
      | _, _ => some (s₂, Const.Pair (c₁, c₂))
  | .AtomicType .TypeValue          => decodeValue s
  | .AtomicType .TypeBls12_381_G1_element -- BLS values are not serializable
  | .AtomicType .TypeBls12_381_G2_element
  | .AtomicType .TypeBls12_381_MlResult   => none

/- Decodes a constant. -/
def decodeConst (s : List Bool) : Option (List Bool × Const) := do
  let (s', l)      ← decodeList (decodeFixedNat 4) s
  let (l', t)      ← decodeConstType l
  let _            ← Option.filter (λ () => l' = []) (.some ())
  decodeConstValue s' t

def builtinTable : List (Nat × BuiltinFun) :=
  [
    ( 0, .AddInteger),
    ( 1, .SubtractInteger),
    ( 2, .MultiplyInteger),
    ( 3, .DivideInteger),
    ( 4, .QuotientInteger),
    ( 5, .RemainderInteger),
    ( 6, .ModInteger),
    ( 7, .EqualsInteger),
    ( 8, .LessThanInteger),
    ( 9, .LessThanEqualsInteger),
    (10, .AppendByteString),
    (11, .ConsByteString),
    (12, .SliceByteString),
    (13, .LengthOfByteString),
    (14, .IndexByteString),
    (15, .EqualsByteString),
    (16, .LessThanByteString),
    (17, .LessThanEqualsByteString),
    (18, .Sha2_256),
    (19, .Sha3_256),
    (20, .Blake2b_256),
    (21, .VerifyEd25519Signature),
    (22, .AppendString),
    (23, .EqualsString),
    (24, .EncodeUtf8),
    (25, .DecodeUtf8),
    (26, .IfThenElse),
    (27, .ChooseUnit),
    (28, .Trace),
    (29, .FstPair),
    (30, .SndPair),
    (31, .ChooseList),
    (32, .MkCons),
    (33, .HeadList),
    (34, .TailList),
    (35, .NullList),
    (36, .ChooseData),
    (37, .ConstrData),
    (38, .MapData),
    (39, .ListData),
    (40, .IData),
    (41, .BData),
    (42, .UnConstrData),
    (43, .UnMapData),
    (44, .UnListData),
    (45, .UnIData),
    (46, .UnBData),
    (47, .EqualsData),
    (48, .MkPairData),
    (49, .MkNilData),
    (50, .MkNilPairData),
    (51, .SerializeData),
    (52, .VerifyEcdsaSecp256k1Signature),
    (53, .VerifySchnorrSecp256k1Signature),
    (54, .Bls12_381_G1_add),
    (55, .Bls12_381_G1_neg),
    (56, .Bls12_381_G1_scalarMul),
    (57, .Bls12_381_G1_equal),
    (58, .Bls12_381_G1_compress),
    (59, .Bls12_381_G1_uncompress),
    (60, .Bls12_381_G1_hashToGroup),
    (61, .Bls12_381_G2_add),
    (62, .Bls12_381_G2_neg),
    (63, .Bls12_381_G2_scalarMul),
    (64, .Bls12_381_G2_equal),
    (65, .Bls12_381_G2_compress),
    (66, .Bls12_381_G2_uncompress),
    (67, .Bls12_381_G2_hashToGroup),
    (68, .Bls12_381_millerLoop),
    (69, .Bls12_381_mulMlResult),
    (70, .Bls12_381_finalVerify),
    (71, .Keccak_256),
    (72, .Blake2b_224),
    (73, .IntegerToByteString),
    (74, .ByteStringToInteger),
    (75, .AndByteString),
    (76, .OrByteString),
    (77, .XorByteString),
    (78, .ComplementByteString),
    (79, .ReadBit),
    (80, .WriteBits),
    (81, .ReplicateByte),
    (82, .ShiftByteString),
    (83, .RotateByteString),
    (84, .CountSetBits),
    (85, .FindFirstSetBit),
    (86, .Ripemd_160),
    (87, .ExpModInteger),
    (88, .DropList),
    (89, .LengthOfArray),
    (90, .ListToArray),
    (91, .IndexArray),
    (92, .Bls12_381_G1_multiScalarMul),
    (93, .Bls12_381_G2_multiScalarMul),
    (94, .InsertCoin),
    (95, .LookupCoin),
    (96, .UnionValue),
    (97, .ValueContains),
    (98, .ValueData),
    (99, .UnValueData),
    (100, .ScaleValue),
  ]

def decodeBuiltinFun (_v : Version) (s : List Bool) : Option (List Bool × BuiltinFun) := do
  let (s', n)    ← decodeFixedNat 7 s
  let builtinFun ← List.lookup n builtinTable
  .some (s', builtinFun)

/- Decodes a DeBruijn index.
   Flat encodes 1-based relative indices, as a `Word64` (1.64's `Index`); `Term.Var`
   uses 0-based indices (0 = innermost binder), so we subtract 1 as 1.64 would, modulo
   2 ^ 64. Index 0 refers to no binder, and neither does `Var (2 ^ 64 - 1)`, which it
   decodes to: a program cannot have 2 ^ 64 binders. 1.64 decodes it too, and rejects
   the program only when it checks that the program is closed, before evaluating it
   (`checkScope` in `mkTermToEvaluate`), so the script fails in phase 2, not phase 1. -/
def decodeVar (s : List Bool) : Option (List Bool × Nat) := do
  let (s', n) ← decodeWord64 s
  .some (s', (n + (2 ^ 64 - 1)) % 2 ^ 64)

/- Decodes a UPLC term.
   `nextDeBruijn` counts enclosing binders and is used only to synthesize
   display names for lambdas; variables decode to plain indices. -/
partial def decodeTerm (v : Version) (nextDeBruijn : Nat) : List Bool → Option (List Bool × Term)
  | false :: false :: false :: false :: s => Prod.map id .Var                          <$> decodeVar s
  | false :: false :: false :: true  :: s => Prod.map id .Delay                        <$> decodeTerm v nextDeBruijn s
  | false :: false :: true  :: false :: s => Prod.map id .Lam  <$> decodeTerm v (nextDeBruijn + 1) s
  | false :: false :: true  :: true  :: s => do
      let (s' , t₁) ← decodeTerm v nextDeBruijn s
      let (s'', t₂) ← decodeTerm v nextDeBruijn s'
      .some (s'', .Apply t₁ t₂)
  | false :: true  :: false :: false :: s => Prod.map id .Const   <$> decodeConst s
  | false :: true  :: false :: true  :: s => Prod.map id .Force   <$> decodeTerm v nextDeBruijn s
  | false :: true  :: true  :: false :: s => .some (s, .Error)
  | false :: true  :: true  :: true  :: s => Prod.map id .Builtin <$> decodeBuiltinFun v s
  | true  :: false :: false :: false :: s => do
      let _        ← if v < .Version 1 1 0 then .none else .some ()
      let (s' , i) ← decodeWord64 s
      let (s'', l) ← decodeList (decodeTerm v nextDeBruijn) s'
      .some (s'', .Constr i l)
  | true  :: false :: false :: true  :: s => do
      let _        ← if v < .Version 1 1 0 then .none else .some ()
      let (s' , u) ← decodeTerm v nextDeBruijn s
      let (s'', l) ← decodeList (decodeTerm v nextDeBruijn) s'
      .some (s'', .Case u l)
  | _ => .none

/- Decodes the Version of the Program. -/
def decodeVersion (s : List Bool) : Option (List Bool × Version) := do
  let (s'  , a) ← decodeNat s
  let (s'' , b) ← decodeNat s'
  let (s''', c) ← decodeNat s''
  .some (s''', .Version a b c)

/- Decodes a Program from a bit sequence of whole bytes. As in 1.64 (`unflatWith`), the
   padding after the term may be longer than a byte, but must reach the end of the
   bits. -/
def decodeProgramFromBits (s : List Bool) : Option Program := do
  guard (s.length % 8 = 0)
  let (s', version) ← decodeVersion s
  let (r , t      ) ← decodeTerm version 0 s'
  let unpadded      ← unpad r
  let _             ← Option.filter (λ () => unpadded = []) (.some ())
  .some (.Program version t)

def bitSequenceFromHexDigit : Char → Option (List Bool)
  | '0'       => [false, false, false, false]
  | '1'       => [false, false, false,  true]
  | '2'       => [false, false,  true, false]
  | '3'       => [false, false,  true,  true]
  | '4'       => [false,  true, false, false]
  | '5'       => [false,  true, false,  true]
  | '6'       => [false,  true,  true, false]
  | '7'       => [false,  true,  true,  true]
  | '8'       => [ true, false, false, false]
  | '9'       => [ true, false, false,  true]
  | 'a' | 'A' => [ true, false,  true, false]
  | 'b' | 'B' => [ true, false,  true,  true]
  | 'c' | 'C' => [ true,  true, false, false]
  | 'd' | 'D' => [ true,  true, false,  true]
  | 'e' | 'E' => [ true,  true,  true, false]
  | 'f' | 'F' => [ true,  true,  true,  true]
  | _         => .none

/- Generates a bit sequence for a hex string. -/
def bitSequenceFromHexString : List Char → List Bool → Option (List Bool)
  | []           , acc => .some acc
  | h₁ :: h₂ :: t, acc => do
      let b₁ ← bitSequenceFromHexDigit (Char.toLower h₁)
      let b₂ ← bitSequenceFromHexDigit (Char.toLower h₂)
      bitSequenceFromHexString t (acc ++ b₁ ++ b₂)
  | _            , _   => .none

/- Generates a bit sequence for a byte string. -/
def bitSequenceFromByteString : List Char → List Bool → Option (List Bool)
  | []    , acc => .some acc
  | c :: t, acc =>
      let b   := c |> Char.toUInt8 |> UInt8.toBitVec
      let bcc := [b.getLsb 7, b.getLsb 6, b.getLsb 5, b.getLsb 4, b.getLsb 3, b.getLsb 2, b.getLsb 1, b.getLsb 0]
      bitSequenceFromByteString t (acc ++ bcc)

/- Decodes a Program from a hex string. -/
def decodeProgramFromHexString (hexString : String) : Option Program :=
  bitSequenceFromHexString hexString.data [] >>= decodeProgramFromBits

/- Decodes a Program from a byte string. -/
def decodeProgramFromByteString (s : String) : Option Program :=
  bitSequenceFromByteString s.data [] >>= decodeProgramFromBits

end Internal

export Internal
  (
    decodeProgramFromHexString
    decodeProgramFromByteString
  )

end PlutusCore.UPLC.FlatEncoding
