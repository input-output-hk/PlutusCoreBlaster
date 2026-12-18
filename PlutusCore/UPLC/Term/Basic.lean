import PlutusCore.Crypto.BLS12_381.G1
import PlutusCore.Crypto.BLS12_381.G2
import PlutusCore.Crypto.BLS12_381.Pairing
import PlutusCore.Data
import PlutusCore.Value

namespace PlutusCore.UPLC.Term

open PlutusCore.ByteString (ByteString)
open PlutusCore.Crypto.BLS12_381.G1 (BLS12_381_G1_Element)
open PlutusCore.Crypto.BLS12_381.G2 (BLS12_381_G2_Element)
open PlutusCore.Crypto.BLS12_381.Pairing (BLS12_381_MlResult)
open PlutusCore.Data (Data)
open PlutusCore.Integer (Integer)
open PlutusCore.Value (Value)

inductive AtomicType
  | TypeInteger
  | TypeByteString
  | TypeString
  | TypeBool
  | TypeUnit
  | TypeData
  | TypeBls12_381_G1_element
  | TypeBls12_381_G2_element
  | TypeBls12_381_MlResult
  | TypeValue
deriving BEq

instance : LawfulBEq AtomicType where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | contradiction
  rfl {a} := by cases a <;> rfl

instance : DecidableEq AtomicType := instDecidableEqOfLawfulBEq

mutual
  inductive BuiltinType
    | AtomicType   : AtomicType → BuiltinType
    | TypeOperator : TypeOperator → BuiltinType

  inductive TypeOperator
    | TypeList  : BuiltinType → TypeOperator
    | TypeArray : BuiltinType → TypeOperator
    | TypePair  : BuiltinType → BuiltinType → TypeOperator
end

deriving instance DecidableEq for BuiltinType

instance : Repr AtomicType where
  reprPrec t _ :=
    match t with
    | .TypeInteger              => "Integer"
    | .TypeByteString           => "ByteString"
    | .TypeString               => "String"
    | .TypeBool                 => "Bool"
    | .TypeUnit                 => "Unit"
    | .TypeData                 => "Data"
    | .TypeValue                => "Value"
    | .TypeBls12_381_G1_element => "Bls12_381_G1_element"
    | .TypeBls12_381_G2_element => "Bls12_381_G2_element"
    | .TypeBls12_381_MlResult   => "Bls12_381_MlResult"

deriving instance Repr for BuiltinType

/-- `(pair data data)` -/
abbrev BuiltinType.dataPair : BuiltinType :=
  .TypeOperator (.TypePair (.AtomicType .TypeData) (.AtomicType .TypeData))

inductive Const
  | Integer               : Integer → Const
  | ByteString            : ByteString → Const
  | String                : String → Const
  | Unit                  : Const
  | Bool                  : Bool → Const
  | ConstList             : BuiltinType → List Const → Const
  | ConstDataList         : List Data → Const          -- NOTE: Added to properly implement builtins evaluation and to avoid using List.map
  | ConstPairDataList     : List (Data × Data) → Const -- NOTE: Added to properly implement builtins evaluation and to avoid using List.map
  | ConstArray            : BuiltinType → List Const → Const -- TODO: Replace list with array once Blaster adds support
  | Pair                  : Const × Const → Const
  | PairData              : Data × Data → Const        -- NOTE: Added to properly implement builtins evaluation and to avoid using List.map
  | Data                  : Data → Const
  | Value                 : Value → Const
  | Bls12_381_G1_element  : BLS12_381_G1_Element → Const
  | Bls12_381_G2_element  : BLS12_381_G2_Element → Const
  | Bls12_381_MlResult    : BLS12_381_MlResult   → Const
deriving Repr

/-- The type of a constant. `ConstDataList`, `ConstPairDataList` and `PairData`
    have types `(list data)`, `(list (pair data data))` and `(pair data data)`. -/
def Const.type : Const → BuiltinType
  | .Integer _              => .AtomicType .TypeInteger
  | .ByteString _           => .AtomicType .TypeByteString
  | .String _               => .AtomicType .TypeString
  | .Unit                   => .AtomicType .TypeUnit
  | .Bool _                 => .AtomicType .TypeBool
  | .ConstList t _          => .TypeOperator (.TypeList t)
  | .ConstDataList _        => .TypeOperator (.TypeList (.AtomicType .TypeData))
  | .ConstPairDataList _    => .TypeOperator (.TypeList .dataPair)
  | .ConstArray t _         => .TypeOperator (.TypeArray t)
  | .Pair (a, b)            => .TypeOperator (.TypePair a.type b.type)
  | .PairData _             => .dataPair
  | .Data _                 => .AtomicType .TypeData
  | .Value _                => .AtomicType .TypeValue
  | .Bls12_381_G1_element _ => .AtomicType .TypeBls12_381_G1_element
  | .Bls12_381_G2_element _ => .AtomicType .TypeBls12_381_G2_element
  | .Bls12_381_MlResult _   => .AtomicType .TypeBls12_381_MlResult

/-- The number of nodes in a type, one per tag in its Flat encoding: `(list integer)`
    has 3 and `(pair integer bool)` has 5 (`defaultUniSize` in 1.64's
    `Default/Universe.hs`). The number is always odd. -/
def BuiltinType.size : BuiltinType → Nat
  | .AtomicType _                 => 1
  | .TypeOperator (.TypeList t)   => t.size + 2
  | .TypeOperator (.TypeArray t)  => t.size + 2
  | .TypeOperator (.TypePair a b) => a.size + b.size + 3


inductive BuiltinFun
-- Batch 1
-- Integer
  | AddInteger
  | SubtractInteger
  | MultiplyInteger
  | DivideInteger
  | QuotientInteger
  | RemainderInteger
  | ModInteger
  | EqualsInteger
  | LessThanInteger
  | LessThanEqualsInteger
-- ByteString
  | AppendByteString
  | ConsByteString
  | SliceByteString
  | LengthOfByteString
  | IndexByteString
  | EqualsByteString
  | LessThanByteString
  | LessThanEqualsByteString
-- Cryptography
  | Sha2_256
  | Sha3_256
  | Blake2b_256
  | VerifyEd25519Signature
-- String
  | AppendString
  | EqualsString
  | EncodeUtf8
  | DecodeUtf8
-- Bool
  | IfThenElse
-- Unit
  | ChooseUnit
-- Tracing
  | Trace
-- Pair
  | FstPair
  | SndPair
-- List
  | ChooseList
  | MkCons
  | HeadList
  | TailList
  | NullList
-- Data
  | ChooseData
  | ConstrData
  | MapData
  | ListData
  | IData
  | BData
  | UnConstrData
  | UnMapData
  | UnListData
  | UnIData
  | UnBData
  | EqualsData
-- Misc constructors
  | MkPairData
  | MkNilData
  | MkNilPairData
-- Batch 2
  | SerializeData
-- Batch 3
  | VerifyEcdsaSecp256k1Signature
  | VerifySchnorrSecp256k1Signature
-- Batch 4 = Chang
-- Bls curve
  | Bls12_381_G1_add
  | Bls12_381_G1_neg
  | Bls12_381_G1_scalarMul
  | Bls12_381_G1_equal
  | Bls12_381_G1_hashToGroup
  | Bls12_381_G1_compress
  | Bls12_381_G1_uncompress
  | Bls12_381_G2_add
  | Bls12_381_G2_neg
  | Bls12_381_G2_scalarMul
  | Bls12_381_G2_equal
  | Bls12_381_G2_hashToGroup
  | Bls12_381_G2_compress
  | Bls12_381_G2_uncompress
  | Bls12_381_G1_multiScalarMul
  | Bls12_381_G2_multiScalarMul
  | Bls12_381_millerLoop
  | Bls12_381_mulMlResult
  | Bls12_381_finalVerify
-- Cryptography
  | Keccak_256
  | Blake2b_224
  | IntegerToByteString
  | ByteStringToInteger

-- Not live yet
-- Batch 5
-- ByteString
  | AndByteString
  | OrByteString
  | XorByteString
  | ComplementByteString
  | ReadBit
  | WriteBits
  | ReplicateByte
  | ShiftByteString
  | RotateByteString
  | CountSetBits
  | FindFirstSetBit
-- Cryptography
  | Ripemd_160
-- Batch 6
  | ExpModInteger
  | DropList
  | LengthOfArray
  | ListToArray
  | IndexArray
-- Value
  | InsertCoin
  | LookupCoin
  | UnionValue
  | ValueContains
  | ValueData
  | UnValueData
  | ScaleValue
deriving Repr, BEq

deriving instance DecidableEq for BuiltinFun

instance : LawfulBEq BuiltinFun where
  eq_of_beq {a b} h := by
    simp only [BEq.beq, instBEqBuiltinFun.beq, decide_eq_true_eq] at h
    rw [← BuiltinFun.ofNat_ctorIdx a, ← BuiltinFun.ofNat_ctorIdx b, h]
  rfl {a} := by simp [BEq.beq, instBEqBuiltinFun.beq]

/-- Terms use de Bruijn indices: `Var i` refers to the binder `i` levels out
    (0 = innermost enclosing `Lam`). An index that reaches past the enclosing
    binders denotes a free variable, which the CEK machine rejects at
    evaluation time. -/
inductive Term
  | Var : Nat → Term
  | Const : Const → Term
  | Builtin : BuiltinFun → Term
  | Lam : Term → Term
  | Apply : Term → Term → Term
  | Delay : Term → Term
  | Force : Term → Term
  | Constr : Nat → List Term → Term
  | Case : Term → List Term → Term
  | Error : Term
deriving Repr

inductive Version
  | Version : Nat → Nat → Nat → Version

instance : Repr Version where
  reprPrec v _ :=
    "Version " ++ repr v.1 ++ "." ++ repr v.2 ++ "." ++ repr v.3

/-- A version as programs write it: `1.1.0`. -/
instance : ToString Version where
  toString
    | .Version major minor patch => s!"{major}.{minor}.{patch}"

inductive Program
  | Program : Version → Term → Program
deriving Repr

end PlutusCore.UPLC.Term
