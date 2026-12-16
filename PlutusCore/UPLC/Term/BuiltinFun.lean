import PlutusCore.UPLC.Term.Basic

namespace PlutusCore.UPLC.Term

/-- The batches in which builtins were introduced (`batch1` to `batch6` in 1.64's
    `PlutusLedgerApi/Common/Versions.hs`). A ledger language that existed when a batch
    was deployed did not necessarily get it then. -/
inductive BuiltinBatch
  /-- The builtins of PlutusV1. -/
  | batch1
  /-- `serialiseData`. -/
  | batch2
  /-- The ECDSA and Schnorr signature checks over secp256k1. -/
  | batch3
  /-- BLS12-381 (but not `multiScalarMul`), `keccak_256` and `blake2b_224`. -/
  | batch4a
  /-- `integerToByteString` and `byteStringToInteger`. -/
  | batch4b
  /-- The bitwise builtins and `ripemd_160`. -/
  | batch5
  /-- `expModInteger`, `dropList`, arrays, `multiScalarMul` and values. -/
  | batch6
deriving DecidableEq, Repr

/-- The batch that introduced a builtin. -/
def BuiltinFun.batch : BuiltinFun → BuiltinBatch
  | .AddInteger | .SubtractInteger | .MultiplyInteger | .DivideInteger
  | .QuotientInteger | .RemainderInteger | .ModInteger | .EqualsInteger
  | .LessThanInteger | .LessThanEqualsInteger
  | .AppendByteString | .ConsByteString | .SliceByteString | .LengthOfByteString
  | .IndexByteString | .EqualsByteString | .LessThanByteString | .LessThanEqualsByteString
  | .Sha2_256 | .Sha3_256 | .Blake2b_256 | .VerifyEd25519Signature
  | .AppendString | .EqualsString | .EncodeUtf8 | .DecodeUtf8
  | .IfThenElse | .ChooseUnit | .Trace | .FstPair | .SndPair
  | .ChooseList | .MkCons | .HeadList | .TailList | .NullList
  | .ChooseData | .ConstrData | .MapData | .ListData | .IData | .BData
  | .UnConstrData | .UnMapData | .UnListData | .UnIData | .UnBData | .EqualsData
  | .MkPairData | .MkNilData | .MkNilPairData =>
      .batch1
  | .SerializeData =>
      .batch2
  | .VerifyEcdsaSecp256k1Signature | .VerifySchnorrSecp256k1Signature =>
      .batch3
  | .Bls12_381_G1_add | .Bls12_381_G1_neg | .Bls12_381_G1_scalarMul | .Bls12_381_G1_equal
  | .Bls12_381_G1_hashToGroup | .Bls12_381_G1_compress | .Bls12_381_G1_uncompress
  | .Bls12_381_G2_add | .Bls12_381_G2_neg | .Bls12_381_G2_scalarMul | .Bls12_381_G2_equal
  | .Bls12_381_G2_hashToGroup | .Bls12_381_G2_compress | .Bls12_381_G2_uncompress
  | .Bls12_381_millerLoop | .Bls12_381_mulMlResult | .Bls12_381_finalVerify
  | .Keccak_256 | .Blake2b_224 =>
      .batch4a
  | .IntegerToByteString | .ByteStringToInteger =>
      .batch4b
  | .AndByteString | .OrByteString | .XorByteString | .ComplementByteString
  | .ReadBit | .WriteBits | .ReplicateByte | .ShiftByteString | .RotateByteString
  | .CountSetBits | .FindFirstSetBit | .Ripemd_160 =>
      .batch5
  | .ExpModInteger | .DropList | .LengthOfArray | .ListToArray | .IndexArray
  | .Bls12_381_G1_multiScalarMul | .Bls12_381_G2_multiScalarMul
  | .InsertCoin | .LookupCoin | .UnionValue | .ValueContains | .ValueData | .UnValueData
  | .ScaleValue =>
      .batch6

end PlutusCore.UPLC.Term
