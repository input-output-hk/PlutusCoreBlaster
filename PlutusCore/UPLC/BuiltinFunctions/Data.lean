import PlutusCore.ByteString
import PlutusCore.Cbor
import PlutusCore.Data
import PlutusCore.Default
import PlutusCore.UPLC.CekValue
import PlutusCore.UPLC.Term
import PlutusCore.UPLC.BuiltinFunctions.Utils

namespace PlutusCore.UPLC.BuiltinFunctions.Data

namespace PLC
  open PlutusCore.Data
  export PlutusCore.Data (
    -- macro_rules chooseData imported implicitly
    constrData
    mapData
    listData
    iData
    bData
    unConstrData
    unMapData
    unListData
    unIData
    unBData
    equalsData
    mkPairData
    mkNilData
    mkNilPairData
    -- serialiseData
  )
  open PlutusCore.Cbor
  export PlutusCore.Cbor (
    encodeData
  )
  open PlutusCore.Default
  export PlutusCore.Default (
    BuiltinSemanticsVariant
  )
end PLC

open PlutusCore.ByteString (ByteString)
open PlutusCore.Integer (Integer)
open PlutusCore.UPLC.Term
open PlutusCore.UPLC.CekValue
open PlutusCore.UPLC.BuiltinFunctions.Utils

-- NOTE: Args are deliberately reversed on the Cek machine stack for performance

-- Define chooseData
def chooseData (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [bCase, iCase, listCase, mapCase, constrCase, CekValue.VCon (Const.Data d)] =>
      some (UPLC.chooseData d constrCase mapCase listCase iCase bCase)
  | _ => none

-- Define constrData
-- Word64 max, i.e. 2^64 - 1. Under semantics variants D/E the constructor
-- index must unlift as a Word64; under A/B/C it stays an unbounded Integer.
private def word64Max : Integer := 18446744073709551615

def constrData (semanticsVariant : PLC.BuiltinSemanticsVariant) (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [CekValue.VCon (Const.ConstDataList xs), CekValue.VCon (Const.Integer i)] =>
      match semanticsVariant with
      | .defaultFunSemanticsVariantD | .defaultFunSemanticsVariantE =>
          if 0 ≤ i ∧ i ≤ word64Max then
            some (CekValue.VCon (Const.Data (PLC.constrData i xs)))
          else none
      | _ => some (CekValue.VCon (Const.Data (PLC.constrData i xs)))
  | _ => none

-- Define mapData
def mapData (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [CekValue.VCon (Const.ConstPairDataList xs)] =>
      some (CekValue.VCon (Const.Data (PLC.mapData xs)))
  | _ => none

-- Define listData
def listData (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [CekValue.VCon (Const.ConstDataList xs)] =>
      some (CekValue.VCon (Const.Data (PLC.listData xs)))
  | _ => none

-- Define iData
def iData (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [CekValue.VCon (Const.Integer i)] =>
      some (CekValue.VCon (Const.Data (PLC.iData i)))
  | _ => none

-- Define bData
def bData (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [CekValue.VCon (Const.ByteString b)] =>
      some (CekValue.VCon (Const.Data (PLC.bData b)))
  | _ => none

-- Define unConstrData
def unConstrData (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [CekValue.VCon (Const.Data d)] =>
        match d with
        | .Constr idx fields =>
            some (CekValue.VCon (Const.Pair ((Const.Integer idx), Const.ConstDataList fields)))
        | _ => none
  | _ => none

-- Define unMapData
def unMapData (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [CekValue.VCon (Const.Data d)] =>
       match d with
       | .Map map => some (CekValue.VCon (Const.ConstPairDataList map))
       | _ => none
  | _ => none

-- Define unListData
def unListData (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [CekValue.VCon (Const.Data d)] =>
        match d with
        | .List xs => some (CekValue.VCon (Const.ConstDataList xs))
        | _ => none
  | _ => none

-- Define unIData
def unIData (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [CekValue.VCon (Const.Data d)] =>
        match d with
        | .I i => some (CekValue.VCon (Const.Integer i))
        | _ => none
  | _ => none

-- Define unBData
def unBData (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [CekValue.VCon (Const.Data d)] =>
        match d with
        | .B bs => some (CekValue.VCon (Const.ByteString bs))
        | _ => none
  | _ => none


-- Define equalsData
def equalsData (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [CekValue.VCon (Const.Data op2), CekValue.VCon (Const.Data op1)] =>
      CekValue.VCon $ Const.Bool (PLC.equalsData op1 op2)
  | _ => none

-- Define mkPairData
def mkPairData (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [CekValue.VCon (Const.Data s), CekValue.VCon (Const.Data f)] =>
      CekValue.VCon $ Const.PairData (PLC.mkPairData f s)
  | _ => none

-- Define mkNilData
def mkNilData (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [CekValue.VCon Const.Unit] =>
      CekValue.VCon $ Const.ConstDataList (PLC.mkNilData ())
  | _ => none

-- Define mkNilPairData
def mkNilPairData (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [CekValue.VCon Const.Unit] =>
      CekValue.VCon $ Const.ConstPairDataList (PLC.mkNilPairData ())
  | _ => none

/-- Opaque alias of the CBOR encoder, used only by the SerializeData builtin.
    Declared `opaque` so symbolic tools (e.g. Blaster) treat it as an
    uninterpreted function instead of unfolding the recursive encoder — whose
    higher-order recursion (`List.foldlM` closing over `encodeData`) and
    byte-level `UInt8`/`BitVec` arithmetic they cannot translate. Compiled
    evaluation (CEK execution, `native_decide`, conformance tests) is
    unchanged: the provided value IS `encodeData`. `PlutusCore.Cbor.encodeData`
    itself stays a plain def for direct use and proofs. -/
opaque encodeDataOpaque (d : PlutusCore.Data.Data) : Option String := PLC.encodeData d

-- Define serializeData
def serializeData (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [CekValue.VCon (Const.Data d)] => (CekValue.VCon ∘ Const.ByteString ∘ ByteString.mk) <$> encodeDataOpaque d
  | _                              => none

end PlutusCore.UPLC.BuiltinFunctions.Data
