import PlutusCore.Array
import PlutusCore.UPLC.CekValue
import PlutusCore.UPLC.Term

namespace PlutusCore.UPLC.BuiltinFunctions.Array

namespace PLC
  export PlutusCore.Array (lengthOfArray listToArray indexArray)
end PLC

open PlutusCore.Array
open PlutusCore.UPLC.Term
open CekValue

def lengthOfArray (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [.VCon (.ConstArray _ a)] => PLC.lengthOfArray a |> Int.ofNat |> .Integer |> .VCon |> .some
  | _                         => none

def listToArray (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [.VCon (.ConstList t l)]       =>               l |> PLC.listToArray |> .ConstArray t                       |> .VCon |> some
  | [.VCon (.ConstDataList l)]     => .Data     <$> l |> PLC.listToArray |> .ConstArray (.AtomicType .TypeData) |> .VCon |> some
  | [.VCon (.ConstPairDataList l)] => .PairData <$> l |> PLC.listToArray |> .ConstArray .dataPair               |> .VCon |> some
  | _                              => none

def indexArray (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [.VCon (.Integer (.ofNat n)), .VCon (.ConstArray _ a)] => .VCon <$> PLC.indexArray a n
  | _                                                      => none

end PlutusCore.UPLC.BuiltinFunctions.Array
