import PlutusCore.Bitwise
import PlutusCore.ByteString
import PlutusCore.Default
import PlutusCore.UPLC.BuiltinFunctions.Bounds
import PlutusCore.UPLC.BuiltinFunctions.Utils
import PlutusCore.UPLC.CekValue
import PlutusCore.UPLC.Term

namespace PlutusCore.UPLC.BuiltinFunctions.Bitwise

namespace PLC
  open PlutusCore.Bitwise
  export PlutusCore.Bitwise (
    integerToByteString
    byteStringToInteger
    andByteString
    orByteString
    xorByteString
    complementByteString
    shiftByteString
    rotateByteString
    countSetBits
    findFirstSetBit
    readBit
    writeBits
    replicateByte
  )
end PLC

open PlutusCore.ByteString
open PlutusCore.Default (BuiltinSemanticsVariant)
open PlutusCore.UPLC.BuiltinFunctions.Utils
open PlutusCore.UPLC.BuiltinFunctions.Bounds (ensurable)
open PlutusCore.UPLC.CekValue
open PlutusCore.UPLC.Term

-- NOTE: Args are deliberately reversed on the Cek machine stack for performance

-- Define integerToByteString: args reversed as [n, w, e]
def integerToByteString (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [.VCon (.Integer n), .VCon (.Integer w), .VCon (.Bool e)] =>
      tryCatchSome (PLC.integerToByteString e w n) (.VCon ∘ .ByteString ∘ .mk)
  | _ => none

/-- Opaque alias of `byteStringToInteger`, used only by the ByteStringToInteger builtin.
    Declared `opaque` so symbolic tools (e.g. Blaster) treat it as an uninterpreted
    function of the whole string instead of unfolding `bstoi_be_loop`, whose fold of
    `Char.toNat` over the `List Char` reaches `Char`'s `UInt32`, a `BitVec` they cannot
    translate. It returns the `Nat` that `byteStringToInteger` wraps, so the builtin's
    result stays known to be non-negative. Compiled evaluation (CEK execution,
    `native_decide`, conformance tests) is unchanged: the provided value IS
    `byteStringToInteger`'s, and `PlutusCore.Bitwise.byteStringToInteger` itself stays a
    plain def for direct use and proofs. -/
opaque byteStringToIntegerOpaque (e : Bool) (s : String) : Nat :=
  (PLC.byteStringToInteger e s).toNat

-- Define byteStringToInteger: args reversed as [bs, e]
def byteStringToInteger (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [.VCon (.ByteString bs), .VCon (.Bool e)] =>
      some (.VCon (.Integer (.ofNat (byteStringToIntegerOpaque e bs.data))))
  | _ => none

-- Define andByteString: args reversed as [op2, op1, e]
def andByteString (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [.VCon (.ByteString op2), .VCon (.ByteString op1), .VCon (.Bool e)] =>
      some (.VCon (.ByteString ⟨PLC.andByteString e op1.data op2.data⟩))
  | _ => none

-- Define orByteString: args reversed as [op2, op1, e]
def orByteString (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [.VCon (.ByteString op2), .VCon (.ByteString op1), .VCon (.Bool e)] =>
      some (.VCon (.ByteString ⟨PLC.orByteString e op1.data op2.data⟩))
  | _ => none

-- Define xorByteString: args reversed as [op2, op1, e]
def xorByteString (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [.VCon (.ByteString op2), .VCon (.ByteString op1), .VCon (.Bool e)] =>
      some (.VCon (.ByteString ⟨PLC.xorByteString e op1.data op2.data⟩))
  | _ => none

-- Define complementByteString
def complementByteString (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [.VCon (.ByteString bs)] =>
      some (.VCon (.ByteString ⟨PLC.complementByteString bs.data⟩))
  | _ => none

-- Define shiftByteString: args reversed as [k, s]
-- Under variants D and E, 1.64 reads the shift amount as an `Int`, so an amount
-- outside [-2^63, 2^63 - 1] fails before the builtin runs (see `Unlifting.lean`).
-- Variants A–C read it as an `Integer` and accept any amount.
def shiftByteString (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [.VCon (.Integer k), .VCon (.ByteString s)] =>
      some (.VCon (.ByteString ⟨PLC.shiftByteString s.data k⟩))
  | _ => none

-- Define rotateByteString: args reversed as [k, s]
-- The rotation amount is read as `shiftByteString`'s is.
def rotateByteString (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [.VCon (.Integer k), .VCon (.ByteString s)] =>
      some (.VCon (.ByteString ⟨PLC.rotateByteString s.data k⟩))
  | _ => none

-- Define countSetBits
def countSetBits (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [.VCon (.ByteString s)] =>
      some (.VCon (.Integer (PLC.countSetBits s.data)))
  | _ => none

-- Define findFirstSetBit
def findFirstSetBit (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [.VCon (.ByteString s)] =>
      some (.VCon (.Integer (PLC.findFirstSetBit s.data)))
  | _ => none

-- Define readBit: args reversed as [i, s]
def readBit (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [.VCon (.Integer i), .VCon (.ByteString s)] =>
      tryCatchSome (PLC.readBit s.data i) (.VCon ∘ .Bool)
  | _ => none

/-- Under variants D and E, `writeBits` takes a bytestring of at most this many
    bytes (`maximumInputLength` in 1.64's `Bitwise.hs`). -/
def maximumInputLength : Nat := 4096

-- Define writeBits: args reversed as [x, ixs, s]
-- Under variants D and E, 1.64 fails on a bytestring longer than
-- `maximumInputLength` ("writeBits: input too long", `writeBits` in
-- `Default/Builtins.hs`). The arguments can be read, so the failure is charged.
-- Variants A–C have no limit.
def writeBits (semanticsVariant : BuiltinSemanticsVariant) (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [.VCon (.Bool x), .VCon (.ConstList _ ixs), .VCon (.ByteString s)] =>
      if ensurable semanticsVariant && s.length > maximumInputLength
        then none
        else
          match ixs.mapM (fun c => match c with | .Integer i => some i | _ => none) with
          | some intList => tryCatchSome (PLC.writeBits s.data intList x) (.VCon ∘ .ByteString ∘ .mk)
          | none         => none
  | _ => none

-- Define replicateByte: args reversed as [b, l]
def replicateByte (Vs : List CekValue) : Option CekValue :=
  match Vs with
  | [.VCon (.Integer b), .VCon (.Integer l)] =>
      tryCatchSome (PLC.replicateByte l b) (.VCon ∘ .ByteString ∘ .mk)
  | _ => none

end PlutusCore.UPLC.BuiltinFunctions.Bitwise
