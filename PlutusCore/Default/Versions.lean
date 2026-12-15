import PlutusCore.Default.Basic
import PlutusCore.UPLC.Term

namespace PlutusCore.Default

namespace Internal

open PlutusCore.UPLC.Term (BuiltinBatch BuiltinFun Version)

/-! # Versions

Which ledger languages, builtins and Plutus Core versions a script may use at each
major protocol version, and how large its constants' types and its `constr`s may be.
This follows 1.64's `PlutusLedgerApi/Common/Versions.hs` and `ProtocolVersions.hs`.
Once a ledger language, a builtin or a Plutus Core version is available, it stays
available at every later protocol version. -/

/-- A major protocol version, as a number. The checks the ledger makes when it
    decodes a script need the number; `ProtocolVersion` only tells apart the three
    ranges that evaluation needs. -/
abbrev MajorProtocolVersion := Nat

/-- Alonzo, which introduced PlutusV1. -/
def alonzoPV : MajorProtocolVersion := 5
/-- Vasil, which introduced PlutusV2. -/
def vasilPV : MajorProtocolVersion := 7
/-- Valentine. -/
def valentinePV : MajorProtocolVersion := 8
/-- Chang, which introduced PlutusV3. -/
def changPV : MajorProtocolVersion := 9
/-- Plomin. -/
def plominPV : MajorProtocolVersion := 10
/-- van Rossem. -/
def vanRossemPV : MajorProtocolVersion := 11

/-- Mainnet's major protocol version: van Rossem, since 2026-07-18. Script imports make
    the ledger's checks at this protocol version unless told otherwise. Update it, and
    the `ProtocolVersion` default in `Default/Basic.lean`, when the next hard fork
    ships. -/
def mainnetPV : MajorProtocolVersion := vanRossemPV

/-- The range of protocol versions that `pv` is in, for evaluating a script that
    was decoded at `pv`. -/
def MajorProtocolVersion.toProtocolVersion (pv : MajorProtocolVersion) : ProtocolVersion :=
  if pv < changPV then .preConway
  else if pv < vanRossemPV then .postConwayPreVanRossem
  else .postVanRossem

/-- The protocol version from which the ledger accepts scripts of a ledger language
    (`ledgerLanguageIntroducedIn`). -/
def PlutusVersion.introducedIn : PlutusVersion → MajorProtocolVersion
  | .plutusV1 => alonzoPV
  | .plutusV2 => vasilPV
  | .plutusV3 => changPV

/-- The protocol version from which scripts of a ledger language may use the
    builtins of a batch (`builtinsIntroducedIn`). From van Rossem, every ledger
    language has every builtin. -/
def batchIntroducedIn : BuiltinBatch → PlutusVersion → MajorProtocolVersion
  | .batch1 , .plutusV1 => alonzoPV
  | _       , .plutusV1 => vanRossemPV
  | .batch1 , .plutusV2 => vasilPV
  | .batch2 , .plutusV2 => vasilPV
  | .batch3 , .plutusV2 => valentinePV
  | .batch4b, .plutusV2 => plominPV
  | _       , .plutusV2 => vanRossemPV
  | .batch5 , .plutusV3 => plominPV
  | .batch6 , .plutusV3 => vanRossemPV
  | _       , .plutusV3 => changPV

/-- The protocol version from which scripts of ledger language `lang` may use the
    builtin `b` (`builtinsAvailableIn`). -/
def functionIntroducedIn (b : BuiltinFun) (lang : PlutusVersion) : MajorProtocolVersion :=
  batchIntroducedIn b.batch lang

/-- How large the parts of a decoded script may be (`MaxBounds` in `Versions.hs`).
    `none` means there is no bound. -/
structure MaxBounds where
  /-- The most nodes the type of a constant may have (`mbHeader`); see
      `BuiltinType.size`. -/
  constantTypeSize : Option Nat
  /-- The most fields a `constr` may have (`mbConstr`). -/
  constrFields : Option Nat

/-- From van Rossem, the type of a constant may have at most 32 nodes and a `constr`
    at most 1,024 fields. Before, neither is bounded (`maxBoundsByPV`). -/
def maxBoundsByPV (pv : MajorProtocolVersion) : MaxBounds :=
  if vanRossemPV ≤ pv
    then { constantTypeSize := some 32, constrFields := some 1024 }
    else { constantTypeSize := none   , constrFields := none      }

/-- The protocol version from which a script of ledger language `lang` may be written
    in Plutus Core version `v` (`plcVersionsIntroducedIn`): 1.0.0 from the ledger
    language's introduction, and 1.1.0 from Chang for PlutusV3 and from van Rossem for
    PlutusV1 and PlutusV2. `none` for every other version. -/
def plcVersionIntroducedIn : PlutusVersion → Version → Option MajorProtocolVersion
  | lang     , .Version 1 0 0 => some lang.introducedIn
  | .plutusV3, .Version 1 1 0 => some changPV
  | _        , .Version 1 1 0 => some vanRossemPV
  | _        , _              => none

/-- Whether a script of ledger language `lang` may be written in Plutus Core version
    `v` at protocol version `pv` (`plcVersionsAvailableIn`). The ledger checks this
    when it evaluates the script, not when it decodes it. -/
def plcVersionAvailableIn (lang : PlutusVersion) (pv : MajorProtocolVersion) (v : Version) : Bool :=
  (plcVersionIntroducedIn lang v).any (· ≤ pv)

end Internal

export Internal
  (
    MajorProtocolVersion
    alonzoPV
    vasilPV
    valentinePV
    changPV
    plominPV
    vanRossemPV
    mainnetPV
    MajorProtocolVersion.toProtocolVersion
    functionIntroducedIn
    MaxBounds
    maxBoundsByPV
    plcVersionIntroducedIn
    plcVersionAvailableIn
  )

end PlutusCore.Default
