import PlutusCore.Default.Basic
import PlutusCore.UPLC.Term

namespace PlutusCore.Default

namespace Internal

open PlutusCore.UPLC.Term (BuiltinBatch BuiltinFun)

/-! # Versions

Which ledger languages and builtins a script may use at each major protocol version,
and how large its constants' types and its `constr`s may be. This follows 1.64's
`PlutusLedgerApi/Common/Versions.hs` and `ProtocolVersions.hs`. Once a ledger language
or a builtin is available, it stays available at every later protocol version. -/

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
    else { constantTypeSize := none, constrFields := none }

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
    MajorProtocolVersion.toProtocolVersion
    functionIntroducedIn
    MaxBounds
    maxBoundsByPV
  )

end PlutusCore.Default
