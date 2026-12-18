import PlutusCore.Default.Basic
import PlutusCore.UPLC.Term

namespace PlutusCore.UPLC.PlutusScript
open PlutusCore.Default (PlutusVersion)
open Term (Program)

/-- Plutus script envelope type
    NOTE: This structure can be extended to also include the script hash which can correspond
    to the applied/unapplied script hash.
-/
structure PlutusScript where
  /-- The ledger language of the imported UPLC program. This is not its Plutus Core
      version, which is part of `script`. -/
  lang : PlutusVersion
  /-- uplc program -/
  script : Program
deriving Repr


end PlutusCore.UPLC.PlutusScript
