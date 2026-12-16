-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.SkelScheme

/-! Common interface for machine refinement, completeness and security. -/
namespace ShrincsGolfCandidate.S2769
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme

namespace Red

abbrev Sizes69 : Sizes := { signature := S_BYTES }

def idealProgram : (p : Program) → Input Sizes69 p → OracleComp HashSpec (Option (Output Sizes69 p))
  | .keygen, sk => some <$> keygenIdeal sk
  | .sign, (sk, msg) => signIdeal sk msg
  | .verify, (msg, pk, sig) => (fun ok => if ok then some () else none) <$> verifyIdeal pk msg sig

end Red

namespace Top
open Red (Sizes69)

def sub69 (layout : Layout) (image : Program → Riscv.Image) : Submission := { sizes := Sizes69, layout := layout, image := image }

end Top
end ShrincsGolfCandidate.S2769
