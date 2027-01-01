-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.DPImage
import ShrincsGolfCandidate.CamusA156.Compact.TinyInstall

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
attribute [local irreducible] DP.image signer

/-- Bundle the verifier with the proved execution of the loader at its entry point. -/
def verifier : {im : Image // Price.Boots im 69966} := ⟨DP.image,DP.verified⟩

def proposal := install signer verifier.val

theorem result (spec : A156.Bounded.Reduced) : Certificate proposal 547623 :=
  combine verifier.property (by decide) (by change DP.image.byteSize < _;rw [DP.image_size];decide) spec

end A156.Compact
