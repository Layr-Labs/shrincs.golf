-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.AbstractInstall
import ShrincsGolfCandidate.CamusA156.Compact.CompactSign

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 36000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv A156.Images A156.Yukon A156.Assembly
attribute [local irreducible] keygenImage verifyImage signer
theorem combine {im : Image} {extra : Nat} (boot : Price.Boots im extra)
    (cap : extra+477657 ≤ 549600) (small : im.byteSize < MAX_PROGRAM_BYTES)
    (spec : A156.Bounded.Reduced) :
    Certificate (install signer im) (extra+477657) := by
  have ok := boot.correct (cap.trans (by decide))
  exact install_cert signer keygenImage verifyImage VerifyWalk.Compress.simulation keygenImage_fits
    ok cap small (by rw [sign_size];decide) (sign_cert spec)
end A156.Compact
