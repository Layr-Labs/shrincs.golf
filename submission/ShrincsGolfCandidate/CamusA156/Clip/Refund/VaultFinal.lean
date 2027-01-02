-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Clip.Refund.VaultCodes
import ShrincsGolfCandidate.CamusText.MathBlocks

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
noncomputable section
namespace A156.ClipClosed.Refunds.Duplex.Playback.Catalogue.Profiles.Joint

theorem packFinal_ok (s : Size) (hn : 0 < s.n) (hs : s.width ≤ 4) :
    packFinal s = assemble .last s.dates := by
  rw [packFinal, if_pos ⟨hn, hs⟩, fast_ok]

end A156.ClipClosed.Refunds.Duplex.Playback.Catalogue.Profiles.Joint

end
