-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Clip.Refund.VaultCodes
import ShrincsGolfCandidate.CamusA156.Clip.Refund.Wires
import ShrincsGolfCandidate.CamusA156.Clip.Refund.Digits
import ShrincsGolfCandidate.CamusText.MathBlocks

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
noncomputable section
namespace A156.ClipClosed.Refunds.Duplex.Playback.Catalogue.Profiles.Joint

def vouchers (endgame n a b c j : Nat) : Nat :=
  A156.ClipClosed.Refunds.Duplex.Counters.vouchers endgame n a b c j

end A156.ClipClosed.Refunds.Duplex.Playback.Catalogue.Profiles.Joint

