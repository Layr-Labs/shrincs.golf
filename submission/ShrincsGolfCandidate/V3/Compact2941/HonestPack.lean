import ShrincsGolfCandidate.V3.Compact2941.Wire

namespace ShrincsGolfCandidate.V3.Compact2941.Honest
open ShrincsGolf
set_option maxHeartbeats 900000
set_option maxRecDepth 65000
theorem exists_pack (v : Wire.Long) (good : Wire.fits (Wire.longView v)) :
    ∃ b, Wire.pack v = some b := by
  let fields := Wire.longView v
  let b := Wire.compactView.symm (Wire.packed fields)
  exact ⟨b,show (if Wire.fits fields then some b else none)=some b from if_pos good⟩

end ShrincsGolfCandidate.V3.Compact2941.Honest
