import ShrincsGolfCandidate.M167_2832.PairDPLocalGridsL0

namespace ShrincsGolfCandidate.M167_2832.PairDPLocalGrids

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.PairDPLocalData

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem tvL2_l2_ok :
    tvL2L2Fast pfGridLLit =
      (List.range 6).map (fun i => (tvL2NumL2.getD (i + 1) 0 : Int)) := by
  decide +kernel

end ShrincsGolfCandidate.M167_2832.PairDPLocalGrids
