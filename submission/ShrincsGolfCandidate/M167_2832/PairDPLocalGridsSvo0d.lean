import ShrincsGolfCandidate.M167_2832.PairDPLocalGridsSvo0c

namespace ShrincsGolfCandidate.M167_2832.PairDPLocalGrids

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.PairDPLocalData

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem sVo2_0_vec_ok_d :
    ([12, 13, 14, 15] : List Nat).all (fun mask =>
      decide (sumGrid4Vec pfGrid0Lit 8 10 11 11 mask mtGrid0Lit = sVo2Tri true mask)) = true := by
  decide +kernel

end ShrincsGolfCandidate.M167_2832.PairDPLocalGrids
