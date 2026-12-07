import ShrincsGolfCandidate.M167_2832.PairDPLocalGridsSvoMa

namespace ShrincsGolfCandidate.M167_2832.PairDPLocalGrids

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.PairDPLocalData

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem sVo2_M_vec_ok_b :
    ([8, 9, 10, 11, 12, 13, 14, 15] : List Nat).all (fun mask =>
      decide (sumGrid4Vec pfGridMLit 8 9 9 5 mask mtGridMLit = sVo2Tri false mask)) = true := by
  decide +kernel

end ShrincsGolfCandidate.M167_2832.PairDPLocalGrids
