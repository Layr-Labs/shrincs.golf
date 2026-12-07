import ShrincsGolfCandidate.M167_2832.PairDPKSplitGridsMg

namespace ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem check_Mh_grp : (checkV1V2Nat false 1 1 && checkV1V2Nat false 1 2) = true := by decide +kernel

theorem check_M_11 : checkV1V2Nat false 1 1 = true :=
  ((Bool.and_eq_true _ _).mp check_Mh_grp).1
theorem check_M_12 : checkV1V2Nat false 1 2 = true :=
  ((Bool.and_eq_true _ _).mp check_Mh_grp).2

end ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids
