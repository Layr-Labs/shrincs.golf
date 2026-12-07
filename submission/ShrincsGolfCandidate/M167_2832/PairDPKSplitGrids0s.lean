import ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids0r

namespace ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem check_0s_grp : (checkV1V2Nat true 2 2 && (checkV1V2Nat true 2 3 && (checkV1V2Nat true 2 4 && checkV1V2Nat true 3 3))) = true := by decide +kernel

theorem check_0_22 : checkV1V2Nat true 2 2 = true :=
  ((Bool.and_eq_true _ _).mp check_0s_grp).1
theorem check_0_23 : checkV1V2Nat true 2 3 = true :=
  ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp check_0s_grp).2).1
theorem check_0_24 : checkV1V2Nat true 2 4 = true :=
  ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp check_0s_grp).2).2).1
theorem check_0_33 : checkV1V2Nat true 3 3 = true :=
  ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp check_0s_grp).2).2).2

end ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids
