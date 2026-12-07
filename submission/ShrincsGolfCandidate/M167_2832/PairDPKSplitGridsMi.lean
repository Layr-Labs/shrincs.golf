import ShrincsGolfCandidate.M167_2832.PairDPKSplitGridsMh

namespace ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem check_Mi_grp : (checkV1V2Nat false 1 3 && (checkV1V2Nat false 1 4 && checkV1V2Nat false 1 5)) = true := by decide +kernel

theorem check_M_13 : checkV1V2Nat false 1 3 = true :=
  ((Bool.and_eq_true _ _).mp check_Mi_grp).1
theorem check_M_14 : checkV1V2Nat false 1 4 = true :=
  ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp check_Mi_grp).2).1
theorem check_M_15 : checkV1V2Nat false 1 5 = true :=
  ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp check_Mi_grp).2).2

end ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids
