import ShrincsGolfCandidate.M167_2832.PairDPKSplitGridsMi

namespace ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem check_Mj_grp : (checkV1V2Nat false 2 2 && (checkV1V2Nat false 2 3 && (checkV1V2Nat false 2 4 && checkV1V2Nat false 3 3))) = true := by decide +kernel

theorem check_M_22 : checkV1V2Nat false 2 2 = true :=
  ((Bool.and_eq_true _ _).mp check_Mj_grp).1
theorem check_M_23 : checkV1V2Nat false 2 3 = true :=
  ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp check_Mj_grp).2).1
theorem check_M_24 : checkV1V2Nat false 2 4 = true :=
  ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp check_Mj_grp).2).2).1
theorem check_M_33 : checkV1V2Nat false 3 3 = true :=
  ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp check_Mj_grp).2).2).2

end ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids
