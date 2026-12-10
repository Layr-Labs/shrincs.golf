import ShrincsGolfCandidate.S2795.PathCB28a
/-! Path tables: load 28, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace P512E
noncomputable def MB28 : List (List (List ℕ)) := ck3% 28 16100 (midW mB 28 3 LB28b (pk3b 28 16100))
theorem MB28c : midW mB 28 3 LB28b (fun R => bN (eq3 R MB28)) = 1 := by decide +kernel
theorem MB28a : At2w mB 28 MB28 := midW_lit (j := 9) (n := 3) (V := LB28b) okB (by decide) (Eq.refl 12) LB28ba MB28c
end P512E
