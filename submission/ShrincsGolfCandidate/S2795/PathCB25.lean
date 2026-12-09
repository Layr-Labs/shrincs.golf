import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
/-! Path tables: load 25, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace P512E
noncomputable def LB25 : List (List (List ℕ)) := ck3% 25 14100 (midP mB 25 5 (P512.init 25 mB.T) (pk3b 25 14100))
theorem LB25c : midP mB 25 5 (P512.init 25 mB.T) (fun R => bN (eq3 R LB25)) = 1 := by decide +kernel
theorem LB25a : At2 mB 25 5 LB25 := mid_lit (j := 0) (n := 5) (i := 5) (V := (P512.init 25 mB.T)) okB (by decide) (Eq.refl 5) (by decide) (at2_0 okB) LB25c
noncomputable def LB25b : List (List (List ℕ)) := ck3% 25 14100 (midP mB 25 4 LB25 (pk3b 25 14100))
theorem LB25bc : midP mB 25 4 LB25 (fun R => bN (eq3 R LB25b)) = 1 := by decide +kernel
theorem LB25ba : At2 mB 25 9 LB25b := mid_lit (j := 5) (n := 4) (i := 9) (V := LB25) okB (by decide) (Eq.refl 9) (by decide) LB25a LB25bc
noncomputable def MB25 : List (List (List ℕ)) := ck3% 25 16100 (midW mB 25 3 LB25b (pk3b 25 16100))
theorem MB25c : midW mB 25 3 LB25b (fun R => bN (eq3 R MB25)) = 1 := by decide +kernel
theorem MB25a : At2w mB 25 MB25 := midW_lit (j := 9) (n := 3) (V := LB25b) okB (by decide) (Eq.refl 12) LB25ba MB25c
noncomputable def NB25 : List (List (List ℕ)) := ck3% 25 16100 (run1 1 313 171 50 25 OP12 ON12 MB25 (pk3b 25 16100))
theorem NB25c : run1 1 313 171 50 25 OP12 ON12 MB25 (fun R => bN (eq3 R NB25)) = 1 := by decide +kernel
theorem NB25a : At1 mB 25 NB25 := r1_lit (V := MB25) okB (by decide) MB25a ot1.2 NB25c
theorem cB25 : run0 1 313 171 50 25 OP02 ON02 NB25 (cmp mB 25 48 47 45 25385733854 5902639012 2658576772) = 1 := by decide +kernel
theorem ldB25 : Ld mB 25 48 47 45 25385733854 5902639012 2658576772 := ld1 okB (by decide) (by decide) NB25a ot0.2 cB25
end P512E
