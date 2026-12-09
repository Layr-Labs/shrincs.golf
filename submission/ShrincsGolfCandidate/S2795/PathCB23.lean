import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
/-! Path tables: load 23, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace P512E
noncomputable def LB23 : List (List (List ℕ)) := ck3% 23 14100 (midP mB 23 6 (P512.init 23 mB.T) (pk3b 23 14100))
theorem LB23c : midP mB 23 6 (P512.init 23 mB.T) (fun R => bN (eq3 R LB23)) = 1 := by decide +kernel
theorem LB23a : At2 mB 23 6 LB23 := mid_lit (j := 0) (n := 6) (i := 6) (V := (P512.init 23 mB.T)) okB (by decide) (Eq.refl 6) (by decide) (at2_0 okB) LB23c
noncomputable def MB23 : List (List (List ℕ)) := ck3% 23 16100 (midW mB 23 6 LB23 (pk3b 23 16100))
theorem MB23c : midW mB 23 6 LB23 (fun R => bN (eq3 R MB23)) = 1 := by decide +kernel
theorem MB23a : At2w mB 23 MB23 := midW_lit (j := 6) (n := 6) (V := LB23) okB (by decide) (Eq.refl 12) LB23a MB23c
noncomputable def NB23 : List (List (List ℕ)) := ck3% 23 16100 (run1 1 313 171 50 23 OP12 ON12 MB23 (pk3b 23 16100))
theorem NB23c : run1 1 313 171 50 23 OP12 ON12 MB23 (fun R => bN (eq3 R NB23)) = 1 := by decide +kernel
theorem NB23a : At1 mB 23 NB23 := r1_lit (V := MB23) okB (by decide) MB23a ot1.2 NB23c
theorem cB23 : run0 1 313 171 50 23 OP02 ON02 NB23 (cmp mB 23 48 47 45 9676878877 2239660737 987165811) = 1 := by decide +kernel
theorem ldB23 : Ld mB 23 48 47 45 9676878877 2239660737 987165811 := ld1 okB (by decide) (by decide) NB23a ot0.2 cB23
end P512E
