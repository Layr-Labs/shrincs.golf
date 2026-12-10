import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
/-! Path tables: load 24, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace P512E
noncomputable def LB24 : List (List (List ℕ)) := ck3% 24 14100 (midP mB 24 6 (P512.init 24 mB.T) (pk3b 24 14100))
theorem LB24c : midP mB 24 6 (P512.init 24 mB.T) (fun R => bN (eq3 R LB24)) = 1 := by decide +kernel
theorem LB24a : At2 mB 24 6 LB24 := mid_lit (j := 0) (n := 6) (i := 6) (V := (P512.init 24 mB.T)) okB (by decide) (Eq.refl 6) (by decide) (at2_0 okB) LB24c
noncomputable def MB24 : List (List (List ℕ)) := ck3% 24 16100 (midW mB 24 6 LB24 (pk3b 24 16100))
theorem MB24c : midW mB 24 6 LB24 (fun R => bN (eq3 R MB24)) = 1 := by decide +kernel
theorem MB24a : At2w mB 24 MB24 := midW_lit (j := 6) (n := 6) (V := LB24) okB (by decide) (Eq.refl 12) LB24a MB24c
noncomputable def NB24 : List (List (List ℕ)) := ck3% 24 16100 (run1 1 313 171 50 24 OP12 ON12 MB24 (pk3b 24 16100))
theorem NB24c : run1 1 313 171 50 24 OP12 ON12 MB24 (fun R => bN (eq3 R NB24)) = 1 := by decide +kernel
theorem NB24a : At1 mB 24 NB24 := r1_lit (V := MB24) okB (by decide) MB24a ot1.2 NB24c
theorem cB24 : run0 1 313 171 50 24 OP02 ON02 NB24 (cmp mB 24 48 47 45 15776451386 3659107410 1630368355) = 1 := by decide +kernel
theorem ldB24 : Ld mB 24 48 47 45 15776451386 3659107410 1630368355 := ld1 okB (by decide) (by decide) NB24a ot0.2 cB24
end P512E
