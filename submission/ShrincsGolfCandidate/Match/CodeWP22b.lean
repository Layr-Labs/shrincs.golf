import ShrincsGolfCandidate.Match.CodeWPathCut
/-! Path tables, weighted middle code: load 22, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def LB22 : List (List (List ℕ)) := ck3W% 22 14100 (midP mB 22 6 (P512.init 22 mB.T) (pk3b 22 14100))
theorem LB22c : midP mB 22 6 (P512.init 22 mB.T) (fun R => bN (eq3 R LB22)) = 1 := by decide +kernel
theorem LB22a : At2 mB 22 6 LB22 := mid_lit (j := 0) (n := 6) (i := 6) (V := (P512.init 22 mB.T)) okB (by decide) (Eq.refl 6) (by decide) (at2_0 okB) LB22c
noncomputable def MB22 : List (List (List ℕ)) := ck3W% 22 16100 (midW mB 22 6 LB22 (pk3b 22 16100))
theorem MB22c : midW mB 22 6 LB22 (fun R => bN (eq3 R MB22)) = 1 := by decide +kernel
theorem MB22a : At2w mB 22 MB22 := midW_lit (j := 6) (n := 6) (V := LB22) okB (by decide) (Eq.refl 12) LB22a MB22c
noncomputable def NB22 : List (List (List ℕ)) := ck3W% 22 16100 (run1 1 313 171 50 22 OP12 ON12 MB22 (pk3b 22 16100))
theorem NB22c : run1 1 313 171 50 22 OP12 ON12 MB22 (fun R => bN (eq3 R NB22)) = 1 := by decide +kernel
theorem NB22a : At1 mB 22 NB22 := r1_lit (V := MB22) okB (by decide) MB22a ot1.2 NB22c
theorem cB22 : run0 1 313 171 50 22 OP02 ON02 NB22 (cmp mB 22 50 48 47 3647890392 1070566723 369110043) = 1 := by decide +kernel
theorem ldB22 : Ld mB 22 50 48 47 3647890392 1070566723 369110043 := ld1 okB (by decide) (by decide) NB22a ot0.2 cB22
end PWE
