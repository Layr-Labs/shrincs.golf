import ShrincsGolfCandidate.Match.CodeWPathCut
/-! Path tables, weighted middle code: loads 19 and 20, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def LB19 : List (List (List ℕ)) := ck3W% 19 14100 (midP mB 19 6 (P512.init 19 mB.T) (pk3b 19 14100))
theorem LB19c : midP mB 19 6 (P512.init 19 mB.T) (fun R => bN (eq3 R LB19)) = 1 := by decide +kernel
theorem LB19a : At2 mB 19 6 LB19 := mid_lit (j := 0) (n := 6) (i := 6) (V := (P512.init 19 mB.T)) okB (by decide) (Eq.refl 6) (by decide) (at2_0 okB) LB19c
noncomputable def MB19 : List (List (List ℕ)) := ck3W% 19 16100 (midW mB 19 6 LB19 (pk3b 19 16100))
theorem MB19c : midW mB 19 6 LB19 (fun R => bN (eq3 R MB19)) = 1 := by decide +kernel
theorem MB19a : At2w mB 19 MB19 := midW_lit (j := 6) (n := 6) (V := LB19) okB (by decide) (Eq.refl 12) LB19a MB19c
noncomputable def NB19 : List (List (List ℕ)) := ck3W% 19 16100 (run1 1 313 171 50 19 OP12 ON12 MB19 (pk3b 19 16100))
theorem NB19c : run1 1 313 171 50 19 OP12 ON12 MB19 (fun R => bN (eq3 R NB19)) = 1 := by decide +kernel
theorem NB19a : At1 mB 19 NB19 := r1_lit (V := MB19) okB (by decide) MB19a ot1.2 NB19c
theorem cB19 : run0 1 313 171 50 19 OP02 ON02 NB19 (cmp mB 19 50 48 47 735334984 213319261 71584042) = 1 := by decide +kernel
theorem ldB19 : Ld mB 19 50 48 47 735334984 213319261 71584042 := ld1 okB (by decide) (by decide) NB19a ot0.2 cB19
noncomputable def LB20 : List (List (List ℕ)) := ck3W% 20 14100 (midP mB 20 6 (P512.init 20 mB.T) (pk3b 20 14100))
theorem LB20c : midP mB 20 6 (P512.init 20 mB.T) (fun R => bN (eq3 R LB20)) = 1 := by decide +kernel
theorem LB20a : At2 mB 20 6 LB20 := mid_lit (j := 0) (n := 6) (i := 6) (V := (P512.init 20 mB.T)) okB (by decide) (Eq.refl 6) (by decide) (at2_0 okB) LB20c
noncomputable def MB20 : List (List (List ℕ)) := ck3W% 20 16100 (midW mB 20 6 LB20 (pk3b 20 16100))
theorem MB20c : midW mB 20 6 LB20 (fun R => bN (eq3 R MB20)) = 1 := by decide +kernel
theorem MB20a : At2w mB 20 MB20 := midW_lit (j := 6) (n := 6) (V := LB20) okB (by decide) (Eq.refl 12) LB20a MB20c
noncomputable def NB20 : List (List (List ℕ)) := ck3W% 20 16100 (run1 1 313 171 50 20 OP12 ON12 MB20 (pk3b 20 16100))
theorem NB20c : run1 1 313 171 50 20 OP12 ON12 MB20 (fun R => bN (eq3 R NB20)) = 1 := by decide +kernel
theorem NB20a : At1 mB 20 NB20 := r1_lit (V := MB20) okB (by decide) MB20a ot1.2 NB20c
theorem cB20 : run0 1 313 171 50 20 OP02 ON02 NB20 (cmp mB 20 50 48 47 1275451213 371223178 125705298) = 1 := by decide +kernel
theorem ldB20 : Ld mB 20 50 48 47 1275451213 371223178 125705298 := ld1 okB (by decide) (by decide) NB20a ot0.2 cB20
end PWE
