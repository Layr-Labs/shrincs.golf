import ShrincsGolfCandidate.Match.CodeWPathCut
/-! Path tables, weighted middle code: loads 17 and 18, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def LB17 : List (List (List ℕ)) := ck3W% 17 14100 (midP mB 17 6 (P512.init 17 mB.T) (pk3b 17 14100))
theorem LB17c : midP mB 17 6 (P512.init 17 mB.T) (fun R => bN (eq3 R LB17)) = 1 := by decide +kernel
theorem LB17a : At2 mB 17 6 LB17 := mid_lit (j := 0) (n := 6) (i := 6) (V := (P512.init 17 mB.T)) okB (by decide) (Eq.refl 6) (by decide) (at2_0 okB) LB17c
noncomputable def MB17 : List (List (List ℕ)) := ck3W% 17 16100 (midW mB 17 6 LB17 (pk3b 17 16100))
theorem MB17c : midW mB 17 6 LB17 (fun R => bN (eq3 R MB17)) = 1 := by decide +kernel
theorem MB17a : At2w mB 17 MB17 := midW_lit (j := 6) (n := 6) (V := LB17) okB (by decide) (Eq.refl 12) LB17a MB17c
noncomputable def NB17 : List (List (List ℕ)) := ck3W% 17 16100 (run1 1 313 171 50 17 OP12 ON12 MB17 (pk3b 17 16100))
theorem NB17c : run1 1 313 171 50 17 OP12 ON12 MB17 (fun R => bN (eq3 R NB17)) = 1 := by decide +kernel
theorem NB17a : At1 mB 17 NB17 := r1_lit (V := MB17) okB (by decide) MB17a ot1.2 NB17c
theorem cB17 : run0 1 313 171 50 17 OP02 ON02 NB17 (cmp mB 17 50 48 47 230923035 66691891 21975816) = 1 := by decide +kernel
theorem ldB17 : Ld mB 17 50 48 47 230923035 66691891 21975816 := ld1 okB (by decide) (by decide) NB17a ot0.2 cB17
noncomputable def LB18 : List (List (List ℕ)) := ck3W% 18 14100 (midP mB 18 6 (P512.init 18 mB.T) (pk3b 18 14100))
theorem LB18c : midP mB 18 6 (P512.init 18 mB.T) (fun R => bN (eq3 R LB18)) = 1 := by decide +kernel
theorem LB18a : At2 mB 18 6 LB18 := mid_lit (j := 0) (n := 6) (i := 6) (V := (P512.init 18 mB.T)) okB (by decide) (Eq.refl 6) (by decide) (at2_0 okB) LB18c
noncomputable def MB18 : List (List (List ℕ)) := ck3W% 18 16100 (midW mB 18 6 LB18 (pk3b 18 16100))
theorem MB18c : midW mB 18 6 LB18 (fun R => bN (eq3 R MB18)) = 1 := by decide +kernel
theorem MB18a : At2w mB 18 MB18 := midW_lit (j := 6) (n := 6) (V := LB18) okB (by decide) (Eq.refl 12) LB18a MB18c
noncomputable def NB18 : List (List (List ℕ)) := ck3W% 18 16100 (run1 1 313 171 50 18 OP12 ON12 MB18 (pk3b 18 16100))
theorem NB18c : run1 1 313 171 50 18 OP12 ON12 MB18 (fun R => bN (eq3 R NB18)) = 1 := by decide +kernel
theorem NB18a : At1 mB 18 NB18 := r1_lit (V := MB18) okB (by decide) MB18a ot1.2 NB18c
theorem cB18 : run0 1 313 171 50 18 OP02 ON02 NB18 (cmp mB 18 50 48 47 416184939 120419642 40043829) = 1 := by decide +kernel
theorem ldB18 : Ld mB 18 50 48 47 416184939 120419642 40043829 := ld1 okB (by decide) (by decide) NB18a ot0.2 cB18
end PWE
