import ShrincsGolfCandidate.Match.CodeWPathCut
/-! Path tables, weighted middle code: load 21, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def LB21 : List (List (List ℕ)) := ck3W% 21 14100 (midP mB 21 6 (P512.init 21 mB.T) (pk3b 21 14100))
theorem LB21c : midP mB 21 6 (P512.init 21 mB.T) (fun R => bN (eq3 R LB21)) = 1 := by decide +kernel
theorem LB21a : At2 mB 21 6 LB21 := mid_lit (j := 0) (n := 6) (i := 6) (V := (P512.init 21 mB.T)) okB (by decide) (Eq.refl 6) (by decide) (at2_0 okB) LB21c
noncomputable def MB21 : List (List (List ℕ)) := ck3W% 21 16100 (midW mB 21 6 LB21 (pk3b 21 16100))
theorem MB21c : midW mB 21 6 LB21 (fun R => bN (eq3 R MB21)) = 1 := by decide +kernel
theorem MB21a : At2w mB 21 MB21 := midW_lit (j := 6) (n := 6) (V := LB21) okB (by decide) (Eq.refl 12) LB21a MB21c
noncomputable def NB21 : List (List (List ℕ)) := ck3W% 21 16100 (run1 1 313 171 50 21 OP12 ON12 MB21 (pk3b 21 16100))
theorem NB21c : run1 1 313 171 50 21 OP12 ON12 MB21 (fun R => bN (eq3 R NB21)) = 1 := by decide +kernel
theorem NB21a : At1 mB 21 NB21 := r1_lit (V := MB21) okB (by decide) MB21a ot1.2 NB21c
theorem cB21 : run0 1 313 171 50 21 OP02 ON02 NB21 (cmp mB 21 50 48 47 2174485237 635350631 217095286) = 1 := by decide +kernel
theorem ldB21 : Ld mB 21 50 48 47 2174485237 635350631 217095286 := ld1 okB (by decide) (by decide) NB21a ot0.2 cB21
end PWE
