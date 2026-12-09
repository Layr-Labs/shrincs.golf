import ShrincsGolfCandidate.S2795.PathCB26a
/-! Path tables: load 26, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace P512E
noncomputable def NB26 : List (List (List ℕ)) := ck3% 26 16100 (run1 1 313 171 50 26 OP12 ON12 MB26 (pk3b 26 16100))
theorem NB26c : run1 1 313 171 50 26 OP12 ON12 MB26 (fun R => bN (eq3 R NB26)) = 1 := by decide +kernel
theorem NB26a : At1 mB 26 NB26 := r1_lit (V := MB26) okB (by decide) MB26a ot1.2 NB26c
theorem cB26 : run0 1 313 171 50 26 OP02 ON02 NB26 (cmp mB 26 48 47 45 40344664532 9407710034 4283198862) = 1 := by decide +kernel
theorem ldB26 : Ld mB 26 48 47 45 40344664532 9407710034 4283198862 := ld1 okB (by decide) (by decide) NB26a ot0.2 cB26
end P512E
