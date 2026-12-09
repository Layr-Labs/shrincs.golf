import ShrincsGolfCandidate.S2795.PathCB27a
/-! Path tables: load 27, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace P512E
noncomputable def NB27 : List (List (List ℕ)) := ck3% 27 16100 (run1 1 313 171 50 27 OP12 ON12 MB27 (pk3b 27 16100))
theorem NB27c : run1 1 313 171 50 27 OP12 ON12 MB27 (fun R => bN (eq3 R NB27)) = 1 := by decide +kernel
theorem NB27a : At1 mB 27 NB27 := r1_lit (V := MB27) okB (by decide) MB27a ot1.2 NB27c
theorem cB27 : run0 1 313 171 50 27 OP02 ON02 NB27 (cmp mB 27 48 47 45 63369825650 14823587865 6821923052) = 1 := by decide +kernel
theorem ldB27 : Ld mB 27 48 47 45 63369825650 14823587865 6821923052 := ld1 okB (by decide) (by decide) NB27a ot0.2 cB27
end P512E
