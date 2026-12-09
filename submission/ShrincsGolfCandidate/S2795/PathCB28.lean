import ShrincsGolfCandidate.S2795.PathCB28c
/-! Path tables: load 28, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace P512E
theorem NB28c : run1 1 313 171 50 28 OP12 ON12 MB28 (fun R => bN (eq3 R NB28)) = 1 := by decide +kernel
theorem NB28a : At1 mB 28 NB28 := r1_lit (V := MB28) okB (by decide) MB28a ot1.2 NB28c
theorem cB28 : run0 1 313 171 50 28 OP02 ON02 NB28 (cmp mB 28 48 47 45 98432900488 23104617969 10747513450) = 1 := by decide +kernel
theorem ldB28 : Ld mB 28 48 47 45 98432900488 23104617969 10747513450 := ld1 okB (by decide) (by decide) NB28a ot0.2 cB28
end P512E
