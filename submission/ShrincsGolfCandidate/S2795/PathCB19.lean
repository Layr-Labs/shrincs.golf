import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def MB19 : List (List (List ℕ)) := ck3% 19 16100 (midW mB 19 12 (P512.init 19 mB.T) (pk3b 19 16100))
theorem MB19c : midW mB 19 12 (P512.init 19 mB.T) (fun R => bN (eq3 R MB19)) = 1 := by decide +kernel
theorem MB19a : At2w mB 19 MB19 := midW_lit (j := 0) (n := 12) (V := P512.init 19 mB.T) okB (by decide) (Eq.refl 12) (at2_0 okB) MB19c
theorem cB19 : run1 1 313 171 50 19 OP12 ON12 MB19 (fun V => run0 1 313 171 50 19 OP02 ON02 V (cmp mB 19 49 48 47 904318425 216935603 76333008)) = 1 := by decide +kernel
theorem ldB19 : Ld mB 19 49 48 47 904318425 216935603 76333008 := ld2 okB (by decide) (by decide) MB19a ot1.2 ot0.2 cB19
end P512E
