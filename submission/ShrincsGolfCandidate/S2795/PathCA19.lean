import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def MA19 : List (List (List ℕ)) := ck3% 19 14500 (midW mA 19 12 (P512.init 19 mA.T) (pk3b 19 14500))
theorem MA19c : midW mA 19 12 (P512.init 19 mA.T) (fun R => bN (eq3 R MA19)) = 1 := by decide +kernel
theorem MA19a : At2w mA 19 MA19 := midW_lit (j := 0) (n := 12) (V := P512.init 19 mA.T) okA (by decide) (Eq.refl 12) (at2_0 okA) MA19c
theorem cA19 : run1 0 288 146 50 19 OP11 ON11 MA19 (fun V => run0 0 288 146 50 19 OP01 ON01 V (cmp mA 19 49 48 47 808547167 112853999 23744082)) = 1 := by decide +kernel
theorem ldA19 : Ld mA 19 49 48 47 808547167 112853999 23744082 := ld2 okA (by decide) (by decide) MA19a ot1.1 ot0.1 cA19
end P512E
