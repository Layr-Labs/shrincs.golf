import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def MA20 : List (List (List ℕ)) := ck3% 20 14500 (midW mA 20 12 (P512.init 20 mA.T) (pk3b 20 14500))
theorem MA20c : midW mA 20 12 (P512.init 20 mA.T) (fun R => bN (eq3 R MA20)) = 1 := by decide +kernel
theorem MA20a : At2w mA 20 MA20 := midW_lit (j := 0) (n := 12) (V := P512.init 20 mA.T) okA (by decide) (Eq.refl 12) (at2_0 okA) MA20c
theorem cA20 : run1 0 288 146 50 20 OP11 ON11 MA20 (fun V => run0 0 288 146 50 20 OP01 ON01 V (cmp mA 20 49 48 46 1420157533 198442431 33823138)) = 1 := by decide +kernel
theorem ldA20 : Ld mA 20 49 48 46 1420157533 198442431 33823138 := ld2 okA (by decide) (by decide) MA20a ot1.1 ot0.1 cA20
end P512E
