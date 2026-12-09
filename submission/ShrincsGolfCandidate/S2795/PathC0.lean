import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cA0 : midW mA 0 12 (P512.init 0 mA.T) (fun V => run1 0 288 146 50 0 OP11 ON11 V fun V => run0 0 288 146 50 0 OP01 ON01 V (cmp mA 0 0 0 0 0 0 0)) = 1 := by decide +kernel
theorem ldA0 : Ld mA 0 0 0 0 0 0 0 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA0
theorem cB0 : midW mB 0 12 (P512.init 0 mB.T) (fun V => run1 1 313 171 50 0 OP12 ON12 V fun V => run0 1 313 171 50 0 OP02 ON02 V (cmp mB 0 0 0 0 0 0 0)) = 1 := by decide +kernel
theorem ldB0 : Ld mB 0 0 0 0 0 0 0 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB0
theorem cA1 : midW mA 1 12 (P512.init 1 mA.T) (fun V => run1 0 288 146 50 1 OP11 ON11 V fun V => run0 0 288 146 50 1 OP01 ON01 V (cmp mA 1 0 0 0 0 0 0)) = 1 := by decide +kernel
theorem ldA1 : Ld mA 1 0 0 0 0 0 0 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA1
theorem cB1 : midW mB 1 12 (P512.init 1 mB.T) (fun V => run1 1 313 171 50 1 OP12 ON12 V fun V => run0 1 313 171 50 1 OP02 ON02 V (cmp mB 1 0 0 0 1 1 1)) = 1 := by decide +kernel
theorem ldB1 : Ld mB 1 0 0 0 1 1 1 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB1
theorem cA2 : midW mA 2 12 (P512.init 2 mA.T) (fun V => run1 0 288 146 50 2 OP11 ON11 V fun V => run0 0 288 146 50 2 OP01 ON01 V (cmp mA 2 50 48 0 143 38 0)) = 1 := by decide +kernel
theorem ldA2 : Ld mA 2 50 48 0 143 38 0 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA2
theorem cB2 : midW mB 2 12 (P512.init 2 mB.T) (fun V => run1 1 313 171 50 2 OP12 ON12 V fun V => run0 1 313 171 50 2 OP02 ON02 V (cmp mB 2 50 48 0 329 117 75)) = 1 := by decide +kernel
theorem ldB2 : Ld mB 2 50 48 0 329 117 75 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB2
theorem cA3 : midW mA 3 12 (P512.init 3 mA.T) (fun V => run1 0 288 146 50 3 OP11 ON11 V fun V => run0 0 288 146 50 3 OP01 ON01 V (cmp mA 3 50 48 0 969 145 0)) = 1 := by decide +kernel
theorem ldA3 : Ld mA 3 50 48 0 969 145 0 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA3
theorem cB3 : midW mB 3 12 (P512.init 3 mB.T) (fun V => run1 1 313 171 50 3 OP12 ON12 V fun V => run0 1 313 171 50 3 OP02 ON02 V (cmp mB 3 50 48 0 2055 709 409)) = 1 := by decide +kernel
theorem ldB3 : Ld mB 3 50 48 0 2055 709 409 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB3
theorem cA4 : midW mA 4 12 (P512.init 4 mA.T) (fun V => run1 0 288 146 50 4 OP11 ON11 V fun V => run0 0 288 146 50 4 OP01 ON01 V (cmp mA 4 50 48 47 4471 539 125)) = 1 := by decide +kernel
theorem ldA4 : Ld mA 4 50 48 47 4471 539 125 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA4
theorem cB4 : midW mB 4 12 (P512.init 4 mB.T) (fun V => run1 1 313 171 50 4 OP12 ON12 V fun V => run0 1 313 171 50 4 OP02 ON02 V (cmp mB 4 50 48 47 8249 2804 837)) = 1 := by decide +kernel
theorem ldB4 : Ld mB 4 50 48 47 8249 2804 837 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB4
theorem cA5 : midW mA 5 12 (P512.init 5 mA.T) (fun V => run1 0 288 146 50 5 OP11 ON11 V fun V => run0 0 288 146 50 5 OP01 ON01 V (cmp mA 5 50 48 47 16484 1905 361)) = 1 := by decide +kernel
theorem ldA5 : Ld mA 5 50 48 47 16484 1905 361 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA5
theorem cB5 : midW mB 5 12 (P512.init 5 mB.T) (fun V => run1 1 313 171 50 5 OP12 ON12 V fun V => run0 1 313 171 50 5 OP02 ON02 V (cmp mB 5 50 48 47 26746 8976 2717)) = 1 := by decide +kernel
theorem ldB5 : Ld mB 5 50 48 47 26746 8976 2717 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB5
theorem cA6 : midW mA 6 12 (P512.init 6 mA.T) (fun V => run1 0 288 146 50 6 OP11 ON11 V fun V => run0 0 288 146 50 6 OP01 ON01 V (cmp mA 6 50 48 47 52238 5972 1083)) = 1 := by decide +kernel
theorem ldA6 : Ld mA 6 50 48 47 52238 5972 1083 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA6
theorem cB6 : midW mB 6 12 (P512.init 6 mB.T) (fun V => run1 1 313 171 50 6 OP12 ON12 V fun V => run0 1 313 171 50 6 OP02 ON02 V (cmp mB 6 50 48 47 76005 25218 7746)) = 1 := by decide +kernel
theorem ldB6 : Ld mB 6 50 48 47 76005 25218 7746 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB6
theorem cA7 : midW mA 7 12 (P512.init 7 mA.T) (fun V => run1 0 288 146 50 7 OP11 ON11 V fun V => run0 0 288 146 50 7 OP01 ON01 V (cmp mA 7 50 48 47 148493 16952 3078)) = 1 := by decide +kernel
theorem ldA7 : Ld mA 7 50 48 47 148493 16952 3078 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA7
theorem cB7 : midW mB 7 12 (P512.init 7 mB.T) (fun V => run1 1 313 171 50 7 OP12 ON12 V fun V => run0 1 313 171 50 7 OP02 ON02 V (cmp mB 7 50 48 47 196925 64660 20136)) = 1 := by decide +kernel
theorem ldB7 : Ld mB 7 50 48 47 196925 64660 20136 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB7
theorem cA8 : midW mA 8 12 (P512.init 8 mA.T) (fun V => run1 0 288 146 50 8 OP11 ON11 V fun V => run0 0 288 146 50 8 OP01 ON01 V (cmp mA 8 50 48 47 388640 44410 8161)) = 1 := by decide +kernel
theorem ldA8 : Ld mA 8 50 48 47 388640 44410 8161 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA8
theorem cB8 : midW mB 8 12 (P512.init 8 mB.T) (fun V => run1 1 313 171 50 8 OP12 ON12 V fun V => run0 1 313 171 50 8 OP02 ON02 V (cmp mB 8 50 48 47 475723 154749 48811)) = 1 := by decide +kernel
theorem ldB8 : Ld mB 8 50 48 47 475723 154749 48811 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB8
end P512E
