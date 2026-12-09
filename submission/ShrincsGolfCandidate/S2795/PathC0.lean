import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
/-! Path tables: loads 0 to 16. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace P512E
theorem cA0 : midW mA 0 12 (P512.init 0 mA.T) (fun V => run1 0 288 146 50 0 OP11 ON11 V fun V => run0 0 288 146 50 0 OP01 ON01 V (cmp mA 0 0 0 0 0 0 0)) = 1 := by decide +kernel
theorem ldA0 : Ld mA 0 0 0 0 0 0 0 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA0
theorem cB0 : midW mB 0 12 (P512.init 0 mB.T) (fun V => run1 1 313 171 50 0 OP12 ON12 V fun V => run0 1 313 171 50 0 OP02 ON02 V (cmp mB 0 0 0 0 0 0 0)) = 1 := by decide +kernel
theorem ldB0 : Ld mB 0 0 0 0 0 0 0 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB0
theorem cA1 : midW mA 1 12 (P512.init 1 mA.T) (fun V => run1 0 288 146 50 1 OP11 ON11 V fun V => run0 0 288 146 50 1 OP01 ON01 V (cmp mA 1 0 0 0 0 0 0)) = 1 := by decide +kernel
theorem ldA1 : Ld mA 1 0 0 0 0 0 0 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA1
theorem cB1 : midW mB 1 12 (P512.init 1 mB.T) (fun V => run1 1 313 171 50 1 OP12 ON12 V fun V => run0 1 313 171 50 1 OP02 ON02 V (cmp mB 1 0 0 0 1 1 1)) = 1 := by decide +kernel
theorem ldB1 : Ld mB 1 0 0 0 1 1 1 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB1
theorem cA2 : midW mA 2 12 (P512.init 2 mA.T) (fun V => run1 0 288 146 50 2 OP11 ON11 V fun V => run0 0 288 146 50 2 OP01 ON01 V (cmp mA 2 48 46 45 142 95 91)) = 1 := by decide +kernel
theorem ldA2 : Ld mA 2 48 46 45 142 95 91 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA2
theorem cB2 : midW mB 2 12 (P512.init 2 mB.T) (fun V => run1 1 313 171 50 2 OP12 ON12 V fun V => run0 1 313 171 50 2 OP02 ON02 V (cmp mB 2 48 46 45 284 97 31)) = 1 := by decide +kernel
theorem ldB2 : Ld mB 2 48 46 45 284 97 31 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB2
theorem cA3 : midW mA 3 12 (P512.init 3 mA.T) (fun V => run1 0 288 146 50 3 OP11 ON11 V fun V => run0 0 288 146 50 3 OP01 ON01 V (cmp mA 3 48 46 45 547 132 97)) = 1 := by decide +kernel
theorem ldA3 : Ld mA 3 48 46 45 547 132 97 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA3
theorem cB3 : midW mB 3 12 (P512.init 3 mB.T) (fun V => run1 1 313 171 50 3 OP12 ON12 V fun V => run0 1 313 171 50 3 OP02 ON02 V (cmp mB 3 48 46 45 1870 603 174)) = 1 := by decide +kernel
theorem ldB3 : Ld mB 3 48 46 45 1870 603 174 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB3
theorem cA4 : midW mA 4 12 (P512.init 4 mA.T) (fun V => run1 0 288 146 50 4 OP11 ON11 V fun V => run0 0 288 146 50 4 OP01 ON01 V (cmp mA 4 48 46 45 2441 311 124)) = 1 := by decide +kernel
theorem ldA4 : Ld mA 4 48 46 45 2441 311 124 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA4
theorem cB4 : midW mB 4 12 (P512.init 4 mB.T) (fun V => run1 1 313 171 50 4 OP12 ON12 V fun V => run0 1 313 171 50 4 OP02 ON02 V (cmp mB 4 48 46 45 7959 2517 724)) = 1 := by decide +kernel
theorem ldB4 : Ld mB 4 48 46 45 7959 2517 724 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB4
theorem cA5 : midW mA 5 12 (P512.init 5 mA.T) (fun V => run1 0 288 146 50 5 OP11 ON11 V fun V => run0 0 288 146 50 5 OP01 ON01 V (cmp mA 5 48 47 45 9327 1394 228)) = 1 := by decide +kernel
theorem ldA5 : Ld mA 5 48 47 45 9327 1394 228 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA5
theorem cB5 : midW mB 5 12 (P512.init 5 mB.T) (fun V => run1 1 313 171 50 5 OP12 ON12 V fun V => run0 1 313 171 50 5 OP02 ON02 V (cmp mB 5 48 47 45 27279 7182 2477)) = 1 := by decide +kernel
theorem ldB5 : Ld mB 5 48 47 45 27279 7182 2477 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB5
theorem cA6 : midW mA 6 12 (P512.init 6 mA.T) (fun V => run1 0 288 146 50 6 OP11 ON11 V fun V => run0 0 288 146 50 6 OP01 ON01 V (cmp mA 6 48 47 45 30742 4370 570)) = 1 := by decide +kernel
theorem ldA6 : Ld mA 6 48 47 45 30742 4370 570 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA6
theorem cB6 : midW mB 6 12 (P512.init 6 mB.T) (fun V => run1 1 313 171 50 6 OP12 ON12 V fun V => run0 1 313 171 50 6 OP02 ON02 V (cmp mB 6 48 47 45 81659 21025 7427)) = 1 := by decide +kernel
theorem ldB6 : Ld mB 6 48 47 45 81659 21025 7427 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB6
theorem cA7 : midW mA 7 12 (P512.init 7 mA.T) (fun V => run1 0 288 146 50 7 OP11 ON11 V fun V => run0 0 288 146 50 7 OP01 ON01 V (cmp mA 7 48 47 45 90485 12610 1564)) = 1 := by decide +kernel
theorem ldA7 : Ld mA 7 48 47 45 90485 12610 1564 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA7
theorem cB7 : midW mB 7 12 (P512.init 7 mB.T) (fun V => run1 1 313 171 50 7 OP12 ON12 V fun V => run0 1 313 171 50 7 OP02 ON02 V (cmp mB 7 48 47 45 222192 56115 20242)) = 1 := by decide +kernel
theorem ldB7 : Ld mB 7 48 47 45 222192 56115 20242 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB7
theorem cA8 : midW mA 8 12 (P512.init 8 mA.T) (fun V => run1 0 288 146 50 8 OP11 ON11 V fun V => run0 0 288 146 50 8 OP01 ON01 V (cmp mA 8 48 47 45 244107 33670 4212)) = 1 := by decide +kernel
theorem ldA8 : Ld mA 8 48 47 45 244107 33670 4212 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA8
theorem cB8 : midW mB 8 12 (P512.init 8 mB.T) (fun V => run1 1 313 171 50 8 OP12 ON12 V fun V => run0 1 313 171 50 8 OP02 ON02 V (cmp mB 8 48 47 45 562166 139609 51302)) = 1 := by decide +kernel
theorem ldB8 : Ld mB 8 48 47 45 562166 139609 51302 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB8
theorem cA9 : midW mA 9 12 (P512.init 9 mA.T) (fun V => run1 0 288 146 50 9 OP11 ON11 V fun V => run0 0 288 146 50 9 OP01 ON01 V (cmp mA 9 48 47 45 614495 84202 10798)) = 1 := by decide +kernel
theorem ldA9 : Ld mA 9 48 47 45 614495 84202 10798 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA9
theorem cB9 : midW mB 9 12 (P512.init 9 mB.T) (fun V => run1 1 313 171 50 9 OP12 ON12 V fun V => run0 1 313 171 50 9 OP02 ON02 V (cmp mB 9 48 47 45 1341607 328345 122662)) = 1 := by decide +kernel
theorem ldB9 : Ld mB 9 48 47 45 1341607 328345 122662 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB9
theorem cA10 : midW mA 10 12 (P512.init 10 mA.T) (fun V => run1 0 288 146 50 10 OP11 ON11 V fun V => run0 0 288 146 50 10 OP01 ON01 V (cmp mA 10 48 47 45 1461601 199319 26280)) = 1 := by decide +kernel
theorem ldA10 : Ld mA 10 48 47 45 1461601 199319 26280 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA10
theorem cB10 : midW mB 10 12 (P512.init 10 mB.T) (fun V => run1 1 313 171 50 10 OP12 ON12 V fun V => run0 1 313 171 50 10 OP02 ON02 V (cmp mB 10 48 47 45 3049403 736973 279456)) = 1 := by decide +kernel
theorem ldB10 : Ld mB 10 48 47 45 3049403 736973 279456 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB10
theorem cA11 : midW mA 11 12 (P512.init 11 mA.T) (fun V => run1 0 288 146 50 11 OP11 ON11 V fun V => run0 0 288 146 50 11 OP01 ON01 V (cmp mA 11 48 47 45 3314631 450354 61003)) = 1 := by decide +kernel
theorem ldA11 : Ld mA 11 48 47 45 3314631 450354 61003 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA11
theorem cB11 : midW mB 11 12 (P512.init 11 mB.T) (fun V => run1 1 313 171 50 11 OP12 ON12 V fun V => run0 1 313 171 50 11 OP02 ON02 V (cmp mB 11 48 47 45 6647325 1589362 611030)) = 1 := by decide +kernel
theorem ldB11 : Ld mB 11 48 47 45 6647325 1589362 611030 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB11
theorem cA12 : midW mA 12 12 (P512.init 12 mA.T) (fun V => run1 0 288 146 50 12 OP11 ON11 V fun V => run0 0 288 146 50 12 OP01 ON01 V (cmp mA 12 48 47 45 7215454 977558 135797)) = 1 := by decide +kernel
theorem ldA12 : Ld mA 12 48 47 45 7215454 977558 135797 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA12
theorem cB12 : midW mB 12 12 (P512.init 12 mB.T) (fun V => run1 1 313 171 50 12 OP12 ON12 V fun V => run0 1 313 171 50 12 OP02 ON02 V (cmp mB 12 48 47 45 13969607 3310107 1289106)) = 1 := by decide +kernel
theorem ldB12 : Ld mB 12 48 47 45 13969607 3310107 1289106 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB12
theorem cA13 : midW mA 13 12 (P512.init 13 mA.T) (fun V => run1 0 288 146 50 13 OP11 ON11 V fun V => run0 0 288 146 50 13 OP01 ON01 V (cmp mA 13 48 47 45 15155184 2048818 291336)) = 1 := by decide +kernel
theorem ldA13 : Ld mA 13 48 47 45 15155184 2048818 291336 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA13
theorem cB13 : midW mB 13 12 (P512.init 13 mB.T) (fun V => run1 1 313 171 50 13 OP12 ON12 V fun V => run0 1 313 171 50 13 OP02 ON02 V (cmp mB 13 48 47 45 28417855 6683592 2635084)) = 1 := by decide +kernel
theorem ldB13 : Ld mB 13 48 47 45 28417855 6683592 2635084 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB13
theorem cA14 : midW mA 14 12 (P512.init 14 mA.T) (fun V => run1 0 288 146 50 14 OP11 ON11 V fun V => run0 0 288 146 50 14 OP01 ON01 V (cmp mA 14 48 47 45 30838898 4162696 604878)) = 1 := by decide +kernel
theorem ldA14 : Ld mA 14 48 47 45 30838898 4162696 604878 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA14
theorem cB14 : midW mB 14 12 (P512.init 14 mB.T) (fun V => run1 1 313 171 50 14 OP12 ON12 V fun V => run0 1 313 171 50 14 OP02 ON02 V (cmp mB 14 48 47 45 56141952 13124545 5236183)) = 1 := by decide +kernel
theorem ldB14 : Ld mB 14 48 47 45 56141952 13124545 5236183 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB14
theorem cA15 : midW mA 15 12 (P512.init 15 mA.T) (fun V => run1 0 288 146 50 15 OP11 ON11 V fun V => run0 0 288 146 50 15 OP01 ON01 V (cmp mA 15 48 47 45 60996428 8225488 1219593)) = 1 := by decide +kernel
theorem ldA15 : Ld mA 15 48 47 45 60996428 8225488 1219593 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA15
theorem cB15 : midW mB 15 12 (P512.init 15 mB.T) (fun V => run1 1 313 171 50 15 OP12 ON12 V fun V => run0 1 313 171 50 15 OP02 ON02 V (cmp mB 15 48 47 45 108004856 25129064 10141847)) = 1 := by decide +kernel
theorem ldB15 : Ld mB 15 48 47 45 108004856 25129064 10141847 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB15
theorem cA16 : midW mA 16 12 (P512.init 16 mA.T) (fun V => run1 0 288 146 50 16 OP11 ON11 V fun V => run0 0 288 146 50 16 OP01 ON01 V (cmp mA 16 48 47 45 117585052 15849666 2394879)) = 1 := by decide +kernel
theorem ldA16 : Ld mA 16 48 47 45 117585052 15849666 2394879 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA16
theorem cB16 : midW mB 16 12 (P512.init 16 mB.T) (fun V => run1 1 313 171 50 16 OP12 ON12 V fun V => run0 1 313 171 50 16 OP02 ON02 V (cmp mB 16 48 47 45 202788659 47012700 19189839)) = 1 := by decide +kernel
theorem ldB16 : Ld mB 16 48 47 45 202788659 47012700 19189839 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB16
end P512E
