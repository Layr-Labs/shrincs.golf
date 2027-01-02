-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.GuardedRoots
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 40000
section
set_option Elab.async false
set_option maxErrors 2
namespace A156.MatchCheck
theorem s0_1 : check 7 659 2869 36384 3649 50 40=true:=by decide +kernel
theorem s0_2 : check 6 246 658 30265 3338 47 40=true:=by decide +kernel
theorem s0_3 : check 5 121 245 32495 3132 48 40=true:=by decide +kernel
theorem s0_4 : check 4 70 120 39612 3069 52 40=true:=by decide +kernel
theorem s0_5 : check 4 60 69 33496 2826 49 40=true:=by decide +kernel
theorem s0_6 : check 3 45 59 51416 3072 58 40=true:=by decide +kernel
theorem s1_1 : check 7 678 3012 38300 3642 51 46=true:=by decide +kernel
theorem s1_2 : check 6 252 677 31562 3330 48 46=true:=by decide +kernel
theorem s1_3 : check 5 124 251 33645 3131 49 46=true:=by decide +kernel
theorem s1_4 : check 4 73 123 41620 3074 53 46=true:=by decide +kernel
theorem s1_5 : check 3 50 72 57464 3155 61 46=true:=by decide +kernel
theorem s1_6 : check 2 38 49 84959 3341 74 46=true:=by decide +kernel
theorem s1_7 : check 4 54 37 29741 2519 47 46=true:=by decide +kernel
theorem s2_1 : check 7 749 3713 42869 3676 53 51=true:=by decide +kernel
theorem s2_2 : check 6 265 748 33635 3351 49 52=true:=by decide +kernel
theorem s2_3 : check 5 129 264 35438 3140 50 51=true:=by decide +kernel
theorem s2_4 : check 4 76 128 43564 3088 54 51=true:=by decide +kernel
theorem s2_5 : check 3 52 75 59771 3175 62 51=true:=by decide +kernel
theorem s2_6 : check 4 60 51 33470 2683 49 51=true:=by decide +kernel
theorem s3_1 : check 8 1492 7182 44464 3642 66 140=true:=by decide +kernel
theorem s3_1_two : check 8 1490 7182 44464 3642 66 100=true:=by decide +kernel
theorem s3_2 : check 7 543 1491 35658 3319 61 140=true:=by decide +kernel
theorem s3_2_two : check 7 541 1491 35658 3319 61 100=true:=by decide +kernel
theorem s3_3 : check 6 274 542 38639 3129 63 140=true:=by decide +kernel
theorem s3_3_two : check 6 272 542 38639 3129 63 100=true:=by decide +kernel
theorem s3_4 : check 4 134 273 78624 3381 87 140=true:=by decide +kernel
theorem s3_4_two : check 4 132 273 78624 3381 87 100=true:=by decide +kernel
theorem s3_5 : check 4 115 133 65593 3172 80 140=true:=by decide +kernel
theorem s3_5_two : check 4 113 133 65593 3172 80 100=true:=by decide +kernel
theorem s3_6 : check 4 112 114 63473 3123 78 140=true:=by decide +kernel
theorem s3_6_two : check 4 110 114 63473 3123 78 100=true:=by decide +kernel
theorem s4_1 : check 7 617 2511 33443 3635 49 36=true:=by decide +kernel
theorem s4_2 : check 8 465 616 11103 3158 38 36=true:=by decide +kernel
theorem s4_3 : check 4 111 464 64270 3518 64 36=true:=by decide +kernel
theorem s4_4 : check 4 67 110 37683 3036 51 36=true:=by decide +kernel
end A156.MatchCheck
end

