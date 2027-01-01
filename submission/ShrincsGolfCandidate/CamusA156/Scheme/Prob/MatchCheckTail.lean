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
theorem s0_1 : check 9 2132 8076 23658 3771 53 40=true:=by decide +kernel
theorem s0_2 : check 8 810 2131 19835 3532 50 40=true:=by decide +kernel
theorem s0_3 : check 7 375 809 20532 3305 50 40=true:=by decide +kernel
theorem s0_4 : check 6 195 374 23744 3136 53 40=true:=by decide +kernel
theorem s0_5 : check 4 82 194 46967 3250 68 40=true:=by decide +kernel
theorem s0_6 : check 4 63 81 35356 2899 61 40=true:=by decide +kernel
theorem s1_1 : check 9 2153 8193 24309 3757 53 46=true:=by decide +kernel
theorem s1_2 : check 8 818 2152 20393 3513 50 46=true:=by decide +kernel
theorem s1_3 : check 7 380 817 21192 3285 51 46=true:=by decide +kernel
theorem s1_4 : check 6 199 379 24672 3119 53 46=true:=by decide +kernel
theorem s1_5 : check 5 114 198 30799 3033 58 46=true:=by decide +kernel
theorem s1_6 : check 3 56 113 65448 3302 79 46=true:=by decide +kernel
theorem s1_7 : check 4 59 55 32893 2717 59 46=true:=by decide +kernel
theorem s2_1 : check 9 2008 7043 22890 3722 52 51=true:=by decide +kernel
theorem s2_2 : check 8 797 2007 20209 3473 50 51=true:=by decide +kernel
theorem s2_3 : check 7 379 796 21474 3255 51 51=true:=by decide +kernel
theorem s2_4 : check 6 202 378 25458 3098 54 51=true:=by decide +kernel
theorem s2_5 : check 5 117 201 31940 3029 58 51=true:=by decide +kernel
theorem s2_6 : check 4 74 116 42311 3049 65 51=true:=by decide +kernel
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
theorem s4_1 : check 9 1953 6751 21354 3757 51 36=true:=by decide +kernel
theorem s4_2 : check 8 775 1952 18701 3527 49 36=true:=by decide +kernel
theorem s4_3 : check 4 136 774 79292 3637 88 36=true:=by decide +kernel
theorem s4_4 : check 4 71 135 40059 3120 64 36=true:=by decide +kernel
end A156.MatchCheck
end

