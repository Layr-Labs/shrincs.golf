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
theorem s0_1 : check 9 2083 7694 23075 3765 52 40=true:=by decide +kernel
theorem s0_2 : check 8 801 2082 19579 3528 50 40=true:=by decide +kernel
theorem s0_3 : check 8 524 800 12734 3229 45 40=true:=by decide +kernel
theorem s0_4 : check 6 223 523 27238 3264 55 40=true:=by decide +kernel
theorem s0_5 : check 4 86 222 49426 3296 70 40=true:=by decide +kernel
theorem s0_6 : check 4 63 85 35316 2922 60 40=true:=by decide +kernel
theorem s1_1 : check 9 2115 7893 23853 3752 53 46=true:=by decide +kernel
theorem s1_2 : check 8 812 2114 20296 3505 50 46=true:=by decide +kernel
theorem s1_3 : check 7 379 811 21157 3281 51 46=true:=by decide +kernel
theorem s1_4 : check 6 199 378 24693 3117 53 46=true:=by decide +kernel
theorem s1_5 : check 5 114 198 30799 3033 58 46=true:=by decide +kernel
theorem s1_6 : check 3 56 113 65448 3302 79 46=true:=by decide +kernel
theorem s1_7 : check 4 59 55 32893 2717 59 46=true:=by decide +kernel
theorem s2_1 : check 9 1996 6952 22790 3718 52 51=true:=by decide +kernel
theorem s2_2 : check 8 795 1995 20164 3471 50 51=true:=by decide +kernel
theorem s2_3 : check 7 379 794 21510 3252 51 51=true:=by decide +kernel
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
theorem s4_1 : check 9 1919 6503 21019 3749 51 36=true:=by decide +kernel
theorem s4_2 : check 9 1085 1918 11808 3490 44 36=true:=by decide +kernel
theorem s4_3 : check 4 157 1084 92137 3702 95 36=true:=by decide +kernel
theorem s4_4 : check 4 75 156 42548 3174 65 36=true:=by decide +kernel
end A156.MatchCheck
end

