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
theorem s0_1 : check 8 1111 4216 27384 3681 14 40=true:=by decide +kernel
theorem s0_2 : check 7 430 1110 23595 3408 12 40=true:=by decide +kernel
theorem s0_3 : check 6 206 429 25139 3189 13 40=true:=by decide +kernel
theorem s0_4 : check 5 113 205 30183 3061 15 40=true:=by decide +kernel
theorem s0_5 : check 4 69 112 38981 3053 46 40=true:=by decide +kernel
theorem s0_6 : check 4 60 68 33480 2845 43 40=true:=by decide +kernel
theorem s1_1 : check 8 1120 4253 28046 3669 40 46=true:=by decide +kernel
theorem s1_2 : check 7 435 1119 24292 3391 38 46=true:=by decide +kernel
theorem s1_3 : check 6 210 434 26060 3175 39 46=true:=by decide +kernel
theorem s1_4 : check 5 117 209 31642 3066 42 46=true:=by decide +kernel
theorem s1_5 : check 4 72 116 41004 3056 47 46=true:=by decide +kernel
theorem s1_6 : check 3 50 71 57652 3175 56 46=true:=by decide +kernel
theorem s1_7 : check 3 46 49 52300 3044 53 46=true:=by decide +kernel
theorem s2_1 : check 8 1182 4744 31130 3650 16 51=true:=by decide +kernel
theorem s2_2 : check 7 449 1181 26624 3315 12 51=true:=by decide +kernel
theorem s2_3 : check 6 215 448 27034 3160 14 51=true:=by decide +kernel
theorem s2_4 : check 5 120 214 32787 3063 43 51=true:=by decide +kernel
theorem s2_5 : check 4 75 119 42929 3070 48 51=true:=by decide +kernel
theorem s2_6 : check 4 66 74 37283 2874 45 51=true:=by decide +kernel
theorem s3_1 : check 6 492 2573 70832 3605 63 140=true:=by decide +kernel
theorem s3_1_two : check 6 490 2573 70832 3605 63 100=true:=by decide +kernel
theorem s3_2 : check 5 200 491 59083 3320 57 140=true:=by decide +kernel
theorem s3_2_two : check 5 198 491 59083 3320 57 100=true:=by decide +kernel
theorem s3_3 : check 3 105 199 119467 3558 88 140=true:=by decide +kernel
theorem s3_3_two : check 3 103 199 119467 3558 88 100=true:=by decide +kernel
theorem s3_4 : check 3 95 104 105033 3433 81 140=true:=by decide +kernel
theorem s3_4_two : check 3 93 104 105033 3433 81 100=true:=by decide +kernel
theorem s3_5 : check 3 94 94 103552 3416 80 140=true:=by decide +kernel
theorem s3_5_two : check 3 92 94 103552 3416 80 100=true:=by decide +kernel
theorem s3_6 : check 3 94 93 103552 3416 80 140=true:=by decide +kernel
theorem s3_6_two : check 3 92 93 103552 3416 80 100=true:=by decide +kernel
theorem s4_1 : check 8 1201 5010 29086 3729 41 36=true:=by decide +kernel
theorem s4_2 : check 8 622 1200 14910 3395 33 36=true:=by decide +kernel
theorem s4_3 : check 3 92 621 112343 3713 84 36=true:=by decide +kernel
theorem s4_4 : check 3 48 91 55691 3224 55 36=true:=by decide +kernel
end A156.MatchCheck
end
