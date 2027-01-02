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
theorem s0_1 : check 8 1111 4240 26979 3696 40 37=true:=by decide +kernel
theorem s0_2 : check 7 428 1110 23143 3426 38 37=true:=by decide +kernel
theorem s0_3 : check 6 204 427 24559 3205 38 37=true:=by decide +kernel
theorem s0_4 : check 5 112 203 29601 3083 41 37=true:=by decide +kernel
theorem s0_5 : check 4 68 111 38254 3062 46 37=true:=by decide +kernel
theorem s0_6 : check 4 59 67 32784 2856 43 37=true:=by decide +kernel
theorem s1_1 : check 8 1129 4356 27905 3685 40 42=true:=by decide +kernel
theorem s1_2 : check 7 435 1128 23968 3410 38 42=true:=by decide +kernel
theorem s1_3 : check 6 209 434 25611 3195 39 42=true:=by decide +kernel
theorem s1_4 : check 5 115 208 30815 3075 42 42=true:=by decide +kernel
theorem s1_5 : check 4 70 114 39661 3054 46 42=true:=by decide +kernel
theorem s1_6 : check 3 48 69 55342 3160 55 42=true:=by decide +kernel
theorem s1_7 : check 3 44 47 50032 3025 52 42=true:=by decide +kernel
theorem s2_1 : check 8 1204 4958 30266 3696 41 47=true:=by decide +kernel
theorem s2_2 : check 7 450 1203 25218 3411 39 47=true:=by decide +kernel
theorem s2_3 : check 6 214 449 26639 3188 39 47=true:=by decide +kernel
theorem s2_4 : check 5 118 213 31982 3070 42 47=true:=by decide +kernel
theorem s2_5 : check 4 73 117 41628 3067 47 47=true:=by decide +kernel
theorem s2_6 : check 4 64 72 36018 2867 44 47=true:=by decide +kernel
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
theorem s4_1 : check 9 1460 3675 15647 3670 34 31=true:=by decide +kernel
theorem s4_2 : check 7 479 1459 25296 3529 39 31=true:=by decide +kernel
theorem s4_3 : check 3 81 478 97857 3666 77 31=true:=by decide +kernel
theorem s4_4 : check 3 45 80 51985 3197 53 31=true:=by decide +kernel
end A156.MatchCheck
end
