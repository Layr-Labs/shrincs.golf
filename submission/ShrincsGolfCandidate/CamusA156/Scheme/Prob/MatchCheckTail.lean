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
theorem s0_1 : check 8 1324 6134 32448 3753 43 39=true:=by decide +kernel
theorem s0_2 : check 7 464 1323 25319 3468 39 39=true:=by decide +kernel
theorem s0_3 : check 6 212 463 25735 3227 39 39=true:=by decide +kernel
theorem s0_4 : check 5 114 211 30307 3088 41 39=true:=by decide +kernel
theorem s0_5 : check 4 69 113 38953 3062 46 39=true:=by decide +kernel
theorem s0_6 : check 4 59 68 32840 2830 43 39=true:=by decide +kernel
theorem s1_1 : check 8 1348 6329 33603 3746 43 44=true:=by decide +kernel
theorem s1_2 : check 8 662 1347 16340 3388 34 44=true:=by decide +kernel
theorem s1_3 : check 6 248 661 30731 3333 42 44=true:=by decide +kernel
theorem s1_4 : check 5 123 247 33200 3137 43 44=true:=by decide +kernel
theorem s1_5 : check 4 72 122 40954 3074 47 44=true:=by decide +kernel
theorem s1_6 : check 3 49 71 56492 3168 55 44=true:=by decide +kernel
theorem s1_7 : check 3 45 48 51160 3035 52 44=true:=by decide +kernel
theorem s2_1 : check 8 1406 6893 35396 3753 44 47=true:=by decide +kernel
theorem s2_2 : check 8 677 1405 16875 3388 34 47=true:=by decide +kernel
theorem s2_3 : check 6 252 676 31516 3332 42 47=true:=by decide +kernel
theorem s2_4 : check 5 125 251 33971 3136 43 47=true:=by decide +kernel
theorem s2_5 : check 4 74 124 42259 3085 48 47=true:=by decide +kernel
theorem s2_6 : check 4 64 73 36025 2867 44 47=true:=by decide +kernel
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
theorem s4_1 : check 8 1220 5220 28970 3752 41 31=true:=by decide +kernel
theorem s4_2 : check 8 622 1219 14621 3430 33 31=true:=by decide +kernel
theorem s4_3 : check 3 90 621 109243 3715 83 31=true:=by decide +kernel
theorem s4_4 : check 3 46 89 53260 3224 53 31=true:=by decide +kernel
end A156.MatchCheck
end
