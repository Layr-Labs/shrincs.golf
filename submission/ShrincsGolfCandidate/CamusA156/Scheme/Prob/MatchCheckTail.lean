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
theorem s0_1 : check 8 1325 6141 32470 3754 43 39=true:=by decide +kernel
theorem s0_2 : check 7 464 1324 25319 3468 39 39=true:=by decide +kernel
theorem s0_3 : check 6 212 463 25738 3227 39 39=true:=by decide +kernel
theorem s0_4 : check 5 114 211 30302 3088 41 39=true:=by decide +kernel
theorem s0_5 : check 4 69 113 38947 3062 46 39=true:=by decide +kernel
theorem s0_6 : check 4 60 68 33458 2858 43 39=true:=by decide +kernel
theorem s1_1 : check 8 1356 6406 33804 3748 43 44=true:=by decide +kernel
theorem s1_2 : check 7 472 1355 26228 3456 39 44=true:=by decide +kernel
theorem s1_3 : check 6 216 471 26663 3214 39 44=true:=by decide +kernel
theorem s1_4 : check 5 117 215 31516 3080 42 44=true:=by decide +kernel
theorem s1_5 : check 4 72 116 40947 3074 47 44=true:=by decide +kernel
theorem s1_6 : check 3 49 71 56502 3168 55 44=true:=by decide +kernel
theorem s1_7 : check 3 45 48 51172 3035 52 44=true:=by decide +kernel
theorem s2_1 : check 8 1414 6979 35610 3755 44 47=true:=by decide +kernel
theorem s2_2 : check 7 483 1413 27104 3458 40 47=true:=by decide +kernel
theorem s2_3 : check 6 220 482 27405 3215 40 47=true:=by decide +kernel
theorem s2_4 : check 5 119 219 32272 3080 42 47=true:=by decide +kernel
theorem s2_5 : check 4 73 118 41628 3067 47 47=true:=by decide +kernel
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
theorem s4_1 : check 8 1227 5284 29137 3754 41 31=true:=by decide +kernel
theorem s4_2 : check 8 624 1226 14671 3432 33 31=true:=by decide +kernel
theorem s4_3 : check 3 90 623 109261 3715 83 31=true:=by decide +kernel
theorem s4_4 : check 3 46 89 53271 3224 53 31=true:=by decide +kernel
end A156.MatchCheck
end
