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
theorem s0_1 : check 9 2126 8028 23593 3770 53 40=true:=by decide +kernel
theorem s0_2 : check 9 1141 2125 12558 3499 45 40=true:=by decide +kernel
theorem s0_3 : check 7 435 1140 23874 3416 53 40=true:=by decide +kernel
theorem s0_4 : check 6 207 434 25273 3193 54 40=true:=by decide +kernel
theorem s0_5 : check 6 155 206 18697 2874 49 40=true:=by decide +kernel
theorem s0_6 : check 4 76 154 43304 3166 66 40=true:=by decide +kernel
theorem s1_1 : check 9 2096 7747 23612 3750 53 46=true:=by decide +kernel
theorem s1_2 : check 9 1140 2095 12763 3466 45 46=true:=by decide +kernel
theorem s1_3 : check 7 439 1139 24632 3391 53 46=true:=by decide +kernel
theorem s1_4 : check 6 211 438 26247 3175 54 46=true:=by decide +kernel
theorem s1_5 : check 5 117 210 31734 3055 58 46=true:=by decide +kernel
theorem s1_6 : check 4 72 116 41010 3050 64 46=true:=by decide +kernel
theorem s1_7 : check 4 63 71 35399 2838 61 46=true:=by decide +kernel
theorem s2_1 : check 9 1981 6843 22600 3716 52 51=true:=by decide +kernel
theorem s2_2 : check 8 792 1980 20068 3470 50 51=true:=by decide +kernel
theorem s2_3 : check 7 378 791 21413 3253 51 51=true:=by decide +kernel
theorem s2_4 : check 7 280 377 15756 2946 47 51=true:=by decide +kernel
theorem s2_5 : check 5 132 279 36358 3160 61 51=true:=by decide +kernel
theorem s2_6 : check 4 77 131 44201 3097 66 51=true:=by decide +kernel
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
theorem s4_1 : check 9 1902 6383 20830 3746 51 36=true:=by decide +kernel
theorem s4_2 : check 9 1080 1901 11730 3491 44 36=true:=by decide +kernel
theorem s4_3 : check 4 156 1079 91286 3702 95 36=true:=by decide +kernel
theorem s4_4 : check 4 75 155 42568 3171 65 36=true:=by decide +kernel
end A156.MatchCheck
end

