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
theorem s0_1 : check 8 1260 5513 31087 3730 58 40=true:=by decide +kernel
theorem s0_2 : check 8 639 1259 15580 3384 47 40=true:=by decide +kernel
theorem s0_3 : check 6 242 638 29589 3334 57 40=true:=by decide +kernel
theorem s0_4 : check 5 120 241 32180 3126 58 40=true:=by decide +kernel
theorem s0_5 : check 4 70 119 39628 3065 63 40=true:=by decide +kernel
theorem s0_6 : check 4 60 69 33496 2826 59 40=true:=by decide +kernel
theorem s1_1 : check 9 1837 5859 20705 3700 51 46=true:=by decide +kernel
theorem s1_2 : check 7 542 1836 30539 3526 57 46=true:=by decide +kernel
theorem s1_3 : check 6 230 541 28740 3252 56 46=true:=by decide +kernel
theorem s1_4 : check 5 120 229 32507 3094 59 46=true:=by decide +kernel
theorem s1_5 : check 4 73 119 41649 3060 65 46=true:=by decide +kernel
theorem s1_6 : check 4 63 72 35399 2844 61 46=true:=by decide +kernel
theorem s1_7 : check 3 48 62 54863 3101 73 46=true:=by decide +kernel
theorem s2_1 : check 8 1370 6501 34908 3734 60 51=true:=by decide +kernel
theorem s2_2 : check 8 672 1369 16981 3359 48 51=true:=by decide +kernel
theorem s2_3 : check 6 253 671 32006 3317 58 51=true:=by decide +kernel
theorem s2_4 : check 5 127 252 34875 3121 60 52=true:=by decide +kernel
theorem s2_5 : check 5 101 126 27369 2813 55 51=true:=by decide +kernel
theorem s2_6 : check 4 71 100 40425 2988 64 51=true:=by decide +kernel
theorem s3_1 : check 6 492 2573 70878 3604 83 140=true:=by decide +kernel
theorem s3_1_two : check 6 490 2573 70878 3604 83 100=true:=by decide +kernel
theorem s3_2 : check 5 200 491 59092 3318 76 140=true:=by decide +kernel
theorem s3_2_two : check 5 198 491 59092 3318 76 100=true:=by decide +kernel
theorem s3_3 : check 3 105 199 119136 3552 111 140=true:=by decide +kernel
theorem s3_3_two : check 3 103 199 119136 3552 111 100=true:=by decide +kernel
theorem s3_4 : check 3 95 104 104861 3428 103 140=true:=by decide +kernel
theorem s3_4_two : check 3 93 104 104861 3428 103 100=true:=by decide +kernel
theorem s3_5 : check 3 94 94 103289 3408 102 140=true:=by decide +kernel
theorem s3_5_two : check 3 92 94 103289 3408 102 100=true:=by decide +kernel
theorem s3_6 : check 3 94 93 103254 3407 102 140=true:=by decide +kernel
theorem s3_6_two : check 3 92 93 103254 3407 102 100=true:=by decide +kernel
theorem s4_1 : check 9 1678 4902 18329 3702 49 36=true:=by decide +kernel
theorem s4_2 : check 8 723 1677 17401 3489 48 36=true:=by decide +kernel
theorem s4_3 : check 3 97 722 118820 3735 111 36=true:=by decide +kernel
theorem s4_4 : check 3 49 96 56964 3240 74 36=true:=by decide +kernel
end A156.MatchCheck
end
