import ShrincsGolfCandidate.Bgs4.Ext2899.Ext16.GTFlat2899

/-!
# EXT-16 · `GTXC1_2899`: per-load kernel certificates `XCv q`, `q = 1..35`

`XCv q = expShifted (binomRowUb8 q) (vecX q 7) 0` (EXT-4's clamped DP on the guard-top terminal vector `v0X`), one
`decide +kernel` per declaration, as EXT-4's `OccCert*_D180`. Values: `py/gt_mirror.py`.
No `sorry`, no `admit`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.Ext16

theorem XCv_1 : XCv 1 = 37 := by decide +kernel
theorem XCv_2 : XCv 2 = 1431031 := by decide +kernel
theorem XCv_3 : XCv 3 = 26437042 := by decide +kernel
theorem XCv_4 : XCv 4 = 224915994 := by decide +kernel
theorem XCv_5 : XCv 5 = 1273888043 := by decide +kernel
theorem XCv_6 : XCv 6 = 5561251115 := by decide +kernel
theorem XCv_7 : XCv 7 = 20196294876 := by decide +kernel
theorem XCv_8 : XCv 8 = 63865137518 := by decide +kernel
theorem XCv_9 : XCv 9 = 181182547401 := by decide +kernel
theorem XCv_10 : XCv 10 = 470804303991 := by decide +kernel
theorem XCv_11 : XCv 11 = 1137592728561 := by decide +kernel
theorem XCv_12 : XCv 12 = 2585152747739 := by decide +kernel
theorem XCv_13 : XCv 13 = 5573837564276 := by decide +kernel
theorem XCv_14 : XCv 14 = 11481849048213 := by decide +kernel
theorem XCv_15 : XCv 15 = 22724606485225 := by decide +kernel
theorem XCv_16 : XCv 16 = 43411793583187 := by decide +kernel
theorem XCv_17 : XCv 17 = 80354622818936 := by decide +kernel
theorem XCv_18 : XCv 18 = 144580871002184 := by decide +kernel
theorem XCv_19 : XCv 19 = 253576318506874 := by decide +kernel
theorem XCv_20 : XCv 20 = 434554354417561 := by decide +kernel
theorem XCv_21 : XCv 21 = 729169433917634 := by decide +kernel
theorem XCv_22 : XCv 22 = 1200247676962893 := by decide +kernel
theorem XCv_23 : XCv 23 = 1941328162928083 := by decide +kernel
theorem XCv_24 : XCv 24 = 3090119164495889 := by decide +kernel
theorem XCv_25 : XCv 25 = 4847414750238167 := by decide +kernel
theorem XCv_26 : XCv 26 = 7503645797208938 := by decide +kernel
theorem XCv_27 : XCv 27 = 11476134927278238 := by decide +kernel
theorem XCv_28 : XCv 28 = 17361396002610891 := by decide +kernel
theorem XCv_29 : XCv 29 = 26008611800798880 := by decide +kernel
theorem XCv_30 : XCv 30 = 38622931244780251 := by decide +kernel
theorem XCv_31 : XCv 31 = 56910700047617355 := by decide +kernel
theorem XCv_32 : XCv 32 = 83283494149153941 := by decide +kernel
theorem XCv_33 : XCv 33 = 121144262475113356 := by decide +kernel
theorem XCv_34 : XCv 34 = 175287495567238407 := by decide +kernel
theorem XCv_35 : XCv 35 = 252456715669056152 := by decide +kernel

end ShrincsGolfCandidate.Bgs4.Ext2899.Ext16
