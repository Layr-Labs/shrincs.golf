-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Rows.Grid.Batch
import ShrincsGolfCandidate.CamusA156.Rows.Grid.Snap

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

noncomputable section
namespace A156.RowsClosed.Calendar8.Grid

def mergePack (L lenA pA pB : Nat) : Nat :=
  pA + (pB <<< (L * lenA))

theorem packWL_cat {i s a b pA pB : Nat}
    (ha : packWideLateSlice i s a = some pA)
    (hb : packWideLateSlice i (s + a) b = some pB)
    (hlim : a + b ≤ 78) :
    packWideLateSlice i s (a + b) = some (mergePack 200 (2 * a) pA pB) := by
  unfold packWideLateSlice at ha hb ⊢
  rw [wideLateSlice_split]
  have hl := wideLateSlice_length i s a
  have hr := wideLateSlice_length i (s + a) b
  have hm := packListCheckedFast_append ha hb (by omega) (by omega) (by rw [List.length_append]; omega)
  rw [hl] at hm; exact hm

theorem packDC_cat {i s a b pA pB : Nat}
    (ha : packDeeperContSlice i s a = some pA)
    (hb : packDeeperContSlice i (s + a) b = some pB)
    (hlim : a + b ≤ 78) :
    packDeeperContSlice i s (a + b) = some (mergePack 200 (3 * a) pA pB) := by
  unfold packDeeperContSlice at ha hb ⊢
  rw [deeperContSlice_split]
  have hl := deeperContSlice_length i s a
  have hr := deeperContSlice_length i (s + a) b
  have hm := packListCheckedFast_append ha hb (by omega) (by omega) (by rw [List.length_append]; omega)
  rw [hl] at hm; exact hm

def mergeWL6 (p0 p1 p2 p3 p4 p5 : Nat) : Nat :=
  let a01 := mergePack 200 2 p0 p1
  let a02 := mergePack 200 4 a01 p2
  let a03 := mergePack 200 6 a02 p3
  let a04 := mergePack 200 8 a03 p4
  mergePack 200 10 a04 p5

theorem packWL_merge6 {i s p0 p1 p2 p3 p4 p5 : Nat}
    (h0 : packWideLateSlice i s 1 = some p0)
    (h1 : packWideLateSlice i (s + 1) 1 = some p1)
    (h2 : packWideLateSlice i (s + 2) 1 = some p2)
    (h3 : packWideLateSlice i (s + 3) 1 = some p3)
    (h4 : packWideLateSlice i (s + 4) 1 = some p4)
    (h5 : packWideLateSlice i (s + 5) 1 = some p5) :
    packWideLateSlice i s 6 = some (mergeWL6 p0 p1 p2 p3 p4 p5) := by
  have a01 := packWL_cat h0 h1 (by decide)
  have a02 := packWL_cat a01 (by simpa [Nat.add_assoc] using h2) (by decide)
  have a03 := packWL_cat a02 (by simpa [Nat.add_assoc] using h3) (by decide)
  have a04 := packWL_cat a03 (by simpa [Nat.add_assoc] using h4) (by decide)
  exact packWL_cat a04 (by simpa [Nat.add_assoc] using h5) (by decide)

def mergeWL13 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Nat) : Nat :=
  let a1 := mergePack 200 12 p0 p1
  let a2 := mergePack 200 24 a1 p2
  let a3 := mergePack 200 36 a2 p3
  let a4 := mergePack 200 48 a3 p4
  let a5 := mergePack 200 60 a4 p5
  let a6 := mergePack 200 72 a5 p6
  let a7 := mergePack 200 84 a6 p7
  let a8 := mergePack 200 96 a7 p8
  let a9 := mergePack 200 108 a8 p9
  let a10 := mergePack 200 120 a9 p10
  let a11 := mergePack 200 132 a10 p11
  mergePack 200 144 a11 p12

theorem packWL_merge13 {i p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Nat}
    (h0 : packWideLateSlice i 0 6 = some p0)
    (h1 : packWideLateSlice i 6 6 = some p1)
    (h2 : packWideLateSlice i 12 6 = some p2)
    (h3 : packWideLateSlice i 18 6 = some p3)
    (h4 : packWideLateSlice i 24 6 = some p4)
    (h5 : packWideLateSlice i 30 6 = some p5)
    (h6 : packWideLateSlice i 36 6 = some p6)
    (h7 : packWideLateSlice i 42 6 = some p7)
    (h8 : packWideLateSlice i 48 6 = some p8)
    (h9 : packWideLateSlice i 54 6 = some p9)
    (h10 : packWideLateSlice i 60 6 = some p10)
    (h11 : packWideLateSlice i 66 6 = some p11)
    (h12 : packWideLateSlice i 72 6 = some p12) :
    packWideLateSlice i 0 78 = some (mergeWL13 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12) := by
  have a1 := packWL_cat h0 h1 (by decide)
  have a2 := packWL_cat a1 h2 (by decide)
  have a3 := packWL_cat a2 h3 (by decide)
  have a4 := packWL_cat a3 h4 (by decide)
  have a5 := packWL_cat a4 h5 (by decide)
  have a6 := packWL_cat a5 h6 (by decide)
  have a7 := packWL_cat a6 h7 (by decide)
  have a8 := packWL_cat a7 h8 (by decide)
  have a9 := packWL_cat a8 h9 (by decide)
  have a10 := packWL_cat a9 h10 (by decide)
  have a11 := packWL_cat a10 h11 (by decide)
  exact packWL_cat a11 h12 (by decide)

def mergeWL6x13 (p0 p1 p2 p3 p4 p5 : Nat) : Nat :=
  let a1 := mergePack 200 26 p0 p1
  let a2 := mergePack 200 52 a1 p2
  let a3 := mergePack 200 78 a2 p3
  let a4 := mergePack 200 104 a3 p4
  mergePack 200 130 a4 p5

theorem packWL_merge6x13 {i p0 p1 p2 p3 p4 p5 : Nat}
    (h0 : packWideLateSlice i 0 13 = some p0)
    (h1 : packWideLateSlice i 13 13 = some p1)
    (h2 : packWideLateSlice i 26 13 = some p2)
    (h3 : packWideLateSlice i 39 13 = some p3)
    (h4 : packWideLateSlice i 52 13 = some p4)
    (h5 : packWideLateSlice i 65 13 = some p5) :
    packWideLateSlice i 0 78 = some (mergeWL6x13 p0 p1 p2 p3 p4 p5) := by
  have a1 := packWL_cat h0 h1 (by decide)
  have a2 := packWL_cat a1 h2 (by decide)
  have a3 := packWL_cat a2 h3 (by decide)
  have a4 := packWL_cat a3 h4 (by decide)
  exact packWL_cat a4 h5 (by decide)

def mergeDC6 (p0 p1 p2 p3 p4 p5 : Nat) : Nat :=
  let a01 := mergePack 200 3 p0 p1
  let a02 := mergePack 200 6 a01 p2
  let a03 := mergePack 200 9 a02 p3
  let a04 := mergePack 200 12 a03 p4
  mergePack 200 15 a04 p5

theorem packDC_merge6 {i s p0 p1 p2 p3 p4 p5 : Nat}
    (h0 : packDeeperContSlice i s 1 = some p0)
    (h1 : packDeeperContSlice i (s + 1) 1 = some p1)
    (h2 : packDeeperContSlice i (s + 2) 1 = some p2)
    (h3 : packDeeperContSlice i (s + 3) 1 = some p3)
    (h4 : packDeeperContSlice i (s + 4) 1 = some p4)
    (h5 : packDeeperContSlice i (s + 5) 1 = some p5) :
    packDeeperContSlice i s 6 = some (mergeDC6 p0 p1 p2 p3 p4 p5) := by
  have a01 := packDC_cat h0 h1 (by decide)
  have a02 := packDC_cat a01 (by simpa [Nat.add_assoc] using h2) (by decide)
  have a03 := packDC_cat a02 (by simpa [Nat.add_assoc] using h3) (by decide)
  have a04 := packDC_cat a03 (by simpa [Nat.add_assoc] using h4) (by decide)
  exact packDC_cat a04 (by simpa [Nat.add_assoc] using h5) (by decide)

def mergeDC13 (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Nat) : Nat :=
  let a1 := mergePack 200 18 p0 p1
  let a2 := mergePack 200 36 a1 p2
  let a3 := mergePack 200 54 a2 p3
  let a4 := mergePack 200 72 a3 p4
  let a5 := mergePack 200 90 a4 p5
  let a6 := mergePack 200 108 a5 p6
  let a7 := mergePack 200 126 a6 p7
  let a8 := mergePack 200 144 a7 p8
  let a9 := mergePack 200 162 a8 p9
  let a10 := mergePack 200 180 a9 p10
  let a11 := mergePack 200 198 a10 p11
  mergePack 200 216 a11 p12

theorem packDC_merge13 {i p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Nat}
    (h0 : packDeeperContSlice i 0 6 = some p0)
    (h1 : packDeeperContSlice i 6 6 = some p1)
    (h2 : packDeeperContSlice i 12 6 = some p2)
    (h3 : packDeeperContSlice i 18 6 = some p3)
    (h4 : packDeeperContSlice i 24 6 = some p4)
    (h5 : packDeeperContSlice i 30 6 = some p5)
    (h6 : packDeeperContSlice i 36 6 = some p6)
    (h7 : packDeeperContSlice i 42 6 = some p7)
    (h8 : packDeeperContSlice i 48 6 = some p8)
    (h9 : packDeeperContSlice i 54 6 = some p9)
    (h10 : packDeeperContSlice i 60 6 = some p10)
    (h11 : packDeeperContSlice i 66 6 = some p11)
    (h12 : packDeeperContSlice i 72 6 = some p12) :
    packDeeperContSlice i 0 78 = some (mergeDC13 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12) := by
  have a1 := packDC_cat h0 h1 (by decide)
  have a2 := packDC_cat a1 h2 (by decide)
  have a3 := packDC_cat a2 h3 (by decide)
  have a4 := packDC_cat a3 h4 (by decide)
  have a5 := packDC_cat a4 h5 (by decide)
  have a6 := packDC_cat a5 h6 (by decide)
  have a7 := packDC_cat a6 h7 (by decide)
  have a8 := packDC_cat a7 h8 (by decide)
  have a9 := packDC_cat a8 h9 (by decide)
  have a10 := packDC_cat a9 h10 (by decide)
  have a11 := packDC_cat a10 h11 (by decide)
  exact packDC_cat a11 h12 (by decide)

def mergeDC6x13 (p0 p1 p2 p3 p4 p5 : Nat) : Nat :=
  let a1 := mergePack 200 39 p0 p1
  let a2 := mergePack 200 78 a1 p2
  let a3 := mergePack 200 117 a2 p3
  let a4 := mergePack 200 156 a3 p4
  mergePack 200 195 a4 p5

theorem packDC_merge6x13 {i p0 p1 p2 p3 p4 p5 : Nat}
    (h0 : packDeeperContSlice i 0 13 = some p0)
    (h1 : packDeeperContSlice i 13 13 = some p1)
    (h2 : packDeeperContSlice i 26 13 = some p2)
    (h3 : packDeeperContSlice i 39 13 = some p3)
    (h4 : packDeeperContSlice i 52 13 = some p4)
    (h5 : packDeeperContSlice i 65 13 = some p5) :
    packDeeperContSlice i 0 78 = some (mergeDC6x13 p0 p1 p2 p3 p4 p5) := by
  have a1 := packDC_cat h0 h1 (by decide)
  have a2 := packDC_cat a1 h2 (by decide)
  have a3 := packDC_cat a2 h3 (by decide)
  have a4 := packDC_cat a3 h4 (by decide)
  exact packDC_cat a4 h5 (by decide)

macro "wl_seg " d:ident t:ident i:num s:num len:num : command =>
  `(snap_opt_nat $d := packWideLateSlice $i $s $len
    theorem $t : packWideLateSlice $i $s $len = some $d := by decide +kernel)

macro "dc_seg " d:ident t:ident i:num s:num len:num : command =>
  `(snap_opt_nat $d := packDeeperContSlice $i $s $len
    theorem $t : packDeeperContSlice $i $s $len = some $d := by decide +kernel)

-- Row i = 0 (e = 28): 78 independent len=1 kernel theorems (~0.22s each, ~1,010 MiB flat RSS!)
snap_opt_nat w0_00 := some 0x300c0b0706750482e674c6c8af90afb59ed0ea7ffd66000040100c0806c54493ed8498d7ea73fe13e507d8de165216
theorem w0_00_ok : packWideLateSlice 0 0 1 = some w0_00 := by decide +kernel
snap_opt_nat w0_01 := some 0x6c28b7e571a9a1d1080f78461639d3edc4699d65f2450000602428a8b37e1b5937954529f1d7a4758fdfdab88d6275
theorem w0_01_ok : packWideLateSlice 0 1 1 = some w0_01 := by decide +kernel
snap_opt_nat w0_02 := some 0xc060b0e19e8486d2db41db38eb9ec4ff9672ac4423fb000080406080d9524bf10de9c8334ffa662f1c3551fa91f99d
theorem w0_02_ok : packWideLateSlice 0 2 1 = some w0_02 := by decide +kernel
snap_opt_nat w0_03 := some 0x12cbd3061c7ae88df4c47bfe69660f5c6111d5d77c6210000a064bcbb183ab543a36aa04086528a09d0b9d070412a23
theorem w0_03_ok : packWideLateSlice 0 3 1 = some w0_03 := by decide +kernel
snap_opt_nat w0_04 := some 0x1b14781b7801b68894766c3b3c4668785ff35eddf61fe0000c091468e775a9f9011c27a448730343a48e0a73ea847cc
theorem w0_04_ok : packWideLateSlice 0 4 1 = some w0_04 := by decide +kernel
snap_opt_nat w0_05 := some 0x24e09013b410f9e2cde44894a80ec41d6cc5f0e9c377d0000e0c6073e7f60ec5be4de5547e1f017e5185c4ea7ed74a5
theorem w0_05_ok : packWideLateSlice 0 5 1 = some w0_05 := by decide +kernel
private def wg0_0 := mergeWL6 w0_00 w0_01 w0_02 w0_03 w0_04 w0_05
private theorem wg0_0_ok : packWideLateSlice 0 0 6 = some wg0_0 :=
  packWL_merge6 w0_00_ok w0_01_ok w0_02_ok w0_03_ok w0_04_ok w0_05_ok

snap_opt_nat w0_06 := some 0x3030b1c68448ebdaec9bfdee1b354d066301928648bf100010103081b5527f82edad0ba1564f8299f4a5c67455cee69
theorem w0_06_ok : packWideLateSlice 0 6 1 = some w0_06 := by decide +kernel
snap_opt_nat w0_07 := some 0x3d05751f8ad0732ed195f586a962dc3d36664df774d43000121485281d494ef98f49d00af1b4f32ab8de217535f1995
theorem w0_07_ok : packWideLateSlice 0 7 1 = some w0_07 := by decide +kernel
snap_opt_nat w0_08 := some 0x4b5f73201fb13201ea0efae5aaae6da216774d008e6d800014195efdbabb75ba6190e03b0ffc005247b005cdd65d7fc
theorem w0_08_ok : packWideLateSlice 0 8 1 = some w0_08 := by decide +kernel
snap_opt_nat w0_09 := some 0x5b3f45e11d2293af83f6415c3d3b6d7bce6db49c71b41000161ebe99f7629ac92435ecead4f09b3a8b43026dde187f9
theorem w0_09_ok : packWideLateSlice 0 9 1 = some w0_09 := by decide +kernel
snap_opt_nat w0_10 := some 0x6ca58894b0d1ba510b6ffc4614096270ee131623fbf8b0001824a4950d8b38c4ba80d01c618e81f8e5efa102dd2fc8e
theorem w0_10_ok : packWideLateSlice 0 10 1 = some w0_10 := by decide +kernel
snap_opt_nat w0_11 := some 0x7f92d78832345e7d37442da6f8af0a5f53c88668bd0d20001a2b118809d2ec515871dc7647e156bc044a70a89578243
theorem w0_11_ok : packWideLateSlice 0 11 1 = some w0_11 := by decide +kernel
private def wg0_1 := mergeWL6 w0_06 w0_07 w0_08 w0_09 w0_10 w0_11
private theorem wg0_1_ok : packWideLateSlice 0 6 6 = some wg0_1 :=
  packWL_merge6 w0_06_ok w0_07_ok w0_08_ok w0_09_ok w0_10_ok w0_11_ok

snap_opt_nat w0_12 := some 0x9407d025fdf4e748ef6701ff94c380830b7eec4c744580001c32060ccceaf8b6eb16c42a0e5e9832b2cfa335906048c
theorem w0_12_ok : packWideLateSlice 0 12 1 = some w0_12 := by decide +kernel
snap_opt_nat w0_13 := some 0xaa0510f7568634dfbed9ac612a0ea0ce75fff3b7e10c20001e3982be0d5f0fd3a3bcd87bb5612cd86b7d6ffecc50a71
theorem w0_13_ok : packWideLateSlice 0 13 1 = some w0_13 := by decide +kernel
snap_opt_nat w0_14 := some 0xc18b39a649edcd22ea257647180e8a2e5072de522c4740002041883759606ab0f9d0c544968bfec89c6c9dcd4243a40
theorem w0_14_ok : packWideLateSlice 0 14 1 = some w0_14 := by decide +kernel
snap_opt_nat w0_15 := some 0xda9aeaff9cd34fa6da85a28403cb62ab0352db860858c000224a1715189540389a9a1b1d59f212a5936181b3860b920
theorem w0_15_ok : packWideLateSlice 0 15 1 = some w0_15 := by decide +kernel
snap_opt_nat w0_16 := some 0xf534c6f4bae44d218c338c08534cac76b77eafd846f6300024532ff48deca7b69b0dfb52cd1028b2bf831fc830ed12c
theorem w0_16_ok : packWideLateSlice 0 16 1 = some w0_16 := by decide +kernel
snap_opt_nat w0_17 := some 0x11159709dac9bd5ed38ff3c4ee7e34b7b9885d97200d72000265cd373d976f506d92d7c8a2ecd746acdc7a22bc95533a
theorem w0_17_ok : packWideLateSlice 0 17 1 = some w0_17 := by decide +kernel
private def wg0_2 := mergeWL6 w0_12 w0_13 w0_14 w0_15 w0_16 w0_17
private theorem wg0_2_ok : packWideLateSlice 0 12 6 = some wg0_2 :=
  packWL_merge6 w0_12_ok w0_13_ok w0_14_ok w0_15_ok w0_16_ok w0_17_ok

snap_opt_nat w0_18 := some 0x12f098c3b127d4babc07ef7fb62e64e6a2608b17d91e3800028670231fa429c7cd250ee43b0f3eacd4a5d0b4fe613439
theorem w0_18_ok : packWideLateSlice 0 18 1 = some w0_18 := by decide +kernel
snap_opt_nat w0_19 := some 0x14e45bf3825d23b5c92364b8beae8638ed886178f7059f0002a71bcced03dacc74cf1c368b48b3c9917ca4b447701f73
theorem w0_19_ok : packWideLateSlice 0 19 1 = some w0_19 := by decide +kernel
snap_opt_nat w0_20 := some 0x16f0eb02cbefb3f5b665ef67960a8d420f646308d071c70002c7d03eb1e1bed441194506139282bd3749415c8878bfdc
theorem w0_20_ok : packWideLateSlice 0 20 1 = some w0_20 := by decide +kernel
snap_opt_nat w0_21 := some 0x1916506df616423c536a30f5bd96aa0c3b03aefa47cc950002e88d8288b41af6b920572147328a5ea99cc4c659bc430b
theorem w0_21_ok : packWideLateSlice 0 21 1 = some w0_21 := by decide +kernel
snap_opt_nat w0_22 := some 0x1b5496c474d2bc3ae0d61595daf2f54a3dee09291155e500030953a29a5b36230cae5a0b9129eca2ce35859747c020ca
theorem w0_22_ok : packWideLateSlice 0 22 1 = some w0_22 := by decide +kernel
snap_opt_nat w0_23 := some 0x1dabc8a8e96905268d9a86011501f70a93a0b20b6a2a1400032a22a91e409f666e42c4ce757b96fd7f7255cc58fd0a0f
theorem w0_23_ok : packWideLateSlice 0 23 1 = some w0_23 := by decide +kernel
private def wg0_3 := mergeWL6 w0_18 w0_19 w0_20 w0_21 w0_22 w0_23
private theorem wg0_3_ok : packWideLateSlice 0 18 6 = some wg0_3 :=
  packWL_merge6 w0_18_ok w0_19_ok w0_20_ok w0_21_ok w0_22_ok w0_23_ok

snap_opt_nat w0_24 := some 0x201bf0d14433101e5ff2ea602d84eaabbe8795c218631a00034afaa05a76c23741cafae725691f1c3a23f4ae2e308e49
theorem w0_24_ok : packWideLateSlice 0 24 1 = some w0_24 := by decide +kernel
snap_opt_nat w0_25 := some 0x22a51a06e6d3635e1613ccdba03a3bdb4b9aad8d22883900036bdb92a3d8c9bd0659d25faeed948ab4c54affb56e75b3
theorem w0_25_ok : packWideLateSlice 0 25 1 = some w0_25 := by decide +kernel
snap_opt_nat w0_26 := some 0x25474f26c6c71b340c8e0a8a0f7b54e0996cca6570007200038cc58a5e2ad4105c006b04c427a34a8689b1f74b745a8a
theorem w0_26_ok : packWideLateSlice 0 26 1 = some w0_26 := by decide +kernel
snap_opt_nat w0_27 := some 0x28029b21905887ba36b41f09d4191af777dbd827aec0840003adb891fc3a76720f31f8230d2c84278b2490d0bf779614
theorem w0_27_ok : packWideLateSlice 0 27 1 = some w0_27 := by decide +kernel
snap_opt_nat w0_28 := some 0x2ad708fbc9f3846beb48ccbe87c6caad8763411c1f7fbb0003ceb4b3ffff937ba9064d9aef79515ff7816318ff6a1f1a
theorem w0_28_ok : packWideLateSlice 0 28 1 = some w0_28 := by decide +kernel
snap_opt_nat w0_29 := some 0x2dc4a3cdf7dcacdbf1d62845d5a9b4f547dbc7ab044a8d0003efb9fafabd844fa76bc0c90dc644a3d05f55169d5e3bc0
theorem w0_29_ok : packWideLateSlice 0 29 1 = some w0_29 := by decide +kernel
private def wg0_4 := mergeWL6 w0_24 w0_25 w0_26 w0_27 w0_28 w0_29
private theorem wg0_4_ok : packWideLateSlice 0 24 6 = some wg0_4 :=
  packWL_merge6 w0_24_ok w0_25_ok w0_26_ok w0_27_ok w0_28_ok w0_29_ok

snap_opt_nat w0_30 := some 0x30cb76c4c04c9608189f4f9b006f40026a8b0c0ac55ea6000410c8718d2495d33218b345f9fe2b230d1a6fdbe7828ca5
theorem w0_30_ok : packWideLateSlice 0 30 1 = some w0_30 := by decide +kernel
snap_opt_nat w0_31 := some 0x33eb8d210ff03811e680696e11dd3233c317347907ac16000431e0226773dafee1011cb12ffd10beff1e0cbd462cdcee
theorem w0_31_ok : packWideLateSlice 0 31 1 = some w0_31 := by decide +kernel
snap_opt_nat w0_32 := some 0x3724f2383ecfb87ef68bedcd7e283bf24b9e0a3ddb74f60004530118499b5557f76e96f75bb36151b9e0268b3fe702a8
theorem w0_32_ok : packWideLateSlice 0 32 1 = some w0_32 := by decide +kernel
snap_opt_nat w0_33 := some 0x3a77b174359cc98f75136db0645ed41889a2fb675b1f130004742b5e035e74a753cc87ef93e3829314b7847e347e3ee7
theorem w0_33_ok : packWideLateSlice 0 33 1 = some w0_33 := by decide +kernel
snap_opt_nat w0_34 := some 0x3de3d6539369d7b65058ff94114b3ca81c2509dc7829c00004955efe7476ef073ff98607abec2d90c59c778099a43e97
theorem w0_34_ok : packWideLateSlice 0 34 1 = some w0_34 := by decide +kernel
snap_opt_nat w0_35 := some 0x41696c69d3cb42cd3cb7bf1731cf31d7bc474da92ed4150004b69c048cb7f26548af51c44de0aadb709514ccaf814c1c
theorem w0_35_ok : packWideLateSlice 0 35 1 = some w0_35 := by decide +kernel
private def wg0_5 := mergeWL6 w0_30 w0_31 w0_32 w0_33 w0_34 w0_35
private theorem wg0_5_ok : packWideLateSlice 0 30 6 = some wg0_5 :=
  packWL_merge6 w0_30_ok w0_31_ok w0_32_ok w0_33_ok w0_34_ok w0_35_ok

snap_opt_nat w0_36 := some 0x45087f5f7563e53ef0034cb2bc63d18630177f8041d32a0004d7e27b4c31b0994c88cfc5be1215eff5875efea842d1e2
theorem w0_36_ok : packWideLateSlice 0 36 1 = some w0_36 := by decide +kernel
snap_opt_nat w0_37 := some 0x48c11af220de3014369dc47dddb527374333a86efc819f0004f9326dc35547370c8f45efd7a05169f6fd9a1a4f3e4130
theorem w0_37_ok : packWideLateSlice 0 37 1 = some w0_37 := by decide +kernel
snap_opt_nat w0_38 := some 0x4c934af4d053279503d3c0c28ed5aa9bee1c18c60e318f00051a8be713190443b13c7f69716dca880450a55310ba6f43
theorem w0_38_ok : packWideLateSlice 0 38 1 = some w0_38 := by decide +kernel
snap_opt_nat w0_39 := some 0x507f1b4ff7209105a50ac97f12c958d0b688bec2bb0dfd00053beef26d1d08fcefbe0532c0a57cef9e1aebc9de139ad5
theorem w0_39_ok : packWideLateSlice 0 39 1 = some w0_39 := by decide +kernel
snap_opt_nat w0_40 := some 0x54849801aa2fa6f213f2aa515c3d6dc9925e664ce140c500055d5b9b13d04be3c436c83c581e311ff196cc7f6e75de3d
theorem w0_40_ok : packWideLateSlice 0 40 1 = some w0_40 := by decide +kernel
snap_opt_nat w0_41 := some 0x58a3cd1dc8adae765013b75e992738fafa9151a157a86800057ed1ec5a95fb410ef9cb79cf0eb7899a6c4634e8b82ea7
theorem w0_41_ok : packWideLateSlice 0 41 1 = some w0_41 := by decide +kernel
private def wg0_6 := mergeWL6 w0_36 w0_37 w0_38 w0_39 w0_40 w0_41
private theorem wg0_6_ok : packWideLateSlice 0 36 6 = some wg0_6 :=
  packWL_merge6 w0_36_ok w0_37_ok w0_38_ok w0_39_ok w0_40_ok w0_41_ok

snap_opt_nat w0_42 := some 0x5cdcc6ce2537cd02f5c9e9c9df8d93902c43127e51a3320005a051f1a5eb415ecc7bd2a2d8548c55bc91e8fadede99c9
theorem w0_42_ok : packWideLateSlice 0 42 1 = some w0_42 := by decide +kernel
snap_opt_nat w0_43 := some 0x612f9152af7b83414333b252fbcd413ea7b6e76d50c73f0005c1dbb66b8d6bb51a3f0050fe1ea51d4905fa3befba4116
theorem w0_43_ok : packWideLateSlice 0 43 1 = some w0_43 := by decide +kernel
snap_opt_nat w0_44 := some 0x659c39019e4d36f1af3b717d900d826450696929e57e1e0005e36f4632a0764ec67dbbdd69eeeca7c61583a7ea2ea7b8
theorem w0_44_ok : packWideLateSlice 0 44 1 = some w0_44 := by decide +kernel
snap_opt_nat w0_45 := some 0x6a22ca479a363aec714c633432d27e0647daacd79607580006050cac93d5fcadc51735acec7f08d58ff0011ade0ab2ed
theorem w0_45_ok : packWideLateSlice 0 45 1 = some w0_45 := by decide +kernel
snap_opt_nat w0_46 := some 0x6ec351a7e87bc9cc285662b7b08941981da2a1bbcb275e000626b3f53994917c92756d5a2a770425a1c6010383c3d3de
theorem w0_46_ok : packWideLateSlice 0 46 1 = some w0_46 := by decide +kernel
snap_opt_nat w0_47 := some 0x737ddbbc96a06d4085a200dfd0ec39093c7efea35780ae000648652be01f7e5e4d11af804c6651ef74bf808c9e8204dd
theorem w0_47_ok : packWideLateSlice 0 47 1 = some w0_47 := by decide +kernel
private def wg0_7 := mergeWL6 w0_42 w0_43 w0_44 w0_45 w0_46 w0_47
private theorem wg0_7_ok : packWideLateSlice 0 42 6 = some wg0_7 :=
  packWL_merge6 w0_42_ok w0_43_ok w0_44_ok w0_45_ok w0_46_ok w0_47_ok

snap_opt_nat w0_48 := some 0x78527536a6615191cd0c5b923f0aac59ca3ffc0cf820c800066a205c55beed3420210d64fecfb5f4009b3c2cf2c79fed
theorem w0_48_ok : packWideLateSlice 0 48 1 = some w0_48 := by decide +kernel
snap_opt_nat w0_49 := some 0x7d412ade3a310a7e734bd23b502fbfada20ac1f903186700068be5927ae87c337e0f4dda23e1eb03c53e5038155a5032
theorem w0_49_ok : packWideLateSlice 0 49 1 = some w0_49 := by decide +kernel
snap_opt_nat w0_50 := some 0x824a0992c231545277ed5fe98f8472654b0fa066cf91ee0006adb4da42683e2da0064122abbc5454c0278710f134fcd8
theorem w0_50_ok : packWideLateSlice 0 50 1 = some w0_50 := by decide +kernel
snap_opt_nat w0_51 := some 0x876d1e4b29ad61e4a13adda16c0bae79ae18180da7cf4a0006cf8e3fb18a286dc91440fc06dc01f24bf12798ea40a402
theorem w0_51_ok : packWideLateSlice 0 51 1 = some w0_51 := by decide +kernel
snap_opt_nat w0_52 := some 0x8caa761605164e08d2fb3cb261cd57117ba64bfe8ae99f0006f171cee043ef98e7db111634ce330407014849447d6103
theorem w0_52_ok : packWideLateSlice 0 52 1 = some w0_52 := by decide +kernel
snap_opt_nat w0_53 := some 0x92021e19c0834d00ae357a7be8d232e5dc374afa8178500007135f93f95f54fe614d76442b15654152d6fd26552da70a
theorem w0_53_ok : packWideLateSlice 0 53 1 = some w0_53 := by decide +kernel
private def wg0_8 := mergeWL6 w0_48 w0_49 w0_50 w0_51 w0_52 w0_53
private theorem wg0_8_ok : packWideLateSlice 0 48 6 = some wg0_8 :=
  packWL_merge6 w0_48_ok w0_49_ok w0_50_ok w0_51_ok w0_52_ok w0_53_ok

snap_opt_nat w0_54 := some 0x97742394ceb74084d972b2aa8ba2a4a5b389eebec0f462000735579b3aa4e5cf122bf763912fdea1158e27e0860dca23
theorem w0_54_ok : packWideLateSlice 0 54 1 = some w0_54 := by decide +kernel
snap_opt_nat w0_55 := some 0x9d0093ddd8ad572a19856560aa745b561f4ef0c5bbaab500075759f0f5072db4ebefb3f8f33ad021093fa13ef3b379a0
theorem w0_55_ok : packWideLateSlice 0 55 1 = some w0_55 := by decide +kernel
snap_opt_nat w0_56 := some 0xa2a77c63edae66261f319d9ea24da33fc38e4b62b6901500077966a18cce5e4afced95ff18cc4cb5e8dca024fa1e13ad
theorem w0_56_ok : packWideLateSlice 0 56 1 = some w0_56 := by decide +kernel
snap_opt_nat w0_57 := some 0xa868eaaeb3f0b2d0fc4b8c86cbad13d33c9bf3ccc540db00079b7db979c46cfb32fe0a584dc622194ab2426a1853b77a
theorem w0_57_ok : packWideLateSlice 0 57 1 = some w0_57 := by decide +kernel
snap_opt_nat w0_58 := some 0xae44ec5e99c3e7b1f2a2585bb5552c65d52dce1417b8560007bd9f454761a8ccbc28b66c42f3bf2123d712580546bedd
theorem w0_58_ok : packWideLateSlice 0 58 1 = some w0_58 := by decide +kernel
snap_opt_nat w0_59 := some 0xb43b8f2d074af7712185d747446279b227b8c49df73f350007dfcb5194f9c9b392045c8d6be64a636e0d4a69a81ec894
theorem w0_59_ok : packWideLateSlice 0 59 1 = some w0_59 := by decide +kernel
private def wg0_9 := mergeWL6 w0_54 w0_55 w0_56 w0_57 w0_58 w0_59
private theorem wg0_9_ok : packWideLateSlice 0 54 6 = some wg0_9 :=
  packWL_merge6 w0_54_ok w0_55_ok w0_56_ok w0_57_ok w0_58_ok w0_59_ok

snap_opt_nat w0_60 := some 0xba4ce0ec90c5b6abdeb219698cee20cad58bd42bac751800080201eb15e97af77af68debf57cf945a39721bc2c15aa25
theorem w0_60_ok : packWideLateSlice 0 60 1 = some w0_60 := by decide +kernel
snap_opt_nat w0_61 := some 0xc078ef89296bfc67a9549af03b48874ed0dc551a17bde1000824431e91c4624ea0936712992c58c978264bb98bd2d965
theorem w0_61_ok : packWideLateSlice 0 61 1 = some w0_61 := by decide +kernel
snap_opt_nat w0_62 := some 0xc6bfc90856dc1fb807c5046cd5e98b9b6754236eb8ade10008468ef8e483a54dc45b24695e54a9926e52fcd3885f267f
theorem w0_62_ok : packWideLateSlice 0 62 1 = some w0_62 := by decide +kernel
snap_opt_nat w0_63 := some 0xcd217b89651eb01eaa2d32783da5591b5e797fe0484862000868e586feb4eed61c4ae830b7680406808723ead0e58728
theorem w0_63_ok : packWideLateSlice 0 63 1 = some w0_63 := by decide +kernel
snap_opt_nat w0_64 := some 0xd39e15459b414d3b472eb01e6d40e483060a102df994fc00088b46d5e5a9f62ef779e9a9b9745f7eea80b64867021041
theorem w0_64_ok : packWideLateSlice 0 64 1 = some w0_64 := by decide +kernel
snap_opt_nat w0_65 := some 0xda35a490708a898a3ec9ddfaef97791765fa44ec99c0030008adb2f2b3a8897f78a02001d90deaead84c240b6e8e2871
theorem w0_65_ok : packWideLateSlice 0 65 1 = some w0_65 := by decide +kernel
private def wg0_10 := mergeWL6 w0_60 w0_61 w0_62 w0_63 w0_64 w0_65
private theorem wg0_10_ok : packWideLateSlice 0 60 6 = some wg0_10 :=
  packWL_merge6 w0_60_ok w0_61_ok w0_62_ok w0_63_ok w0_64_ok w0_65_ok

snap_opt_nat w0_66 := some 0xe0e837d7c248cb36905de60fbbe2a64bea67b01f90872d0008d029ea981b1d62f93c56dc5f253062e7404e60d0b86f74
theorem w0_66_ok : packWideLateSlice 0 66 1 = some w0_66 := by decide +kernel
snap_opt_nat w0_67 := some 0xe7b5dda40a3e256589501ae41f4426d808b76da11255d60008f2abcad7c1e3590473d939748e8f796f631fea8ce2c63b
theorem w0_67_ok : packWideLateSlice 0 67 1 = some w0_67 := by decide +kernel
snap_opt_nat w0_68 := some 0xee9ea49895ab2be133642c44805e47f2de924ca449612a00091538a0cce468d84d0d4ae9a35233bfb1d7b1b35e4eb451
theorem w0_68_ok : packWideLateSlice 0 68 1 = some w0_68 := by decide +kernel
snap_opt_nat w0_69 := some 0xf5a29b73bcfacaa2668af7c455230f9b9aa61eeffe7aae000937d079e783c0d28e6c158c2f175bc7b7613803c2c1d69e
theorem w0_69_ok : packWideLateSlice 0 69 1 = some w0_69 := by decide +kernel
snap_opt_nat w0_70 := some 0xfcc1d10f1c113274ee523c550653b20640f69c7f1fa1b900095a7363ad8d397ded8ca373c09030fb8cb369bee85ec0b2
theorem w0_70_ok : packWideLateSlice 0 70 1 = some w0_70 := by decide +kernel
snap_opt_nat w0_71 := some 0x103fc545fcb3ff3c7e583f8132d309d8e2c48bebf9850e200097d216bbb0da03f2d0fa0bf65ed2850d8beca36f86c6018
theorem w0_71_ok : packWideLateSlice 0 71 1 = some w0_71 := by decide +kernel
private def wg0_11 := mergeWL6 w0_66 w0_67 w0_68 w0_69 w0_70 w0_71
private theorem wg0_11_ok : packWideLateSlice 0 66 6 = some wg0_11 :=
  packWL_merge6 w0_66_ok w0_67_ok w0_68_ok w0_69_ok w0_70_ok w0_71_ok

snap_opt_nat w0_72 := some 0x10b52347698e168b2bb3af107a29e963d8fb13ff747d3e800099fda9fc2651596dec1410485b65793e4ac7e9d731a05e1
theorem w0_72_ok : packWideLateSlice 0 72 1 = some w0_72 := by decide +kernel
snap_opt_nat w0_73 := some 0x112c38080439d974cbe10c67405f431ded91dfe29b6dc940009c29f0d8c7b72faae183bda8fcbe17f2fa20e19bc9b0c20
theorem w0_73_ok : packWideLateSlice 0 73 1 = some w0_73 := by decide +kernel
snap_opt_nat w0_74 := some 0x11a5047c5b55abdaa0873fb5d3e8a7b87e14c9cfe414da20009e56ec2f8f5448aea478763cf9f5c9b3670e56e32b0753c
theorem w0_74_ok : packWideLateSlice 0 74 1 = some w0_74 := by decide +kernel
snap_opt_nat w0_75 := some 0x121f899ac3edbc125bb239c52063839ff588cc02b7bf7cd000a0849cdfe69589b9c1014ada0411040908afb8a8f39de38
theorem w0_75_ok : packWideLateSlice 0 75 1 = some w0_75 := by decide +kernel
snap_opt_nat w0_76 := some 0x129bc85b5d40ec31718dd0b304067f3ca8f005d58499fa1000a2b303caa96e70fb3e8d8e7cef7e2991c253001d779e811
theorem w0_76_ok : packWideLateSlice 0 76 1 = some w0_76 := by decide +kernel
snap_opt_nat w0_77 := some 0x1319c1b81490e25a5d33c750f85fb5491938693c27bf1f5000a4e221d229c528c38b8c5102b888dbb2565409be384e20e
theorem w0_77_ok : packWideLateSlice 0 77 1 = some w0_77 := by decide +kernel
private def wg0_12 := mergeWL6 w0_72 w0_73 w0_74 w0_75 w0_76 w0_77
private theorem wg0_12_ok : packWideLateSlice 0 72 6 = some wg0_12 :=
  packWL_merge6 w0_72_ok w0_73_ok w0_74_ok w0_75_ok w0_76_ok w0_77_ok

def wl0 : Nat := mergeWL13 wg0_0 wg0_1 wg0_2 wg0_3 wg0_4 wg0_5 wg0_6 wg0_7 wg0_8 wg0_9 wg0_10 wg0_11 wg0_12
theorem wl0_ok : packWideLateSlice 0 0 78 = some wl0 :=
  packWL_merge13 wg0_0_ok wg0_1_ok wg0_2_ok wg0_3_ok wg0_4_ok wg0_5_ok wg0_6_ok wg0_7_ok wg0_8_ok wg0_9_ok wg0_10_ok wg0_11_ok wg0_12_ok

end A156.RowsClosed.Calendar8.Grid
