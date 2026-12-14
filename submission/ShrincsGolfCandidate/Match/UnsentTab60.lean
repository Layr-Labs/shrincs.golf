-- Modified from Yukon 51500e80 for the memory-limited Lean build.
import ShrincsGolfCandidate.Match.Unsent60Key17

-- Check the large numeric proofs one at a time to bound peak memory.
set_option Elab.async false

namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 3000000

def keyTop18g := grid Nat.mul 18447261662779191468 1501 keyTop16 keyTop17

def keyTop18f (_ : ℕ) := 19999706390539708773

def keyTop18hllll : Hull :=
  (.fork 2 (.ray 20033901766046430079 179676992706321 8891647225843297)
    (.ray 20060234799280446069 127519766730979 8295587855441028))
theorem keyTop18hllll_ok : keyTop18hllll.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlllrl : Hull :=
  (.ray 20100526108241670495 84691592401575 9009318865978925)
theorem keyTop18hlllrl_ok : keyTop18hlllrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlllrr : Hull :=
  (.fork 11 (.ray 20143240644504456683 59445862116602 9763371349006686)
    (.ray 20192315997279990624 43133439059469 5426045719179408))
theorem keyTop18hlllrr_ok : keyTop18hlllrr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlllr := Hull.fork 7 keyTop18hlllrl keyTop18hlllrr
theorem keyTop18hlllr_ok : keyTop18hlllr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hlllrl_ok, keyTop18hlllrr_ok⟩

def keyTop18hlll := Hull.fork 4 keyTop18hllll keyTop18hlllr
theorem keyTop18hlll_ok : keyTop18hlll.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hllll_ok, keyTop18hlllr_ok⟩

def keyTop18hllrl : Hull :=
  (.fork 23 (.ray 20236840508519576219 32713075506284 2940665314375142)
    (.ray 20280622425496404970 25365071028987 1851688753202368))
theorem keyTop18hllrl_ok : keyTop18hllrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hllrrl : Hull :=
  (.ray 20328079671079932181 19667573847710 1907523612487512)
theorem keyTop18hllrrl_ok : keyTop18hllrrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hllrrr : Hull :=
  (.fork 65 (.ray 20376703908678855552 15590962001366 2076327415582670)
    (.ray 20422747099607714505 12776331210507 2510557373904046))
theorem keyTop18hllrrr_ok : keyTop18hllrrr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hllrr := Hull.fork 47 keyTop18hllrrl keyTop18hllrrr
theorem keyTop18hllrr_ok : keyTop18hllrr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hllrrl_ok, keyTop18hllrrr_ok⟩

def keyTop18hllr := Hull.fork 33 keyTop18hllrl keyTop18hllrr
theorem keyTop18hllr_ok : keyTop18hllr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hllrl_ok, keyTop18hllrr_ok⟩

def keyTop18hll := Hull.fork 16 keyTop18hlll keyTop18hllr
theorem keyTop18hll_ok : keyTop18hll.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hlll_ok, keyTop18hllr_ok⟩

def keyTop18hlrll : Hull :=
  (.fork 117 (.ray 20472427709864106413 10586273720022 1108959738065999)
    (.ray 20526816137873539015 8771625392982 894295358679961))
theorem keyTop18hlrll_ok : keyTop18hlrll.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlrlrl : Hull :=
  (.ray 20593125379829210577 7030818844259 872669229944082)
theorem keyTop18hlrlrl_ok : keyTop18hlrlrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlrlrr : Hull :=
  (.fork 248 (.ray 20645636082454217662 5955939561104 1092565125629141)
    (.ray 20703654690454138195 5045388999675 831729286248836))
theorem keyTop18hlrlrr_ok : keyTop18hlrlrr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlrlr := Hull.fork 192 keyTop18hlrlrl keyTop18hlrlrr
theorem keyTop18hlrlr_ok : keyTop18hlrlr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hlrlrl_ok, keyTop18hlrlrr_ok⟩

def keyTop18hlrl := Hull.fork 149 keyTop18hlrll keyTop18hlrlr
theorem keyTop18hlrl_ok : keyTop18hlrl.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hlrll_ok, keyTop18hlrlr_ok⟩

def keyTop18hlrrll : Hull :=
  (.ray 20762344076070181328 4321581804918 556212095003021)
theorem keyTop18hlrrll_ok : keyTop18hlrrll.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlrrlr : Hull :=
  (.fork 504 (.ray 20825638751719136604 3701611371849 692832040146168)
    (.ray 20889708122543447423 3205845669729 550133172063857))
theorem keyTop18hlrrlr_ok : keyTop18hlrrlr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlrrl := Hull.fork 400 keyTop18hlrrll keyTop18hlrrlr
theorem keyTop18hlrrl_ok : keyTop18hlrrl.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hlrrll_ok, keyTop18hlrrlr_ok⟩

def keyTop18hlrrrl : Hull :=
  (.ray 20959016858597050311 2776479058899 416308741267462)
theorem keyTop18hlrrrl_ok : keyTop18hlrrrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlrrrr : Hull :=
  (.fork 841 (.ray 20998844106453435623 2569617275784 404938056288871)
    (.ray 21034270918450748792 2404618549574 473071085003785))
theorem keyTop18hlrrrr_ok : keyTop18hlrrrr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlrrr := Hull.fork 752 keyTop18hlrrrl keyTop18hlrrrr
theorem keyTop18hlrrr_ok : keyTop18hlrrr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hlrrrl_ok, keyTop18hlrrrr_ok⟩

def keyTop18hlrr := Hull.fork 630 keyTop18hlrrl keyTop18hlrrr
theorem keyTop18hlrr_ok : keyTop18hlrr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hlrrl_ok, keyTop18hlrrr_ok⟩

def keyTop18hlr := Hull.fork 316 keyTop18hlrl keyTop18hlrr
theorem keyTop18hlr_ok : keyTop18hlr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hlrl_ok, keyTop18hlrr_ok⟩

def keyTop18hl := Hull.fork 87 keyTop18hll keyTop18hlr
theorem keyTop18hl_ok : keyTop18hl.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hll_ok, keyTop18hlr_ok⟩

def keyTop18hrlll : Hull :=
  (.fork 1065 (.ray 21077581623504158046 2225462261944 441292760799916)
    (.ray 21116487037517396264 2082562211454 462968618287854))
theorem keyTop18hrlll_ok : keyTop18hrlll.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrllrl : Hull :=
  (.ray 21156979347529429080 1948837973459 331766370233002)
theorem keyTop18hrllrl_ok : keyTop18hrllrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrllrr : Hull :=
  (.fork 1458 (.ray 21199211182897812284 1823700356180 336075003623569)
    (.ray 21235790446427379823 1725579373780 369710249947344))
theorem keyTop18hrllrr_ok : keyTop18hrllrr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrllr := Hull.fork 1319 keyTop18hrllrl keyTop18hrllrr
theorem keyTop18hrllr_ok : keyTop18hrllr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrllrl_ok, keyTop18hrllrr_ok⟩

def keyTop18hrll := Hull.fork 1179 keyTop18hrlll keyTop18hrllr
theorem keyTop18hrll_ok : keyTop18hrll.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrlll_ok, keyTop18hrllr_ok⟩

def keyTop18hrlrl : Hull :=
  (.fork 1789 (.ray 21281464284679014010 1614777504050 322958160387340)
    (.ray 21321228295054236707 1527897247368 328551369105697))
theorem keyTop18hrlrl_ok : keyTop18hrlrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrlrrl : Hull :=
  (.ray 21362290831425584859 1445691429723 278567187312624)
theorem keyTop18hrlrrl_ok : keyTop18hrlrrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrlrrr : Hull :=
  (.fork 2352 (.ray 21405190551155377187 1367908551165 287280977143170)
    (.ray 21449461584270741488 1294310643252 323407720973050))
theorem keyTop18hrlrrr_ok : keyTop18hrlrrr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrlrr := Hull.fork 2155 keyTop18hrlrrl keyTop18hrlrrr
theorem keyTop18hrlrr_ok : keyTop18hrlrr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrlrrl_ok, keyTop18hrlrrr_ok⟩

def keyTop18hrlr := Hull.fork 1949 keyTop18hrlrl keyTop18hrlrr
theorem keyTop18hrlr_ok : keyTop18hrlr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrlrl_ok, keyTop18hrlrr_ok⟩

def keyTop18hrl := Hull.fork 1609 keyTop18hrll keyTop18hrlr
theorem keyTop18hrl_ok : keyTop18hrl.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrll_ok, keyTop18hrlr_ok⟩

def keyTop18hrrll : Hull :=
  (.fork 2842 (.ray 21495901648223745733 1224672541018 279589185626856)
    (.ray 21543870430963073895 1158781194100 242637206306837))
theorem keyTop18hrrll_ok : keyTop18hrrll.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrrlrl : Hull :=
  (.ray 21594121658896089360 1096435014934 260953677805593)
theorem keyTop18hrrlrl_ok : keyTop18hrrlrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrrlrr : Hull :=
  (.fork 3712 (.ray 21635552416410143778 1048982064731 265210229230243)
    (.ray 21678700067042286483 1003582845439 257750458613033))
theorem keyTop18hrrlrr_ok : keyTop18hrrlrr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrrlr := Hull.fork 3411 keyTop18hrrlrl keyTop18hrrlrr
theorem keyTop18hrrlr_ok : keyTop18hrrlr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrrlrl_ok, keyTop18hrrlrr_ok⟩

def keyTop18hrrl := Hull.fork 3150 keyTop18hrrll keyTop18hrrlr
theorem keyTop18hrrl_ok : keyTop18hrrl.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrrll_ok, keyTop18hrrlr_ok⟩

def keyTop18hrrrll : Hull :=
  (.ray 21734395095959261619 949586839801 217323134468996)
theorem keyTop18hrrrll_ok : keyTop18hrrrll.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrrrlr : Hull :=
  (.fork 4767 (.ray 21780924111183907476 908489377198 220128795755421)
    (.ray 21828860798528983103 869170584393 261069426382660))
theorem keyTop18hrrrlr_ok : keyTop18hrrrlr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrrrl := Hull.fork 4423 keyTop18hrrrll keyTop18hrrrlr
theorem keyTop18hrrrl_ok : keyTop18hrrrl.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrrrll_ok, keyTop18hrrrlr_ok⟩

def keyTop18hrrrrl : Hull :=
  (.ray 21878672948811212740 831553481785 188599673225629)
theorem keyTop18hrrrrl_ok : keyTop18hrrrrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrrrrr : Hull :=
  (.fork 6662 (.ray 21984266563490922925 761132942690 210263728414479)
    (.ray 22067648397551891196 712259529826 175796945821570))
theorem keyTop18hrrrrr_ok : keyTop18hrrrrr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrrrr := Hull.fork 5859 keyTop18hrrrrl keyTop18hrrrrr
theorem keyTop18hrrrr_ok : keyTop18hrrrr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrrrrl_ok, keyTop18hrrrrr_ok⟩

def keyTop18hrrr := Hull.fork 5166 keyTop18hrrrl keyTop18hrrrr
theorem keyTop18hrrr_ok : keyTop18hrrr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrrrl_ok, keyTop18hrrrr_ok⟩

def keyTop18hrr := Hull.fork 4027 keyTop18hrrl keyTop18hrrr
theorem keyTop18hrr_ok : keyTop18hrr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrrl_ok, keyTop18hrrr_ok⟩

def keyTop18hr := Hull.fork 2603 keyTop18hrl keyTop18hrr
theorem keyTop18hr_ok : keyTop18hr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrl_ok, keyTop18hrr_ok⟩

def keyTop18h := Hull.fork 944 keyTop18hl keyTop18hr
theorem keyTop18h_ok : keyTop18h.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hl_ok, keyTop18hr_ok⟩

def keyTop18face := curve 8 1 keyTop18f keyTop18h

def keyTop18 := row keyTop18face 7260
theorem keyTop18cdf1 : segment (cdf 8 keyTop18g) keyTop18f 1 1 = true := by decide +kernel
theorem keyTop18mono1 : segment keyTop18face (later keyTop18face) 2500 1 = true := by decide +kernel
theorem keyTop18mono2501 : segment keyTop18face (later keyTop18face) 2500 2501 = true := by decide +kernel
theorem keyTop18mono5001 : segment keyTop18face (later keyTop18face) 2259 5001 = true := by decide +kernel
theorem troot1 : sparseTest 18447261662779191468 14520 keyTop8face keyTop18face topStep (ur (2^19)) 1441 keyLimit = true := by decide +kernel

theorem keyTop8_major : Major 7260 keyTop8 keyTop8face := by
  refine major_row (by decide) ?_
  intro i hi he
  by_cases a : i < 2501
  · exact segment_ok keyTop8mono1 i hi a
  by_cases b : i < 5001
  · exact segment_ok keyTop8mono2501 i (by omega) b
  · exact segment_ok keyTop8mono5001 i (by omega) he

theorem keyTop18_major : Major 7260 keyTop18 keyTop18face := by
  refine major_row (by decide) ?_
  intro i hi he
  by_cases a : i < 2501
  · exact segment_ok keyTop18mono1 i hi a
  by_cases b : i < 5001
  · exact segment_ok keyTop18mono2501 i (by omega) b
  · exact segment_ok keyTop18mono5001 i (by omega) he

theorem keyTop_bound {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {z : ℝ}
    (hz : 1 ≤ z) (hu : z * S ≤ (18447261662779191468 : ℕ))
    (bal : BalAt π res (.join 19 1 shapeTop8 shapeTop18)) :
    Mo π res z (.join 19 1 shapeTop8 shapeTop18) 1 ≤ keyLimit / S := by
  have bal8 := bal.2.1
  have bal18 := bal.2.2
  have bal16 := bal18.2.1
  have bal17 := bal18.2.2
  have bal15 := bal17.2.1
  have bal12 := bal16.2.1
  have bal14 := bal15.2.1
  have bal13 := bal14.2.1
  have bal9 := bal13.2.1
  have bal5 := bal12.2.1
  have bal11 := bal12.2.2
  have bal4 := bal11.2.1
  have bal10 := bal11.2.2
  have bal3 := bal10.2.1
  have bal1 := bal9.2.1
  have bal7 := bal8.2.1
  have bal6 := bal7.2.1
  have bal2 := bal3.2.1

  have len : 5 < t0.length := by rw [t0,List.length_replicate]; decide
  have bd0 : Bd π res z shapeTop0 t0 := by
    intro j hj
    rw [shapeTop0, Mo_tip, t0_get j (le_trans hj (by decide)), div_self S_pos.ne']
  have v1 : Bounds 0 5 12 z keyTop0 keyTop0 keyTop1 := zeroRow_ok hz hu t0_tb t0_tb (by decide) len len
  have bd1 := v1.join hz t0_tb t0_tb len len rfl rfl bal1 bd0 bd0
  have v2 : Bounds 0 12 114 z keyTop1 keyTop1 keyTop2 := zeroRow_ok hz hu v1.1 v1.1 (by decide) v1.2.1 v1.2.1
  have bd2 := v2.join hz v1.1 v1.1 v1.2.1 v1.2.1 rfl rfl bal2 bd1 bd1
  have v3 : Bounds 4 114 120 z keyTop2 keyTop2 keyTop3 := by
    refine curve_ok hz hu v2.1 v2.1 (by decide) v2.2.1 v2.2.1 keyTop3h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop3cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop3cdf33 i (by omega) h33
    exact segment_ok keyTop3cdf65 i (by omega) (by omega)
  have bd3 := v3.join hz v2.1 v2.1 v2.2.1 v2.2.1 rfl rfl bal3 bd2 bd2
  have v4 : Bounds 4 120 158 z keyTop3 keyTop3 keyTop4 := by
    refine curve_ok hz hu v3.1 v3.1 (by decide) v3.2.1 v3.2.1 keyTop4h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop4cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop4cdf33 i (by omega) h33
    exact segment_ok keyTop4cdf65 i (by omega) (by omega)
  have bd4 := v4.join hz v3.1 v3.1 v3.2.1 v3.2.1 rfl rfl bal4 bd3 bd3
  have v5 : Bounds 5 158 208 z keyTop4 keyTop4 keyTop5 := by
    refine curve_ok hz hu v4.1 v4.1 (by decide) v4.2.1 v4.2.1 keyTop5h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop5cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop5cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok keyTop5cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok keyTop5cdf97 i (by omega) h97
    exact segment_ok keyTop5cdf129 i (by omega) (by omega)
  have bd5 := v5.join hz v4.1 v4.1 v4.2.1 v4.2.1 rfl rfl bal5 bd4 bd4
  have v6 : Bounds 5 208 546 z keyTop5 keyTop5 keyTop6 := by
    refine curve_ok hz hu v5.1 v5.1 (by decide) v5.2.1 v5.2.1 keyTop6h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop6cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop6cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok keyTop6cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok keyTop6cdf97 i (by omega) h97
    exact segment_ok keyTop6cdf129 i (by omega) (by omega)
  have bd6 := v6.join hz v5.1 v5.1 v5.2.1 v5.2.1 rfl rfl bal6 bd5 bd5
  have v7 : Bounds 7 546 1501 z keyTop6 keyTop6 keyTop7 := by
    refine curve_ok hz hu v6.1 v6.1 (by decide) v6.2.1 v6.2.1 keyTop7h_ok ?_
    intro i hi he
    exact segment_ok keyTop7cdf1 i (by omega) (by omega)
  have bd7 := v7.join hz v6.1 v6.1 v6.2.1 v6.2.1 rfl rfl bal7 bd6 bd6
  have v8 : Bounds 8 1501 7260 z keyTop7 keyTop7 keyTop8 := by
    refine curve_ok hz hu v7.1 v7.1 (by decide) v7.2.1 v7.2.1 keyTop8h_ok ?_
    intro i hi he
    exact segment_ok keyTop8cdf1 i (by omega) (by omega)
  have bd8 := v8.join hz v7.1 v7.1 v7.2.1 v7.2.1 rfl rfl bal8 bd7 bd7
  have v9 : Bounds 0 12 120 z keyTop1 keyTop1 keyTop9 := zeroRow_ok hz hu v1.1 v1.1 (by decide) v1.2.1 v1.2.1
  have bd9 := v9.join hz v1.1 v1.1 v1.2.1 v1.2.1 rfl rfl bal9 bd1 bd1
  have v10 : Bounds 4 120 158 z keyTop3 keyTop9 keyTop10 := by
    refine curve_ok hz hu v3.1 v9.1 (by decide) v3.2.1 v9.2.1 keyTop10h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop10cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop10cdf33 i (by omega) h33
    exact segment_ok keyTop10cdf65 i (by omega) (by omega)
  have bd10 := v10.join hz v3.1 v9.1 v3.2.1 v9.2.1 rfl rfl bal10 bd3 bd9
  have v11 : Bounds 5 158 208 z keyTop4 keyTop10 keyTop11 := by
    refine curve_ok hz hu v4.1 v10.1 (by decide) v4.2.1 v10.2.1 keyTop11h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop11cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop11cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok keyTop11cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok keyTop11cdf97 i (by omega) h97
    exact segment_ok keyTop11cdf129 i (by omega) (by omega)
  have bd11 := v11.join hz v4.1 v10.1 v4.2.1 v10.2.1 rfl rfl bal11 bd4 bd10
  have v12 : Bounds 5 208 546 z keyTop5 keyTop11 keyTop12 := by
    refine curve_ok hz hu v5.1 v11.1 (by decide) v5.2.1 v11.2.1 keyTop12h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop12cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop12cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok keyTop12cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok keyTop12cdf97 i (by omega) h97
    exact segment_ok keyTop12cdf129 i (by omega) (by omega)
  have bd12 := v12.join hz v5.1 v11.1 v5.2.1 v11.2.1 rfl rfl bal12 bd5 bd11
  have v13 : Bounds 4 120 158 z keyTop9 keyTop9 keyTop13 := by
    refine curve_ok hz hu v9.1 v9.1 (by decide) v9.2.1 v9.2.1 keyTop13h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop13cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop13cdf33 i (by omega) h33
    exact segment_ok keyTop13cdf65 i (by omega) (by omega)
  have bd13 := v13.join hz v9.1 v9.1 v9.2.1 v9.2.1 rfl rfl bal13 bd9 bd9
  have v14 : Bounds 5 158 208 z keyTop13 keyTop13 keyTop14 := by
    refine curve_ok hz hu v13.1 v13.1 (by decide) v13.2.1 v13.2.1 keyTop14h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop14cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop14cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok keyTop14cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok keyTop14cdf97 i (by omega) h97
    exact segment_ok keyTop14cdf129 i (by omega) (by omega)
  have bd14 := v14.join hz v13.1 v13.1 v13.2.1 v13.2.1 rfl rfl bal14 bd13 bd13
  have v15 : Bounds 5 208 546 z keyTop14 keyTop14 keyTop15 := by
    refine curve_ok hz hu v14.1 v14.1 (by decide) v14.2.1 v14.2.1 keyTop15h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop15cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop15cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok keyTop15cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok keyTop15cdf97 i (by omega) h97
    exact segment_ok keyTop15cdf129 i (by omega) (by omega)
  have bd15 := v15.join hz v14.1 v14.1 v14.2.1 v14.2.1 rfl rfl bal15 bd14 bd14
  have v16 : Bounds 7 546 1501 z keyTop12 keyTop15 keyTop16 := by
    refine curve_ok hz hu v12.1 v15.1 (by decide) v12.2.1 v15.2.1 keyTop16h_ok ?_
    intro i hi he
    exact segment_ok keyTop16cdf1 i (by omega) (by omega)
  have bd16 := v16.join hz v12.1 v15.1 v12.2.1 v15.2.1 rfl rfl bal16 bd12 bd15
  have v17 : Bounds 7 546 1501 z keyTop15 keyTop15 keyTop17 := by
    refine curve_ok hz hu v15.1 v15.1 (by decide) v15.2.1 v15.2.1 keyTop17h_ok ?_
    intro i hi he
    exact segment_ok keyTop17cdf1 i (by omega) (by omega)
  have bd17 := v17.join hz v15.1 v15.1 v15.2.1 v15.2.1 rfl rfl bal17 bd15 bd15
  have v18 : Bounds 8 1501 7260 z keyTop16 keyTop17 keyTop18 := by
    refine curve_ok hz hu v16.1 v17.1 (by decide) v16.2.1 v17.2.1 keyTop18h_ok ?_
    intro i hi he
    exact segment_ok keyTop18cdf1 i (by omega) (by omega)
  have bd18 := v18.join hz v16.1 v17.1 v16.2.1 v17.2.1 rfl rfl bal18 bd16 bd17
  exact top_join hz hu bal v8.1 v18.1 v8.2.1 v18.2.1 bd8 bd18
    keyTop8_major keyTop18_major troot1

end
end Next60.Cost.Fraction
