-- Modified from UnsentTab60 in Yukon 51500e80. Split into smaller kernel checks.
import ShrincsGolfCandidate.Match.Unsent60Sign17

-- Check the large numeric proofs one at a time to bound peak memory.
set_option Elab.async false

namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 3000000

def signTop18g := grid Nat.mul 18446798701602677395 1501 signTop16 signTop17

def signTop18f (_ : ℕ) := 18604748102564247805

def signTop18hllll : Hull :=
  (.fork 2 (.ray 18608183469886154548 17483008871121 863136731458145)
    (.ray 18610857822884947563 12271495968668 806585856304300))
theorem signTop18hllll_ok : signTop18hllll.valid 8 signTop18g = true := by decide +kernel

def signTop18hlllrl : Hull :=
  (.ray 18614681597538504138 8240698149296 876122735539796)
theorem signTop18hlllrl_ok : signTop18hlllrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hlllrr : Hull :=
  (.fork 11 (.ray 18618838521317710033 5784227123807 937712117748023)
    (.ray 18623745984059207964 4150821767497 510528328824798))
theorem signTop18hlllrr_ok : signTop18hlllrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hlllr := Hull.fork 7 signTop18hlllrl signTop18hlllrr
theorem signTop18hlllr_ok : signTop18hlllr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hlllrl_ok, signTop18hlllrr_ok⟩

def signTop18hlll := Hull.fork 4 signTop18hllll signTop18hlllr
theorem signTop18hlll_ok : signTop18hlll.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hllll_ok, signTop18hlllr_ok⟩

def signTop18hllrl : Hull :=
  (.fork 23 (.ray 18628059257319758606 3148048216281 261312772179782)
    (.ray 18632436307558793081 2414083978768 187398289693417))
theorem signTop18hllrl_ok : signTop18hllrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hllrrl : Hull :=
  (.ray 18637239559868582505 1851242756196 182508492279725)
theorem signTop18hllrrl_ok : signTop18hllrrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hllrrr : Hull :=
  (.fork 68 (.ray 18642159492388824586 1451382182573 204925341304619)
    (.ray 18646902687809018022 1176281665091 213131196219388))
theorem signTop18hllrrr_ok : signTop18hllrrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hllrr := Hull.fork 49 signTop18hllrrl signTop18hllrrr
theorem signTop18hllrr_ok : signTop18hllrr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hllrrl_ok, signTop18hllrrr_ok⟩

def signTop18hllr := Hull.fork 34 signTop18hllrl signTop18hllrr
theorem signTop18hllr_ok : signTop18hllr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hllrl_ok, signTop18hllrr_ok⟩

def signTop18hll := Hull.fork 16 signTop18hlll signTop18hllr
theorem signTop18hll_ok : signTop18hll.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hlll_ok, signTop18hllr_ok⟩

def signTop18hlrll : Hull :=
  (.fork 125 (.ray 18651999559961062973 963927957026 99150378115798)
    (.ray 18657536720806328936 789910387887 99578127881823))
theorem signTop18hlrll_ok : signTop18hlrll.valid 8 signTop18g = true := by decide +kernel

def signTop18hlrlrl : Hull :=
  (.ray 18663523419157844232 640187758602 83124000488112)
theorem signTop18hlrlrl_ok : signTop18hlrlrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hlrlrr : Hull :=
  (.fork 266 (.ray 18668903721267945534 536349686423 115441539037181)
    (.ray 18674873817972747974 449354087548 56880770160144))
theorem signTop18hlrlrr_ok : signTop18hlrlrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hlrlr := Hull.fork 204 signTop18hlrlrl signTop18hlrlrr
theorem signTop18hlrlr_ok : signTop18hlrlr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hlrlrl_ok, signTop18hlrlrr_ok⟩

def signTop18hlrl := Hull.fork 156 signTop18hlrll signTop18hlrlr
theorem signTop18hlrl_ok : signTop18hlrl.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hlrll_ok, signTop18hlrlr_ok⟩

def signTop18hlrrl : Hull :=
  (.fork 436 (.ray 18680888790304497547 380656342633 55337952381192)
    (.ray 18686959768435549451 326047708978 70070043132462))
theorem signTop18hlrrl_ok : signTop18hlrrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hlrrrl : Hull :=
  (.ray 18693563726779456153 279273183247 48714782153467)
theorem signTop18hlrrrl_ok : signTop18hlrrrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hlrrrr : Hull :=
  (.fork 814 (.ray 18700172039634240392 241869455014 38668365315659)
    (.ray 18703917583262605093 223848952902 45487028653059))
theorem signTop18hlrrrr_ok : signTop18hlrrrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hlrrr := Hull.fork 690 signTop18hlrrrl signTop18hlrrrr
theorem signTop18hlrrr_ok : signTop18hlrrr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hlrrrl_ok, signTop18hlrrrr_ok⟩

def signTop18hlrr := Hull.fork 550 signTop18hlrrl signTop18hlrrr
theorem signTop18hlrr_ok : signTop18hlrr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hlrrl_ok, signTop18hlrrr_ok⟩

def signTop18hlr := Hull.fork 342 signTop18hlrl signTop18hlrr
theorem signTop18hlr_ok : signTop18hlr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hlrl_ok, signTop18hlrr_ok⟩

def signTop18hl := Hull.fork 92 signTop18hll signTop18hlr
theorem signTop18hl_ok : signTop18hl.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hll_ok, signTop18hlr_ok⟩

def signTop18hrlll : Hull :=
  (.fork 1036 (.ray 18707866034620042506 207171069668 44518168920330)
    (.ray 18711968537870419685 191735773391 33470908026460))
theorem signTop18hrlll_ok : signTop18hrlll.valid 8 signTop18g = true := by decide +kernel

def signTop18hrllrl : Hull :=
  (.ray 18716270434076175317 177450485035 33359538236315)
theorem signTop18hrllrl_ok : signTop18hrllrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hrllrr : Hull :=
  (.fork 1471 (.ray 18720088759159368431 166056140721 31705325557106)
    (.ray 18724738249131946148 153684115347 38675335685209))
theorem signTop18hrllrr_ok : signTop18hrllrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hrllr := Hull.fork 1309 signTop18hrllrl signTop18hrllrr
theorem signTop18hrllr_ok : signTop18hrllr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrllrl_ok, signTop18hrllrr_ok⟩

def signTop18hrll := Hull.fork 1177 signTop18hrlll signTop18hrllr
theorem signTop18hrll_ok : signTop18hrll.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrlll_ok, signTop18hrllr_ok⟩

def signTop18hrlrl : Hull :=
  (.fork 1827 (.ray 18728916474449794586 143815842935 34210519265460)
    (.ray 18733242988000825412 134581226124 25040837693949))
theorem signTop18hrlrl_ok : signTop18hrlrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hrlrrl : Hull :=
  (.ray 18737757724309163484 125939576999 26295928775883)
theorem signTop18hrlrrl_ok : signTop18hrlrrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hrlrrr : Hull :=
  (.fork 2481 (.ray 18741643605608355777 119163620096 30496669939001)
    (.ray 18746505368588436786 111511957060 27514979446986))
theorem signTop18hrlrrr_ok : signTop18hrlrrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hrlrr := Hull.fork 2243 signTop18hrlrrl signTop18hrlrrr
theorem signTop18hrlrr_ok : signTop18hrlrr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrlrrl_ok, signTop18hrlrrr_ok⟩

def signTop18hrlr := Hull.fork 2042 signTop18hrlrl signTop18hrlrr
theorem signTop18hrlr_ok : signTop18hrlr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrlrl_ok, signTop18hrlrr_ok⟩

def signTop18hrl := Hull.fork 1653 signTop18hrll signTop18hrlr
theorem signTop18hrl_ok : signTop18hrl.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrll_ok, signTop18hrlr_ok⟩

def signTop18hrrll : Hull :=
  (.fork 3017 (.ray 18750713765366583144 105512252811 23375678603262)
    (.ray 18755946155581281843 98737163198 22435382161074))
theorem signTop18hrrll_ok : signTop18hrrll.valid 8 signTop18g = true := by decide +kernel

def signTop18hrrlrl : Hull :=
  (.ray 18760493407525387463 93424784210 23641257475663)
theorem signTop18hrrlrl_ok : signTop18hrrlrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hrrlrr : Hull :=
  (.fork 4011 (.ray 18765188872209226656 88398228408 20256864358015)
    (.ray 18770073410204890193 83642117578 18562318765561))
theorem signTop18hrrlrr_ok : signTop18hrrlrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hrrlr := Hull.fork 3647 signTop18hrrlrl signTop18hrrlrr
theorem signTop18hrrlr_ok : signTop18hrrlr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrrlrl_ok, signTop18hrrlrr_ok⟩

def signTop18hrrl := Hull.fork 3345 signTop18hrrll signTop18hrrlr
theorem signTop18hrrl_ok : signTop18hrrl.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrrll_ok, signTop18hrrlr_ok⟩

def signTop18hrrrl : Hull :=
  (.fork 4787 (.ray 18775110075607949430 79141900907 21464985652816)
    (.ray 18779309276899942717 75716694094 19079600871108))
theorem signTop18hrrrl_ok : signTop18hrrrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hrrrrl : Hull :=
  (.ray 18784751145557391318 71642890860 17033876556997)
theorem signTop18hrrrrl_ok : signTop18hrrrrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hrrrrr : Hull :=
  (.fork 6821 (.ray 18793748153110045127 65575775386 20645076599775)
    (.ray 18803450454194211429 60022456742 14920133887886))
theorem signTop18hrrrrr_ok : signTop18hrrrrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hrrrr := Hull.fork 5795 signTop18hrrrrl signTop18hrrrrr
theorem signTop18hrrrr_ok : signTop18hrrrr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrrrrl_ok, signTop18hrrrrr_ok⟩

def signTop18hrrr := Hull.fork 5217 signTop18hrrrl signTop18hrrrr
theorem signTop18hrrr_ok : signTop18hrrr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrrrl_ok, signTop18hrrrr_ok⟩

def signTop18hrr := Hull.fork 4375 signTop18hrrl signTop18hrrr
theorem signTop18hrr_ok : signTop18hrr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrrl_ok, signTop18hrrr_ok⟩

def signTop18hr := Hull.fork 2738 signTop18hrl signTop18hrr
theorem signTop18hr_ok : signTop18hr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrl_ok, signTop18hrr_ok⟩

def signTop18h := Hull.fork 925 signTop18hl signTop18hr
theorem signTop18h_ok : signTop18h.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hl_ok, signTop18hr_ok⟩

def signTop18face := curve 8 1 signTop18f signTop18h

def signTop18 := row signTop18face 7260
theorem signTop18cdf1 : segment (cdf 8 signTop18g) signTop18f 1 1 = true := by decide +kernel
theorem signTop18mono1 : segment signTop18face (later signTop18face) 2500 1 = true := by decide +kernel
theorem signTop18mono2501 : segment signTop18face (later signTop18face) 2500 2501 = true := by decide +kernel
theorem signTop18mono5001 : segment signTop18face (later signTop18face) 2259 5001 = true := by decide +kernel
theorem troot0 : sparseTest 18446798701602677395 14520 signTop8face signTop18face topStep (ur (2^19)) 1441 topLimit = true := by decide +kernel

theorem signTop8_major : Major 7260 signTop8 signTop8face := by
  refine major_row (by decide) ?_
  intro i hi he
  by_cases a : i < 2501
  · exact segment_ok signTop8mono1 i hi a
  by_cases b : i < 5001
  · exact segment_ok signTop8mono2501 i (by omega) b
  · exact segment_ok signTop8mono5001 i (by omega) he

theorem signTop18_major : Major 7260 signTop18 signTop18face := by
  refine major_row (by decide) ?_
  intro i hi he
  by_cases a : i < 2501
  · exact segment_ok signTop18mono1 i hi a
  by_cases b : i < 5001
  · exact segment_ok signTop18mono2501 i (by omega) b
  · exact segment_ok signTop18mono5001 i (by omega) he

theorem signTop_bound {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {z : ℝ}
    (hz : 1 ≤ z) (hu : z * S ≤ (18446798701602677395 : ℕ))
    (bal : BalAt π res (.join 19 1 shapeTop8 shapeTop18)) :
    Mo π res z (.join 19 1 shapeTop8 shapeTop18) 1 ≤ topLimit / S := by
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
  have v1 : Bounds 0 5 12 z signTop0 signTop0 signTop1 := zeroRow_ok hz hu t0_tb t0_tb (by decide) len len
  have bd1 := v1.join hz t0_tb t0_tb len len rfl rfl bal1 bd0 bd0
  have v2 : Bounds 0 12 114 z signTop1 signTop1 signTop2 := zeroRow_ok hz hu v1.1 v1.1 (by decide) v1.2.1 v1.2.1
  have bd2 := v2.join hz v1.1 v1.1 v1.2.1 v1.2.1 rfl rfl bal2 bd1 bd1
  have v3 : Bounds 4 114 120 z signTop2 signTop2 signTop3 := by
    refine curve_ok hz hu v2.1 v2.1 (by decide) v2.2.1 v2.2.1 signTop3h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop3cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop3cdf33 i (by omega) h33
    exact segment_ok signTop3cdf65 i (by omega) (by omega)
  have bd3 := v3.join hz v2.1 v2.1 v2.2.1 v2.2.1 rfl rfl bal3 bd2 bd2
  have v4 : Bounds 4 120 158 z signTop3 signTop3 signTop4 := by
    refine curve_ok hz hu v3.1 v3.1 (by decide) v3.2.1 v3.2.1 signTop4h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop4cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop4cdf33 i (by omega) h33
    exact segment_ok signTop4cdf65 i (by omega) (by omega)
  have bd4 := v4.join hz v3.1 v3.1 v3.2.1 v3.2.1 rfl rfl bal4 bd3 bd3
  have v5 : Bounds 5 158 208 z signTop4 signTop4 signTop5 := by
    refine curve_ok hz hu v4.1 v4.1 (by decide) v4.2.1 v4.2.1 signTop5h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop5cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop5cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok signTop5cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok signTop5cdf97 i (by omega) h97
    exact segment_ok signTop5cdf129 i (by omega) (by omega)
  have bd5 := v5.join hz v4.1 v4.1 v4.2.1 v4.2.1 rfl rfl bal5 bd4 bd4
  have v6 : Bounds 5 208 546 z signTop5 signTop5 signTop6 := by
    refine curve_ok hz hu v5.1 v5.1 (by decide) v5.2.1 v5.2.1 signTop6h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop6cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop6cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok signTop6cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok signTop6cdf97 i (by omega) h97
    exact segment_ok signTop6cdf129 i (by omega) (by omega)
  have bd6 := v6.join hz v5.1 v5.1 v5.2.1 v5.2.1 rfl rfl bal6 bd5 bd5
  have v7 : Bounds 7 546 1501 z signTop6 signTop6 signTop7 := by
    refine curve_ok hz hu v6.1 v6.1 (by decide) v6.2.1 v6.2.1 signTop7h_ok ?_
    intro i hi he
    exact segment_ok signTop7cdf1 i (by omega) (by omega)
  have bd7 := v7.join hz v6.1 v6.1 v6.2.1 v6.2.1 rfl rfl bal7 bd6 bd6
  have v8 : Bounds 8 1501 7260 z signTop7 signTop7 signTop8 := by
    refine curve_ok hz hu v7.1 v7.1 (by decide) v7.2.1 v7.2.1 signTop8h_ok ?_
    intro i hi he
    exact segment_ok signTop8cdf1 i (by omega) (by omega)
  have bd8 := v8.join hz v7.1 v7.1 v7.2.1 v7.2.1 rfl rfl bal8 bd7 bd7
  have v9 : Bounds 0 12 120 z signTop1 signTop1 signTop9 := zeroRow_ok hz hu v1.1 v1.1 (by decide) v1.2.1 v1.2.1
  have bd9 := v9.join hz v1.1 v1.1 v1.2.1 v1.2.1 rfl rfl bal9 bd1 bd1
  have v10 : Bounds 4 120 158 z signTop3 signTop9 signTop10 := by
    refine curve_ok hz hu v3.1 v9.1 (by decide) v3.2.1 v9.2.1 signTop10h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop10cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop10cdf33 i (by omega) h33
    exact segment_ok signTop10cdf65 i (by omega) (by omega)
  have bd10 := v10.join hz v3.1 v9.1 v3.2.1 v9.2.1 rfl rfl bal10 bd3 bd9
  have v11 : Bounds 5 158 208 z signTop4 signTop10 signTop11 := by
    refine curve_ok hz hu v4.1 v10.1 (by decide) v4.2.1 v10.2.1 signTop11h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop11cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop11cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok signTop11cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok signTop11cdf97 i (by omega) h97
    exact segment_ok signTop11cdf129 i (by omega) (by omega)
  have bd11 := v11.join hz v4.1 v10.1 v4.2.1 v10.2.1 rfl rfl bal11 bd4 bd10
  have v12 : Bounds 5 208 546 z signTop5 signTop11 signTop12 := by
    refine curve_ok hz hu v5.1 v11.1 (by decide) v5.2.1 v11.2.1 signTop12h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop12cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop12cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok signTop12cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok signTop12cdf97 i (by omega) h97
    exact segment_ok signTop12cdf129 i (by omega) (by omega)
  have bd12 := v12.join hz v5.1 v11.1 v5.2.1 v11.2.1 rfl rfl bal12 bd5 bd11
  have v13 : Bounds 4 120 158 z signTop9 signTop9 signTop13 := by
    refine curve_ok hz hu v9.1 v9.1 (by decide) v9.2.1 v9.2.1 signTop13h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop13cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop13cdf33 i (by omega) h33
    exact segment_ok signTop13cdf65 i (by omega) (by omega)
  have bd13 := v13.join hz v9.1 v9.1 v9.2.1 v9.2.1 rfl rfl bal13 bd9 bd9
  have v14 : Bounds 5 158 208 z signTop13 signTop13 signTop14 := by
    refine curve_ok hz hu v13.1 v13.1 (by decide) v13.2.1 v13.2.1 signTop14h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop14cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop14cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok signTop14cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok signTop14cdf97 i (by omega) h97
    exact segment_ok signTop14cdf129 i (by omega) (by omega)
  have bd14 := v14.join hz v13.1 v13.1 v13.2.1 v13.2.1 rfl rfl bal14 bd13 bd13
  have v15 : Bounds 5 208 546 z signTop14 signTop14 signTop15 := by
    refine curve_ok hz hu v14.1 v14.1 (by decide) v14.2.1 v14.2.1 signTop15h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop15cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop15cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok signTop15cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok signTop15cdf97 i (by omega) h97
    exact segment_ok signTop15cdf129 i (by omega) (by omega)
  have bd15 := v15.join hz v14.1 v14.1 v14.2.1 v14.2.1 rfl rfl bal15 bd14 bd14
  have v16 : Bounds 7 546 1501 z signTop12 signTop15 signTop16 := by
    refine curve_ok hz hu v12.1 v15.1 (by decide) v12.2.1 v15.2.1 signTop16h_ok ?_
    intro i hi he
    exact segment_ok signTop16cdf1 i (by omega) (by omega)
  have bd16 := v16.join hz v12.1 v15.1 v12.2.1 v15.2.1 rfl rfl bal16 bd12 bd15
  have v17 : Bounds 7 546 1501 z signTop15 signTop15 signTop17 := by
    refine curve_ok hz hu v15.1 v15.1 (by decide) v15.2.1 v15.2.1 signTop17h_ok ?_
    intro i hi he
    exact segment_ok signTop17cdf1 i (by omega) (by omega)
  have bd17 := v17.join hz v15.1 v15.1 v15.2.1 v15.2.1 rfl rfl bal17 bd15 bd15
  have v18 : Bounds 8 1501 7260 z signTop16 signTop17 signTop18 := by
    refine curve_ok hz hu v16.1 v17.1 (by decide) v16.2.1 v17.2.1 signTop18h_ok ?_
    intro i hi he
    exact segment_ok signTop18cdf1 i (by omega) (by omega)
  have bd18 := v18.join hz v16.1 v17.1 v16.2.1 v17.2.1 rfl rfl bal18 bd16 bd17
  exact top_join hz hu bal v8.1 v18.1 v8.2.1 v18.2.1 bd8 bd18
    signTop8_major signTop18_major troot0

end
end Next60.Cost.Fraction
