import ShrincsGolfCandidate.Match.Unsent60RootChecks
import ShrincsGolfCandidate.Match.UnsentTab60
import ShrincsGolfCandidate.Match.UnsentBud60Sign
import ShrincsGolfCandidate.Match.Unsent0Law

/-! # Stopped search costs, before the winning reread
The two top moments and three HT list moments use plain Merkle reduction.
The F bound must account for shared guards and the delayed twin test.
-/
namespace Next60.Cost

/-! HT 1 has a deep left half and a mixed right half. The shallow
portion skips one four-bit match. Each mixed join uses the deep row
on the left and the appropriate shorter branch on the right. -/
namespace Fraction
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 3000000

def shapeU0 := Shp.tip 3
def shapeU1 := Shp.join 0 9 shapeU0 shapeU0
def shapeU2 := Shp.join 0 66 shapeU1 shapeU1
def shapeU3 := Shp.join 4 73 shapeU2 shapeU2
def shapeU4 := Shp.join 4 107 shapeU3 shapeU3
def shapeU5 := Shp.join 5 149 shapeU4 shapeU4
def shapeU6 := Shp.join 5 388 shapeU5 shapeU5
def shapeU7 := Shp.join 7 837 shapeU6 shapeU6
def shapeU8 := Shp.join 8 2229 shapeU7 shapeU7
def shapeU9 := Shp.join 9 8758 shapeU8 shapeU8
def shapeU10 := Shp.join 0 73 shapeU1 shapeU1
def shapeU11 := Shp.join 4 107 shapeU10 shapeU10
def shapeU12 := Shp.join 5 149 shapeU11 shapeU11
def shapeU13 := Shp.join 5 388 shapeU12 shapeU12
def shapeU14 := Shp.join 7 837 shapeU6 shapeU13
def shapeU15 := Shp.join 8 2229 shapeU7 shapeU14
def shapeU16 := Shp.join 9 8758 shapeU8 shapeU15

theorem shape1 : tr 1 = .join 6 (mT 1) shapeU9 shapeU16 := by rfl

/-- Identify the small integer checker with the original root test before
substituting any of the four grids. -/
theorem root_checked (i : ℕ) {f g step : ℕ → ℕ} {n : ℕ}
    (h : RootChecks.check f g step n (params i).E0 (params i).E1 (params i).R0 = true) :
    sparseTest rate (2*8758) f g step (tilt (params i)) n (params i).R0 = true := h

theorem rootHT1 : sparseTest rate (2*8758) faceU9 faceU16 rootStep
    (tilt (params 1)) 1146 (params 1).R0 = true :=
  root_checked 1 RootChecks.ht1

theorem by_cdf {C n zn b : ℕ} {z : ℝ} {A B : List ℕ}
    (hz : 1 ≤ z) (hu : z * S ≤ zn) (a : Tb A) (d : Tb B)
    (hc : 0 < C) (ha : C < A.length) (hd : C < B.length)
    {f : ℕ → ℕ} (init : ∀ i, 1 ≤ i → i ≤ n → cdf b (grid Nat.mul zn C A B) i ≤ f i) :
    Bounds b C n z A B (row f n) := by
  refine of_bound a d ?_
  intro T ht hn
  exact (cdf_ok (by omega) (cost_mono hz a.1 d.1 ha hd)
    (grid_ok Nat.mul (zero_le_one.trans hz) hu hc ha hd) ht).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (init T ht hn)) S_pos.le)

theorem majorU9 : Major 8758 outU9 faceU9 := by
  refine major_row (by decide) ?_
  intro i hi he
  by_cases a : i < 3001
  · exact segment_ok monoU9_1 i hi a
  by_cases b : i < 6001
  · exact segment_ok monoU9_3001 i (by omega) b
  · exact segment_ok monoU9_6001 i (by omega) he

theorem majorU16 : Major 8758 outU16 faceU16 := by
  refine major_row (by decide) ?_
  intro i hi he
  by_cases a : i < 3001
  · exact segment_ok monoU16_1 i hi a
  by_cases b : i < 6001
  · exact segment_ok monoU16_3001 i (by omega) b
  · exact segment_ok monoU16_6001 i (by omega) he

theorem halves1 {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {z : ℝ}
    (hz : 1 ≤ z) (lo : (18446798701602677371 : ℕ) ≤ z * S) (hu : z * S ≤ rate)
    (bal : BalAt π res (.join 6 (mT 1) shapeU9 shapeU16)) :
    Tb outU9 ∧ Tb outU16 ∧ Bd π res z shapeU9 outU9 ∧ Bd π res z shapeU16 outU16 ∧
      RootPay (params 1) z outU9 outU16 := by
  have bal9 := bal.2.1
  have bal16 := bal.2.2
  have bal8 := bal9.2.1
  have bal7 := bal8.2.1
  have bal6 := bal7.2.1
  have bal5 := bal6.2.1
  have bal4 := bal5.2.1
  have bal3 := bal4.2.1
  have bal2 := bal3.2.1
  have bal1 := bal2.2.1
  have bal15 := bal16.2.2
  have bal14 := bal15.2.2
  have bal13 := bal14.2.2
  have bal12 := bal13.2.2
  have bal11 := bal12.2.2
  have bal10 := bal11.2.2

  have len : 3 < t0.length := by rw [t0,List.length_replicate]; decide
  have bd0 : Bd π res z shapeU0 t0 := by
    intro j hj
    rw [shapeU0, ShrincsGolfCandidate.Match.Mo_tip, t0_get j (le_trans hj (by decide)), div_self S_pos.ne']
  have v1 : Bounds 0 3 9 z t0 t0 outU1 := zeroRow_ok hz hu t0_tb t0_tb (by decide) len len
  have bd1 := v1.join hz t0_tb t0_tb len len rfl rfl bal1 bd0 bd0
  have v2 : Bounds 0 9 66 z outU1 outU1 outU2 := zeroRow_ok hz hu v1.1 v1.1 (by decide) v1.2.1 v1.2.1
  have bd2 := v2.join hz v1.1 v1.1 v1.2.1 v1.2.1 rfl rfl bal2 bd1 bd1
  have v3 : Bounds 4 66 73 z outU2 outU2 outU3 := tail_ok hz hu v2.1 v2.1 (by decide) v2.2.1 v2.2.1
  have bd3 := v3.join hz v2.1 v2.1 v2.2.1 v2.2.1 rfl rfl bal3 bd2 bd2
  have v4 : Bounds 4 73 107 z outU3 outU3 outU4 := by
    refine curve_ok hz hu v3.1 v3.1 (by decide) v3.2.1 v3.2.1 hullU4_ok ?_
    intro i hi he
    by_cases h1 : i < 41
    · exact segment_ok cdfU4_1 i (by omega) h1
    exact segment_ok cdfU4_41 i (by omega) (by omega)
  have bd4 := v4.join hz v3.1 v3.1 v3.2.1 v3.2.1 rfl rfl bal4 bd3 bd3
  have v5 : Bounds 5 107 149 z outU4 outU4 outU5 := by
    refine by_cdf hz hu v4.1 v4.1 (by decide) v4.2.1 v4.2.1 ?_
    intro i hi he
    by_cases h1 : i < 41
    · exact segment_ok cdfU5_1 i (by omega) h1
    by_cases h41 : i < 81
    · exact segment_ok cdfU5_41 i (by omega) h41
    by_cases h81 : i < 121
    · exact segment_ok cdfU5_81 i (by omega) h81
    exact segment_ok cdfU5_121 i (by omega) (by omega)
  have bd5 := v5.join hz v4.1 v4.1 v4.2.1 v4.2.1 rfl rfl bal5 bd4 bd4
  have v6 : Bounds 5 149 388 z outU5 outU5 outU6 := by
    refine curve_ok hz hu v5.1 v5.1 (by decide) v5.2.1 v5.2.1 hullU6_ok ?_
    intro i hi he
    by_cases h1 : i < 41
    · exact segment_ok cdfU6_1 i (by omega) h1
    by_cases h41 : i < 81
    · exact segment_ok cdfU6_41 i (by omega) h41
    by_cases h81 : i < 121
    · exact segment_ok cdfU6_81 i (by omega) h81
    exact segment_ok cdfU6_121 i (by omega) (by omega)
  have bd6 := v6.join hz v5.1 v5.1 v5.2.1 v5.2.1 rfl rfl bal6 bd5 bd5
  have v7 : Bounds 7 388 837 z outU6 outU6 outU7 := by
    refine curve_ok hz hu v6.1 v6.1 (by decide) v6.2.1 v6.2.1 hullU7_ok ?_
    intro i hi he
    exact segment_ok cdfU7_1 i (by omega) (by omega)
  have bd7 := v7.join hz v6.1 v6.1 v6.2.1 v6.2.1 rfl rfl bal7 bd6 bd6
  have v8 : Bounds 8 837 2229 z outU7 outU7 outU8 := by
    refine curve_ok hz hu v7.1 v7.1 (by decide) v7.2.1 v7.2.1 hullU8_ok ?_
    intro i hi he
    exact segment_ok cdfU8_1 i (by omega) (by omega)
  have bd8 := v8.join hz v7.1 v7.1 v7.2.1 v7.2.1 rfl rfl bal8 bd7 bd7
  have v9 : Bounds 9 2229 8758 z outU8 outU8 outU9 := by
    refine curve_ok hz hu v8.1 v8.1 (by decide) v8.2.1 v8.2.1 hullU9_ok ?_
    intro i hi he
    exact segment_ok cdfU9_1 i (by omega) (by omega)
  have bd9 := v9.join hz v8.1 v8.1 v8.2.1 v8.2.1 rfl rfl bal9 bd8 bd8
  have v10 : Bounds 0 9 73 z outU1 outU1 outU10 := zeroRow_ok hz hu v1.1 v1.1 (by decide) v1.2.1 v1.2.1
  have bd10 := v10.join hz v1.1 v1.1 v1.2.1 v1.2.1 rfl rfl bal10 bd1 bd1
  have v11 : Bounds 4 73 107 z outU10 outU10 outU11 := by
    refine curve_ok hz hu v10.1 v10.1 (by decide) v10.2.1 v10.2.1 hullU11_ok ?_
    intro i hi he
    by_cases h1 : i < 41
    · exact segment_ok cdfU11_1 i (by omega) h1
    exact segment_ok cdfU11_41 i (by omega) (by omega)
  have bd11 := v11.join hz v10.1 v10.1 v10.2.1 v10.2.1 rfl rfl bal11 bd10 bd10
  have v12 : Bounds 5 107 149 z outU11 outU11 outU12 := by
    refine by_cdf hz hu v11.1 v11.1 (by decide) v11.2.1 v11.2.1 ?_
    intro i hi he
    by_cases h1 : i < 41
    · exact segment_ok cdfU12_1 i (by omega) h1
    by_cases h41 : i < 81
    · exact segment_ok cdfU12_41 i (by omega) h41
    by_cases h81 : i < 121
    · exact segment_ok cdfU12_81 i (by omega) h81
    exact segment_ok cdfU12_121 i (by omega) (by omega)
  have bd12 := v12.join hz v11.1 v11.1 v11.2.1 v11.2.1 rfl rfl bal12 bd11 bd11
  have v13 : Bounds 5 149 388 z outU12 outU12 outU13 := by
    refine curve_ok hz hu v12.1 v12.1 (by decide) v12.2.1 v12.2.1 hullU13_ok ?_
    intro i hi he
    by_cases h1 : i < 41
    · exact segment_ok cdfU13_1 i (by omega) h1
    by_cases h41 : i < 81
    · exact segment_ok cdfU13_41 i (by omega) h41
    by_cases h81 : i < 121
    · exact segment_ok cdfU13_81 i (by omega) h81
    exact segment_ok cdfU13_121 i (by omega) (by omega)
  have bd13 := v13.join hz v12.1 v12.1 v12.2.1 v12.2.1 rfl rfl bal13 bd12 bd12
  have v14 : Bounds 7 388 837 z outU6 outU13 outU14 := by
    refine curve_ok hz hu v6.1 v13.1 (by decide) v6.2.1 v13.2.1 hullU14_ok ?_
    intro i hi he
    exact segment_ok cdfU14_1 i (by omega) (by omega)
  have bd14 := v14.join hz v6.1 v13.1 v6.2.1 v13.2.1 rfl rfl bal14 bd6 bd13
  have v15 : Bounds 8 837 2229 z outU7 outU14 outU15 := by
    refine curve_ok hz hu v7.1 v14.1 (by decide) v7.2.1 v14.2.1 hullU15_ok ?_
    intro i hi he
    exact segment_ok cdfU15_1 i (by omega) (by omega)
  have bd15 := v15.join hz v7.1 v14.1 v7.2.1 v14.2.1 rfl rfl bal15 bd7 bd14
  have v16 : Bounds 9 2229 8758 z outU8 outU15 outU16 := by
    refine curve_ok hz hu v8.1 v15.1 (by decide) v8.2.1 v15.2.1 hullU16_ok ?_
    intro i hi he
    exact segment_ok cdfU16_1 i (by omega) (by omega)
  have bd16 := v16.join hz v8.1 v15.1 v8.2.1 v15.2.1 rfl rfl bal16 bd8 bd15

  exact ⟨v9.1,v16.1,bd9,bd16,
    sparse_pay (params_ok 1 (by decide)).1 hz lo hu majorU9 majorU16
      (by decide) (by decide) v9.1.1 v16.1.1 v9.2.1 v16.2.1 rootHT1⟩
end
end Fraction

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Finset
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2769.BudU ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.BudU60
open ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE)
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks compBlocks_bind compBlocks_pure compBlocks_hQuery)
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.Match (Shp errF errG BalAt Mo MoU MoU_eq geo)
open ShrincsGolfCandidate.Match.Cost (S S_pos pwL pwL_le)
open scoped BigOperators ENNReal

theorem zr_zR' : zr = zR 3744996 := by rw [zr, zR]; norm_num
theorem zr_lo : ((18446798701602677371 : ℕ) : ℝ) ≤ zr * S := zr_zR' ▸ zS_rate.2

theorem rare_guard {i : ℕ} (hi : i ∈ [0,1,2,4,5,6]) :
    (errG (1/2^126) (tr i) + 1/2^86) * zr ^ hc60 i ≤ M / S := by
  have b : errF (1/2^126) (tr i) ≤ 1/2^41 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [err0, err1.trans (by norm_num), err2.trans (by norm_num), err4.trans (by norm_num),
      err5.trans (by norm_num), err6.trans (by norm_num)]
  have h7 : i < 7 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega
  have hs : (Signer.sqs (tr i) : ℝ) ≤ 2 ^ 40 := by exact_mod_cast sq60 i h7
  have g := (errG_le (by positivity : (0:ℝ) ≤ 1/2^126) (tr i)).trans
    (add_le_add b (mul_le_mul_of_nonneg_right hs (by positivity)))
  have cap := (pow_le_pow_right₀ zr_one (pays i hi).2.1).trans zr_times
  exact (mul_le_mul (add_le_add_left g (1/2^86)) cap (pow_nonneg (zero_le_one.trans zr_one) _) (by positivity)).trans (by norm_num [M,S])

theorem rare {i : ℕ} (hi : i ∈ [0,1,2,4,5,6]) :
    errG (1/2^126) (tr i) * zr ^ hc60 i ≤ M / S :=
  (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 1/2^86))
    (pow_nonneg (zero_le_one.trans zr_one) _)).trans (rare_guard hi)

theorem charge_le {i : Nat} (hi : i ∈ [0,1,2,4,5,6]) :
    ENNReal.ofReal ((limit i : ℝ) / S + (M : ℝ) / S) ≤ zSign ^ count i * qE (Sr (lay i)) := by
  obtain ⟨hx,_,hn⟩ := pays i hi
  have z0 := zero_le_one.trans zr_one
  have hn : (((limit i : ℝ) + M) * 10^10 ≤ SrN (lay i) * (pwL 18446798701602677371 16 (count i) : ℕ)) := by exact_mod_cast hn
  have g := hn.trans (mul_le_mul_of_nonneg_left (pwL_le z0 zr_lo 16 _ hx) (Nat.cast_nonneg _))
  rw [zr_eq, ← ENNReal.ofReal_pow z0, qE, Match2769.Sr, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
    Rat.cast_ofNat, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← add_div, div_le_iff₀ S_pos, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- An offer replaces only the root query. Its address cannot coincide with a child. -/
theorem up_inj {l : Nat} (hl : l < 3) (p : HTPos) (ends : List (List Node)) :
    AskInjAt (upOf p l ends) (htShape l) (htHeight l) 0 := by
  obtain ⟨inj, fits⟩ := ask_ht l _ (by omega) (tree_lt l p) ends
  have root : ∀ i n, At (htShape l) (htHeight l) 0 (htHeight l) i n → i = 0 ∧ n = 0 := by
    intro i n atn
    have e := (At.anc fits atn).2
    simp only [Nat.sub_self, pow_zero, Nat.div_one] at e
    have hh : 1 < htHeight l := by unfold htHeight; split <;> decide
    exact ⟨e, (okb_sound (ok_ht l (by omega)).1).2.2.2 _ _ _ _ atn |>.2.2 hh⟩
  have tags (k i n a b) := tag_TQ (by omega : l < 4) (tq_ask (by omega) (tree_lt l p) ends k i n a b)
  intro j j' i i' n n' a a' b b' t t' e
  simp only [upOf, upCtx] at e
  split_ifs at e with h h'
  · subst j j'
    have h1 := root _ _ t
    have h2 := root _ _ t'
    have h3 := wireHWots_inj (by omega : l+1 < 16) (by omega) (tree_lt (l+1) p) (tree_lt (l+1) p)
      (leafAt_lt' p (by omega)) (leafAt_lt' p (by omega)) (by decide) (by decide) e
    exact ⟨rfl,h1.1.trans h2.1.symm,h1.2.trans h2.2.symm,fun _ => h3.2.2.2.2⟩
  · have := tags j' i' n' a' b'; rw [← e,queryTag_wireHWots] at this; contradiction
  · have := tags j i n a b; rw [e,queryTag_wireHWots] at this; contradiction
  · exact inj _ _ _ _ _ _ _ _ _ _ t t' e

/-- The numerical checks depend on the shape and the acceptance
mass alone. In particular the carry and the absorber values are absent. -/
def HTList (l : Nat) : Prop :=
  geo (BudU.hit (l+1)) (tr l).cap (fun m => zr ^ m * Mo merkleNodeOf rsd zr (tr l) m) ≤ (limit l : ℝ) / S

def TopList (budget price : Nat) : Prop :=
  Mo merkleNodeOf rsd (zR budget) (tr 3) 1 ≤ (price : ℝ) / S

section
open ShrincsGolfCandidate.Match.Cost (Mon Bd rtU Tt)
open ShrincsGolfCandidate.Match (RootPay geo_pay pay_rt)

/-- Discharge a lower tree from the two half-list witnesses. The tilted
parameters, carry-zero acceptance count and moment limit are fixed by i. -/
theorem ht_paid {i : Nat} (hi : i < 3) {n : Nat} {l r : Shp}
    (shape : tr i = .join 6 n l r) (hc : l.cap = r.cap) (hC : l.cap ≤ mCap i 1)
    {A D : List Nat} (a : Mon A) (d : Mon D)
    (ba : Bd merkleNodeOf rsd zr l A) (bd : Bd merkleNodeOf rsd zr r D)
    (check : RootPay (params i) zr A D) :
    HTList i := by
  have hcr : 0 < htCarryT (i+1) := by unfold htCarryT; split <;> decide
  have hm := mean_acc (by omega : i+1 < 4) hcr
  have hx : (𝔼 v : BitVec 256, if accU (skipOK (i+1)) (i+1) 0 v then (1:ℝ) else 0) =
      ((params i).B : ℝ) / Tt := by
    rw [hm]
    change (↑(BudU.hit (i+1)) : ℝ) = (↑(K_HIT_144 * N_SKIP (lay i)) : ℝ) / Tt
    rw [(row60.1 i hi).2.1, BudU.hit, Tt]
    push_cast
    norm_num
  have hc' : l.cap ≤ (params i).C := by
    change l.cap ≤ mCap (min i 4) 1
    rwa [min_eq_left (by omega)]
  unfold HTList
  rw [← MoU_eq _ _ _ hm,shape,MoU_eq _ _ _ hx]
  have z0 := zero_le_one.trans zr_one
  refine geo_pay check zr_one hc' a d (fun T => expect_nonneg fun o _ => by split_ifs <;> positivity) ?_
  intro la ld T
  exact ShrincsGolfCandidate.Match.Cost.join_rhs zr_one a d la ld 6 n T l r
    (bal_rsd (by decide)) hc le_rfl ba bd

theorem ht_checked {i : Nat} (hi : i < 3) {n : Nat} {l r : Shp}
    (shape : tr i = .join 6 n l r) (hc : l.cap = r.cap) (hC : l.cap ≤ mCap i 1)
    {A D : List Nat} (a : Mon A) (d : Mon D)
    (ba : Bd merkleNodeOf rsd zr l A) (bd : Bd merkleNodeOf rsd zr r D)
    (check : rtU 18446798701602677371 18446798701602677395 (params i) A D = true) :
    HTList i := by
  have hu : zr * S ≤ (18446798701602677395 : ℕ) := by rw [zr_zR']; exact zS_rate.1
  exact ht_paid hi shape hc hC a d ba bd (pay_rt check zr_one zr_lo hu a d)

/-- Attach the upper joins to the eight-nonce lower tree. -/
theorem ht0_of_upper {A B C D : List ℕ}
    (p : Fraction.Bounds 5 147 385 zr Fraction.first5 Fraction.first5 A)
    (q : Fraction.Bounds 7 385 833 zr A A B)
    (r : Fraction.Bounds 8 833 2222 zr B B C)
    (u : Fraction.Bounds 9 2222 8735 zr C C D)
    (check : RootPay (params 0) zr D D) :
    HTList 0 := by
  have bal : BalAt merkleNodeOf rsd (tr 0) := (okb_sound (ok_ht 0 (by decide)).1).2.2.1.bal
  rw [Fraction.shape0] at bal
  have b9 := bal.2.1
  have b8 := b9.2.1
  have b7 := b8.2.1
  have b5 := b7.2.1
  have hu : zr * S ≤ Fraction.rate := by rw [zr_zR']; exact zS_rate.1
  obtain ⟨ta,la,ba⟩ := Fraction.first5_bd zr_one hu b5.2.1
  have bp := p.join zr_one ta ta la la rfl rfl b5 ba ba
  have bq := q.join zr_one p.1 p.1 p.2.1 p.2.1 rfl rfl b7 bp bp
  have br := r.join zr_one q.1 q.1 q.2.1 q.2.1 rfl rfl b8 bq bq
  have bu := u.join zr_one r.1 r.1 r.2.1 r.2.1 rfl rfl b9 br br
  exact ht_paid (by decide : 0 < 3) Fraction.shape0 rfl (by decide) u.1.1 u.1.1 bu bu check

/-- The HT 0 list bound including the tilted offer loop. -/
theorem ht0 : HTList 0 := by
  have hu : zr * S ≤ Fraction.rate := by rw [zr_zR']; exact zS_rate.1
  obtain ⟨p,q,r,u,h⟩ := Fraction.upper0 zr_one zr_lo hu
  exact ht0_of_upper p q r u h

/-- The HT 2 list bound including the tilted offer loop. -/
theorem ht2 : HTList 2 := by
  have bal : BalAt merkleNodeOf rsd (tr 2) := (okb_sound (ok_ht 2 (by decide)).1).2.2.1.bal
  rw [Fraction.shape2] at bal
  have hu : zr * S ≤ Fraction.rate := by rw [zr_zR']; exact zS_rate.1
  obtain ⟨ta,ba,h⟩ := Fraction.half2_bd zr_one zr_lo hu bal.2.1
  exact ht_paid (by decide : 2 < 3) Fraction.shape2 rfl (by decide) ta.1 ta.1 ba ba h

/-- The HT 1 list bound with the mixed-depth right half. -/
theorem ht1 : HTList 1 := by
  have bal : BalAt merkleNodeOf rsd (tr 1) := (okb_sound (ok_ht 1 (by decide)).1).2.2.1.bal
  rw [Fraction.shape1] at bal
  have hu : zr * S ≤ Fraction.rate := by rw [zr_zR']; exact zS_rate.1
  obtain ⟨ta,td,ba,bd,h⟩ := Fraction.halves1 zr_one zr_lo hu bal
  exact ht_paid (by decide : 1 < 3) Fraction.shape1 rfl (by decide) ta.1 td.1 ba bd h

theorem ht_lists : ∀ l, l < 3 → HTList l := by
  intro l hl
  interval_cases l
  · exact ht0
  · exact ht1
  · exact ht2

/-- One successful root match suffices at both rates. -/
theorem top_sign : TopList 3744996 topLimit := by
  have bal : BalAt merkleNodeOf rsd (tr 3) := (okb_sound (ok_ht 3 (by decide)).1).2.2.1.bal
  unfold TopList
  rw [Fraction.shape3] at bal ⊢
  exact Fraction.signTop_bound (zR_one _) zS_rate.1 bal

theorem top_key : TopList 395263 keyLimit := by
  have bal : BalAt merkleNodeOf rsd (tr 3) := (okb_sound (ok_ht 3 (by decide)).1).2.2.1.bal
  unfold TopList
  rw [Fraction.shape3] at bal ⊢
  exact Fraction.keyTop_bound (zR_one _) zK_rate.1 bal
end

theorem top60 {S' : SearchFn} (hS : Like S') (num : TopList 3744996 topLimit) (ends : List (List Node)) :
    SearchCostS S' zSign (htCtx 3 0 ends) (htShape 3) (htHeight 3) (X 3) := by
  obtain ⟨inj,hf⟩ := ask_ht 3 0 (by decide) (by decide) ends
  obtain ⟨_,wf,bits,_⟩ := okb_sound (ok_ht 3 (by decide)).1
  obtain ⟨x,_,a,_,hh,hp⟩ := pays3
  rw [zr_eq,zr_zR']
  exact cost_of hS (fun _ _ _ => rfl) hp inj hf wf bits (one_ht' _ _ _) (zR_one _) (zR_pow (by decide))
    (hh.trans (by decide)) (sq60 3 (by decide)) (weak err3 (by decide)) num zS_rate.2 x a

theorem key60 {S' : SearchFn} (hS : Like S') (num : TopList 395263 keyLimit) : KeyTable60 S' := by
  intro ends
  obtain ⟨inj,hf⟩ := ask_ht 3 0 (by decide) (by decide) ends
  obtain ⟨_,wf,bits,_⟩ := okb_sound (ok_ht 3 (by decide)).1
  obtain ⟨_,x,_,a,hh,hp⟩ := pays3
  have hz : Match2769.zKey = ENNReal.ofReal (zR 395263) := by
    rw [Match2769.zKey, zR, ← ENNReal.ofReal_rpow_of_pos (by norm_num)]
    norm_num [COMPRESSION_TAIL_PARAMETER, BUDGET_KEYGEN]
  rw [hz]
  exact cost_of hS (fun _ _ _ => rfl) hp inj hf wf bits (one_ht' _ _ _) (zR_one _) (zR_pow (by decide))
    hh (sq60 3 (by decide)) (weak err3 (by decide)) num zK_rate.2 x a

theorem joint60 {l : Nat} (hl : l < 3) (num : HTList l) (p : HTPos) (ends : List (List Node))
    {cr : Nat} (hcr : cr < htCarryT (l+1)) (ch : RCache) (fr : CapU.OfferFresh (upOf p l ends) ch)
    {α : Type} (P : OracleComp HashSpec α)
    (hg : ∀ h, Gd h (upOf p l ends) (htShape l) (htHeight l) 0 →
      compBlocks h P ≤ compBlocks h (fullU (upOf p l ends) (JudgeAt (l+1) cr) (htShape l) (htHeight l)))
    (hh : ∀ h, compBlocks h P ≤ hc60 l) :
    ShrincsGolfCandidate.S2795.Budgets.V zSign P ch ≤ zSign ^ count l * qE (Sr (l+1)) := by
  have hi : l ∈ [0,1,2,4,5,6] := by interval_cases l <;> decide
  obtain ⟨hf,hw,hb,_⟩ := okb_sound (ok_ht l (by omega)).1
  have hi' := up_inj hl p ends
  have hm : MoU merkleNodeOf rsd (JudgeAt (l+1) cr) zr (shp (htShape l)) ≤ (limit l : ℝ) / S := by
    rw [JudgeAt, MoU_eq _ _ _ (mean_acc (by omega) hcr)]
    have he : shp (htShape l) = tr l := by rw [tr,if_pos (by omega)]
    rw [he]; exact num
  have hr := rare hi
  rw [tr,if_pos (by omega)] at hr
  have hc := charge_le hi
  rw [(row60.1 l hl).2.1] at hc
  refine le_trans ?_ hc
  rw [zr_eq]
  have h1 := Bud.one_up (one_ht l (htTree l p.nat) ends) (htHeight l) (l+1) (htTree (l+1) p.nat) (p.leafAt (l+1))
  have plain : Signer.Plain (upOf p l ends) := fun _ _ _ => rfl
  obtain ⟨a,b,e⟩ := roots.1 l hl
  rw [e] at hf hw hb hi' hg hm hr
  exact (V_unsent_le _ plain _ P hi' hf hw hb (fun h g =>
    (hg h g).trans (searchU_lazy h _ plain h1 _ _ hw g)) hh (fresh_at fr.1 _ _) (fun _ => fr.1 ..) zr zr_one).trans
      (ENNReal.ofReal_le_ofReal (add_le_add hm hr))

/-- A finite domain for all one-block messages. This is a type-level
sampling argument. No query table is computed or stored. -/
noncomputable def singles : Finset Query :=
  Finset.univ.image (fun a : Bytes 64 => (⟨0,a⟩ : Query))

theorem V_clear {α : Type} (P : OracleComp HashSpec α) (ch : RCache)
    (fresh : OnlyQueries (fun q => ch q = none) P) : ShrincsGolfCandidate.S2795.Budgets.V zSign P ch = ShrincsGolfCandidate.S2795.Budgets.V zSign P ∅ := by
  have clear : OnlyQueries (fun q => ch q = none) (countBlocks P) := by
    apply only_fst
    rw [countBlocks, fst_countWith]
    exact fresh
  let Q := footprint (countBlocks P)
  unfold ShrincsGolfCandidate.S2795.Budgets.V
  rw [Signer.ev_run _ Q (Finset.Subset.refl _) ch (fun x => zSign ^ x.2),
      Signer.ev_run _ Q (Finset.Subset.refl _) ∅ (fun x => zSign ^ x.2)]
  refine congrArg (expectedValue _) (funext fun g => ?_)
  rw [evalWithAnswerFn_congr_of_onlyQueries clear
    (h1 := extend Q ch g) (h2 := extend Q ∅ g) (fun q hq => by simp [extend,hq])]

open Classical in
noncomputable def guardCharge (p : HTPos) (tops : List (Node × Node)) (ds : List Nat)
    (cr : Nat) (h : Hash) : Nat :=
  let c := upF p tops ds
  let t := ftsShape p.uLog
  let k := p.uLog + 2
  if Gd h c t k 0 then compBlocks h (fullU c (JudgeAt 0 cr) t k) else hc60 (4+p.sh)

/-- Required F comparison on a uniform oracle. Unlike HTList, the model
here does not assume that equal guards get independent answers. -/
def FList (s : Nat) : Prop :=
  ∀ (p : HTPos), p.sh = s → ∀ tops (ds : List Nat), (∀ d, ds.getD d 0 ≤ cap 0 d) →
    ∀ cr, cr < htCarryT 0 → ∀ Q : Finset Query, singles ⊆ Q →
    expectedValue (tableDraw Q) (fun g => zSign ^ guardCharge p tops ds cr (extend Q ∅ g)) ≤
      ENNReal.ofReal ((limit (4+s) : ℝ) / S + (M : ℝ) / S)

section
open ShrincsGolfCandidate.Match (tries lst Goodn good_fail pr ex_prod ex_le_ex)
open ShrincsGolfCandidate.Match.Weighted (work offered offered_eq offered_rt Bound)
open ShrincsGolfCandidate.Match.Shp (Orc Inp)
open ShrincsGolfCandidate.Match.Cost (Mon rtU Tt)

/-- The numerical F check is independent of carry, position and guard
inputs. The charge at the offer itself is one. -/
def FPrice (s : ℕ) : Prop :=
  geo (BudU.hit 0) (tr (4+s)).cap (fun j => zr ^ j *
    ShrincsGolfCandidate.Match.Weighted.moment merkleNodeOf rsd ftsWeight zr (tr (4+s)) (4+s+2) j) ≤ (limit (4+s) : ℝ) / S

theorem f_checked {s n : ℕ} (hs : s < 3) {l r : Shp}
    (shape : tr (4+s) = .join 6 n l r) (hc : l.cap = r.cap) (hC : l.cap ≤ mCap 4 1)
    {A D : List ℕ} (a : Mon A) (d : Mon D)
    (ba : Bound merkleNodeOf rsd ftsWeight zr l (4+s+1) A)
    (bd : Bound merkleNodeOf rsd ftsWeight zr r (4+s+1) D)
    (check : rtU 18446798701602677371 18446798701602677395 (params (4+s)) A D = true) :
    FPrice s := by
  have hm := mean_acc (by decide : 0 < 4) (by decide : 0 < htCarryT 0)
  have hx : (𝔼 v : BitVec 256, if accU (skipOK 0) 0 0 v then (1:ℝ) else 0) =
      ((params (4+s)).B : ℝ) / Tt := by
    rw [hm]
    change (↑(BudU.hit 0) : ℝ) = (↑(K_HIT_144 * N_SKIP (lay (4+s))) : ℝ) / Tt
    rw [(row60.2 s hs).2.1, BudU.hit, Tt]
    push_cast
    norm_num
  have cap' : l.cap ≤ (params (4+s)).C := by
    change l.cap ≤ mCap (min (4+s) 4) 1
    rwa [min_eq_right (by omega)]
  have hu : zr * S ≤ (18446798701602677395 : ℕ) := by rw [zr_zR']; exact zS_rate.1
  unfold FPrice
  rw [← offered_eq _ _ _ _ hm,shape]
  exact offered_rt check zr_one zr_lo hu hx (bal_rsd (by change 6 ≤ 120; decide))
    hc cap' a d (by rw [show 4+s+1 = s+5 by omega]; rfl) ba bd

abbrev DrawF (s : ℕ) :=
  Orc Node Ans (tr (4+s)) × (Inp Node (tr (4+s)) → Ans)

def weightF (s cr : ℕ) (o : DrawF s) : ℕ :=
  let t := tr (4+s)
  let j := tries (JudgeAt 0 cr) o.2 (lst merkleNodeOf rsd t o.1)
  j + work merkleNodeOf rsd ftsWeight t (4+s+2) j o.1

/-- A coupling may use extra randomness. A collision of the intermediate
guard values is the only exceptional event needed here in addition to
short lists and twins, which are handled by good_fail. -/
def GuardCoupling (s : ℕ) : Prop :=
  ∀ (p : HTPos), p.sh = s → ∀ tops (ds : List ℕ), (∀ d, ds.getD d 0 ≤ cap 0 d) →
    ∀ cr, cr < htCarryT 0 → ∀ Q : Finset Query, singles ⊆ Q →
    ∃ (Ω : Type) (_ : Fintype Ω) (real : Ω → Q → Ans) (model : Ω → DrawF s) (bad : Ω → Prop),
      (∀ f : (Q → Ans) → ℝ, (𝔼 i, f (real i)) = 𝔼 g, f g) ∧
      (∀ f : DrawF s → ℝ, (𝔼 i, f (model i)) = 𝔼 o, f o) ∧
      pr bad ≤ 1 / 2^86 ∧
      ∀ i, ¬bad i → Goodn merkleNodeOf rsd (tr (4+s)) (model i).1 →
        guardCharge p tops ds cr (extend Q ∅ (real i)) ≤ weightF s cr (model i)

theorem guard_cap (p : HTPos) (tops : List (Node × Node)) (ds : List ℕ)
    (hd : ∀ d, ds.getD d 0 ≤ cap 0 d) (cr : ℕ) (h : Hash) :
    guardCharge p tops ds cr h ≤ hc60 (4+p.sh) := by
  unfold guardCharge
  dsimp only
  split
  · have sh := sh_lt p
    have hc : Bud.One (upF p tops ds) := Bud.one_up (one_fts _ _ _) _ _ _ _
    refine (full_bound h _ ftsWeight hc (weigh_fts h p.nat tops ds hd) _ _ _).trans ?_
    unfold HTPos.uLog
    rw [(fts_caps _ sh).2, show 4+p.sh+2 = 6+p.sh by omega, Next60.hard_values.2.2 _ sh,
        (row60.2 _ sh).2.2]
  · exact le_rfl

open Classical in
theorem f_of_coupling {s : ℕ} (hs : s < 3) (price : FPrice s) (matchF : GuardCoupling s) :
    FList s := by
  intro p hps tops ds hd cr hcr Q hQ
  obtain ⟨Ω,inst,real,model,bad,hr,hm,hb,hgood⟩ := matchF p hps tops ds hd cr hcr Q hQ
  let t := tr (4+s)
  let C := hc60 (4+s)
  let G := fun o : DrawF s => Goodn merkleNodeOf rsd t o.1
  let paid := fun o : DrawF s =>
    (if G o then zr ^ weightF s cr o else 0) + (if ¬ G o then 1 else 0) * zr ^ C
  let actual := fun g : Q → Ans => guardCharge p tops ds cr (extend Q ∅ g)
  have z0 := zero_le_one.trans zr_one
  have point (i : Ω) : zr ^ actual (real i) ≤
      paid (model i) + (if bad i then 1 else 0) * zr ^ C := by
    have cap' : actual (real i) ≤ C := by
      unfold C; rw [← hps]; exact guard_cap p tops ds hd cr _
    by_cases b : bad i
    · simp only [paid, b, if_true, one_mul]
      exact (pow_le_pow_right₀ zr_one cap').trans (le_add_of_nonneg_left (by split_ifs <;> positivity))
    by_cases g : G (model i)
    · simpa only [paid, g, if_true, b, if_false, not_true, zero_mul, add_zero] using
        pow_le_pow_right₀ zr_one (hgood i b g)
    · simp only [paid, g, if_false, not_false_eq_true, if_true, one_mul, b, zero_mul,
        zero_add, add_zero]
      exact pow_le_pow_right₀ zr_one cap'
  have hnum : offered merkleNodeOf rsd ftsWeight (JudgeAt 0 cr) zr t (4+s+2) ≤
      (limit (4+s) : ℝ) / S := by
    rw [JudgeAt,offered_eq _ _ _ _ (mean_acc (by decide) hcr)]
    exact price
  have hf : pr (fun o : DrawF s => ¬ G o) ≤ errG (1/2^126) t := by
    obtain ⟨_,wf,bit,_⟩ := okb_sound (ok_fts (4+s) (by omega) (by omega)).1
    have e : t = shp (ftsShape (4+s)) := by unfold t tr; rw [if_neg (by omega)]
    refine le_trans (b := pr (fun o : Orc Node Ans t => ¬ Goodn merkleNodeOf rsd t o))
      (le_of_eq ?_) (good_fail _ _ _ share_merkle t (e ▸ wf.shp) (e ▸ bit.bal))
    rw [pr,ex_prod,pr]
    exact Finset.expect_congr rfl fun o _ => by
      by_cases good : Goodn merkleNodeOf rsd t o <;> simp [G, good]
  have hx := ex_le_ex (fun i => point i)
  rw [Finset.expect_add_distrib, hm paid, ← Finset.expect_mul, hr (fun g => zr ^ actual g)] at hx
  have hpaid : (𝔼 o, paid o) = offered merkleNodeOf rsd ftsWeight (JudgeAt 0 cr) zr t (4+s+2) +
      pr (fun o : DrawF s => ¬ G o) * zr ^ C := by
    unfold paid
    rw [Finset.expect_add_distrib, ← Finset.expect_mul]
    rw [offered, pr]
    congr 1
    · apply congrArg (· * zr ^ C)
      exact Finset.expect_congr rfl fun o _ => by by_cases g : G o <;> simp [g]
  rw [hpaid, add_assoc, ← add_mul] at hx
  have hrare := rare_guard (i := 4+s) (by simp; omega)
  have total := hx.trans (add_le_add hnum ((mul_le_mul_of_nonneg_right
    (add_le_add hf hb) (pow_nonneg z0 C)).trans hrare))
  rw [zr_eq]
  simp_rw [← ENNReal.ofReal_pow z0]
  rw [ev_table Q (fun g => zr ^ actual g) (fun _ => pow_nonneg z0 _)]
  exact ENNReal.ofReal_le_ofReal total
end

theorem fts60 (p : HTPos) (num : FList p.sh) (tops : List (Node × Node)) (ds : List Nat)
    (hd : ∀ d, ds.getD d 0 ≤ cap 0 d) {cr : Nat} (hcr : cr < htCarryT 0)
    (ch : RCache) (fr : ∀ q, site 0 p q → ch q = none)
    {α : Type} (P : OracleComp HashSpec α) (ho : OnlyQueries (site 0 p) P)
    (hg : ∀ h, Gd h (upF p tops ds) (ftsShape p.uLog) (p.uLog+2) 0 →
      compBlocks h P ≤ compBlocks h (fullU (upF p tops ds) (JudgeAt 0 cr) (ftsShape p.uLog) (p.uLog+2)))
    (hh : ∀ h, compBlocks h P ≤ hc60 (4+p.sh)) :
    ShrincsGolfCandidate.S2795.Budgets.V zSign P ch ≤ zSign ^ count (4+p.sh) * qE (Sr 0) := by
  classical
  have sh := sh_lt p
  have hi : 4+p.sh ∈ [0,1,2,4,5,6] := by simp; omega
  have hc := charge_le hi
  rw [(row60.2 _ sh).2.1] at hc
  rw [V_clear P ch (onlyQueries_mono fr ho)]
  let Q := singles ∪ footprint (countBlocks P)
  refine le_trans ?_ ((num p rfl tops ds hd cr hcr Q Finset.subset_union_left).trans hc)
  unfold ShrincsGolfCandidate.S2795.Budgets.V
  rw [Signer.ev_run _ Q Finset.subset_union_right ∅ (fun x => zSign ^ x.2)]
  refine expectedValue_mono _ fun g => ?_
  rw [evalWithAnswerFn_countBlocks]
  apply pow_le_pow_right₀ one_le_zSign
  unfold guardCharge
  dsimp only
  split
  · exact hg _ (by assumption)
  · exact hh _

structure Prices : Prop where
  top : TopList 3744996 topLimit
  ht : ∀ l, l < 3 → HTList l
  fts : ∀ s, s < 3 → FList s

/-- SEC's conditional failure statements reduce to these empty-cache laws. -/
structure EmptyLaws : Prop where
  ht : ∀ l, l < 3 → ∀ p ends cr, cr < htCarryT (l+1) →
    CapU.OfferLaw (l+1) cr (upOf p l ends) (htShape l) (htHeight l) ∅
  fts : ∀ p tops (ds : List Nat), (∀ d, ds.getD d 0 ≤ cap 0 d) → ∀ cr, cr < htCarryT 0 →
    CapU.OfferLaw 0 cr (upF p tops ds) (ftsShape p.uLog) (p.uLog+2) ∅

theorem empty_of (e : CapU.EmptyOffers) : EmptyLaws where
  ht l hl p ends cr hcr := e.ht l _ hl (tree_lt l p) ends _ _ cr hcr
  fts p tops ds hd cr hcr := by
    have hu := sh_lt p
    exact e.fts p.nat p.uLog (Nat.le_add_right _ _) (by unfold HTPos.uLog; omega)
      tops ds hd _ _ cr hcr

theorem emptyLaws : EmptyLaws := empty_of emptyOffers

theorem laws_of (e : EmptyLaws) : Laws where
  ht l hl p ends cr hcr ch fr :=
    (ht_offer_law_iff l (htTree l p.nat) hl ends (htTree (l+1) p.nat) (p.leafAt (l+1)) cr ch fr).mpr
      (e.ht l hl p ends cr hcr)
  fts p tops ds hd cr hcr ch fr := by
    have hu := sh_lt p
    exact (fts_offer_law_iff p.nat p.uLog (Nat.le_add_right _ _) (by unfold HTPos.uLog; omega)
      tops ds hd (htTree 0 p.nat) (p.leafAt 0) cr ch fr).mpr (e.fts p tops ds hd cr hcr)

end Next60.Cost
