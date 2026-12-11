import ShrincsGolfCandidate.S2795.PairTSVal

/-!
# The kernel check proves the law of two leaves of one owner (`TOk.lean`)
-/
namespace P512S
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
open Finset P512L P512T PD0
open ShrincsGolfCandidate.M167_2832.SplitPack (pack)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_mono umean_const)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth)

/-! ### What the check says -/
theorem ckt_spec {W s a i D z : ℕ} {K : List (List (List ℕ))} (h : ckt (2 ^ W) s a i D z (nth [] K s) = true) {x j : ℕ} (hx : x + (x + j) ≤ s) (hax : a + x ≠ 0) :
    (slot W z (32 * x + (x + j)) + if j = 0 then 0 else slot W z (32 * (x + j) + x)) * 2 ^ 40 ≤ D * tss K s x j i := by
  unfold ckt at h
  simp only [fn_eq] at h
  have h2 := al_iff h x (Nat.lt_succ_of_le (by omega))
  rw [cond_beq, if_neg (show ¬ Nat.add a x = 0 from hax)] at h2
  have h3 := Nat.le_of_ble_eq_true (al_iff h2 j (by simp only [Nat.sub_eq]; omega))
  rw [cond_beq] at h3
  exact h3

theorem tsA_spec {W q a : ℕ} {K : List (List (List ℕ))} (h : tsA W q a K = true) {s x j : ℕ} (hsT : s ≤ q) (ha : a ≤ s) (hx : x + (x + j) ≤ s) (hax : a + x ≠ 0) :
    (slot W (zTs ((2 ^ W) ^ 32) (2 ^ W) a (s - a)) (32 * x + (x + j)) + if j = 0 then 0 else slot W (zTs ((2 ^ W) ^ 32) (2 ^ W) a (s - a)) (32 * (x + j) + x)) * 2 ^ 40 ≤
      47 ^ (a + 2) * 8 ^ s * tss K s x j (min s 8 - a) := by
  unfold tsA at h
  rw [fn_eq, fn_eq, fn3_eq, fn3_eq, fn2_eq, fn2_eq, fn1_eq, fn1_eq] at h
  have h1 := al_iff h s (Nat.lt_succ_of_le hsT)
  rw [cond_ble, if_pos ha, fn_eq, fn_eq, cond_ble] at h1
  have h2 := ckt_spec h1 hx hax
  rw [← Nat.min_def] at h2
  exact h2

theorem tsH_spec {W q : ℕ} {K : List (List (List ℕ))} (h : tsH W q K = true) {s x j : ℕ} (hsT : s ≤ q) (ha : 8 ≤ s) (hx : x + (x + j) ≤ s) :
    (slot W (7 * ((2 ^ W) ^ 32 + 2 ^ W + 6) ^ s) (32 * x + (x + j)) + if j = 0 then 0 else slot W (7 * ((2 ^ W) ^ 32 + 2 ^ W + 6) ^ s) (32 * (x + j) + x)) * 2 ^ 40 ≤
      8 ^ s * tss K s x j 0 := by
  unfold tsH at h
  rw [fn_eq, fn_eq] at h
  have h1 := al_iff h s (Nat.lt_succ_of_le hsT)
  rw [cond_ble, if_pos ha, fn_eq] at h1
  exact ckt_spec h1 hx (by omega)

section
attribute [local instance 10] Classical.propDecidable
variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- Hits. -/
noncomputable def hi (r : Z → Leaf) (l : Leaf) : ℕ := (univ.filter fun i => r i = l).card
theorem hi_le (r : Z → Leaf) {l m : Leaf} (h : l ≠ m) {s : ℕ} (hsT : Fintype.card Z = s) : hi r l + hi r m ≤ s := hsT ▸ hits_le r h
/-- Packed outcomes for the leaves `l`, `m`. -/
noncomputable def pk (W : ℕ) (M : Finset Z) (l m : Leaf) : ℕ := ∑ p : (Z → Leaf) × (M → Wd), tw M l p.1 p.2 * tw M m p.1 p.2 * (((2 ^ W) ^ 32) ^ hi p.1 l * (2 ^ W) ^ hi p.1 m)

theorem pk_eq (W : ℕ) (M : Finset Z) {l m : Leaf} (h : l ≠ m) : (pk W M l m : ℤ) = ZT (dvl l m) M.card (Fintype.card Z - M.card) ((2 ^ W) ^ 32 : ℕ) (2 ^ W : ℕ) := by
  rw [← countT M h]
  unfold pk
  rw [Fintype.sum_prod_type]
  push_cast; rfl

theorem tw_sum {q W : ℕ} (hW : 7 * (8 ^ q * 47 ^ 9) < 2 ^ W) (M : Finset Z) (hZ : Fintype.card Z ≤ q) (ha : M.card < 8) (l : Leaf) (m : Fin 7 → Leaf) :
    ∑ o : Fin 7 × (Z → Leaf) × (M → Wd), tw M l o.2.1 o.2.2 * tw M (m o.1) o.2.1 o.2.2 < 2 ^ W := by
  refine lt_of_le_of_lt ((sum_le_sum fun o _ => (Nat.mul_le_mul (Tc_le _ _ _) (Tc_le _ _ _) : _ ≤ 47 * 47)).trans ?_) hW
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fun, card_wd, Fintype.card_coe, Fintype.card_fin, smul_eq_mul]
  have e : 47 ^ M.card * (47 * 47) ≤ 47 ^ 9 := by
    rw [show 47 ^ M.card * (47 * 47) = 47 ^ (M.card + 2) by ring]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 7 * (8 ^ Fintype.card Z * 47 ^ M.card) * (47 * 47) = 7 * (8 ^ Fintype.card Z * (47 ^ M.card * (47 * 47))) := by ring
    _ ≤ 7 * (8 ^ q * 47 ^ 9) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hZ) e)

/-- One slot. -/
theorem pk_slot {q W : ℕ} (hq : q < 32) (hW : 7 * (8 ^ q * 47 ^ 9) < 2 ^ W) (M : Finset Z) (hZ : Fintype.card Z ≤ q) (ha : M.card < 8) {l m : Leaf} (h : l ≠ m) {x y : ℕ}
    (hxy : x + y ≤ Fintype.card Z) : slot W (pk W M l m) (32 * x + y) = ∑ p : (Z → Leaf) × (M → Wd), if hi p.1 l = x ∧ hi p.1 m = y then tw M l p.1 p.2 * tw M m p.1 p.2 else 0 := by
  refine slot2 (fun p : (Z → Leaf) × (M → Wd) => tw M l p.1 p.2 * tw M m p.1 p.2) (fun p => hi p.1 l) (fun p => hi p.1 m) (lt_of_le_of_lt hZ hq) (fun p => hits_le p.1 h) ?_ hxy
  have := tw_sum hW M hZ ha l fun _ => m
  simp only [Fintype.sum_prod_type (α₁ := Fin 7), Fin.sum_const, smul_eq_mul] at this
  omega

theorem sev (f : ℕ → ℕ) : ∑ k : Fin 7, f (dvl 0 k.succ) = 4 * f 0 + 2 * f 1 + f 2 := by
  have e : ∀ k : Fin 7, dvl 0 k.succ = ![2, 1, 1, 0, 0, 0, 0] k := by decide +kernel
  simp only [e, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp; ring

/-- The packed outcomes as a function of the distance. -/
noncomputable def zd (W d a b : ℕ) : ℕ := (ZT d a b ((2 ^ W) ^ 32 : ℕ) (2 ^ W : ℕ)).toNat
theorem zd_eq (W : ℕ) (M : Finset Z) {l m : Leaf} (h : l ≠ m) : zd W (dvl l m) M.card (Fintype.card Z - M.card) = pk W M l m := by
  unfold zd; rw [← pk_eq W M h, Int.toNat_natCast]

theorem sl7 {q W : ℕ} (hq : q < 32) (hW : 7 * (8 ^ q * 47 ^ 9) < 2 ^ W) {a b : ℕ} (hab : a + b ≤ q) (ha : a < 8) {x y : ℕ} (hxy : x + y ≤ a + b) :
    slot W (zTs ((2 ^ W) ^ 32) (2 ^ W) a b) (32 * x + y) = 4 * slot W (zd W 0 a b) (32 * x + y) + 2 * slot W (zd W 1 a b) (32 * x + y) + slot W (zd W 2 a b) (32 * x + y) := by
  obtain ⟨M, -, hM⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (a + b)))) (n := a) (by rw [card_univ, Fintype.card_fin]; omega)
  have hsT : Fintype.card (Fin (a + b)) = a + b := Fintype.card_fin _
  have h0 : ∀ k : Fin 7, (0 : Leaf) ≠ k.succ := fun k => (Fin.succ_ne_zero k).symm
  have e : ∀ k : Fin 7, zd W (dvl 0 k.succ) a b = pk W M 0 k.succ := fun k => by
    have := zd_eq W M (h0 k)
    rwa [hM, hsT, Nat.add_sub_cancel_left] at this
  have e1 : zTs ((2 ^ W) ^ 32) (2 ^ W) a b = ∑ k : Fin 7, pk W M 0 k.succ := by
    refine zTs_eq _ _ _ _ ?_
    have nn : ∀ k : Fin 7, ((zd W (dvl 0 k.succ) a b : ℕ) : ℤ) = ZT (dvl 0 k.succ) a b ((2 ^ W) ^ 32 : ℕ) (2 ^ W : ℕ) := fun k => by
      rw [e k, pk_eq W M (h0 k), hM, hsT, Nat.add_sub_cancel_left]
    have n0 := nn 3
    have n1 := nn 1
    have n2 := nn 0
    rw [show dvl 0 (Fin.succ 3) = 0 by decide +kernel] at n0
    rw [show dvl 0 (Fin.succ 1) = 1 by decide +kernel] at n1
    rw [show dvl 0 (Fin.succ 0) = 2 by decide +kernel] at n2
    rw [← sum_congr rfl fun k _ => e k, sev fun d => zd W d a b, ← n0, ← n1, ← n2]
    push_cast; ring
  rw [← sev fun d => slot W (zd W d a b) (32 * x + y), e1]
  have e2 : ∑ k : Fin 7, pk W M 0 k.succ = ∑ o : Fin 7 × (Fin (a + b) → Leaf) × (M → Wd), tw M 0 o.2.1 o.2.2 * tw M o.1.succ o.2.1 o.2.2 *
      (((2 ^ W) ^ 32) ^ hi o.2.1 0 * (2 ^ W) ^ hi o.2.1 o.1.succ) := by rw [Fintype.sum_prod_type]; rfl
  rw [e2, slot2 (fun o : Fin 7 × (Fin (a + b) → Leaf) × (M → Wd) => tw M 0 o.2.1 o.2.2 * tw M o.1.succ o.2.1 o.2.2) (fun o => hi o.2.1 0) (fun o => hi o.2.1 o.1.succ)
    (lt_of_le_of_lt hab hq) (fun o => hi_le o.2.1 (h0 o.1) hsT) (tw_sum hW M (by omega) (by omega) 0 fun k => k.succ) hxy, Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  rw [e k, pk_slot hq hW M (by omega) (by omega) (h0 k) (by omega)]

/-- Leaves only. -/
theorem full {W s : ℕ} (hsT : Fintype.card Z = s) {l m : Leaf} (h : l ≠ m) : ((2 ^ W) ^ 32 + 2 ^ W + 6) ^ s = ∑ r : Z → Leaf, 1 * (((2 ^ W) ^ 32) ^ hi r l * (2 ^ W) ^ hi r m) := by
  have e1 := sum_fn (F := Z) (w2 l m ((2 ^ W) ^ 32) (2 ^ W))
  have e2 := sumA ∅ h (notMem_empty l) ((2 ^ W) ^ 32) (2 ^ W)
  simp only [notMem_empty, if_false, card_empty] at e2
  simp only [w2_prod] at e1
  rw [e2, hsT] at e1
  unfold hi
  zify
  simp only [one_mul]
  rw [e1]; push_cast; ring

theorem full_lt {q W s : ℕ} (hW : 7 * (8 ^ q * 47 ^ 9) < 2 ^ W) (hsT : Fintype.card Z = s) (hZ : s ≤ q) : ∑ _o : Fin 7 × (Z → Leaf), 1 < 2 ^ W := by
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, hsT, smul_eq_mul, mul_one]
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hW
  exact (Nat.pow_le_pow_right (by norm_num) hZ).trans (Nat.le_mul_of_pos_right _ (by positivity))

/-- The law: exact up to owner load 7, then everything counts as covered. -/
noncomputable def tsQ (W d a b x z : ℕ) : ℚ := if a < 8 then (if a + x = 0 ∨ a + z = 0 then 0 else (slot W (zd W d a b) (32 * x + z) : ℚ) / (47 ^ (a + 2) * 8 ^ (a + b))) else
  (slot W (((2 ^ W) ^ 32 + 2 ^ W + 6) ^ (a + b)) (32 * x + z) : ℚ) / 8 ^ (a + b)

theorem cov0T (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) (h : M.card + hi r l = 0) : frZ M l r v = 0 := by
  refine frZ_zero M l r v ?_
  rintro (h' | ⟨i, hi'⟩)
  · have := card_pos.mpr h'; omega
  · have : 0 < hi r l := card_pos.mpr ⟨i, by simpa using hi'⟩
    omega

/-- **The exact law bounds every pair of leaves.** -/
theorem tsQ_ok {q W : ℕ} (hq : q < 32) (hW : 7 * (8 ^ q * 47 ^ 9) < 2 ^ W) : TSOK q (tsQ W) := by
  intro Z _ _ M l m x z hlm hZ hxz
  obtain ⟨s, hsT⟩ : ∃ s, Fintype.card Z = s := ⟨_, rfl⟩
  have hMs : M.card ≤ s := hsT ▸ card_le_univ M
  have cL : Fintype.card (Z → Leaf) = 8 ^ s := by rw [Fintype.card_fun, Fintype.card_fin, hsT]
  have cW : Fintype.card (M → Wd) = 47 ^ M.card := by rw [Fintype.card_fun, card_wd, Fintype.card_coe]
  change (umean (Z → Leaf) fun r => umean (M → Wd) fun v => if hi r l = x ∧ hi r m = z then frZ M l r v * frZ M m r v else 0) ≤ _
  unfold tsQ
  rw [Nat.add_sub_cancel' (hsT ▸ hMs)]
  split_ifs with ha h0
  · refine le_of_eq ?_
    unfold umean
    rw [sum_eq_zero fun r _ => ?_, zero_div]
    rw [sum_eq_zero fun v _ => ?_, zero_div]
    split_ifs with h
    · rcases h0 with h0 | h0
      · rw [cov0T M l r v (by omega), zero_mul]
      · rw [cov0T M m r v (by omega), mul_zero]
    · rfl
  · rw [zd_eq W M hlm, pk_slot hq hW M hZ ha hlm hxz, Fintype.sum_prod_type, le_div_iff₀ (by positivity), hsT]
    unfold umean
    rw [cL, cW, ← sum_div]
    push_cast
    rw [div_div, pow_add, show ((47 : ℚ) ^ M.card * 47 ^ 2 * 8 ^ s) = (47 ^ M.card * 8 ^ s) * 47 ^ 2 by ring, ← mul_assoc,
      div_mul_cancel₀ _ (by positivity), sum_mul]
    refine sum_le_sum fun r _ => ?_
    rw [sum_mul]
    refine sum_le_sum fun v _ => ?_
    split_ifs
    · have h1 := frZ_le_tw M l r v
      have h2 := frZ_le_tw M m r v
      have := mul_le_mul h1 h2 (frZ_nonneg _ _ _ _) (by positivity)
      calc frZ M l r v * frZ M m r v * 47 ^ 2 ≤ (tw M l r v : ℚ) / 47 * ((tw M m r v : ℚ) / 47) * 47 ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring
    · rw [zero_mul]
  · have b1 : ∑ _r : Z → Leaf, 1 < 2 ^ W := by
      have := full_lt (Z := Z) hW hsT (hsT ▸ hZ)
      rw [Fintype.sum_prod_type, Fin.sum_const, smul_eq_mul] at this
      omega
    rw [hsT, full hsT hlm, slot2 (fun _ : Z → Leaf => 1) (fun r => hi r l) (fun r => hi r m) (lt_of_le_of_lt (hsT ▸ hZ) hq) (fun r => hi_le r hlm hsT) b1 (hsT ▸ hxz),
      umean, cL]
    push_cast
    refine div_le_div_of_nonneg_right (sum_le_sum fun r _ => ?_) (by positivity)
    split_ifs
    · exact (umean_mono fun v => mul_le_one₀ (frZ_le_one M l r v) (frZ_nonneg M m r v) (frZ_le_one M m r v)).trans_eq (umean_const _ 1)
    · exact (umean_const _ 0).le

/-- **The law of two leaves of one owner holds for the literal `K`** if the nine closed checks pass. -/
theorem ts_ok {q W : ℕ} (hq : q < 32) (hW : 7 * (8 ^ q * 47 ^ 9) < 2 ^ W) {K : List (List (List ℕ))} (hA : ∀ a < 8, tsA W q a K = true) (hH : tsH W q K = true) : TSlit q K := by
  refine ⟨tsQ W, tsQ_ok hq hW, fun a b x z hab hxz hsT => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hxz
  rw [Nat.add_sub_cancel_left, le_div_iff₀ (by positivity)]
  have hj : (x < x + j) ↔ ¬ j = 0 := by omega
  simp only [hj]
  by_cases ha : a < 8
  · rw [min_eq_left ha.le]
    by_cases hax : a + x = 0
    · refine le_trans (le_of_eq ?_) (Nat.cast_nonneg _)
      have e1 : ∀ d, tsQ W d a b x (x + j) = 0 := fun d => by unfold tsQ; rw [if_pos ha, if_pos (Or.inl hax)]
      have e2 : ∀ d, tsQ W d a b (x + j) x = 0 := fun d => by unfold tsQ; rw [if_pos ha, if_pos (Or.inr hax)]
      unfold ks7
      simp [e1, e2]
    have spec := tsA_spec (hA a ha) hab (Nat.le_add_right a b) hsT hax
    rw [Nat.add_sub_cancel_left, sl7 hq hW hab ha hsT, sl7 hq hW hab ha (show x + j + x ≤ a + b by omega)] at spec
    have spec' := (Nat.cast_le (α := ℚ)).mpr spec
    have e1 : ∀ d, tsQ W d a b x (x + j) = (slot W (zd W d a b) (32 * x + (x + j)) : ℚ) / (47 ^ (a + 2) * 8 ^ (a + b)) := fun d => by
      unfold tsQ; rw [if_pos ha, if_neg (by omega)]
    have e2 : ∀ d, tsQ W d a b (x + j) x = (slot W (zd W d a b) (32 * (x + j) + x) : ℚ) / (47 ^ (a + 2) * 8 ^ (a + b)) := fun d => by
      unfold tsQ; rw [if_pos ha, if_neg (by omega)]
    unfold ks7
    simp only [e1, e2]
    have D0 : (0 : ℚ) < 47 ^ (a + 2) * 8 ^ (a + b) := by positivity
    push_cast at spec'
    generalize (47 : ℚ) ^ (a + 2) * 8 ^ (a + b) = D at *
    refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) spec') D0
    split_ifs <;> field_simp <;> ring
  · have h8 : 8 ≤ a := by omega
    have s8 : 8 ≤ a + b := by omega
    rw [min_eq_right h8, min_eq_right s8, Nat.sub_self]
    have spec := tsH_spec hH hab s8 hsT
    have hc : Fintype.card (Fin (a + b)) = a + b := Fintype.card_fin _
    have h01 : (0 : Leaf) ≠ 1 := by decide
    have s7 : ∀ x y, x + y ≤ a + b → slot W (7 * ((2 ^ W) ^ 32 + 2 ^ W + 6) ^ (a + b)) (32 * x + y) = 7 * slot W (((2 ^ W) ^ 32 + 2 ^ W + 6) ^ (a + b)) (32 * x + y) := fun x y hxy => by
      have b7 := full_lt (Z := Fin (a + b)) hW hc hab
      have b1 : ∑ _r : Fin (a + b) → Leaf, 1 < 2 ^ W := by
        have := b7
        rw [Fintype.sum_prod_type, Fin.sum_const, smul_eq_mul] at this
        omega
      rw [full hc h01, slot2 (fun _ : Fin (a + b) → Leaf => 1) (fun r => hi r 0) (fun r => hi r 1) (lt_of_le_of_lt hab hq) (fun r => hi_le r h01 hc) b1 hxy]
      have e : 7 * ∑ r : Fin (a + b) → Leaf, 1 * (((2 ^ W) ^ 32) ^ hi r 0 * (2 ^ W) ^ hi r 1) = ∑ o : Fin 7 × (Fin (a + b) → Leaf), 1 * (((2 ^ W) ^ 32) ^ hi o.2 0 * (2 ^ W) ^ hi o.2 1) := by
        simp only [Fintype.sum_prod_type (α₁ := Fin 7), Fin.sum_const, smul_eq_mul]
      rw [e, slot2 (fun _ : Fin 7 × (Fin (a + b) → Leaf) => 1) (fun o => hi o.2 0) (fun o => hi o.2 1) (lt_of_le_of_lt hab hq) (fun o => hi_le o.2 h01 hc) b7 hxy, Fintype.sum_prod_type]
      exact (Fin.sum_const 7 _).trans (smul_eq_mul _ _)
    rw [s7 _ _ hsT, s7 _ _ (show x + j + x ≤ a + b by omega)] at spec
    have spec' := (Nat.cast_le (α := ℚ)).mpr spec
    have e1 : ∀ d x z, tsQ W d a b x z = (slot W (((2 ^ W) ^ 32 + 2 ^ W + 6) ^ (a + b)) (32 * x + z) : ℚ) / 8 ^ (a + b) := fun d x z => by
      unfold tsQ; rw [if_neg ha]
    unfold ks7
    simp only [e1]
    have D0 : (0 : ℚ) < 8 ^ (a + b) := by positivity
    generalize ((2 ^ W) ^ 32 + 2 ^ W + 6) ^ (a + b) = X at *
    push_cast at spec'
    generalize (8 : ℚ) ^ (a + b) = D at *
    refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) spec') D0
    split_ifs <;> field_simp <;> ring
end
end P512S
