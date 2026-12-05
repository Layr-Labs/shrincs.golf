import ShrincsGolfCandidate.RhoB2.PairBound
import ShrincsGolfCandidate.RhoB2.PairLayerSpec

/-!
# RHO-B2 · pair-chain soundness: `exactPairCover q ≤ pairNum T q / pairDen T q`

For every codebook `dig : C → Fin 7 → ℕ` and every transition-kernel set `T : PairDP.TK` with
`TKSound dig T` (kernels dominate the exact folded local counts) and `TKShape T` (outer list lengths),
and EVERY load `q`:

    exactPairCover dig (2 ^ T.u) q ≤ (pairNum T q : ℝ) / (pairDen T q : ℝ)        (`exactPairCover_le`)

Proof: backward induction over the 8 layers (`PV_le`), each layer bounded case by case
(`PairBound`) against the entrywise meaning of `PairDP.layer` (`PairLayerSpec`), with the exact
`m_cut = 10` saturation collapse (trees with more than `cap` priors: coverage factor `≤ 1`, priors
become free visitors), then the first-tree average (`Bin(q, 2^-u)` / multinomial, `sum_hits1/2`).
Together with `exactPairCover_mono` (`PairModel`) this is Bridge 2 of Fable T1 §4.
-/

namespace ShrincsGolfCandidate.RhoB2

open scoped BigOperators
open Finset
open ShrincsGolfCandidate.Fable.T1.PairDP

set_option linter.unusedSectionVars false

/-! ### Forward iteration of `PairDP.layers` -/

/-- Two-tree cap of the layer that produces the arrays with `r + 1` remaining layers. -/
def capOf (T : TK) (r : ℕ) : ℕ := if r = 7 then 10 else T.mc2

/-- Square size parameter of the two-tree array with `r` remaining layers. -/
def clampOf (T : TK) (r : ℕ) : ℕ := if r = 8 then 11 else T.mc2 + 1

/-- `DPV T q r`: PairDP arrays with `r` layers remaining (`r = 8`: input of the first-tree average). -/
def DPV (T : TK) (q : ℕ) : ℕ → List ℕ × List (List ℕ)
  | 0 => (List.replicate 12 1, List.replicate (T.mc2 + 2) (List.replicate (T.mc2 + 2) 1))
  | r + 1 => layer T q (capOf T r) (DPV T q r).1 (DPV T q r).2

theorem layers_DPV (T : TK) (q : ℕ) : ∀ (s k : ℕ), s + k = 8 → layers T q s (DPV T q k) = DPV T q 8
  | 0, k, h => by
    have : k = 8 := by omega
    subst this; rfl
  | s + 1, k, h => by
    show layers T q s (layer T q (if s = 0 then 10 else T.mc2) (DPV T q k).1 (DPV T q k).2) = DPV T q 8
    have hcap : (if s = 0 then 10 else T.mc2) = capOf T k := by
      unfold capOf
      by_cases hs : s = 0
      · rw [if_pos hs, if_pos (by omega)]
      · rw [if_neg hs, if_neg (by omega)]
    rw [hcap]
    exact layers_DPV T q s (k + 1) (by omega)

theorem pairNum_eq (T : TK) (q : ℕ) :
    pairNum T q = hd1 (iter (step1 (2 ^ T.u - 1)) q (DPV T q 8).1) +
      (2 ^ T.u - 1) * hd2 (iter (step2 (2 ^ T.u - 2)) q (DPV T q 8).2) := by
  unfold pairNum
  rw [show (List.replicate 12 1, List.replicate (T.mc2 + 2) (List.replicate (T.mc2 + 2) 1)) = DPV T q 0 from rfl,
    layers_DPV T q 8 0 rfl]

theorem capOf_le (T : TK) (hS : TKShape T) (r : ℕ) : capOf T r ≤ 10 := by
  unfold capOf; split_ifs
  · exact le_rfl
  · exact hS.mc2_le

theorem DPV_shape (T : TK) (hS : TKShape T) (q : ℕ) :
    ∀ r, r ≤ 8 → (DPV T q r).1.length = 12 ∧ Sq (clampOf T r) (DPV T q r).2
  | 0, _ => by
    refine ⟨by simp [DPV], ?_⟩
    unfold clampOf
    rw [if_neg (by omega)]
    refine ⟨by simp [DPV], fun i hi => ?_⟩
    simp only [DPV]
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos (by omega)]
    simp
  | r + 1, h => by
    refine ⟨layer_vs_len T q (capOf T r) _ _ hS, ?_⟩
    have hc : clampOf T (r + 1) = capOf T r + 1 := by
      unfold clampOf capOf
      by_cases hr : r = 7
      · rw [if_pos (by omega), if_pos hr]
      · rw [if_neg (by omega), if_neg hr]
    rw [hc]
    exact layer_vt_sq T q (capOf T r) _ _ hS (capOf_le T hS r)

/-! ### The per-layer normalisation `κ = (64|C|)^(q+2) / L` -/

/-- Ratio of the count normalisation `(64·|C|)^(q+2)` to PairDP's `L = 64^(q+1)·63·B²`. -/
def kap (C : Type) [Fintype C] (T : TK) (q : ℕ) : ℚ :=
  (64 * (Fintype.card C : ℚ)) ^ (q + 2) / ((64 : ℚ) ^ (q + 1) * 63 * scB T ^ 2)

theorem kap_nonneg (C : Type) [Fintype C] (T : TK) (q : ℕ) : 0 ≤ kap C T q := by
  unfold kap; have := scB_pos T; positivity

theorem kap_mul_63B (C : Type) [Fintype C] (T : TK) (q : ℕ) :
    kap C T q * (63 * scB T) = 64 * (Fintype.card C : ℚ) ^ (q + 2) / scB T := by
  unfold kap; have := scB_pos T
  rw [mul_pow, pow_succ (64 : ℚ) (q + 1)]
  field_simp

theorem kap_mul_63 (C : Type) [Fintype C] (T : TK) (q : ℕ) :
    kap C T q * 63 = 64 * (Fintype.card C : ℚ) ^ (q + 2) / scB T ^ 2 := by
  unfold kap; have := scB_pos T
  rw [mul_pow, pow_succ (64 : ℚ) (q + 1)]
  field_simp

theorem kap_mul_63B2 (C : Type) [Fintype C] (T : TK) (q : ℕ) :
    kap C T q * (63 * scB T ^ 2) = 64 * (Fintype.card C : ℚ) ^ (q + 2) := by
  unfold kap; have := scB_pos T
  rw [mul_pow, pow_succ (64 : ℚ) (q + 1)]
  field_simp

/-! ### One layer of the backward induction -/

section Induction

variable {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 7 → ℕ)

theorem layerSum_empty1 {q : ℕ} (A2 : Finset (Fin q)) (gs : ℕ → ℚ) (gt : ℕ → ℕ → ℚ) :
    layerSum dig ∅ A2 gs gt = 0 := by
  unfold layerSum
  apply Finset.sum_eq_zero; intro x _
  rw [if_neg (fun h => covIn_empty dig x.1 x.2.2 h.1)]

theorem layerSum_empty2 {q : ℕ} (A1 : Finset (Fin q)) (gs : ℕ → ℚ) (gt : ℕ → ℕ → ℚ) :
    layerSum dig A1 ∅ gs gt = 0 := by
  unfold layerSum
  apply Finset.sum_eq_zero; intro x _
  rw [if_neg (fun h => covIn_empty dig x.2.1 x.2.2 h.2)]

theorem nextSet_disjoint {q : ℕ} (p : Fin q → LR C) (ℓ1 ℓ2 : Fin 64) (h : ℓ1 ≠ ℓ2) :
    Disjoint (nextSet p ℓ1) (nextSet p ℓ2) := by
  rw [Finset.disjoint_left]; intro a h1 h2
  simp only [nextSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact h (h1.symm.trans h2)

/-- `PV (r+1) ≤ κ^r · layerSum` from the induction hypothesis at `r`. -/
theorem PV_succ_le {q r : ℕ} (c : ℚ) (gs : ℕ → ℚ) (gt : ℕ → ℕ → ℚ)
    (ihS : ∀ A : Finset (Fin q), (PV dig q r A A : ℚ) ≤ c * gs A.card)
    (ihT : ∀ A1 A2 : Finset (Fin q), Disjoint A1 A2 → (PV dig q r A1 A2 : ℚ) ≤ c * gt A1.card A2.card)
    (A1 A2 : Finset (Fin q)) :
    (PV dig q (r + 1) A1 A2 : ℚ) ≤ c * layerSum dig A1 A2 gs gt := by
  unfold PV layerSum
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro x _
  split_ifs with hc
  · by_cases hℓ : x.1.1 = x.2.1.1
    · have hN : nextSet x.2.2 x.2.1.1 = nextSet x.2.2 x.1.1 := by rw [hℓ]
      rw [hN]
      refine (ihS _).trans (le_of_eq ?_)
      unfold Hf; rw [if_pos hℓ, card_nextSet]
    · refine (ihT _ _ (nextSet_disjoint x.2.2 _ _ hℓ)).trans (le_of_eq ?_)
      unfold Hf; rw [if_neg hℓ, card_nextSet, card_nextSet]
  · simp

theorem vfun_clamped (V : List ℕ) (hV : V.length = 12) : Clamped1 11 (vfun V) := by
  intro c; unfold vfun; rw [hV]; congr 2; omega

theorem mfun_clamped (L : ℕ) (M : List (List ℕ)) : Clamped2 L (mfun L M) := by
  intro c1 c2; unfold mfun
  rw [show min (min c1 L) L = min c1 L by omega, show min (min c2 L) L = min c2 L by omega]

theorem getD_replicate_lt {α : Type} (n i : ℕ) (a d : α) (h : i < n) : (List.replicate n a).getD i d = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos h]; rfl

theorem vfun_nonneg (V : List ℕ) (c : ℕ) : 0 ≤ vfun V c := by unfold vfun; positivity

theorem mfun_nonneg (L : ℕ) (M : List (List ℕ)) (c1 c2 : ℕ) : 0 ≤ mfun L M c1 c2 := by
  unfold mfun; positivity

/-- **Backward induction over the layers.** -/
theorem PV_le (T : TK) (hT : TKSound dig T) (hS : TKShape T) (q : ℕ) :
    ∀ r, r ≤ 8 →
      (∀ A : Finset (Fin q),
        (PV dig q r A A : ℚ) ≤ kap C T q ^ r * (((DPV T q r).1.getD (min A.card 11) 0 : ℕ) : ℚ)) ∧
      (∀ A1 A2 : Finset (Fin q), Disjoint A1 A2 →
        (PV dig q r A1 A2 : ℚ) ≤ kap C T q ^ r *
          ((((DPV T q r).2.getD (min A1.card (clampOf T r)) []).getD (min A2.card (clampOf T r)) 0 : ℕ) : ℚ))
  | 0, _ => by
    have hcl : clampOf T 0 = T.mc2 + 1 := by unfold clampOf; rw [if_neg (by omega)]
    refine ⟨fun A => ?_, fun A1 A2 _ => ?_⟩
    · simp only [PV, DPV, pow_zero, one_mul]
      rw [getD_replicate_lt _ _ _ _ (by omega)]
    · simp only [PV, DPV, pow_zero, one_mul]
      rw [hcl, getD_replicate_lt _ _ _ _ (by omega), getD_replicate_lt _ _ _ _ (by omega)]
  | r + 1, hr => by
    obtain ⟨ihS, ihT⟩ := PV_le T hT hS q r (by omega)
    obtain ⟨hVs, hVt⟩ := DPV_shape T hS q r (by omega)
    have hcl : clampOf T r = T.mc2 + 1 := by unfold clampOf; rw [if_neg (by omega)]
    rw [hcl] at hVt ihT
    set Vs := (DPV T q r).1 with hVsd
    set Vt := (DPV T q r).2 with hVtd
    set gs := vfun Vs with hgsd
    set gt := mfun (T.mc2 + 1) Vt with hgtd
    have hgs : ∀ c, 0 ≤ gs c := vfun_nonneg Vs
    have hgt : ∀ c1 c2, 0 ≤ gt c1 c2 := mfun_nonneg _ Vt
    have hcs : Clamped1 11 gs := vfun_clamped Vs hVs
    have hct : Clamped2 (T.mc2 + 1) gt := mfun_clamped _ Vt
    have ihS' : ∀ A : Finset (Fin q), (PV dig q r A A : ℚ) ≤ kap C T q ^ r * gs A.card := by
      intro A; refine (ihS A).trans (le_of_eq ?_)
      simp only [gs, vfun, hVs]
    have ihT' : ∀ A1 A2 : Finset (Fin q), Disjoint A1 A2 →
        (PV dig q r A1 A2 : ℚ) ≤ kap C T q ^ r * gt A1.card A2.card := by
      intro A1 A2 hd; exact ihT A1 A2 hd
    have hstep := PV_succ_le dig (kap C T q ^ r) gs gt ihS' ihT'
    have hk := kap_nonneg C T q
    have hkr : 0 ≤ kap C T q ^ r := pow_nonneg hk r
    have hcap := capOf_le T hS r
    have hDPV : DPV T q (r + 1) = layer T q (capOf T r) Vs Vt := rfl
    have hcl1 : clampOf T (r + 1) = capOf T r + 1 := by
      unfold clampOf capOf
      by_cases h7 : r = 7
      · rw [if_pos (by omega), if_pos h7]
      · rw [if_neg (by omega), if_neg h7]
    refine ⟨fun A => ?_, fun A1 A2 hd => ?_⟩
    · -- shared tree
      refine (hstep A A).trans ?_
      rw [hDPV, pow_succ, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hkr
      set n := A.card with hn
      have hnq : n ≤ q := by simpa [hn] using Finset.card_le_univ A
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · have : A = ∅ := Finset.card_eq_zero.mp h0
        rw [this, layerSum_empty1]
        apply mul_nonneg hk; positivity
      · rcases Nat.lt_or_ge n 11 with h10 | h11
        · rw [min_eq_left (by omega), layer_vs_mid T q (capOf T r) Vs Vt hS hVs hVt n hpos (by omega),
            if_pos hnq, ← mul_assoc, kap_mul_63B]
          exact bound_same dig T hT A hpos (by omega) gs gt hgs hgt hct
        · rw [min_eq_right h11, layer_vs_sat T q (capOf T r) Vs Vt hS hVs hVt, ← mul_assoc, kap_mul_63B2]
          exact bound_sat dig A A gs gt hgs hgt
    · -- two trees
      refine (hstep A1 A2).trans ?_
      rw [hDPV, pow_succ, mul_assoc, hcl1]
      apply mul_le_mul_of_nonneg_left _ hkr
      set cap := capOf T r with hcapd
      set n1 := A1.card with hn1
      set n2 := A2.card with hn2
      have hnq : n1 + n2 ≤ q := by
        have := Finset.card_union_of_disjoint hd
        have h2 := Finset.card_le_univ (A1 ∪ A2)
        simp at h2; omega
      rcases Nat.eq_zero_or_pos n1 with h0 | hp1
      · have : A1 = ∅ := Finset.card_eq_zero.mp h0
        rw [this, layerSum_empty1]
        apply mul_nonneg hk; positivity
      rcases Nat.eq_zero_or_pos n2 with h0 | hp2
      · have : A2 = ∅ := Finset.card_eq_zero.mp h0
        rw [this, layerSum_empty2]
        apply mul_nonneg hk; positivity
      rcases Nat.lt_or_ge n1 (cap + 1) with c1 | c1 <;> rcases Nat.lt_or_ge n2 (cap + 1) with c2 | c2
      · rw [min_eq_left (by omega), min_eq_left (by omega),
          layer_vt_mid T q cap Vs Vt hS hcap hVs hVt n1 n2 hp1 (by omega) hp2 (by omega),
          if_pos hnq, ← mul_assoc, kap_mul_63]
        exact bound_two dig T hT A1 A2 hd hp1 (by omega) hp2 (by omega) gs gt hgs hgt hcs hct
      · rw [min_eq_left (by omega), min_eq_right c2,
          layer_vt_oneA T q cap Vs Vt hS hcap hVs hVt n1 hp1 (by omega), if_pos (by omega),
          ← mul_assoc, kap_mul_63B]
        exact bound_sat2 dig T hT A1 A2 hp1 (by omega) gs gt hgs hgt hct
      · rw [min_eq_right c1, min_eq_left (by omega),
          layer_vt_oneB T q cap Vs Vt hS hcap hVs hVt n2 hp2 (by omega), if_pos (by omega),
          ← mul_assoc, kap_mul_63B]
        exact bound_sat1 dig T hT A1 A2 hp2 (by omega) gs gt hgs hgt hct
      · rw [min_eq_right c1, min_eq_right c2, layer_vt_sat T q cap Vs Vt hS hcap hVs hVt,
          ← mul_assoc, kap_mul_63B2]
        exact bound_sat dig A1 A2 gs gt hgs hgt

/-! ### First-tree average and the main theorem -/

theorem card_filter_eq_fin (U : ℕ) (u1 : Fin U) : (univ.filter fun y : Fin U => y = u1).card = 1 := by
  rw [Finset.filter_eq' univ u1]; simp

theorem card_filter_ne_fin (U : ℕ) (u1 : Fin U) : (univ.filter fun y : Fin U => ¬ y = u1).card = U - 1 := by
  rw [Finset.filter_ne' univ u1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]

theorem card_filter_ne2_fin (U : ℕ) (u1 u2 : Fin U) (h : u1 ≠ u2) :
    (univ.filter fun y : Fin U => ¬ y = u1 ∧ ¬ y = u2).card = U - 2 := by
  have : (univ.filter fun y : Fin U => ¬ y = u1 ∧ ¬ y = u2) = ((univ : Finset (Fin U)).erase u1).erase u2 := by
    ext y; simp; tauto
  rw [this, Finset.card_erase_of_mem (by simp [Ne.symm h]), Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  omega

/-- First-tree split: same first tree w.p. `1/U` (`Bin(q, 1/U)` priors), else a multinomial split. -/
theorem first_tree_sum (U q : ℕ) (gs : ℕ → ℚ) (gt : ℕ → ℕ → ℚ) :
    ∑ u1 : Fin U, ∑ u2 : Fin U, ∑ uP : Fin q → Fin U,
      (if u1 = u2 then gs (univ.filter fun a => uP a = u1).card
        else gt (univ.filter fun a => uP a = u1).card (univ.filter fun a => uP a = u2).card) =
      ∑ u1 : Fin U, ∑ u2 : Fin U,
        (if u1 = u2 then (opA ((U - 1 : ℕ) : ℚ) 1)^[q] gs 0
          else (opB ((U - 2 : ℕ) : ℚ) 1 1)^[q] gt 0 0) := by
  apply Finset.sum_congr rfl; intro u1 _
  apply Finset.sum_congr rfl; intro u2 _
  by_cases h : u1 = u2
  · simp only [if_pos h]
    have := sum_hits1 (fun y : Fin U => y = u1) gs 0 (ι := Fin q)
    rw [card_filter_ne_fin, card_filter_eq_fin, Fintype.card_fin] at this
    simp only [zero_add, Nat.cast_one] at this
    rw [← this]
    apply Finset.sum_congr rfl; intro uP _
    rw [Finset.card_filter]
  · simp only [if_neg h]
    have := sum_hits2 (fun y : Fin U => y = u1) (fun y : Fin U => y = u2)
      (fun y h1 h2 => h (h1.symm.trans h2)) gt 0 0 (ι := Fin q)
    rw [card_filter_ne2_fin U u1 u2 h, card_filter_eq_fin, card_filter_eq_fin, Fintype.card_fin] at this
    simp only [zero_add, Nat.cast_one] at this
    rw [← this]
    apply Finset.sum_congr rfl; intro uP _
    rw [Finset.card_filter, Finset.card_filter]

theorem diag_count_fin (U : ℕ) (X Y : ℚ) :
    ∑ u1 : Fin U, ∑ u2 : Fin U, (if u1 = u2 then X else Y) = U * X + U * (U - 1) * Y := by
  have h : ∀ u1 : Fin U, (∑ u2 : Fin U, if u1 = u2 then X else Y) = X + (U - 1) * Y := by
    intro u1
    have e : ∀ u2 : Fin U, (if u1 = u2 then X else Y) = Y + (if u1 = u2 then X - Y else 0) := by
      intro u2; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun u2 _ => e u2), Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp; ring
  rw [Finset.sum_congr rfl (fun u1 _ => h u1)]
  simp; ring

/-- Count form of the main bound. -/
theorem pairCount_le_num (T : TK) (hT : TKSound dig T) (hS : TKShape T) (hu : 1 ≤ T.u) (q : ℕ) :
    (pairCount dig (2 ^ T.u) q : ℚ) ≤ kap C T q ^ 8 * (2 : ℚ) ^ T.u * (pairNum T q : ℚ) := by
  have hU2 : 2 ≤ 2 ^ T.u := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ T.u := Nat.pow_le_pow_right (by norm_num) hu
  obtain ⟨ihS, ihT⟩ := PV_le dig T hT hS q 8 le_rfl
  obtain ⟨hVs, hVt⟩ := DPV_shape T hS q 8 le_rfl
  have hcl : clampOf T 8 = 11 := by unfold clampOf; rw [if_pos rfl]
  rw [hcl] at hVt ihT
  set Vs := (DPV T q 8).1 with hVsd
  set Vt := (DPV T q 8).2 with hVtd
  have hk := pow_nonneg (kap_nonneg C T q) 8
  have hz : ∀ z : (Fin q → Fin (2 ^ T.u)) × Fin (2 ^ T.u) × Fin (2 ^ T.u),
      (PV dig q 8 (univ.filter fun a => z.1 a = z.2.1) (univ.filter fun a => z.1 a = z.2.2) : ℚ) ≤
        kap C T q ^ 8 * (if z.2.1 = z.2.2 then vfun Vs (univ.filter fun a => z.1 a = z.2.1).card
          else mfun 11 Vt (univ.filter fun a => z.1 a = z.2.1).card (univ.filter fun a => z.1 a = z.2.2).card) := by
    intro z
    by_cases h : z.2.1 = z.2.2
    · rw [if_pos h]
      have e : (univ.filter fun a => z.1 a = z.2.2) = (univ.filter fun a => z.1 a = z.2.1) := by rw [h]
      rw [e]
      refine (ihS _).trans (le_of_eq ?_)
      simp only [vfun, hVs]
    · rw [if_neg h]
      have hd : Disjoint (univ.filter fun a => z.1 a = z.2.1) (univ.filter fun a => z.1 a = z.2.2) := by
        rw [Finset.disjoint_left]; intro a h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h (h1.symm.trans h2)
      exact ihT _ _ hd
  rw [pairCount_eq_PV]
  push_cast
  refine (Finset.sum_le_sum (fun z _ => hz z)).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, sum_triple, Finset.sum_comm, Finset.sum_congr rfl (fun u1 _ => Finset.sum_comm)]
  rw [first_tree_sum, diag_count_fin]
  have hne : Vs ≠ [] := by intro h; rw [h] at hVs; simp at hVs
  obtain ⟨_, he1⟩ := iter_step1_spec (2 ^ T.u - 1) q Vs hne
  obtain ⟨_, he2⟩ := iter_step2_spec (2 ^ T.u - 2) 11 q Vt hVt
  rw [pairNum_eq]
  unfold hd1 hd2
  rw [List.headD_eq_getD, List.headD_eq_getD, List.headD_eq_getD]
  push_cast
  rw [he1 0 (by omega), he2 0 0 (by omega) (by omega)]
  have c1 : ((2 ^ T.u - 1 : ℕ) : ℚ) = (2 : ℚ) ^ T.u - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_pow]; norm_num
  have c2 : ((2 ^ T.u - 2 : ℕ) : ℚ) = (2 : ℚ) ^ T.u - 2 := by
    rw [Nat.cast_sub hU2, Nat.cast_pow]; norm_num
  unfold op1 op2
  rw [c1, c2]
  push_cast
  ring

theorem card_body (U : ℕ) : Fintype.card (Body U C) = U * (64 * Fintype.card C) ^ 8 := by
  simp only [Body, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  ring

theorem kap_alg (s c U B : ℚ) (hs : 0 < s) (hB : 0 < B) (q : ℕ) :
    ((s * c) ^ (q + 2) / (s ^ (q + 1) * 63 * B ^ 2)) ^ 8 * U * (U ^ (q + 1) * (s ^ (q + 1) * 63 * B ^ 2) ^ 8) =
      (U * (s * c) ^ 8) ^ (q + 2) := by
  have h : (s ^ (q + 1) * 63 * B ^ 2) ≠ 0 := by positivity
  rw [div_pow]
  field_simp
  ring

/-- **Bridge 2 (rational form).** -/
theorem pairCoverQ_le [Nonempty C] (T : TK) (hT : TKSound dig T) (hS : TKShape T) (hu : 1 ≤ T.u)
    (q : ℕ) : pairCoverQ dig (2 ^ T.u) q ≤ (pairNum T q : ℚ) / (pairDen T q : ℚ) := by
  have hC : (0 : ℚ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hB := scB_pos T
  have hK : (0 : ℚ) < (Fintype.card (Body (2 ^ T.u) C) : ℚ) := by
    rw [card_body]; push_cast; positivity
  have hD : (0 : ℚ) < (pairDen T q : ℚ) := by
    unfold pairDen; push_cast; positivity
  have hid : kap C T q ^ 8 * (2 : ℚ) ^ T.u * (pairDen T q : ℚ) =
      (Fintype.card (Body (2 ^ T.u) C) : ℚ) ^ (q + 2) := by
    unfold kap pairDen scB
    rw [card_body]
    push_cast
    rw [pow_mul (2 : ℚ) T.u (q + 1)]
    exact kap_alg 64 _ _ _ (by norm_num) (by positivity) q
  unfold pairCoverQ
  rw [div_le_div_iff₀ (pow_pos hK _) hD]
  have h := pairCount_le_num dig T hT hS hu q
  calc (pairCount dig (2 ^ T.u) q : ℚ) * (pairDen T q : ℚ)
      ≤ kap C T q ^ 8 * (2 : ℚ) ^ T.u * (pairNum T q : ℚ) * (pairDen T q : ℚ) :=
        mul_le_mul_of_nonneg_right h hD.le
    _ = (pairNum T q : ℚ) * (Fintype.card (Body (2 ^ T.u) C) : ℚ) ^ (q + 2) := by
        rw [← hid]; ring

/-- **Bridge 2 (Fable T1 §4): pair-chain soundness**, for every load `q`. -/
theorem exactPairCover_le [Nonempty C] (T : TK) (hT : TKSound dig T) (hS : TKShape T) (hu : 1 ≤ T.u)
    (q : ℕ) : exactPairCover dig (2 ^ T.u) q ≤ (pairNum T q : ℝ) / (pairDen T q : ℝ) := by
  unfold exactPairCover
  have h := pairCoverQ_le dig T hT hS hu q
  have h' : ((pairCoverQ dig (2 ^ T.u) q : ℚ) : ℝ) ≤ (((pairNum T q : ℚ) / (pairDen T q : ℚ) : ℚ) : ℝ) := by
    exact_mod_cast h
  simpa [Rat.cast_div, Rat.cast_natCast] using h'

/-- The grid form used by RHO-B3 (`q ≤ 104`). -/
theorem exactPairCover_le_grid [Nonempty C] (T : TK) (hT : TKSound dig T) (hS : TKShape T)
    (hu : 1 ≤ T.u) (q : ℕ) (_hq : q ≤ 104) :
    exactPairCover dig (2 ^ T.u) q ≤ (pairNum T q : ℝ) / (pairDen T q : ℝ) :=
  exactPairCover_le dig T hT hS hu q

end Induction

end ShrincsGolfCandidate.RhoB2
