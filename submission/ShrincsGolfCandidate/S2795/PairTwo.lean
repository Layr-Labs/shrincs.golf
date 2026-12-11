import ShrincsGolfCandidate.S2795.PairTgt
/-! Two targets with different last leaves: the leaf pair `l ≠ m` and the merge at `l`. -/
namespace P512S
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_split_finset umean_restrict_finset)
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

theorem dL (p : I → Owner) {t t' : Owner} (h : t.2.2 ≠ t'.2.2) : Disjoint (clL p t) (clL p t') := by
  rw [disjoint_left]; intro i; simp only [clL, mem_filter, mem_univ, true_and]; intro h1 h2; exact h (h1.symm.trans h2)

/-- Signatures in no class. -/
noncomputable def clC (p : I → Owner) (t t' : Owner) : Finset I := (clL p t ∪ clL p t')ᶜ

theorem compl_L (p : I → Owner) {t t' : Owner} (h : t.2.2 ≠ t'.2.2) : (clL p t)ᶜ = clC p t t' ∪ clL p t' := by
  have := disjoint_left.mp (dL p h)
  ext i; have := @this i; simp only [clC, mem_compl, mem_union]; tauto
theorem clC_comm (p : I → Owner) (t t' : Owner) : clC p t t' = clC p t' t := by unfold clC; rw [union_comm]
theorem dCL (p : I → Owner) (t t' : Owner) : Disjoint (clC p t t') (clL p t') := by
  rw [disjoint_left]; intro i; simp only [clC, mem_compl, mem_union]; tauto

theorem hc_L (p : I → Owner) (t : Owner) (l : Leaf) (r : I → Leaf) :
    hc (clL p t) l r = hc (clG p t) l r + hc (clL p t \ clG p t) l r := by
  rw [← hc_union disjoint_sdiff, union_sdiff_of_subset (clG_sub p t)]

theorem expand (p : I → Owner) (t : Owner) (l m : Leaf) (κ : ℚ) (F : Tab) (q n : ℕ) (r : I → Leaf) :
    pr p t l r * κ ^ hc (clL p t) m r * cap q F (hc (clG p t) l r) (hc (clL p t \ clG p t) l r) n =
      ∑ z ∈ range ((clG p t).card + 1) ×ˢ range (sH p t + 1), gU p t l m κ z.1 r * gV p t l m κ z.2 r * cap q F z.1 z.2 n := by
  rw [sum_eq_single (hc (clG p t) l r, hc (clL p t \ clG p t) l r)]
  · simp only [gU, gV, if_true]; rw [hc_L, pow_add]; ring
  · rintro ⟨X, J⟩ _ hn
    by_cases h1 : hc (clG p t) l r = X
    · by_cases h2 : hc (clL p t \ clG p t) l r = J
      · exact absurd (by rw [h1, h2]) hn
      · simp [gV, h2]
    · simp [gU, h1]
  · intro hn
    refine absurd (mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩) hn
    · have := hc_le (clG p t) l r; simp only; omega
    · have := hc_le (clL p t \ clG p t) l r; rw [card_H] at this; simp only; omega

theorem dvl_comm (l m : Leaf) : dvl l m = dvl m l := by unfold dvl; simp only [ne_comm]

/-- **Different leaves.** -/
theorem cross {q : ℕ} (hI : Fintype.card I = q) {KD : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (hD : KDOK q KD) (p : I → Owner) {t t' : Owner}
    (ht : t.2.2 ≠ t'.2.2) {l m : Leaf} (h : l ≠ m) {κ : ℚ} {F : Tab} (T : TabOk q κ F) :
    umean (I → Leaf) (fun r => pr p t l r * pr p t' m r *
      (F (hc (clG p t) l r) (hc (clL p t \ clG p t) l r) (hc (clL p t)ᶜ l r) *
        F (hc (clG p t') m r) (hc (clL p t' \ clG p t') m r) (hc (clL p t')ᶜ m r))) ≤
      alK KD κ F q (dvl l m) (sA p t) (sB p t) (sH p t) * alK KD κ F q (dvl l m) (sA p t') (sB p t') (sH p t') := by
  have k0 : 0 ≤ κ := zero_le_one.trans T.k1
  set C := clC p t t' with hCd
  have side : ∀ (t t' : Owner), t.2.2 ≠ t'.2.2 → ∀ (l : Leaf) (r : I → Leaf),
      0 ≤ F (hc (clG p t) l r) (hc (clL p t \ clG p t) l r) (hc (clL p t)ᶜ l r) ∧
      F (hc (clG p t) l r) (hc (clL p t \ clG p t) l r) (hc (clL p t)ᶜ l r) ≤
        κ ^ hc (clL p t') l r * cap q F (hc (clG p t) l r) (hc (clL p t \ clG p t) l r) (hc (clC p t t') l r) := fun t t' ht l r => by
    have b1 := hc_L p t l r
    have b2 := hc_le (clL p t) l r
    have b3 := hc_le (clL p t)ᶜ l r
    rw [card_compl, hI] at b3
    have b4 : (clL p t).card ≤ q := hI ▸ card_le_univ _
    refine ⟨T.nn _ _ _ (by omega), ?_⟩
    have := cap_add T (X := hc (clG p t) l r) (J := hc (clL p t \ clG p t) l r) (by omega) (hc (clC p t t') l r) (hc (clL p t') l r)
    rw [← hc_union (dCL p t t'), ← compl_L p ht] at this
    refine le_trans (le_of_eq ?_) this
    unfold cap; rw [min_eq_left (by omega)]
  let R : Owner → Finset (ℕ × ℕ) := fun t => range ((clG p t).card + 1) ×ˢ range (sH p t + 1)
  let c : Leaf → ℕ × ℕ → (I → Leaf) → ℚ := fun l z r => cap q F z.1 z.2 (hc C l r)
  have Rq : ∀ t, ∀ z ∈ R t, z.1 + z.2 ≤ q := fun t z hz => by
    have b4 : (clL p t).card ≤ q := hI ▸ card_le_univ _
    have := card_L p t; have := card_G p t
    obtain ⟨h1, h2⟩ := mem_product.mp hz
    have := mem_range.mp h1; have := mem_range.mp h2; omega
  let Tm : Owner → Leaf → Leaf → ℕ × ℕ → ℚ := fun t l m z =>
    umean (I → Leaf) (gU p t l m κ z.1) * umean (I → Leaf) (gV p t l m κ z.2) * umean (I → Leaf) (c l z)
  have s1 : ∑ z ∈ R t, Tm t l m z ≤ alK KD κ F q (dvl l m) (sA p t) (sB p t) (sH p t) := by
    simp only [R, sum_product]
    exact one hI hD p t h T (C := C) (by rw [compl_L p ht]; exact subset_union_left)
  have s2 : ∑ z ∈ R t', Tm t' m l z ≤ alK KD κ F q (dvl l m) (sA p t') (sB p t') (sH p t') := by
    simp only [R, sum_product]
    rw [dvl_comm]
    exact one hI hD p t' h.symm T (C := C) (by rw [compl_L p ht.symm, hCd, clC_comm]; exact subset_union_left)
  have T0 : ∀ t l m, ∀ z ∈ R t, 0 ≤ Tm t l m z := fun t l m z hz =>
    mul_nonneg (mul_nonneg (umean_nonneg fun r => gU_nonneg p t l m k0 _ r) (umean_nonneg fun r => gV_nonneg p t l m k0 _ r))
      (umean_nonneg fun r => cap_nonneg T (Rq t z hz) _)
  refine le_trans ?_ (mul_le_mul s1 s2 (sum_nonneg (T0 _ _ _)) ((sum_nonneg (T0 _ _ _)).trans s1))
  calc _ ≤ umean (I → Leaf) (fun r => ∑ z ∈ R t, ∑ w ∈ R t', gU p t l m κ z.1 r * gV p t l m κ z.2 r * c l z r *
          (gU p t' m l κ w.1 r * gV p t' m l κ w.2 r * c m w r)) := umean_mono fun r => by
        obtain ⟨p1, u1⟩ := side t t' ht l r
        obtain ⟨p2, u2⟩ := side t' t ht.symm m r
        rw [← sum_mul_sum, ← expand, ← expand]
        rw [clC_comm p t' t] at u2
        have := mul_le_mul u1 u2 p2 (p1.trans u1)
        calc _ ≤ _ := mul_le_mul_of_nonneg_left this (mul_nonneg (pr_nonneg _ _ _ _) (pr_nonneg _ _ _ _))
          _ = _ := by ring
    _ = ∑ z ∈ R t, ∑ w ∈ R t', umean (I → Leaf) (fun r => gU p t l m κ z.1 r * gV p t l m κ z.2 r * c l z r *
          (gU p t' m l κ w.1 r * gV p t' m l κ w.2 r * c m w r)) := by
        rw [umean_sum]; exact sum_congr rfl fun z _ => umean_sum _ _
    _ ≤ _ := by
        rw [sum_mul_sum]
        refine sum_le_sum fun z hz => sum_le_sum fun w hw => ?_
        have d1 : ∀ t : Owner, Disjoint (clG p t) (clL p t \ clG p t) := fun t => disjoint_sdiff
        have e1 := union_sdiff_of_subset (clG_sub p t)
        have e2 := union_sdiff_of_subset (clG_sub p t')
        have D1 := (gU_dep p t l m κ z.1).mul (gV_dep p t l m κ z.2)
        have D2 := (gU_dep p t' m l κ w.1).mul (gV_dep p t' m l κ w.2)
        rw [e1] at D1; rw [e2] at D2
        have D3 : Dep C fun r => c l z r * c m w r := fun r r' h => by
          simp only [c]; rw [hc_dep C l r r' h, hc_dep C m r r' h]
        calc _ = umean (I → Leaf) (fun r => gU p t l m κ z.1 r * gV p t l m κ z.2 r * (gU p t' m l κ w.1 r * gV p t' m l κ w.2 r) *
              (c l z r * c m w r)) := umean_congr fun r => by ring
          _ = umean (I → Leaf) (gU p t l m κ z.1) * umean (I → Leaf) (gV p t l m κ z.2) *
              (umean (I → Leaf) (gU p t' m l κ w.1) * umean (I → Leaf) (gV p t' m l κ w.2)) *
              umean (I → Leaf) (fun r => c l z r * c m w r) := by
              rw [indep (D1.mul D2) D3 disjoint_compl_right, indep D1 D2 (dL p ht), indep (gU_dep _ _ _ _ _ _) (gV_dep _ _ _ _ _ _) (d1 t),
                indep (gU_dep _ _ _ _ _ _) (gV_dep _ _ _ _ _ _) (d1 t')]
          _ ≤ umean (I → Leaf) (gU p t l m κ z.1) * umean (I → Leaf) (gV p t l m κ z.2) *
              (umean (I → Leaf) (gU p t' m l κ w.1) * umean (I → Leaf) (gV p t' m l κ w.2)) *
              (umean (I → Leaf) (c l z) * umean (I → Leaf) (c m w)) :=
              mul_le_mul_of_nonneg_left (mean_neg C h (cap_mono T (Rq t z hz)) (cap_mono T (Rq t' w hw)))
                (mul_nonneg (mul_nonneg (umean_nonneg fun r => gU_nonneg _ _ _ _ k0 _ r) (umean_nonneg fun r => gV_nonneg _ _ _ _ k0 _ r))
                  (mul_nonneg (umean_nonneg fun r => gU_nonneg _ _ _ _ k0 _ r) (umean_nonneg fun r => gV_nonneg _ _ _ _ k0 _ r)))
          _ = _ := by simp only [Tm]; ring

/-- **Same leaf.** -/
theorem same {q : ℕ} (hI : Fintype.card I = q) {K1 : ℕ → ℕ → ℕ → ℚ} (h1 : K1OK q K1) (p : I → Owner) {t t' : Owner}
    (ht : t.2.2 ≠ t'.2.2) (l : Leaf) {f : Fam} (ok : f.Ok q) :
    umean (I → Leaf) (fun r => pr p t l r * pr p t' l r * (f.E (hc (clG p t) l r) (hc (clG p t') l r) *
      f.be ^ (hc (clL p t \ clG p t) l r + hc (clL p t' \ clG p t') l r) * f.e1 ^ hc (clC p t t') l r * f.e0 ^ (q - hc univ l r))) ≤
      mrg K1 f (sA p t) (sB p t) (sA p t') (sB p t') * f.v ^ (sH p t + sH p t') * f.u ^ (clC p t t').card := by
  set C := clC p t t' with hCd
  set H := (clL p t \ clG p t) ∪ (clL p t' \ clG p t') with hHd
  have e0 := ok.e00
  have be0 := ok.be0
  have e10 := ok.e10
  have dis := dL p ht
  have dH : Disjoint (clL p t \ clG p t) (clL p t' \ clG p t') := disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset dis)
  have dG : Disjoint (clG p t) (clG p t') := disjoint_of_subset_left (clG_sub p t) (disjoint_of_subset_right (clG_sub p t') dis)
  have dGH : Disjoint (clG p t ∪ clG p t') H := by
    have a1 := disjoint_left.mp dis
    rw [disjoint_left]; intro i
    have a1 := @a1 i; have a2 := @clG_sub _ _ _ p t i; have a3 := @clG_sub _ _ _ p t' i
    simp only [hHd, mem_union, mem_sdiff]; tauto
  have dC : Disjoint (clG p t ∪ clG p t' ∪ H) C := by
    rw [disjoint_left]; intro i
    have a2 := @clG_sub _ _ _ p t i; have a3 := @clG_sub _ _ _ p t' i
    simp only [hHd, hCd, clC, mem_union, mem_sdiff, mem_compl]; tauto
  have cH : H.card = sH p t + sH p t' := by rw [hHd, card_union_of_disjoint dH, card_H, card_H]
  have un : (univ : Finset I) = (clL p t ∪ clL p t') ∪ C := (union_compl _).symm
  have cU : q = (clG p t).card + (clG p t').card + H.card + C.card := by
    rw [← hI, ← card_univ, un, card_union_of_disjoint disjoint_compl_right, card_union_of_disjoint dis, card_L, card_L, card_G, card_G, cH]; ring
  let g : Owner → ℕ → (I → Leaf) → ℚ := fun t X r => if hc (clG p t) l r = X then pr p t l r else 0
  have gD : ∀ t X, Dep (clG p t) (g t X) := fun t X r r' h => by simp only [g]; rw [hc_dep _ l r r' h, pr_dep p t l r r' h]
  have g0 : ∀ t X r, 0 ≤ g t X r := fun t X r => by simp only [g]; have := pr_nonneg p t l r; split_ifs <;> simp [this]
  let wH : (I → Leaf) → ℚ := fun r => f.be ^ hc H l r * f.e0 ^ (H.card - hc H l r)
  let wC : (I → Leaf) → ℚ := fun r => f.e1 ^ hc C l r * f.e0 ^ (C.card - hc C l r)
  have hD : Dep H wH := fun r r' h => by simp only [wH]; rw [hc_dep _ l r r' h]
  have hCD : Dep C wC := fun r r' h => by simp only [wC]; rw [hc_dep _ l r r' h]
  let cf : ℕ → ℕ → ℚ := fun X Y => f.E X Y * f.e0 ^ ((clG p t).card - X + ((clG p t').card - Y))
  have key : ∀ r, pr p t l r * pr p t' l r * (f.E (hc (clG p t) l r) (hc (clG p t') l r) *
      f.be ^ (hc (clL p t \ clG p t) l r + hc (clL p t' \ clG p t') l r) * f.e1 ^ hc C l r * f.e0 ^ (q - hc univ l r)) =
      ∑ X ∈ range ((clG p t).card + 1), ∑ Y ∈ range ((clG p t').card + 1), cf X Y * (g t X r * g t' Y r * wH r * wC r) := fun r => by
    have b1 := hc_le (clG p t) l r
    have b2 := hc_le (clG p t') l r
    have b3 := hc_le H l r
    have b4 := hc_le C l r
    have hh : hc H l r = hc (clL p t \ clG p t) l r + hc (clL p t' \ clG p t') l r := hc_union dH l r
    have b5 : hc univ l r = hc (clG p t) l r + hc (clG p t') l r + hc H l r + hc C l r := by
      rw [un, hc_union disjoint_compl_right, hc_union dis, hc_L, hc_L, hh]; ring
    rw [sum_eq_single (hc (clG p t) l r), sum_eq_single (hc (clG p t') l r)]
    · simp only [cf, g, wH, wC, if_true]
      rw [← hh, show q - hc univ l r = ((clG p t).card - hc (clG p t) l r + ((clG p t').card - hc (clG p t') l r)) +
        (H.card - hc H l r) + (C.card - hc C l r) by omega, pow_add (f.e0) (_ + _) (C.card - _), pow_add f.e0 _ (H.card - _)]
      ring
    · intro Y _ hY; simp [g, hY.symm]
    · intro hn; exact absurd (mem_range.mpr (by omega)) hn
    · intro X _ hX; simp [g, hX.symm]
    · intro hn; exact absurd (mem_range.mpr (by omega)) hn
  rw [umean_congr key, umean_sum]
  unfold mrg
  rw [← card_G, ← card_G, sum_mul, sum_mul]
  refine sum_le_sum fun X hX => ?_
  rw [umean_sum, sum_mul, sum_mul]
  refine sum_le_sum fun Y hY => ?_
  have hX' := mem_range.mp hX
  have hY' := mem_range.mp hY
  rw [umean_mul_left, indep (((gD t X).mul (gD t' Y)).mul hD) hCD dC, indep ((gD t X).mul (gD t' Y)) hD dGH, indep (gD t X) (gD t' Y) dG]
  have mH : umean (I → Leaf) wH = f.v ^ (sH p t + sH p t') := by rw [← cH]; exact mean_pow H l f.be f.e0
  have mC : umean (I → Leaf) wC = f.u ^ C.card := mean_pow C l f.e1 f.e0
  rw [mH, mC]
  have k1 := pr_K1 hI h1 p t l (x := X) (by omega)
  have k2 := pr_K1 hI h1 p t' l (x := Y) (by omega)
  have kk := mul_le_mul k1 k2 (umean_nonneg (g0 t' Y)) ((umean_nonneg (g0 t X)).trans k1)
  have v0 : 0 ≤ f.v := by unfold Fam.v; linarith
  have u0 : 0 ≤ f.u := by unfold Fam.u; linarith
  have E0 := ok.E0 X Y (by omega)
  calc _ = umean (I → Leaf) (g t X) * umean (I → Leaf) (g t' Y) * (cf X Y * f.v ^ (sH p t + sH p t') * f.u ^ C.card) := by ring
    _ ≤ K1 (sA p t) (sB p t) X * K1 (sA p t') (sB p t') Y * (cf X Y * f.v ^ (sH p t + sH p t') * f.u ^ C.card) :=
      mul_le_mul_of_nonneg_right kk (by positivity)
    _ = _ := by simp only [cf]; ring
end P512S
