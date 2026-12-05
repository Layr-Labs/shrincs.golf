import ShrincsGolfCandidate.RhoB2.PairLocal

/-!
# PairStep (9L5 Butterfly Layer Splitting and Outsider Collapse)

Generic single-layer decomposition for the `9L5` Butterfly pair model:
- `DistValid`, `detDist`: factorized `Fin 4` prior-group distributions.
- `missWeight`, `missDist`: exact conditional `Fin 4` distribution of an outsider
  that misses `(ℓ1, g1)` and `(ℓ2, g2)`, together with sharp cleanliness bounds:
  - `≤ 1/4` for `Vs → Vs`, `Vs/Vts → Vts`, `Vtd → Vts`, and `Vs/Vts → Vtd`,
  - `≤ 8/31` for `Vtd → Vtd` (even starting from a dirty outsider!).
- `stepOut1` and `outFold`: single-outsider and multi-outsider linear shift operators
  and monotonicity / cleanliness comparison lemmas.
- `peelOut_le`: peels all outsiders `s : Finset (Fin q)` cleanly from `∑ ga, ∏ dist * ∑ y, ...`.
-/

namespace ShrincsGolfCandidate.RhoB2

open Classical Finset BigOperators

section Dist

def outside {q : ℕ} (A1 A2 : Finset (Fin q)) : Finset (Fin q) := (A1 ∪ A2)ᶜ

theorem card_outside {q : ℕ} (A1 A2 : Finset (Fin q)) (hd : Disjoint A1 A2) :
    (outside A1 A2).card + A1.card + A2.card = q := by
  unfold outside
  have hc := Finset.card_compl (A1 ∪ A2)
  rw [Fintype.card_fin] at hc
  have hu : (A1 ∪ A2).card ≤ q := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (A1 ∪ A2)
  rw [Finset.card_union_of_disjoint hd] at hc hu
  omega

theorem card_outside_self {q : ℕ} (A : Finset (Fin q)) :
    (outside A A).card + A.card = q := by
  unfold outside
  rw [Finset.union_idempotent, Finset.card_compl, Fintype.card_fin]
  have hu : A.card ≤ q := by simpa only [Fintype.card_fin] using Finset.card_le_univ A
  omega

def DistValid {q : ℕ} (dist : Fin q → Fin 4 → ℚ) : Prop :=
  (∀ a g, 0 ≤ dist a g) ∧ (∀ a, ∑ g : Fin 4, dist a g = 1)

def Prob4 (p : Fin 4 → ℚ) : Prop :=
  (∀ g, 0 ≤ p g) ∧ ∑ g : Fin 4, p g = 1

theorem DistValid.prob4 {q : ℕ} {dist : Fin q → Fin 4 → ℚ} (h : DistValid dist) (a : Fin q) :
    Prob4 (dist a) := ⟨h.1 a, h.2 a⟩

def detDist (g0 : Fin 4) (g : Fin 4) : ℚ := if g = g0 then 1 else 0

theorem prob4_detDist (g0 : Fin 4) : Prob4 (detDist g0) := by
  refine ⟨fun g => by unfold detDist; split_ifs <;> norm_num, ?_⟩
  simp [detDist]

theorem detDist_eq_one_iff {p : Fin 4 → ℚ} (hp : Prob4 p) {g0 : Fin 4} (h1 : p g0 = 1) :
    ∀ g, p g = detDist g0 g := by
  intro g
  by_cases hg : g = g0
  · subst hg; simp [detDist, h1]
  · unfold detDist; rw [if_neg hg]
    have hsum : ∑ x : Fin 4, p x = p g0 + ∑ x ∈ Finset.univ.erase g0, p x :=
      (Finset.add_sum_erase _ p (Finset.mem_univ g0)).symm
    rw [hp.2, h1] at hsum
    have hzero : ∑ x ∈ Finset.univ.erase g0, p x = 0 := by linarith
    exact Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hp.1 x) |>.1 hzero g
      (Finset.mem_erase.2 ⟨hg, Finset.mem_univ g⟩)

theorem sum_detDist {p : Fin 4 → ℚ} (hp : Prob4 p) {g0 : Fin 4} (h1 : p g0 = 1) (f : Fin 4 → ℚ) :
    ∑ g : Fin 4, p g * f g = f g0 := by
  calc
    ∑ g : Fin 4, p g * f g = ∑ g : Fin 4, detDist g0 g * f g := by
      apply Finset.sum_congr rfl; intro g _; rw [detDist_eq_one_iff hp h1 g]
    _ = f g0 := by simp [detDist]

end Dist

section MissDist

abbrev isHit1 (g1 : Fin 4) (ℓ1 : Fin 32) (g : Fin 4) (ℓ : Fin 32) : Prop :=
  ℓ = ℓ1 ∧ g = g1

abbrev isHit2 (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32) (g : Fin 4) (ℓ : Fin 32) : Prop :=
  ¬ (g1 = g2 ∧ ℓ1 = ℓ2) ∧ ℓ = ℓ2 ∧ g = g2

abbrev isMiss (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32) (g : Fin 4) (ℓ : Fin 32) : Prop :=
  ¬ isHit1 g1 ℓ1 g ℓ ∧ ¬ isHit2 g1 g2 ℓ1 ℓ2 g ℓ

def hit1Weight (g1 : Fin 4) (p : Fin 4 → ℚ) : ℚ := p g1

def hit2Weight (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32) (p : Fin 4 → ℚ) : ℚ :=
  if g1 = g2 ∧ ℓ1 = ℓ2 then 0 else p g2

def missWeight (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32) (p : Fin 4 → ℚ) : ℚ :=
  if g1 = g2 ∧ ℓ1 = ℓ2 then 32 - p g1 else 32 - p g1 - p g2

private theorem card_mod4_univ' (g' : Fin 4) :
    (Finset.univ.filter fun ℓ : Fin 32 => grp ℓ.val = g').card = 8 := by
  have h : (Finset.univ.filter fun ℓ : Fin 32 => grp ℓ.val = g') =
      Finset.univ.filter fun ℓ : Fin 32 => ℓ.val % 4 = g'.val := by
    ext ℓ; simp [grp, Fin.ext_iff]
  rw [h, card_mod4_univ]

theorem sum_hit1 (g1 : Fin 4) (ℓ1 : Fin 32) (p : Fin 4 → ℚ) :
    (∑ g : Fin 4, p g * ∑ ℓ : Fin 32, if isHit1 g1 ℓ1 g ℓ then (1 : ℚ) else 0) =
      hit1Weight g1 p := by
  unfold hit1Weight
  calc
    ∑ g : Fin 4, p g * ∑ ℓ : Fin 32, (if ℓ = ℓ1 ∧ g = g1 then (1 : ℚ) else 0)
        = ∑ g : Fin 4, p g * (if g = g1 then 1 else 0) := by
          apply Finset.sum_congr rfl; intro g _
          by_cases hg : g = g1
          · subst hg; simp
          · simp [hg]
    _ = p g1 := by simp

theorem sum_hit2 (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32) (p : Fin 4 → ℚ) :
    (∑ g : Fin 4, p g * ∑ ℓ : Fin 32, if isHit2 g1 g2 ℓ1 ℓ2 g ℓ then (1 : ℚ) else 0) =
      hit2Weight g1 g2 ℓ1 ℓ2 p := by
  unfold hit2Weight
  by_cases hsame : g1 = g2 ∧ ℓ1 = ℓ2
  · rw [if_pos hsame]
    apply Finset.sum_eq_zero; intro g _
    simp [hsame]
  · rw [if_neg hsame]
    calc
      ∑ g : Fin 4, p g * ∑ ℓ : Fin 32, (if ¬(g1 = g2 ∧ ℓ1 = ℓ2) ∧ ℓ = ℓ2 ∧ g = g2 then (1 : ℚ) else 0)
          = ∑ g : Fin 4, p g * (if g = g2 then 1 else 0) := by
            apply Finset.sum_congr rfl; intro g _
            by_cases hg : g = g2
            · subst hg; simp [hsame]
            · simp [hg]
      _ = p g2 := by simp

theorem missWeight_eq_sum (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32) {p : Fin 4 → ℚ} (hp : Prob4 p) :
    (∑ g : Fin 4, p g * ∑ ℓ : Fin 32, if isMiss g1 g2 ℓ1 ℓ2 g ℓ then (1 : ℚ) else 0) =
      missWeight g1 g2 ℓ1 ℓ2 p := by
  have hdisj : ∀ (g : Fin 4) (ℓ : Fin 32), isHit1 g1 ℓ1 g ℓ → ¬ isHit2 g1 g2 ℓ1 ℓ2 g ℓ := by
    intro g ℓ ⟨hℓ1, hg1⟩ ⟨hn, hℓ2, hg2⟩
    exact hn ⟨hg1.symm.trans hg2, hℓ1.symm.trans hℓ2⟩
  have hpart : ∀ (g : Fin 4) (ℓ : Fin 32),
      (if isMiss g1 g2 ℓ1 ℓ2 g ℓ then (1 : ℚ) else 0) =
        1 - (if isHit1 g1 ℓ1 g ℓ then 1 else 0) - (if isHit2 g1 g2 ℓ1 ℓ2 g ℓ then 1 else 0) := by
    intro g ℓ
    by_cases h1 : isHit1 g1 ℓ1 g ℓ
    · have h2 := hdisj g ℓ h1
      rw [if_neg (fun hm : isMiss g1 g2 ℓ1 ℓ2 g ℓ => hm.1 h1), if_pos h1, if_neg h2]; ring
    · by_cases h2 : isHit2 g1 g2 ℓ1 ℓ2 g ℓ
      · rw [if_neg (fun hm : isMiss g1 g2 ℓ1 ℓ2 g ℓ => hm.2 h2), if_neg h1, if_pos h2]; ring
      · have hm : isMiss g1 g2 ℓ1 ℓ2 g ℓ := ⟨h1, h2⟩
        rw [if_pos hm, if_neg h1, if_neg h2]; ring
  simp_rw [hpart]
  have hs :
      (∑ g : Fin 4, p g * ∑ ℓ : Fin 32,
        ((1 : ℚ) - (if isHit1 g1 ℓ1 g ℓ then 1 else 0) - (if isHit2 g1 g2 ℓ1 ℓ2 g ℓ then 1 else 0))) =
      (∑ g : Fin 4, p g * (32 : ℚ)) -
        (∑ g : Fin 4, p g * ∑ ℓ : Fin 32, if isHit1 g1 ℓ1 g ℓ then 1 else 0) -
        (∑ g : Fin 4, p g * ∑ ℓ : Fin 32, if isHit2 g1 g2 ℓ1 ℓ2 g ℓ then 1 else 0) := by
    simp only [Finset.sum_sub_distrib, mul_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    norm_num
  rw [hs, ← Finset.sum_mul, hp.2, one_mul, sum_hit1, sum_hit2]
  unfold hit1Weight hit2Weight missWeight
  split_ifs <;> ring

theorem prob4_le_one {p : Fin 4 → ℚ} (hp : Prob4 p) (g : Fin 4) : p g ≤ 1 := by
  have h : p g ≤ ∑ x : Fin 4, p x :=
    Finset.single_le_sum (fun x _ => hp.1 x) (Finset.mem_univ g)
  linarith [hp.2]

theorem prob4_add_le_one {p : Fin 4 → ℚ} (hp : Prob4 p) {g1 g2 : Fin 4} (hne : g1 ≠ g2) :
    p g1 + p g2 ≤ 1 := by
  have hsub : ({g1, g2} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hp.1 x)
  rw [Finset.sum_pair hne, hp.2] at h
  exact h

theorem missWeight_pos (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32) {p : Fin 4 → ℚ} (hp : Prob4 p) :
    0 < missWeight g1 g2 ℓ1 ℓ2 p := by
  unfold missWeight
  split_ifs with h
  · linarith [prob4_le_one hp g1]
  · by_cases hg : g1 = g2
    · subst hg; linarith [prob4_le_one hp g1]
    · linarith [prob4_add_le_one hp hg]

def missDist (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32) (p : Fin 4 → ℚ) (g' : Fin 4) : ℚ :=
  (∑ g : Fin 4, p g * ∑ ℓ : Fin 32,
      if isMiss g1 g2 ℓ1 ℓ2 g ℓ ∧ grp ℓ.val = g' then (1 : ℚ) else 0) /
    missWeight g1 g2 ℓ1 ℓ2 p

theorem prob4_missDist (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32) {p : Fin 4 → ℚ} (hp : Prob4 p) :
    Prob4 (missDist g1 g2 ℓ1 ℓ2 p) := by
  have hpos := missWeight_pos g1 g2 ℓ1 ℓ2 hp
  refine ⟨fun g' => ?_, ?_⟩
  · unfold missDist
    refine div_nonneg (Finset.sum_nonneg fun g _ => mul_nonneg (hp.1 g)
      (Finset.sum_nonneg fun ℓ _ => by split_ifs <;> norm_num)) hpos.le
  · unfold missDist
    rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne']
    rw [← missWeight_eq_sum g1 g2 ℓ1 ℓ2 hp, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro g _
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ℓ _
    by_cases hm : isMiss g1 g2 ℓ1 ℓ2 g ℓ
    · rw [if_pos hm]
      have hs : (∑ g' : Fin 4, if isMiss g1 g2 ℓ1 ℓ2 g ℓ ∧ grp ℓ.val = g' then (1 : ℚ) else 0) = 1 := by
        rw [Finset.sum_eq_single_of_mem (grp ℓ.val) (Finset.mem_univ _)
          (fun g' _ hne => if_neg fun hx : isMiss g1 g2 ℓ1 ℓ2 g ℓ ∧ grp ℓ.val = g' => hne hx.2.symm)]
        simp [hm]
      exact hs
    · rw [if_neg hm]
      exact Finset.sum_eq_zero fun g' _ =>
        if_neg (fun h : isMiss g1 g2 ℓ1 ℓ2 g ℓ ∧ grp ℓ.val = g' => hm h.1)

private theorem missDist_num_eq (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32) {p : Fin 4 → ℚ} (hp : Prob4 p)
    (g' : Fin 4) :
    (∑ g : Fin 4, p g * ∑ ℓ : Fin 32,
      if isMiss g1 g2 ℓ1 ℓ2 g ℓ ∧ grp ℓ.val = g' then (1 : ℚ) else 0) =
    8 - (if grp ℓ1.val = g' then p g1 else 0) -
        (if ¬(g1 = g2 ∧ ℓ1 = ℓ2) ∧ grp ℓ2.val = g' then p g2 else 0) := by
  have hdisj : ∀ (g : Fin 4) (ℓ : Fin 32), isHit1 g1 ℓ1 g ℓ → ¬ isHit2 g1 g2 ℓ1 ℓ2 g ℓ := by
    intro g ℓ ⟨hℓ1, hg1⟩ ⟨hn, hℓ2, hg2⟩
    exact hn ⟨hg1.symm.trans hg2, hℓ1.symm.trans hℓ2⟩
  have hsplit : ∀ g ℓ,
      (if isMiss g1 g2 ℓ1 ℓ2 g ℓ ∧ grp ℓ.val = g' then (1 : ℚ) else 0) =
        (if grp ℓ.val = g' then 1 else 0) -
        (if isHit1 g1 ℓ1 g ℓ ∧ grp ℓ.val = g' then 1 else 0) -
        (if isHit2 g1 g2 ℓ1 ℓ2 g ℓ ∧ grp ℓ.val = g' then 1 else 0) := by
    intro g ℓ
    by_cases hm : grp ℓ.val = g'
    · by_cases h1 : isHit1 g1 ℓ1 g ℓ
      · have h2 := hdisj g ℓ h1
        have hmiss : ¬ isMiss g1 g2 ℓ1 ℓ2 g ℓ := fun hx => hx.1 h1
        rw [if_neg (fun hx => hmiss hx.1), if_pos hm, if_pos ⟨h1, hm⟩, if_neg (fun hx => h2 hx.1)]
        ring
      · by_cases h2 : isHit2 g1 g2 ℓ1 ℓ2 g ℓ
        · have hmiss : ¬ isMiss g1 g2 ℓ1 ℓ2 g ℓ := fun hx => hx.2 h2
          rw [if_neg (fun hx => hmiss hx.1), if_pos hm, if_neg (fun hx => h1 hx.1), if_pos ⟨h2, hm⟩]
          ring
        · have hmiss : isMiss g1 g2 ℓ1 ℓ2 g ℓ := ⟨h1, h2⟩
          rw [if_pos ⟨hmiss, hm⟩, if_pos hm, if_neg (fun hx => h1 hx.1), if_neg (fun hx => h2 hx.1)]
          ring
    · simp [hm]
  simp_rw [hsplit]
  have hs :
      (∑ g : Fin 4, p g * ∑ ℓ : Fin 32,
        ((if grp ℓ.val = g' then (1 : ℚ) else 0) -
          (if isHit1 g1 ℓ1 g ℓ ∧ grp ℓ.val = g' then 1 else 0) -
          (if isHit2 g1 g2 ℓ1 ℓ2 g ℓ ∧ grp ℓ.val = g' then 1 else 0))) =
      (∑ g : Fin 4, p g * ∑ ℓ : Fin 32, if grp ℓ.val = g' then 1 else 0) -
      (∑ g : Fin 4, p g * ∑ ℓ : Fin 32, if isHit1 g1 ℓ1 g ℓ ∧ grp ℓ.val = g' then 1 else 0) -
      (∑ g : Fin 4, p g * ∑ ℓ : Fin 32, if isHit2 g1 g2 ℓ1 ℓ2 g ℓ ∧ grp ℓ.val = g' then 1 else 0) := by
    simp only [Finset.sum_sub_distrib, mul_sub]
  rw [hs]
  have hA : (∑ g : Fin 4, p g * ∑ ℓ : Fin 32, if grp ℓ.val = g' then (1 : ℚ) else 0) = 8 := by
    have hcard : (∑ ℓ : Fin 32, if grp ℓ.val = g' then (1 : ℚ) else 0) = 8 := by
      rw [← Finset.sum_filter, Finset.sum_const, card_mod4_univ', nsmul_eq_mul, mul_one]; norm_num
    simp_rw [hcard]
    rw [← Finset.sum_mul, hp.2, one_mul]
  have hB : (∑ g : Fin 4, p g * ∑ ℓ : Fin 32,
      if isHit1 g1 ℓ1 g ℓ ∧ grp ℓ.val = g' then (1 : ℚ) else 0) =
      if grp ℓ1.val = g' then p g1 else 0 := by
    by_cases hmg : grp ℓ1.val = g'
    · rw [if_pos hmg]
      calc
        _ = ∑ g : Fin 4, p g * ∑ ℓ : Fin 32, if isHit1 g1 ℓ1 g ℓ then (1 : ℚ) else 0 := by
          apply Finset.sum_congr rfl; intro g _
          congr 1
          apply Finset.sum_congr rfl; intro ℓ _
          by_cases h1 : isHit1 g1 ℓ1 g ℓ
          · rcases h1 with ⟨rfl, rfl⟩; simp [hmg]
          · simp [h1]
        _ = p g1 := by rw [sum_hit1]; rfl
    · rw [if_neg hmg]
      apply Finset.sum_eq_zero; intro g _
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero; intro ℓ _
      by_cases h1 : isHit1 g1 ℓ1 g ℓ
      · rcases h1 with ⟨rfl, rfl⟩; simp [hmg]
      · simp [h1]
  have hC : (∑ g : Fin 4, p g * ∑ ℓ : Fin 32,
      if isHit2 g1 g2 ℓ1 ℓ2 g ℓ ∧ grp ℓ.val = g' then (1 : ℚ) else 0) =
      if ¬(g1 = g2 ∧ ℓ1 = ℓ2) ∧ grp ℓ2.val = g' then p g2 else 0 := by
    by_cases hmg : ¬(g1 = g2 ∧ ℓ1 = ℓ2) ∧ grp ℓ2.val = g'
    · rw [if_pos hmg]
      calc
        _ = ∑ g : Fin 4, p g * ∑ ℓ : Fin 32, if isHit2 g1 g2 ℓ1 ℓ2 g ℓ then (1 : ℚ) else 0 := by
          apply Finset.sum_congr rfl; intro g _
          congr 1
          apply Finset.sum_congr rfl; intro ℓ _
          by_cases h2 : isHit2 g1 g2 ℓ1 ℓ2 g ℓ
          · rcases h2 with ⟨hn, rfl, rfl⟩; simp [hn, hmg.2]
          · simp [h2]
        _ = p g2 := by rw [sum_hit2]; unfold hit2Weight; simp [hmg.1]
    · rw [if_neg hmg]
      apply Finset.sum_eq_zero; intro g _
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero; intro ℓ _
      by_cases h2 : isHit2 g1 g2 ℓ1 ℓ2 g ℓ
      · rcases h2 with ⟨hn, rfl, rfl⟩
        have hne : grp ℓ.val ≠ g' := fun h => hmg ⟨hn, h⟩
        simp [hn, hne]
      · simp [h2]
  rw [hA, hB, hC]

/-- For transitions into `Vs` (`ℓ1 = ℓ2` with `g1 = g2`) or `Vts` (`grp ℓ1 = grp ℓ2`), every missing
outsider satisfies `missDist ≤ 1/4`. -/
theorem missDist_le_quarter_of_mod4_eq (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32)
    {p : Fin 4 → ℚ} (hp : Prob4 p) (hmod : grp ℓ1.val = grp ℓ2.val) :
    missDist g1 g2 ℓ1 ℓ2 p (grp ℓ1.val) ≤ 1 / 4 := by
  have hpos := missWeight_pos g1 g2 ℓ1 ℓ2 hp
  rw [missDist, missDist_num_eq g1 g2 ℓ1 ℓ2 hp, div_le_iff₀ hpos]
  unfold missWeight
  by_cases hsame : g1 = g2 ∧ ℓ1 = ℓ2
  · rw [if_pos hsame, if_pos rfl, if_neg (by simp [hsame])]
    linarith [hp.1 g1]
  · rw [if_neg hsame, if_pos rfl, if_pos ⟨hsame, hmod.symm⟩]
    linarith [hp.1 g1, hp.1 g2]

/-- For transitions into `Vtd` (`grp ℓ1 ≠ grp ℓ2`), every missing outsider satisfies
`missDist g1' ≤ 8/31` and `missDist g2' ≤ 8/31` (even when `p` was dirty at `g1` or `g2`!). -/
theorem missDist_le_8_31_of_mod4_ne (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32)
    {p : Fin 4 → ℚ} (hp : Prob4 p) (hmod : grp ℓ1.val ≠ grp ℓ2.val) :
    missDist g1 g2 ℓ1 ℓ2 p (grp ℓ1.val) ≤ 8 / 31 ∧
      missDist g1 g2 ℓ1 ℓ2 p (grp ℓ2.val) ≤ 8 / 31 := by
  have hpos := missWeight_pos g1 g2 ℓ1 ℓ2 hp
  have hne : ¬(g1 = g2 ∧ ℓ1 = ℓ2) := fun ⟨_, h⟩ => hmod (congrArg (fun x : Fin 32 => grp x.val) h)
  constructor
  · rw [missDist, missDist_num_eq g1 g2 ℓ1 ℓ2 hp, div_le_iff₀ hpos]
    unfold missWeight
    rw [if_neg hne, if_pos rfl, if_neg (fun h => hmod h.2.symm)]
    have hp1 := hp.1 g1
    have hp2 := prob4_le_one hp g2
    nlinarith
  · rw [missDist, missDist_num_eq g1 g2 ℓ1 ℓ2 hp, div_le_iff₀ hpos]
    unfold missWeight
    rw [if_neg hne, if_neg hmod, if_pos ⟨hne, rfl⟩]
    have hp1 := prob4_le_one hp g1
    have hp2 := hp.1 g2
    nlinarith

end MissDist

section OutsiderOps

/-- Exact single-outsider linear operator `∑ g, p g * ∑ ℓ, M (c1 + hit1) (c2 + hit2)`
where missing leaves preserve `(c1, c2)`. -/
def stepOut1 (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32) (p : Fin 4 → ℚ)
    (M : ℕ → ℕ → ℚ) (c1 c2 : ℕ) : ℚ :=
  hit1Weight g1 p * M (c1 + 1) (c2 + if g1 = g2 ∧ ℓ1 = ℓ2 then 1 else 0) +
  hit2Weight g1 g2 ℓ1 ℓ2 p * M c1 (c2 + 1) +
  missWeight g1 g2 ℓ1 ℓ2 p * M c1 c2

theorem stepOut1_same (g : Fin 4) (ℓ : Fin 32) (p : Fin 4 → ℚ)
    (M : ℕ → ℕ → ℚ) (c1 c2 : ℕ) :
    stepOut1 g g ℓ ℓ p M c1 c2 = p g * M (c1 + 1) (c2 + 1) + (32 - p g) * M c1 c2 := by
  simp [stepOut1, hit1Weight, hit2Weight, missWeight]

theorem stepOut1_ts (g : Fin 4) {ℓ1 ℓ2 : Fin 32} (hne : ℓ1 ≠ ℓ2) (p : Fin 4 → ℚ)
    (M : ℕ → ℕ → ℚ) (c1 c2 : ℕ) :
    stepOut1 g g ℓ1 ℓ2 p M c1 c2 = opB (32 - 2 * p g) (p g) (p g) M c1 c2 := by
  simp only [stepOut1, hit1Weight, hit2Weight, missWeight, opB_def]
  rw [if_neg (fun h => hne h.2), if_neg (fun h => hne h.2), if_neg (fun h => hne h.2)]
  ring

theorem stepOut1_td {g1 g2 : Fin 4} (hne : g1 ≠ g2) (ℓ1 ℓ2 : Fin 32) (p : Fin 4 → ℚ)
    (M : ℕ → ℕ → ℚ) (c1 c2 : ℕ) :
    stepOut1 g1 g2 ℓ1 ℓ2 p M c1 c2 = opB (32 - p g1 - p g2) (p g1) (p g2) M c1 c2 := by
  simp only [stepOut1, hit1Weight, hit2Weight, missWeight, opB_def]
  rw [if_neg (fun h => hne h.1), if_neg (fun h => hne h.1), if_neg (fun h => hne h.1)]
  ring

theorem stepOut1_nonneg (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32) {p : Fin 4 → ℚ} (hp : Prob4 p)
    {M : ℕ → ℕ → ℚ} (hM : ∀ a b, 0 ≤ M a b) (c1 c2 : ℕ) :
    0 ≤ stepOut1 g1 g2 ℓ1 ℓ2 p M c1 c2 := by
  unfold stepOut1 hit1Weight hit2Weight
  have hmw := (missWeight_pos g1 g2 ℓ1 ℓ2 hp).le
  have h1 := hp.1 g1
  have h2 := hp.1 g2
  split_ifs
  · exact add_nonneg (add_nonneg (mul_nonneg h1 (hM _ _)) (by simp)) (mul_nonneg hmw (hM _ _))
  · exact add_nonneg (add_nonneg (mul_nonneg h1 (hM _ _)) (mul_nonneg h2 (hM _ _)))
      (mul_nonneg hmw (hM _ _))

theorem stepOut1_pointwise_le (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32) {p : Fin 4 → ℚ} (hp : Prob4 p)
    {M M' : ℕ → ℕ → ℚ} (hMM' : ∀ a b, M a b ≤ M' a b) (c1 c2 : ℕ) :
    stepOut1 g1 g2 ℓ1 ℓ2 p M c1 c2 ≤ stepOut1 g1 g2 ℓ1 ℓ2 p M' c1 c2 := by
  unfold stepOut1 hit1Weight hit2Weight
  have hmw := (missWeight_pos g1 g2 ℓ1 ℓ2 hp).le
  have h1 := hp.1 g1
  have h2 := hp.1 g2
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact mul_le_mul_of_nonneg_left (hMM' _ _) h1
  · split_ifs
    · simp
    · exact mul_le_mul_of_nonneg_left (hMM' _ _) h2
  · exact mul_le_mul_of_nonneg_left (hMM' _ _) hmw

theorem stepOut1_same_le_op1 (g : Fin 4) (ℓ : Fin 32) {p : Fin 4 → ℚ} (_hp : Prob4 p)
    (hp4 : p g ≤ 1 / 4) {gs : ℕ → ℚ} (hgs : Mono1 gs) (c : ℕ) :
    stepOut1 g g ℓ ℓ p (fun a _ => gs a) c c ≤ (1 / 4 : ℚ) * op1 127 gs c := by
  rw [stepOut1_same]
  have hle := opA_prob_le (a := 32 - p g) (b := p g) (a' := 127 / 4) (b' := 1 / 4)
    (by ring) hp4 hgs c
  rw [opA_def, opA_def] at hle
  rw [show (1 / 4 : ℚ) * op1 127 gs c = (127 / 4 : ℚ) * gs c + (1 / 4 : ℚ) * gs (c + 1) by
    simp only [op1, opA_def]; ring]
  linarith

theorem stepOut1_ts_le_op2 (g : Fin 4) {ℓ1 ℓ2 : Fin 32} (hne : ℓ1 ≠ ℓ2)
    {p : Fin 4 → ℚ} (_hp : Prob4 p) (hp4 : p g ≤ 1 / 4) {M : ℕ → ℕ → ℚ} (hM : Skew2 M)
    (c1 c2 : ℕ) :
    stepOut1 g g ℓ1 ℓ2 p M c1 c2 ≤ (1 / 4 : ℚ) * op2 126 M c1 c2 := by
  rw [stepOut1_ts g hne]
  have hle := opB_prob_le_skew (a := 32 - 2 * p g) (b := p g) (a' := 126 / 4) (b' := 1 / 4)
    (by ring) hp4 hM c1 c2
  rw [show (1 / 4 : ℚ) * op2 126 M c1 c2 = opB (126 / 4) (1 / 4) (1 / 4) M c1 c2 by
    simp only [op2, opB_def]; ring]
  exact hle

theorem stepOut1_td_le_op2_30 {g1 g2 : Fin 4} (hne : g1 ≠ g2) (ℓ1 ℓ2 : Fin 32)
    {p : Fin 4 → ℚ} (hp : Prob4 p) {M : ℕ → ℕ → ℚ} (hM : Mono2 M) (c1 c2 : ℕ) :
    stepOut1 g1 g2 ℓ1 ℓ2 p M c1 c2 ≤ op2 30 M c1 c2 := by
  rw [stepOut1_td hne]
  exact opB_prob_le (by ring) (prob4_le_one hp g1) (prob4_le_one hp g2) hM c1 c2

theorem stepOut1_td_le_op2_122 {g1 g2 : Fin 4} (hne : g1 ≠ g2) (ℓ1 ℓ2 : Fin 32)
    {p : Fin 4 → ℚ} (_hp : Prob4 p) (hp1 : p g1 ≤ 8 / 31) (hp2 : p g2 ≤ 8 / 31)
    {M : ℕ → ℕ → ℚ} (hM : Mono2 M) (c1 c2 : ℕ) :
    stepOut1 g1 g2 ℓ1 ℓ2 p M c1 c2 ≤ (8 / 31 : ℚ) * op2 122 M c1 c2 := by
  rw [stepOut1_td hne]
  have hle := opB_prob_le (a := 32 - p g1 - p g2) (b1 := p g1) (b2 := p g2)
    (a' := 32 - 16 / 31) (b1' := 8 / 31) (b2' := 8 / 31) (by ring) hp1 hp2 hM c1 c2
  rw [show (8 / 31 : ℚ) * op2 122 M c1 c2 = opB (32 - 16 / 31) (8 / 31) (8 / 31) M c1 c2 by
    simp only [op2, opB_def]; ring]
  exact hle

theorem stepOut1_comm (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32) (p p' : Fin 4 → ℚ)
    (M : ℕ → ℕ → ℚ) (c1 c2 : ℕ) :
    stepOut1 g1 g2 ℓ1 ℓ2 p (stepOut1 g1 g2 ℓ1 ℓ2 p' M) c1 c2 =
      stepOut1 g1 g2 ℓ1 ℓ2 p' (stepOut1 g1 g2 ℓ1 ℓ2 p M) c1 c2 := by
  unfold stepOut1
  split_ifs <;> ring

/-- Linear sum identity for one `(g : Fin 4, ℓ : Fin 32)` pair under `p : Fin 4 → ℚ`. -/
theorem sum_stepOut1_single {C : Type} [Fintype C] (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32)
    {p : Fin 4 → ℚ} (hp : Prob4 p)
    (fHit1 fHit2 : ℚ) (fMiss : Fin 4 → ℚ) :
    (∑ g : Fin 4, p g * ∑ y : LR C,
      if isHit1 g1 ℓ1 g y.1 then fHit1
      else if isHit2 g1 g2 ℓ1 ℓ2 g y.1 then fHit2
      else fMiss (grp y.1.val)) =
    (Fintype.card C : ℚ) *
      (hit1Weight g1 p * fHit1 +
       hit2Weight g1 g2 ℓ1 ℓ2 p * fHit2 +
       missWeight g1 g2 ℓ1 ℓ2 p * ∑ g' : Fin 4, missDist g1 g2 ℓ1 ℓ2 p g' * fMiss g') := by
  have hC : ∀ (g : Fin 4),
      (∑ y : LR C,
        if isHit1 g1 ℓ1 g y.1 then fHit1
        else if isHit2 g1 g2 ℓ1 ℓ2 g y.1 then fHit2
        else fMiss (grp y.1.val)) =
      (Fintype.card C : ℚ) *
        (∑ ℓ : Fin 32,
          if isHit1 g1 ℓ1 g ℓ then fHit1
          else if isHit2 g1 g2 ℓ1 ℓ2 g ℓ then fHit2
          else fMiss (grp ℓ.val)) := by
    intro g
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ℓ _
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [hC]
  have hfactor :
      (∑ g : Fin 4, p g * ((Fintype.card C : ℚ) * ∑ ℓ : Fin 32,
        if isHit1 g1 ℓ1 g ℓ then fHit1
        else if isHit2 g1 g2 ℓ1 ℓ2 g ℓ then fHit2
        else fMiss (grp ℓ.val))) =
      (Fintype.card C : ℚ) * ∑ g : Fin 4, p g * ∑ ℓ : Fin 32,
        if isHit1 g1 ℓ1 g ℓ then fHit1
        else if isHit2 g1 g2 ℓ1 ℓ2 g ℓ then fHit2
        else fMiss (grp ℓ.val) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro g _; ring
  rw [hfactor]
  congr 1
  have hdisj : ∀ (g : Fin 4) (ℓ : Fin 32), isHit1 g1 ℓ1 g ℓ → ¬ isHit2 g1 g2 ℓ1 ℓ2 g ℓ := by
    intro g ℓ ⟨hℓ1, hg1⟩ ⟨hn, hℓ2, hg2⟩
    exact hn ⟨hg1.symm.trans hg2, hℓ1.symm.trans hℓ2⟩
  have hsplit : ∀ (g : Fin 4) (ℓ : Fin 32),
      (if isHit1 g1 ℓ1 g ℓ then fHit1
       else if isHit2 g1 g2 ℓ1 ℓ2 g ℓ then fHit2
       else fMiss (grp ℓ.val)) =
      (if isHit1 g1 ℓ1 g ℓ then (1 : ℚ) else 0) * fHit1 +
      (if isHit2 g1 g2 ℓ1 ℓ2 g ℓ then (1 : ℚ) else 0) * fHit2 +
      (if isMiss g1 g2 ℓ1 ℓ2 g ℓ then (1 : ℚ) else 0) * fMiss (grp ℓ.val) := by
    intro g ℓ
    by_cases h1 : isHit1 g1 ℓ1 g ℓ
    · have h2 := hdisj g ℓ h1
      rw [if_pos h1, if_pos h1, if_neg h2, if_neg (fun hm : isMiss g1 g2 ℓ1 ℓ2 g ℓ => hm.1 h1)]; ring
    · by_cases h2 : isHit2 g1 g2 ℓ1 ℓ2 g ℓ
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2,
          if_neg (fun hm : isMiss g1 g2 ℓ1 ℓ2 g ℓ => hm.2 h2)]; ring
      · have hm : isMiss g1 g2 ℓ1 ℓ2 g ℓ := ⟨h1, h2⟩
        rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, if_pos hm]; ring
  simp_rw [hsplit]
  have hsum :
      (∑ g : Fin 4, p g * ∑ ℓ : Fin 32,
        ((if isHit1 g1 ℓ1 g ℓ then (1 : ℚ) else 0) * fHit1 +
         (if isHit2 g1 g2 ℓ1 ℓ2 g ℓ then (1 : ℚ) else 0) * fHit2 +
         (if isMiss g1 g2 ℓ1 ℓ2 g ℓ then (1 : ℚ) else 0) * fMiss (grp ℓ.val))) =
      (∑ g : Fin 4, p g * ∑ ℓ : Fin 32, if isHit1 g1 ℓ1 g ℓ then (1 : ℚ) else 0) * fHit1 +
      (∑ g : Fin 4, p g * ∑ ℓ : Fin 32, if isHit2 g1 g2 ℓ1 ℓ2 g ℓ then (1 : ℚ) else 0) * fHit2 +
      ∑ g : Fin 4, p g * ∑ ℓ : Fin 32,
        (if isMiss g1 g2 ℓ1 ℓ2 g ℓ then (1 : ℚ) else 0) * fMiss (grp ℓ.val) := by
    simp only [Finset.sum_add_distrib, mul_add, ← Finset.sum_mul]
    congr 1; congr 1
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro g _; rw [mul_assoc]
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro g _; rw [mul_assoc]
  rw [hsum, sum_hit1, sum_hit2]
  congr 1
  have hpos := missWeight_pos g1 g2 ℓ1 ℓ2 hp
  rw [Finset.mul_sum]
  have hmiss :
      (∑ g' : Fin 4, missWeight g1 g2 ℓ1 ℓ2 p * (missDist g1 g2 ℓ1 ℓ2 p g' * fMiss g')) =
      ∑ g' : Fin 4, (∑ g : Fin 4, p g * ∑ ℓ : Fin 32,
        if isMiss g1 g2 ℓ1 ℓ2 g ℓ ∧ grp ℓ.val = g' then (1 : ℚ) else 0) * fMiss g' := by
    apply Finset.sum_congr rfl; intro g' _
    unfold missDist
    rw [← mul_assoc, mul_div_cancel₀ _ hpos.ne']
  rw [hmiss]
  have hlhs :
      (∑ g : Fin 4, p g * ∑ ℓ : Fin 32,
        (if isMiss g1 g2 ℓ1 ℓ2 g ℓ then (1 : ℚ) else 0) * fMiss (grp ℓ.val)) =
      ∑ g' : Fin 4, (∑ g : Fin 4, p g * ∑ ℓ : Fin 32,
        if isMiss g1 g2 ℓ1 ℓ2 g ℓ ∧ grp ℓ.val = g' then (1 : ℚ) else 0) * fMiss g' := by
    have hsplitMiss : ∀ (g : Fin 4) (ℓ : Fin 32),
        p g * ((if isMiss g1 g2 ℓ1 ℓ2 g ℓ then (1 : ℚ) else 0) * fMiss (grp ℓ.val)) =
        ∑ g' : Fin 4, p g * (if isMiss g1 g2 ℓ1 ℓ2 g ℓ ∧ grp ℓ.val = g' then (1 : ℚ) else 0) * fMiss g' := by
      intro g ℓ
      by_cases hm : isMiss g1 g2 ℓ1 ℓ2 g ℓ
      · rw [if_pos hm, one_mul]
        symm
        rw [Finset.sum_eq_single (grp ℓ.val)]
        · simp [hm]
        · intro g' _ hne; simp [hm, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hm]
    calc
      (∑ g : Fin 4, p g * ∑ ℓ : Fin 32,
          (if isMiss g1 g2 ℓ1 ℓ2 g ℓ then (1 : ℚ) else 0) * fMiss (grp ℓ.val))
          = ∑ g : Fin 4, ∑ ℓ : Fin 32,
              ∑ g' : Fin 4, p g * (if isMiss g1 g2 ℓ1 ℓ2 g ℓ ∧ grp ℓ.val = g' then (1 : ℚ) else 0) * fMiss g' := by
            apply Finset.sum_congr rfl; intro g _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro ℓ _
            exact hsplitMiss g ℓ
      _ = ∑ g : Fin 4, ∑ g' : Fin 4, ∑ ℓ : Fin 32,
            p g * (if isMiss g1 g2 ℓ1 ℓ2 g ℓ ∧ grp ℓ.val = g' then (1 : ℚ) else 0) * fMiss g' := by
          apply Finset.sum_congr rfl; intro g _
          exact Finset.sum_comm
      _ = ∑ g' : Fin 4, ∑ g : Fin 4, ∑ ℓ : Fin 32,
            p g * (if isMiss g1 g2 ℓ1 ℓ2 g ℓ ∧ grp ℓ.val = g' then (1 : ℚ) else 0) * fMiss g' :=
          Finset.sum_comm
      _ = ∑ g' : Fin 4, (∑ g : Fin 4, p g * ∑ ℓ : Fin 32,
            if isMiss g1 g2 ℓ1 ℓ2 g ℓ ∧ grp ℓ.val = g' then (1 : ℚ) else 0) * fMiss g' := by
          apply Finset.sum_congr rfl; intro g' _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro g _
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  exact hlhs

theorem stepOut1_add_smul (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32) (p : Fin 4 → ℚ)
    (c : ℚ) (M1 M2 : ℕ → ℕ → ℚ) (c1 c2 : ℕ) :
    stepOut1 g1 g2 ℓ1 ℓ2 p (fun x y => M1 x y + c * M2 x y) c1 c2 =
      stepOut1 g1 g2 ℓ1 ℓ2 p M1 c1 c2 + c * stepOut1 g1 g2 ℓ1 ℓ2 p M2 c1 c2 := by
  unfold stepOut1; ring

end OutsiderOps

section PeelOutsiders

local instance instLeftCommStepOut {q : ℕ} (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32)
    (dist : Fin q → Fin 4 → ℚ) :
    LeftCommutative (fun a (acc : ℕ → ℕ → ℚ) => stepOut1 g1 g2 ℓ1 ℓ2 (dist a) acc) :=
  ⟨fun a b acc => by funext c1 c2; exact stepOut1_comm g1 g2 ℓ1 ℓ2 (dist a) (dist b) acc c1 c2⟩

/-- Fold `stepOut1` over a finite set `s : Finset (Fin q)` via `Multiset.foldr`. -/
def outFold {q : ℕ} (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32) (dist : Fin q → Fin 4 → ℚ)
    (s : Finset (Fin q)) (M : ℕ → ℕ → ℚ) : ℕ → ℕ → ℚ :=
  s.1.foldr (fun a acc => stepOut1 g1 g2 ℓ1 ℓ2 (dist a) acc) M

theorem outFold_empty {q : ℕ} (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32) (dist : Fin q → Fin 4 → ℚ)
    (M : ℕ → ℕ → ℚ) :
    outFold g1 g2 ℓ1 ℓ2 dist ∅ M = M := rfl

theorem outFold_insert {q : ℕ} (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32) (dist : Fin q → Fin 4 → ℚ)
    {a : Fin q} {s : Finset (Fin q)} (ha : a ∉ s) (M : ℕ → ℕ → ℚ) :
    outFold g1 g2 ℓ1 ℓ2 dist (insert a s) M =
      stepOut1 g1 g2 ℓ1 ℓ2 (dist a) (outFold g1 g2 ℓ1 ℓ2 dist s M) := by
  unfold outFold
  rw [Finset.insert_val, Multiset.ndinsert_of_notMem ha, Multiset.foldr_cons]

theorem outFold_nonneg {q : ℕ} (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32) {dist : Fin q → Fin 4 → ℚ}
    (hd : DistValid dist) (s : Finset (Fin q)) {M : ℕ → ℕ → ℚ} (hM : ∀ a b, 0 ≤ M a b)
    (c1 c2 : ℕ) :
    0 ≤ outFold g1 g2 ℓ1 ℓ2 dist s M c1 c2 := by
  induction s using Finset.induction_on generalizing c1 c2 with
  | empty => rw [outFold_empty]; exact hM c1 c2
  | @insert a s ha ih =>
    rw [outFold_insert g1 g2 ℓ1 ℓ2 dist ha]
    exact stepOut1_nonneg g1 g2 ℓ1 ℓ2 (hd.prob4 a) ih c1 c2

theorem outFold_pointwise_le {q : ℕ} (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32) {dist : Fin q → Fin 4 → ℚ}
    (hd : DistValid dist) (s : Finset (Fin q)) {M M' : ℕ → ℕ → ℚ}
    (hMM' : ∀ a b, M a b ≤ M' a b) (c1 c2 : ℕ) :
    outFold g1 g2 ℓ1 ℓ2 dist s M c1 c2 ≤ outFold g1 g2 ℓ1 ℓ2 dist s M' c1 c2 := by
  induction s using Finset.induction_on generalizing c1 c2 with
  | empty => rw [outFold_empty, outFold_empty]; exact hMM' c1 c2
  | @insert a s ha ih =>
    rw [outFold_insert g1 g2 ℓ1 ℓ2 dist ha, outFold_insert g1 g2 ℓ1 ℓ2 dist ha]
    exact stepOut1_pointwise_le g1 g2 ℓ1 ℓ2 (hd.prob4 a) ih c1 c2

theorem outFold_add_smul {q : ℕ} (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32) (dist : Fin q → Fin 4 → ℚ)
    (s : Finset (Fin q)) (c : ℚ) (M1 M2 : ℕ → ℕ → ℚ) (c1 c2 : ℕ) :
    outFold g1 g2 ℓ1 ℓ2 dist s (fun x y => M1 x y + c * M2 x y) c1 c2 =
      outFold g1 g2 ℓ1 ℓ2 dist s M1 c1 c2 + c * outFold g1 g2 ℓ1 ℓ2 dist s M2 c1 c2 := by
  induction s using Finset.induction_on generalizing c1 c2 with
  | empty => simp [outFold_empty]
  | @insert a s ha ih =>
    rw [outFold_insert g1 g2 ℓ1 ℓ2 dist ha, outFold_insert g1 g2 ℓ1 ℓ2 dist ha,
      outFold_insert g1 g2 ℓ1 ℓ2 dist ha]
    have hfun : outFold g1 g2 ℓ1 ℓ2 dist s (fun x y => M1 x y + c * M2 x y) =
        fun x y => outFold g1 g2 ℓ1 ℓ2 dist s M1 x y + c * outFold g1 g2 ℓ1 ℓ2 dist s M2 x y :=
      funext fun x => funext fun y => ih x y
    rw [hfun]
    exact stepOut1_add_smul g1 g2 ℓ1 ℓ2 (dist a) c _ _ c1 c2

theorem outFold_same_le {q : ℕ} (g : Fin 4) (ℓ : Fin 32) {dist : Fin q → Fin 4 → ℚ}
    (hd : DistValid dist) (s : Finset (Fin q)) (hclean : ∀ a ∈ s, dist a g ≤ 1 / 4)
    {gs : ℕ → ℚ} (hgs : Mono1 gs) (c : ℕ) :
    outFold g g ℓ ℓ dist s (fun a _ => gs a) c c ≤
      (1 / 4 : ℚ) ^ s.card * (op1 127)^[s.card] gs c := by
  suffices h : ∀ (_d : ℕ) (c : ℕ),
      outFold g g ℓ ℓ dist s (fun a _ => gs a) c c ≤
        (1 / 4 : ℚ) ^ s.card * (op1 127)^[s.card] gs c by
    exact h c c
  clear c
  induction s using Finset.induction_on with
  | empty => simp [outFold_empty]
  | @insert a s ha ih =>
    intro _ c
    rw [Finset.card_insert_of_notMem ha, outFold_insert g g ℓ ℓ dist ha]
    have hcleanS : ∀ x ∈ s, dist x g ≤ 1 / 4 := fun x hx => hclean x (Finset.mem_insert_of_mem hx)
    have hdiag : ∀ k, outFold g g ℓ ℓ dist s (fun a _ => gs a) k k ≤
        (1 / 4 : ℚ) ^ s.card * (op1 127)^[s.card] gs k := fun k => ih hcleanS k k
    have hstep1 : stepOut1 g g ℓ ℓ (dist a) (outFold g g ℓ ℓ dist s (fun a _ => gs a)) c c ≤
        stepOut1 g g ℓ ℓ (dist a) (fun k _ => (1 / 4 : ℚ) ^ s.card * (op1 127)^[s.card] gs k) c c := by
      rw [stepOut1_same, stepOut1_same]
      exact add_le_add (mul_le_mul_of_nonneg_left (hdiag (c + 1)) (hd.1 a g))
        (mul_le_mul_of_nonneg_left (hdiag c) (by linarith [prob4_le_one (hd.prob4 a) g]))
    refine hstep1.trans ?_
    have hmono' : Mono1 (fun k => (1 / 4 : ℚ) ^ s.card * (op1 127)^[s.card] gs k) := by
      intro k
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact opA_iter_mono1 (by norm_num) (by norm_num) hgs s.card k
    have hle := stepOut1_same_le_op1 g ℓ (hd.prob4 a) (hclean a (Finset.mem_insert_self a s)) hmono' c
    refine hle.trans (le_of_eq ?_)
    rw [Function.iterate_succ_apply', pow_succ']
    simp only [op1, opA_def]
    ring

theorem outFold_ts_le {q : ℕ} (g : Fin 4) {ℓ1 ℓ2 : Fin 32} (hne : ℓ1 ≠ ℓ2)
    {dist : Fin q → Fin 4 → ℚ} (hd : DistValid dist) (s : Finset (Fin q))
    (hclean : ∀ a ∈ s, dist a g ≤ 1 / 4) {M : ℕ → ℕ → ℚ} (hM : Skew2 M) (c1 c2 : ℕ) :
    outFold g g ℓ1 ℓ2 dist s M c1 c2 ≤
      (1 / 4 : ℚ) ^ s.card * (op2 126)^[s.card] M c1 c2 := by
  induction s using Finset.induction_on generalizing c1 c2 with
  | empty => simp [outFold_empty]
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, outFold_insert g g ℓ1 ℓ2 dist ha]
    have hcleanS : ∀ x ∈ s, dist x g ≤ 1 / 4 := fun x hx => hclean x (Finset.mem_insert_of_mem hx)
    have ih' : ∀ x y, outFold g g ℓ1 ℓ2 dist s M x y ≤
        (1 / 4 : ℚ) ^ s.card * (op2 126)^[s.card] M x y := fun x y => ih hcleanS x y
    have hstep1 := stepOut1_pointwise_le g g ℓ1 ℓ2 (hd.prob4 a) ih' c1 c2
    refine hstep1.trans ?_
    have hskew' : Skew2 (fun x y => (1 / 4 : ℚ) ^ s.card * (op2 126)^[s.card] M x y) := by
      intro x y
      have hsk := opB_iter_skew2 (a := 126) (b := 1) (by norm_num) (by norm_num) hM s.card x y
      have hc : (0 : ℚ) ≤ (1 / 4 : ℚ) ^ s.card := by positivity
      nlinarith
    have hle := stepOut1_ts_le_op2 g hne (hd.prob4 a) (hclean a (Finset.mem_insert_self a s)) hskew' c1 c2
    refine hle.trans (le_of_eq ?_)
    rw [Function.iterate_succ_apply', pow_succ']
    simp only [op2, opB_def]
    ring

private theorem opB_iter_mul_const' (K a b1 b2 : ℚ) (M : ℕ → ℕ → ℚ) :
    ∀ n c1 c2, (opB a b1 b2)^[n] (fun x y => K * M x y) c1 c2 = K * (opB a b1 b2)^[n] M c1 c2
  | 0, _, _ => rfl
  | n + 1, c1, c2 => by
    simp only [Function.iterate_succ_apply']
    have h1 : (opB a b1 b2)^[n] (fun x y => K * M x y) = fun x y => K * (opB a b1 b2)^[n] M x y := by
      funext x y; exact opB_iter_mul_const' K a b1 b2 M n x y
    rw [h1, opB_mul_const]

theorem outFold_td_le {q : ℕ} {g1 g2 : Fin 4} (hne : g1 ≠ g2) (ℓ1 ℓ2 : Fin 32)
    {dist : Fin q → Fin 4 → ℚ} (hd : DistValid dist) (s D : Finset (Fin q))
    (hD : D ⊆ s) (hDK : D.card ≤ 12)
    (hclean : ∀ a ∈ s, a ∉ D → dist a g1 ≤ 8 / 31 ∧ dist a g2 ≤ 8 / 31)
    {M : ℕ → ℕ → ℚ} (hM : Mono2 M) (c1 c2 : ℕ) :
    outFold g1 g2 ℓ1 ℓ2 dist s M c1 c2 ≤
      ((32 : ℚ) ^ s.card / ((32 : ℚ) ^ min s.card 12 * (124 : ℚ) ^ (s.card - min s.card 12))) *
        ((op2 30)^[min s.card 12] ((op2 122)^[s.card - min s.card 12] M)) c1 c2 := by
  have hclean_dirty : ∀ (S D0 : Finset (Fin q)), D0 ⊆ S →
      (∀ a ∈ S, a ∉ D0 → dist a g1 ≤ 8 / 31 ∧ dist a g2 ≤ 8 / 31) →
      ∀ x y, outFold g1 g2 ℓ1 ℓ2 dist S M x y ≤
        (8 / 31 : ℚ) ^ (S.card - D0.card) *
          ((op2 30)^[D0.card] ((op2 122)^[S.card - D0.card] M)) x y := by
    intro S D0 hD0 hc0
    induction S using Finset.induction_on generalizing D0 with
    | empty =>
      have : D0 = ∅ := Finset.subset_empty.1 hD0
      subst this
      intro x y; simp [outFold_empty]
    | @insert a S' ha ih =>
      by_cases haD : a ∈ D0
      · set D' := D0.erase a
        have hsub' : D' ⊆ S' := by
          intro z hz
          have hz1 := Finset.mem_erase.1 hz
          exact (Finset.mem_insert.1 (hD0 hz1.2)).resolve_left hz1.1
        have hc' : ∀ z ∈ S', z ∉ D' → dist z g1 ≤ 8 / 31 ∧ dist z g2 ≤ 8 / 31 := by
          intro z hz hnD'
          apply hc0 z (Finset.mem_insert_of_mem hz)
          intro hz0
          exact hnD' (Finset.mem_erase.2 ⟨fun hza => ha (hza ▸ hz), hz0⟩)
        have ih' := ih D' hsub' hc'
        have hcardS : (insert a S').card = S'.card + 1 := Finset.card_insert_of_notMem ha
        have hcardD : D0.card = D'.card + 1 := (Finset.card_erase_add_one haD).symm
        have hleD : D'.card ≤ S'.card := Finset.card_le_card hsub'
        intro x y
        rw [outFold_insert g1 g2 ℓ1 ℓ2 dist ha]
        refine (stepOut1_pointwise_le g1 g2 ℓ1 ℓ2 (hd.prob4 a) ih' x y).trans ?_
        have hmono' : Mono2 (fun u v => (8 / 31 : ℚ) ^ (S'.card - D'.card) *
            ((op2 30)^[D'.card] ((op2 122)^[S'.card - D'.card] M)) u v) := by
          have h122 := opB_iter_mono2 (a := 122) (b1 := 1) (b2 := 1) (by norm_num) (by norm_num) (by norm_num) hM (S'.card - D'.card)
          have h30 := opB_iter_mono2 (a := 30) (b1 := 1) (b2 := 1) (by norm_num) (by norm_num) (by norm_num) h122 D'.card
          have hc : (0 : ℚ) ≤ (8 / 31 : ℚ) ^ (S'.card - D'.card) := by positivity
          exact ⟨fun u v => mul_le_mul_of_nonneg_left (h30.1 u v) hc,
                 fun u v => mul_le_mul_of_nonneg_left (h30.2 u v) hc⟩
        refine (stepOut1_td_le_op2_30 hne ℓ1 ℓ2 (hd.prob4 a) hmono' x y).trans (le_of_eq ?_)
        rw [hcardS, hcardD, show (S'.card + 1) - (D'.card + 1) = S'.card - D'.card by omega,
          Function.iterate_succ_apply']
        simp only [op2, opB_def]; ring
      · have hsub' : D0 ⊆ S' := fun z hz => (Finset.mem_insert.1 (hD0 hz)).resolve_left (fun h => haD (h ▸ hz))
        have hc' : ∀ z ∈ S', z ∉ D0 → dist z g1 ≤ 8 / 31 ∧ dist z g2 ≤ 8 / 31 :=
          fun z hz hn => hc0 z (Finset.mem_insert_of_mem hz) hn
        have ih' := ih D0 hsub' hc'
        have hcardS : (insert a S').card = S'.card + 1 := Finset.card_insert_of_notMem ha
        have hleD : D0.card ≤ S'.card := Finset.card_le_card hsub'
        intro x y
        rw [outFold_insert g1 g2 ℓ1 ℓ2 dist ha]
        refine (stepOut1_pointwise_le g1 g2 ℓ1 ℓ2 (hd.prob4 a) ih' x y).trans ?_
        have hmono' : Mono2 (fun u v => (8 / 31 : ℚ) ^ (S'.card - D0.card) *
            ((op2 30)^[D0.card] ((op2 122)^[S'.card - D0.card] M)) u v) := by
          have h122 := opB_iter_mono2 (a := 122) (b1 := 1) (b2 := 1) (by norm_num) (by norm_num) (by norm_num) hM (S'.card - D0.card)
          have h30 := opB_iter_mono2 (a := 30) (b1 := 1) (b2 := 1) (by norm_num) (by norm_num) (by norm_num) h122 D0.card
          have hc : (0 : ℚ) ≤ (8 / 31 : ℚ) ^ (S'.card - D0.card) := by positivity
          exact ⟨fun u v => mul_le_mul_of_nonneg_left (h30.1 u v) hc,
                 fun u v => mul_le_mul_of_nonneg_left (h30.2 u v) hc⟩
        have hca := hc0 a (Finset.mem_insert_self a S') haD
        refine (stepOut1_td_le_op2_122 hne ℓ1 ℓ2 (hd.prob4 a) hca.1 hca.2 hmono' x y).trans (le_of_eq ?_)
        rw [hcardS, show S'.card + 1 - D0.card = (S'.card - D0.card) + 1 by omega]
        have hpull : (8 / 31 : ℚ) * op2 122 (fun u v => (8 / 31 : ℚ) ^ (S'.card - D0.card) *
            ((op2 30)^[D0.card] ((op2 122)^[S'.card - D0.card] M)) u v) x y =
            (8 / 31 : ℚ) ^ (S'.card - D0.card + 1) *
              (op2 122 ((op2 30)^[D0.card] ((op2 122)^[S'.card - D0.card] M))) x y := by
          simp only [op2, opB_def, pow_succ]; ring
        rw [hpull]
        congr 1
        have hcmm := opB_iter_comm 122 1 1 30 1 1 ((op2 122)^[S'.card - D0.card] M) D0.card
        have heq := congrFun (congrFun hcmm x) y
        simpa [op2, Function.iterate_succ_apply'] using heq
  have h1 := hclean_dirty s D hD hclean c1 c2
  have hle_s : D.card ≤ s.card := Finset.card_le_card hD
  have hdc := opB_dirty_clean_le 12 hM D.card s.card c1 c2 hle_s hDK
  have hnorm1 : ∀ (k m : ℕ) (u v : ℕ),
      ((opB (30 / 32) (1 / 32) (1 / 32))^[k] ((opB (122 / 124) (1 / 124) (1 / 124))^[m] M)) u v =
        (1 / 32 : ℚ) ^ k * (1 / 124 : ℚ) ^ m *
          ((op2 30)^[k] ((op2 122)^[m] M)) u v := by
    intro k m u v
    have hinner : ((opB (122 / 124) (1 / 124) (1 / 124))^[m] M) =
        fun x y => (1 / 124 : ℚ) ^ m * ((op2 122)^[m] M) x y := by
      funext x y
      have hs := opB_iter_scale (1 / 124 : ℚ) 122 1 1 M m x y
      rw [show (1 / 124 : ℚ) * 122 = 122 / 124 by ring, show (1 / 124 : ℚ) * 1 = 1 / 124 by ring] at hs
      simpa [op2] using hs
    rw [hinner, opB_iter_mul_const']
    have houter := opB_iter_scale (1 / 32 : ℚ) 30 1 1 ((op2 122)^[m] M) k u v
    rw [show (1 / 32 : ℚ) * 30 = 30 / 32 by ring, show (1 / 32 : ℚ) * 1 = 1 / 32 by ring] at houter
    rw [houter]; simp only [op2]; ring
  rw [hnorm1 D.card (s.card - D.card) c1 c2,
      hnorm1 (min s.card 12) (s.card - min s.card 12) c1 c2] at hdc
  have hmul32 := mul_le_mul_of_nonneg_left hdc (by positivity : (0 : ℚ) ≤ (32 : ℚ) ^ s.card)
  have hlhs : (32 : ℚ) ^ s.card * ((1 / 32 : ℚ) ^ D.card * (1 / 124 : ℚ) ^ (s.card - D.card) *
      ((op2 30)^[D.card] ((op2 122)^[s.card - D.card] M)) c1 c2) =
      (8 / 31 : ℚ) ^ (s.card - D.card) *
        ((op2 30)^[D.card] ((op2 122)^[s.card - D.card] M)) c1 c2 := by
    rw [show (32 : ℚ) ^ s.card = (32 : ℚ) ^ D.card * (32 : ℚ) ^ (s.card - D.card) by
      rw [← pow_add, Nat.add_sub_cancel' hle_s]]
    rw [show (32 : ℚ) ^ D.card * (32 : ℚ) ^ (s.card - D.card) *
        ((1 / 32 : ℚ) ^ D.card * (1 / 124 : ℚ) ^ (s.card - D.card) *
          ((op2 30)^[D.card] ((op2 122)^[s.card - D.card] M)) c1 c2) =
        ((32 : ℚ) * (1 / 32)) ^ D.card * ((32 : ℚ) * (1 / 124)) ^ (s.card - D.card) *
          ((op2 30)^[D.card] ((op2 122)^[s.card - D.card] M)) c1 c2 by
      simp only [mul_pow]; ring]
    norm_num
  have hrhs : (32 : ℚ) ^ s.card * ((1 / 32 : ℚ) ^ min s.card 12 * (1 / 124 : ℚ) ^ (s.card - min s.card 12) *
      ((op2 30)^[min s.card 12] ((op2 122)^[s.card - min s.card 12] M)) c1 c2) =
      ((32 : ℚ) ^ s.card / ((32 : ℚ) ^ min s.card 12 * (124 : ℚ) ^ (s.card - min s.card 12))) *
        ((op2 30)^[min s.card 12] ((op2 122)^[s.card - min s.card 12] M)) c1 c2 := by
    rw [one_div, one_div, inv_pow, inv_pow]; ring
  rw [hlhs, hrhs] at hmul32
  exact h1.trans hmul32

/-- Generic outsider peeling lemma: peels `s : Finset (Fin q)` cleanly from
`(∑ ga_s, ∏ dist * ∑ y_s, Φ ...)` down to `(Fintype.card C : ℚ) ^ s.card * outFold ... M c1 c2`. -/
theorem peelOut_le {C : Type} [Fintype C] {q : ℕ}
    (g1 g2 : Fin 4) (ℓ1 ℓ2 : Fin 32) (dist : Fin q → Fin 4 → ℚ) (hd : DistValid dist)
    (M : ℕ → ℕ → ℚ)
    (Φ : Finset (Fin q) → Finset (Fin q) → (Fin q → Fin 4 → ℚ) → ℚ)
    (hLin : ∀ (A1 A2 : Finset (Fin q)) (d : Fin q → Fin 4 → ℚ) (a0 : Fin q) (p : Fin 4 → ℚ),
      Prob4 p →
      (∑ g' : Fin 4, p g' * Φ A1 A2 (fun x => if x = a0 then detDist g' else d x)) =
        Φ A1 A2 (fun x => if x = a0 then p else d x))
    (s : Finset (Fin q))
    (hPhi : ∀ (H1 H2 : Finset (Fin q)) (V1 V2 : Finset (Fin q)) (dB : Fin q → Fin 4 → ℚ),
      H1 ⊆ s → H2 ⊆ s → Disjoint V1 s → Disjoint V2 s →
      (if g1 = g2 ∧ ℓ1 = ℓ2 then H1 = H2 else Disjoint H1 H2) →
      (∀ a ∈ H1, dB a = detDist (grp ℓ1.val)) →
      (∀ a ∈ H2 \ H1, dB a = detDist (grp ℓ2.val)) →
      (∀ a ∈ s \ (H1 ∪ H2), dB a = missDist g1 g2 ℓ1 ℓ2 (dist a)) →
      Φ (V1 ∪ H1) (V2 ∪ H2) dB ≤ M (V1.card + H1.card) (V2.card + H2.card)) :
    ∀ (V1 V2 : Finset (Fin q)) (d0 : Fin q → Fin 4 → ℚ),
      Disjoint V1 s → Disjoint V2 s →
      (∑ ga_s : s → Fin 4, (∏ a : s, dist a.1 (ga_s a)) *
        ∑ y_s : s → LR C,
          let H1 := s.filter fun a => ∃ h : a ∈ s, isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
          let H2 := s.filter fun a => ∃ h : a ∈ s, (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
          let d' : Fin q → Fin 4 → ℚ := fun a =>
            if h : a ∈ s then detDist (grp (y_s ⟨a, h⟩).1.val) else d0 a
          Φ (V1 ∪ H1) (V2 ∪ H2) d') ≤
      (Fintype.card C : ℚ) ^ s.card * outFold g1 g2 ℓ1 ℓ2 dist s M V1.card V2.card := by
  intro V1 V2 d0 hV1 hV2
  have hgen : ∀ (s' : Finset (Fin q)), s' ⊆ s →
      ∀ (V1 V2 H1 H2 : Finset (Fin q)) (dB : Fin q → Fin 4 → ℚ),
        Disjoint V1 s → Disjoint V2 s →
        H1 ⊆ s \ s' → H2 ⊆ s \ s' →
        (if g1 = g2 ∧ ℓ1 = ℓ2 then H1 = H2 else Disjoint H1 H2) →
        (∀ a ∈ H1, dB a = detDist (grp ℓ1.val)) →
        (∀ a ∈ H2 \ H1, dB a = detDist (grp ℓ2.val)) →
        (∀ a ∈ (s \ s') \ (H1 ∪ H2), dB a = missDist g1 g2 ℓ1 ℓ2 (dist a)) →
        (∑ ga_s : s' → Fin 4, (∏ a : s', dist a.1 (ga_s a)) *
          ∑ y_s : s' → LR C,
            let A1' := s'.filter fun a => ∃ h : a ∈ s', isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
            let A2' := s'.filter fun a => ∃ h : a ∈ s', (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
            let d' : Fin q → Fin 4 → ℚ := fun a =>
              if h : a ∈ s' then detDist (grp (y_s ⟨a, h⟩).1.val) else dB a
            Φ (V1 ∪ (H1 ∪ A1')) (V2 ∪ (H2 ∪ A2')) d') ≤
        (Fintype.card C : ℚ) ^ s'.card *
          outFold g1 g2 ℓ1 ℓ2 dist s' M (V1.card + H1.card) (V2.card + H2.card) := by
    intro s'
    induction s' using Finset.induction_on with
    | empty =>
      intro _ V1 V2 H1 H2 dB hV1 hV2 hH1 hH2 hsame h1 h2 hm
      simp only [Finset.card_empty, pow_zero, one_mul, outFold_empty]
      have hss : s \ ∅ = s := Finset.sdiff_empty
      rw [hss] at hH1 hH2 hm
      have huniq :
          (∑ ga_s : (∅ : Finset (Fin q)) → Fin 4, (∏ a : (∅ : Finset (Fin q)), dist a.1 (ga_s a)) *
            ∑ y_s : (∅ : Finset (Fin q)) → LR C,
              let A1' := (∅ : Finset (Fin q)).filter fun a => ∃ h : a ∈ (∅ : Finset (Fin q)),
                isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
              let A2' := (∅ : Finset (Fin q)).filter fun a => ∃ h : a ∈ (∅ : Finset (Fin q)),
                (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
              let d' : Fin q → Fin 4 → ℚ := fun a =>
                if h : a ∈ (∅ : Finset (Fin q)) then detDist (grp (y_s ⟨a, h⟩).1.val) else dB a
              Φ (V1 ∪ (H1 ∪ A1')) (V2 ∪ (H2 ∪ A2')) d') =
          Φ (V1 ∪ H1) (V2 ∪ H2) dB := by
        simp
      rw [huniq]
      exact hPhi H1 H2 V1 V2 dB hH1 hH2 hV1 hV2 hsame h1 h2 hm
    | @insert a0 s0 ha0 ih =>
      intro hsub V1 V2 H1 H2 dB hV1 hV2 hH1 hH2 hsame h1 h2 hm
      have ha0_s : a0 ∈ s := hsub (Finset.mem_insert_self a0 s0)
      have hs0_s : s0 ⊆ s := Finset.Subset.trans (Finset.subset_insert a0 s0) hsub
      have ha0_not_H1 : a0 ∉ H1 := fun h => (Finset.mem_sdiff.1 (hH1 h)).2 (Finset.mem_insert_self a0 s0)
      have ha0_not_H2 : a0 ∉ H2 := fun h => (Finset.mem_sdiff.1 (hH2 h)).2 (Finset.mem_insert_self a0 s0)
      have hH1_sub : H1 ⊆ s \ s0 := fun x hx =>
        Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 (hH1 hx)).1, fun hx0 =>
          (Finset.mem_sdiff.1 (hH1 hx)).2 (Finset.mem_insert_of_mem hx0)⟩
      have hH2_sub : H2 ⊆ s \ s0 := fun x hx =>
        Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 (hH2 hx)).1, fun hx0 =>
          (Finset.mem_sdiff.1 (hH2 hx)).2 (Finset.mem_insert_of_mem hx0)⟩
      let eGa : (↑(insert a0 s0) → Fin 4) ≃ Fin 4 × (↑s0 → Fin 4) :=
        { toFun := fun f => (f ⟨a0, Finset.mem_insert_self a0 s0⟩, fun x => f ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
          invFun := fun (g, f) x => if hx : x.1 = a0 then g else f ⟨x.1, (Finset.mem_insert.1 x.2).resolve_left hx⟩
          left_inv := fun f => funext fun ⟨xv, hxv⟩ => by
            by_cases hx : xv = a0
            · subst hx; simp
            · simp [hx]
          right_inv := fun (g, f) => Prod.ext (by simp) (funext fun ⟨xv, hxv⟩ => by
            have hne : xv ≠ a0 := fun h => ha0 (h ▸ hxv)
            simp [hne]) }
      let eY : (↑(insert a0 s0) → LR C) ≃ LR C × (↑s0 → LR C) :=
        { toFun := fun f => (f ⟨a0, Finset.mem_insert_self a0 s0⟩, fun x => f ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
          invFun := fun (y, f) x => if hx : x.1 = a0 then y else f ⟨x.1, (Finset.mem_insert.1 x.2).resolve_left hx⟩
          left_inv := fun f => funext fun ⟨xv, hxv⟩ => by
            by_cases hx : xv = a0
            · subst hx; simp
            · simp [hx]
          right_inv := fun (y, f) => Prod.ext (by simp) (funext fun ⟨xv, hxv⟩ => by
            have hne : xv ≠ a0 := fun h => ha0 (h ▸ hxv)
            simp [hne]) }
      let branchVal := fun (H1' H2' : Finset (Fin q)) (p0 : Fin 4 → ℚ) =>
        ∑ ga_r : s0 → Fin 4, (∏ a : s0, dist a.1 (ga_r a)) *
          ∑ y_r : s0 → LR C,
            let A1' := s0.filter fun a => ∃ h : a ∈ s0, isHit1 g1 ℓ1 (ga_r ⟨a, h⟩) (y_r ⟨a, h⟩).1
            let A2' := s0.filter fun a => ∃ h : a ∈ s0, (y_r ⟨a, h⟩).1 = ℓ2 ∧ ga_r ⟨a, h⟩ = g2
            let dB' : Fin q → Fin 4 → ℚ := fun x => if x = a0 then p0 else dB x
            let d' : Fin q → Fin 4 → ℚ := fun x =>
              if h : x ∈ s0 then detDist (grp (y_r ⟨x, h⟩).1.val) else dB' x
            Φ (V1 ∪ (H1' ∪ A1')) (V2 ∪ (H2' ∪ A2')) d'
      have hsplitSum :
          (∑ ga_s : ↑(insert a0 s0) → Fin 4, (∏ a : ↑(insert a0 s0), dist a.1 (ga_s a)) *
            ∑ y_s : ↑(insert a0 s0) → LR C,
              let A1' := (insert a0 s0).filter fun a => ∃ h : a ∈ insert a0 s0,
                isHit1 g1 ℓ1 (ga_s ⟨a, h⟩) (y_s ⟨a, h⟩).1
              let A2' := (insert a0 s0).filter fun a => ∃ h : a ∈ insert a0 s0,
                (y_s ⟨a, h⟩).1 = ℓ2 ∧ ga_s ⟨a, h⟩ = g2
              let d' : Fin q → Fin 4 → ℚ := fun a =>
                if h : a ∈ insert a0 s0 then detDist (grp (y_s ⟨a, h⟩).1.val) else dB a
              Φ (V1 ∪ (H1 ∪ A1')) (V2 ∪ (H2 ∪ A2')) d') =
          ∑ g0 : Fin 4, dist a0 g0 * ∑ y0 : LR C,
            branchVal
              (if isHit1 g1 ℓ1 g0 y0.1 then insert a0 H1 else H1)
              (if y0.1 = ℓ2 ∧ g0 = g2 then insert a0 H2 else H2)
              (detDist (grp y0.1.val)) := by
        rw [← Equiv.sum_comp eGa.symm, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro g0 _
        have hga' : ∀ ga_r : s0 → Fin 4,
            (∏ a : ↑(insert a0 s0), dist a.1 (eGa.symm (g0, ga_r) a)) =
              dist a0 g0 * ∏ a : s0, dist a.1 (ga_r a) := by
          intro ga_r
          let f : Fin q → ℚ := fun a =>
            if a = a0 then dist a0 g0 else if hs : a ∈ s0 then dist a (ga_r ⟨a, hs⟩) else 1
          calc
            (∏ a : ↑(insert a0 s0), dist a.1 (eGa.symm (g0, ga_r) a))
                = ∏ a : ↑(insert a0 s0), f a.1 := by
                  apply Fintype.prod_congr; rintro ⟨a, ha⟩
                  dsimp only [f, eGa]; rw [Equiv.coe_fn_symm_mk]; dsimp only
                  by_cases h : a = a0
                  · subst h; rw [dif_pos rfl, if_pos rfl]
                  · have hs := (Finset.mem_insert.1 ha).resolve_left h
                    rw [dif_neg h, if_neg h, dif_pos hs]
            _ = ∏ a ∈ insert a0 s0, f a := Finset.prod_coe_sort (insert a0 s0) f
            _ = f a0 * ∏ a ∈ s0, f a := Finset.prod_insert ha0
            _ = dist a0 g0 * ∏ a : s0, f a.1 := by
                  rw [(Finset.prod_coe_sort s0 f).symm]; dsimp only [f]; rw [if_pos rfl]
            _ = dist a0 g0 * ∏ a : s0, dist a.1 (ga_r a) := by
                  congr 1; apply Fintype.prod_congr; rintro ⟨a, ha⟩
                  have hne : a ≠ a0 := fun h => ha0 (h ▸ ha)
                  dsimp only [f]; rw [if_neg hne, dif_pos ha]
        have hy : ∀ ga_r : s0 → Fin 4,
            (∑ y_s : ↑(insert a0 s0) → LR C,
              let A1' := (insert a0 s0).filter fun a => ∃ h : a ∈ insert a0 s0,
                isHit1 g1 ℓ1 (eGa.symm (g0, ga_r) ⟨a, h⟩) (y_s ⟨a, h⟩).1
              let A2' := (insert a0 s0).filter fun a => ∃ h : a ∈ insert a0 s0,
                (y_s ⟨a, h⟩).1 = ℓ2 ∧ eGa.symm (g0, ga_r) ⟨a, h⟩ = g2
              let d' : Fin q → Fin 4 → ℚ := fun a =>
                if h : a ∈ insert a0 s0 then detDist (grp (y_s ⟨a, h⟩).1.val) else dB a
              Φ (V1 ∪ (H1 ∪ A1')) (V2 ∪ (H2 ∪ A2')) d') =
            ∑ y0 : LR C, ∑ y_r : s0 → LR C,
              let A1' := s0.filter fun a => ∃ h : a ∈ s0, isHit1 g1 ℓ1 (ga_r ⟨a, h⟩) (y_r ⟨a, h⟩).1
              let A2' := s0.filter fun a => ∃ h : a ∈ s0, (y_r ⟨a, h⟩).1 = ℓ2 ∧ ga_r ⟨a, h⟩ = g2
              let H1' := if isHit1 g1 ℓ1 g0 y0.1 then insert a0 H1 else H1
              let H2' := if y0.1 = ℓ2 ∧ g0 = g2 then insert a0 H2 else H2
              let dB' : Fin q → Fin 4 → ℚ := fun x =>
                if x = a0 then detDist (grp y0.1.val) else dB x
              let d' : Fin q → Fin 4 → ℚ := fun x =>
                if h : x ∈ s0 then detDist (grp (y_r ⟨x, h⟩).1.val) else dB' x
              Φ (V1 ∪ (H1' ∪ A1')) (V2 ∪ (H2' ∪ A2')) d' := by
          intro ga_r
          rw [← Equiv.sum_comp eY.symm, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro y0 _
          apply Finset.sum_congr rfl; intro y_r _
          have hA1 : H1 ∪ (insert a0 s0).filter (fun a => ∃ h : a ∈ insert a0 s0,
                isHit1 g1 ℓ1 (eGa.symm (g0, ga_r) ⟨a, h⟩) (eY.symm (y0, y_r) ⟨a, h⟩).1) =
              (if isHit1 g1 ℓ1 g0 y0.1 then insert a0 H1 else H1) ∪
                s0.filter (fun a => ∃ h : a ∈ s0, isHit1 g1 ℓ1 (ga_r ⟨a, h⟩) (y_r ⟨a, h⟩).1) := by
            ext x
            by_cases hxa : x = a0
            · subst hxa
              dsimp only [eGa, eY]
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert_self, true_and,
                ha0_not_H1, false_or]
              by_cases ht : isHit1 g1 ℓ1 g0 y0.1
              · rw [if_pos ht]; simpa [Finset.mem_insert_self, ha0] using ht
              · rw [if_neg ht]; simp [ha0_not_H1, ha0, ht]
            · dsimp only [eGa, eY]
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, hxa, false_or]
              by_cases hxH : x ∈ H1 <;> split_ifs with ht <;> simp [hxH, hxa]
          have hA2 : H2 ∪ (insert a0 s0).filter (fun a => ∃ h : a ∈ insert a0 s0,
                (eY.symm (y0, y_r) ⟨a, h⟩).1 = ℓ2 ∧ eGa.symm (g0, ga_r) ⟨a, h⟩ = g2) =
              (if y0.1 = ℓ2 ∧ g0 = g2 then insert a0 H2 else H2) ∪
                s0.filter (fun a => ∃ h : a ∈ s0, (y_r ⟨a, h⟩).1 = ℓ2 ∧ ga_r ⟨a, h⟩ = g2) := by
            ext x
            by_cases hxa : x = a0
            · subst hxa
              dsimp only [eGa, eY]
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert_self, true_and,
                ha0_not_H2, false_or]
              by_cases ht : y0.1 = ℓ2 ∧ g0 = g2
              · rw [if_pos ht]; simpa [Finset.mem_insert_self, ha0] using ht
              · rw [if_neg ht]; simp [ha0_not_H2, ha0, ht]
            · dsimp only [eGa, eY]
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, hxa, false_or]
              by_cases hxH : x ∈ H2 <;> split_ifs with ht <;> simp [hxH, hxa]
          have hd' : (fun a => if h : a ∈ insert a0 s0 then
                detDist (grp (eY.symm (y0, y_r) ⟨a, h⟩).1.val) else dB a) =
              fun x => if h : x ∈ s0 then detDist (grp (y_r ⟨x, h⟩).1.val)
                else if x = a0 then detDist (grp y0.1.val) else dB x := by
            funext x
            by_cases hxa : x = a0
            · subst hxa; simp [ha0, eY]
            · by_cases hxs : x ∈ s0
              · simp [hxa, hxs, eY]
              · simp [hxa, hxs]
          dsimp only
          rw [hA1, hA2, hd']
        simp_rw [hga', hy]
        calc
          ∑ ga_r : s0 → Fin 4, dist a0 g0 * (∏ a : s0, dist a.1 (ga_r a)) *
              ∑ y0 : LR C, ∑ y_r : s0 → LR C, _
              = dist a0 g0 * ∑ ga_r : s0 → Fin 4, (∏ a : s0, dist a.1 (ga_r a)) *
                  ∑ y0 : LR C, ∑ y_r : s0 → LR C, _ := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ga_r _; ring
          _ = dist a0 g0 * ∑ y0 : LR C, ∑ ga_r : s0 → Fin 4, (∏ a : s0, dist a.1 (ga_r a)) *
                  ∑ y_r : s0 → LR C, _ := by
                congr 1
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
      rw [hsplitSum]
      have hre : ∀ (g0 : Fin 4) (y0 : LR C),
          branchVal
            (if isHit1 g1 ℓ1 g0 y0.1 then insert a0 H1 else H1)
            (if y0.1 = ℓ2 ∧ g0 = g2 then insert a0 H2 else H2)
            (detDist (grp y0.1.val)) =
          if isHit1 g1 ℓ1 g0 y0.1 then
            branchVal (insert a0 H1) (if g1 = g2 ∧ ℓ1 = ℓ2 then insert a0 H2 else H2) (detDist (grp ℓ1.val))
          else if isHit2 g1 g2 ℓ1 ℓ2 g0 y0.1 then
            branchVal H1 (insert a0 H2) (detDist (grp ℓ2.val))
          else
            branchVal H1 H2 (detDist (grp y0.1.val)) := by
        intro g0 y0
        by_cases h10 : isHit1 g1 ℓ1 g0 y0.1
        · rw [if_pos h10, if_pos h10]
          rw [h10.1, h10.2]
          by_cases hsame' : g1 = g2 ∧ ℓ1 = ℓ2
          · simp [hsame']
          · have hneg : ¬ (ℓ1 = ℓ2 ∧ g1 = g2) := fun ⟨a, b⟩ => hsame' ⟨b, a⟩
            simp [hsame', hneg]
        · rw [if_neg h10, if_neg h10]
          by_cases h20 : isHit2 g1 g2 ℓ1 ℓ2 g0 y0.1
          · rw [if_pos h20, if_pos h20.2, h20.2.1]
          · rw [if_neg h20]
            have hnot : ¬(y0.1 = ℓ2 ∧ g0 = g2) := by
              intro ⟨hl, hg⟩
              by_cases hsame' : g1 = g2 ∧ ℓ1 = ℓ2
              · exact h10 ⟨hl.trans hsame'.2.symm, hg.trans hsame'.1.symm⟩
              · exact h20 ⟨hsame', hl, hg⟩
            rw [if_neg hnot]
      simp_rw [hre]
      have hid := sum_stepOut1_single (C := C) g1 g2 ℓ1 ℓ2 (hd.prob4 a0)
        (branchVal (insert a0 H1) (if g1 = g2 ∧ ℓ1 = ℓ2 then insert a0 H2 else H2) (detDist (grp ℓ1.val)))
        (branchVal H1 (insert a0 H2) (detDist (grp ℓ2.val)))
        (fun g' => branchVal H1 H2 (detDist g'))
      rw [hid]
      have hmissColl :
          (∑ g' : Fin 4, missDist g1 g2 ℓ1 ℓ2 (dist a0) g' * branchVal H1 H2 (detDist g')) =
          branchVal H1 H2 (missDist g1 g2 ℓ1 ℓ2 (dist a0)) := by
        dsimp only [branchVal]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro ga_r _
        have hstep : ∀ y_r : s0 → LR C,
            (∑ g' : Fin 4, missDist g1 g2 ℓ1 ℓ2 (dist a0) g' *
              Φ (V1 ∪ (H1 ∪ (s0.filter fun a => ∃ h : a ∈ s0, isHit1 g1 ℓ1 (ga_r ⟨a, h⟩) (y_r ⟨a, h⟩).1)))
                (V2 ∪ (H2 ∪ (s0.filter fun a => ∃ h : a ∈ s0, (y_r ⟨a, h⟩).1 = ℓ2 ∧ ga_r ⟨a, h⟩ = g2)))
                (fun x => if h : x ∈ s0 then detDist (grp (y_r ⟨x, h⟩).1.val)
                  else if x = a0 then detDist g' else dB x)) =
            Φ (V1 ∪ (H1 ∪ (s0.filter fun a => ∃ h : a ∈ s0, isHit1 g1 ℓ1 (ga_r ⟨a, h⟩) (y_r ⟨a, h⟩).1)))
              (V2 ∪ (H2 ∪ (s0.filter fun a => ∃ h : a ∈ s0, (y_r ⟨a, h⟩).1 = ℓ2 ∧ ga_r ⟨a, h⟩ = g2)))
              (fun x => if h : x ∈ s0 then detDist (grp (y_r ⟨x, h⟩).1.val)
                else if x = a0 then missDist g1 g2 ℓ1 ℓ2 (dist a0) else dB x) := by
          intro y_r
          let dBase : Fin q → Fin 4 → ℚ := fun x =>
            if h : x ∈ s0 then detDist (grp (y_r ⟨x, h⟩).1.val) else dB x
          have hfn : ∀ (p0 : Fin 4 → ℚ),
              (fun x => if h : x ∈ s0 then detDist (grp (y_r ⟨x, h⟩).1.val)
                else if x = a0 then p0 else dB x) =
              fun x => if x = a0 then p0 else dBase x := by
            intro p0; funext x
            by_cases hxa : x = a0
            · subst hxa; simp [dBase, ha0]
            · simp [dBase, hxa]
          simp_rw [hfn]
          exact hLin _ _ dBase a0 _ (prob4_missDist g1 g2 ℓ1 ℓ2 (hd.prob4 a0))
        trans (∏ a : s0, dist a.1 (ga_r a)) * ∑ y_r : s0 → LR C, ∑ g' : Fin 4,
            missDist g1 g2 ℓ1 ℓ2 (dist a0) g' *
              Φ (V1 ∪ (H1 ∪ (s0.filter fun a => ∃ h : a ∈ s0, isHit1 g1 ℓ1 (ga_r ⟨a, h⟩) (y_r ⟨a, h⟩).1)))
                (V2 ∪ (H2 ∪ (s0.filter fun a => ∃ h : a ∈ s0, (y_r ⟨a, h⟩).1 = ℓ2 ∧ ga_r ⟨a, h⟩ = g2)))
                (fun x => if h : x ∈ s0 then detDist (grp (y_r ⟨x, h⟩).1.val)
                  else if x = a0 then detDist g' else dB x)
        · rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro g' _; apply Finset.sum_congr rfl; intro y_r _; ring
        · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y_r _; congr 1; exact hstep y_r
      rw [hmissColl]
      have hb1 : branchVal (insert a0 H1) (if g1 = g2 ∧ ℓ1 = ℓ2 then insert a0 H2 else H2)
            (detDist (grp ℓ1.val)) ≤
          (Fintype.card C : ℚ) ^ s0.card *
            outFold g1 g2 ℓ1 ℓ2 dist s0 M (V1.card + (H1.card + 1))
              (V2.card + (H2.card + if g1 = g2 ∧ ℓ1 = ℓ2 then 1 else 0)) := by
        have hcard1 : (insert a0 H1).card = H1.card + 1 := Finset.card_insert_of_notMem ha0_not_H1
        have hcard2 : (if g1 = g2 ∧ ℓ1 = ℓ2 then insert a0 H2 else H2).card =
            H2.card + if g1 = g2 ∧ ℓ1 = ℓ2 then 1 else 0 := by
          split_ifs
          · exact Finset.card_insert_of_notMem ha0_not_H2
          · simp
        rw [← hcard1, ← hcard2]
        apply ih hs0_s V1 V2 (insert a0 H1) (if g1 = g2 ∧ ℓ1 = ℓ2 then insert a0 H2 else H2)
          (fun x => if x = a0 then detDist (grp ℓ1.val) else dB x) hV1 hV2
        · intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hxH
          · exact Finset.mem_sdiff.2 ⟨ha0_s, ha0⟩
          · exact hH1_sub hxH
        · intro x hx
          split_ifs at hx with hsame'
          · rcases Finset.mem_insert.1 hx with rfl | hxH
            · exact Finset.mem_sdiff.2 ⟨ha0_s, ha0⟩
            · exact hH2_sub hxH
          · exact hH2_sub hx
        · split_ifs with hsame'
          · simp only [if_pos hsame'] at hsame; rw [hsame]
          · simp only [if_neg hsame'] at hsame
            rw [Finset.disjoint_insert_left]
            exact ⟨ha0_not_H2, hsame⟩
        · intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hxH
          · simp
          · have hxne : x ≠ a0 := fun h => ha0_not_H1 (h ▸ hxH)
            simp [hxne, h1 x hxH]
        · intro x hx
          rcases Finset.mem_sdiff.1 hx with ⟨hx2, hnx1⟩
          have hxne : x ≠ a0 := fun h => hnx1 (h ▸ Finset.mem_insert_self a0 H1)
          have hnx1' : x ∉ H1 := fun h => hnx1 (Finset.mem_insert_of_mem h)
          split_ifs at hx2 with hsame'
          · rcases Finset.mem_insert.1 hx2 with rfl | hxH
            · exact absurd rfl hxne
            · simp [hxne, h2 x (Finset.mem_sdiff.2 ⟨hxH, hnx1'⟩)]
          · simp [hxne, h2 x (Finset.mem_sdiff.2 ⟨hx2, hnx1'⟩)]
        · intro x hx
          rcases Finset.mem_sdiff.1 hx with ⟨hxss0, hnU⟩
          have hxne : x ≠ a0 := fun h => hnU (Finset.mem_union_left _ (h ▸ Finset.mem_insert_self a0 H1))
          have hxss : x ∈ s \ insert a0 s0 := Finset.mem_sdiff.2
            ⟨(Finset.mem_sdiff.1 hxss0).1, fun h => by
              rcases Finset.mem_insert.1 h with rfl | hs'
              · exact hxne rfl
              · exact (Finset.mem_sdiff.1 hxss0).2 hs'⟩
          have hnU' : x ∉ H1 ∪ H2 := by
            intro h; apply hnU
            rcases Finset.mem_union.1 h with h1' | h2'
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h1')
            · apply Finset.mem_union_right
              split_ifs
              · exact Finset.mem_insert_of_mem h2'
              · exact h2'
          simp [hxne, hm x (Finset.mem_sdiff.2 ⟨hxss, hnU'⟩)]
      have hb2 : ¬(g1 = g2 ∧ ℓ1 = ℓ2) →
          branchVal H1 (insert a0 H2) (detDist (grp ℓ2.val)) ≤
          (Fintype.card C : ℚ) ^ s0.card *
            outFold g1 g2 ℓ1 ℓ2 dist s0 M (V1.card + H1.card) (V2.card + (H2.card + 1)) := by
        intro hnot
        have hcard2 : (insert a0 H2).card = H2.card + 1 := Finset.card_insert_of_notMem ha0_not_H2
        rw [← hcard2]
        apply ih hs0_s V1 V2 H1 (insert a0 H2)
          (fun x => if x = a0 then detDist (grp ℓ2.val) else dB x) hV1 hV2 hH1_sub
        · intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hxH
          · exact Finset.mem_sdiff.2 ⟨ha0_s, ha0⟩
          · exact hH2_sub hxH
        · rw [if_neg hnot]
          simp only [if_neg hnot] at hsame
          rw [Finset.disjoint_insert_right]
          exact ⟨ha0_not_H1, hsame⟩
        · intro x hx
          have hxne : x ≠ a0 := fun h => ha0_not_H1 (h ▸ hx)
          simp [hxne, h1 x hx]
        · intro x hx
          rcases Finset.mem_sdiff.1 hx with ⟨hx2, hnx1⟩
          rcases Finset.mem_insert.1 hx2 with rfl | hxH
          · simp
          · have hxne : x ≠ a0 := fun h => ha0_not_H2 (h ▸ hxH)
            simp [hxne, h2 x (Finset.mem_sdiff.2 ⟨hxH, hnx1⟩)]
        · intro x hx
          rcases Finset.mem_sdiff.1 hx with ⟨hxss0, hnU⟩
          have hxne : x ≠ a0 := fun h => hnU (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self a0 H2))
          have hxss : x ∈ s \ insert a0 s0 := Finset.mem_sdiff.2
            ⟨(Finset.mem_sdiff.1 hxss0).1, fun h => by
              rcases Finset.mem_insert.1 h with rfl | hs'
              · exact hxne rfl
              · exact (Finset.mem_sdiff.1 hxss0).2 hs'⟩
          have hnU' : x ∉ H1 ∪ H2 := by
            intro h; apply hnU
            rcases Finset.mem_union.1 h with h1' | h2'
            · exact Finset.mem_union_left _ h1'
            · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h2')
          simp [hxne, hm x (Finset.mem_sdiff.2 ⟨hxss, hnU'⟩)]
      have hb3 : branchVal H1 H2 (missDist g1 g2 ℓ1 ℓ2 (dist a0)) ≤
          (Fintype.card C : ℚ) ^ s0.card *
            outFold g1 g2 ℓ1 ℓ2 dist s0 M (V1.card + H1.card) (V2.card + H2.card) := by
        apply ih hs0_s V1 V2 H1 H2
          (fun x => if x = a0 then missDist g1 g2 ℓ1 ℓ2 (dist a0) else dB x) hV1 hV2 hH1_sub hH2_sub hsame
        · intro x hx
          have hxne : x ≠ a0 := fun h => ha0_not_H1 (h ▸ hx)
          simp [hxne, h1 x hx]
        · intro x hx
          rcases Finset.mem_sdiff.1 hx with ⟨hx2, hnx1⟩
          have hxne : x ≠ a0 := fun h => ha0_not_H2 (h ▸ hx2)
          simp [hxne, h2 x (Finset.mem_sdiff.2 ⟨hx2, hnx1⟩)]
        · intro x hx
          rcases Finset.mem_sdiff.1 hx with ⟨hxss0, hnU⟩
          by_cases hxa : x = a0
          · subst hxa; simp
          · have hxss : x ∈ s \ insert a0 s0 := Finset.mem_sdiff.2
              ⟨(Finset.mem_sdiff.1 hxss0).1, fun h => by
                rcases Finset.mem_insert.1 h with rfl | hs'
                · exact hxa rfl
                · exact (Finset.mem_sdiff.1 hxss0).2 hs'⟩
            simp [hxa, hm x (Finset.mem_sdiff.2 ⟨hxss, hnU⟩)]
      rw [Finset.card_insert_of_notMem ha0, pow_succ', outFold_insert g1 g2 ℓ1 ℓ2 dist ha0]
      unfold stepOut1
      have hw1 : 0 ≤ hit1Weight g1 (dist a0) := hd.1 a0 g1
      have hmw : 0 ≤ missWeight g1 g2 ℓ1 ℓ2 (dist a0) := (missWeight_pos g1 g2 ℓ1 ℓ2 (hd.prob4 a0)).le
      have hterm1 : hit1Weight g1 (dist a0) *
          branchVal (insert a0 H1) (if g1 = g2 ∧ ℓ1 = ℓ2 then insert a0 H2 else H2) (detDist (grp ℓ1.val)) ≤
          (Fintype.card C : ℚ) ^ s0.card * (hit1Weight g1 (dist a0) *
            outFold g1 g2 ℓ1 ℓ2 dist s0 M (V1.card + H1.card + 1)
              (V2.card + H2.card + if g1 = g2 ∧ ℓ1 = ℓ2 then 1 else 0)) := by
        calc
          _ ≤ hit1Weight g1 (dist a0) * ((Fintype.card C : ℚ) ^ s0.card *
              outFold g1 g2 ℓ1 ℓ2 dist s0 M (V1.card + (H1.card + 1))
                (V2.card + (H2.card + if g1 = g2 ∧ ℓ1 = ℓ2 then 1 else 0))) :=
            mul_le_mul_of_nonneg_left hb1 hw1
          _ = _ := by
            rw [Nat.add_assoc V1.card H1.card 1, Nat.add_assoc V2.card H2.card _]; ring
      have hterm2 : hit2Weight g1 g2 ℓ1 ℓ2 (dist a0) *
          branchVal H1 (insert a0 H2) (detDist (grp ℓ2.val)) ≤
          (Fintype.card C : ℚ) ^ s0.card * (hit2Weight g1 g2 ℓ1 ℓ2 (dist a0) *
            outFold g1 g2 ℓ1 ℓ2 dist s0 M (V1.card + H1.card) (V2.card + H2.card + 1)) := by
        by_cases hnot : g1 = g2 ∧ ℓ1 = ℓ2
        · simp [hit2Weight, hnot]
        · have hw2 : 0 ≤ hit2Weight g1 g2 ℓ1 ℓ2 (dist a0) := by
            unfold hit2Weight; rw [if_neg hnot]; exact hd.1 a0 g2
          calc
            _ ≤ hit2Weight g1 g2 ℓ1 ℓ2 (dist a0) * ((Fintype.card C : ℚ) ^ s0.card *
                outFold g1 g2 ℓ1 ℓ2 dist s0 M (V1.card + H1.card) (V2.card + (H2.card + 1))) :=
              mul_le_mul_of_nonneg_left (hb2 hnot) hw2
            _ = _ := by rw [Nat.add_assoc V2.card H2.card 1]; ring
      have hterm3 : missWeight g1 g2 ℓ1 ℓ2 (dist a0) *
          branchVal H1 H2 (missDist g1 g2 ℓ1 ℓ2 (dist a0)) ≤
          (Fintype.card C : ℚ) ^ s0.card * (missWeight g1 g2 ℓ1 ℓ2 (dist a0) *
            outFold g1 g2 ℓ1 ℓ2 dist s0 M (V1.card + H1.card) (V2.card + H2.card)) := by
        calc
          _ ≤ missWeight g1 g2 ℓ1 ℓ2 (dist a0) * ((Fintype.card C : ℚ) ^ s0.card *
              outFold g1 g2 ℓ1 ℓ2 dist s0 M (V1.card + H1.card) (V2.card + H2.card)) :=
            mul_le_mul_of_nonneg_left hb3 hmw
          _ = _ := by ring
      calc
        (Fintype.card C : ℚ) * (hit1Weight g1 (dist a0) * _ + hit2Weight g1 g2 ℓ1 ℓ2 (dist a0) * _ +
            missWeight g1 g2 ℓ1 ℓ2 (dist a0) * _)
            ≤ (Fintype.card C : ℚ) * (
              (Fintype.card C : ℚ) ^ s0.card * (hit1Weight g1 (dist a0) *
                outFold g1 g2 ℓ1 ℓ2 dist s0 M (V1.card + H1.card + 1)
                  (V2.card + H2.card + if g1 = g2 ∧ ℓ1 = ℓ2 then 1 else 0)) +
              (Fintype.card C : ℚ) ^ s0.card * (hit2Weight g1 g2 ℓ1 ℓ2 (dist a0) *
                outFold g1 g2 ℓ1 ℓ2 dist s0 M (V1.card + H1.card) (V2.card + H2.card + 1)) +
              (Fintype.card C : ℚ) ^ s0.card * (missWeight g1 g2 ℓ1 ℓ2 (dist a0) *
                outFold g1 g2 ℓ1 ℓ2 dist s0 M (V1.card + H1.card) (V2.card + H2.card))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact add_le_add (add_le_add hterm1 hterm2) hterm3
        _ = _ := by ring
  have hres := hgen s (Finset.Subset.refl s) V1 V2 ∅ ∅ d0 hV1 hV2 (by simp) (by simp)
    (by split_ifs <;> simp) (by simp) (by simp) (by simp)
  simpa using hres

end PeelOutsiders

end ShrincsGolfCandidate.RhoB2
