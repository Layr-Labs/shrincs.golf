import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccLawV5
import ShrincsGolfCandidate.RhoB2.PairAverageV5

/-! Conditional transition bounds for two distinct successor owners. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open Occ TransitionAverage
open ShrincsGolfCandidate.RhoB2.DeBruijn
open scoped BigOperators

def distinctHit (left right : Owner) (x : Owner × LeafRank) : Option Bool :=
  let next := nextOwner x.1 x.2.1
  if next = left then some false else if next = right then some true else none

@[simp] theorem distinctHit_left (left right : Owner) (x : Owner × LeafRank) :
    distinctHit left right x = some false ↔ nextOwner x.1 x.2.1 = left := by
  dsimp only [distinctHit]
  split_ifs <;> simp_all

theorem distinctHit_right (left right : Owner) (h : left ≠ right) (x : Owner × LeafRank) :
    distinctHit left right x = some true ↔ nextOwner x.1 x.2.1 = right := by
  dsimp only [distinctHit]
  split_ifs <;> simp_all

private theorem productMass_total (p : Owner → ℚ) (hp : ∑ x, p x = 1) :
    ∑ x : Owner × LeafRank, p x.1 * uniformMass LeafRank x.2 = 1 := by
  letI : Nonempty LeafRank := ⟨(0, ⟨0, by decide⟩)⟩
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, uniformMass_total, mul_one]
  exact hp

private theorem tagMass_bound {p : Owner → ℚ} (hp : ∀ x, 0 ≤ p x) (hTotal : ∑ x, p x = 1)
    (target : Owner) : (∑ x : Owner, if OwnerTransition.tag x.val =
      OwnerTransition.tag target.val then p x else 0) ≤ 1 := by
  rw [← hTotal]
  exact Finset.sum_le_sum (fun x _ => by split_ifs <;> first | exact le_rfl | exact hp _)

/-- Bound the two successor counts by mutually exclusive hits, with a
    separate owner-tag bound for cold priors. -/
theorem distinct_transitions_le_of_cold {q : ℕ} (p : Fin q → Owner → ℚ)
    (hp : ∀ a x, 0 ≤ p a x) (hTotal : ∀ a, ∑ x, p a x = 1)
    (cold : Fin q → Bool) (left right : Owner) (leaf other : Fin 32)
    (hDistinct : nextOwner left leaf ≠ nextOwner right other)
    (tagBound : ℚ) (hTagNonneg : 0 ≤ tagBound) (hTagOne : tagBound ≤ 1)
    (hCold : ∀ a, cold a = true → ∀ t ∈ ({left, right} : Finset Owner),
      (∑ x : Owner, if OwnerTransition.tag x.val = OwnerTransition.tag t.val
        then p a x else 0) ≤ tagBound)
    (f : ℕ → ℕ → ℚ) (hf₁ : ∀ b, Monotone (fun a => f a b)) (hf₂ : ∀ a, Monotone (f a))
    (a₀ b₀ : ℕ) :
    let hit := distinctHit (nextOwner left leaf) (nextOwner right other)
    productMean (fun a (z : Owner × LeafRank) => p a z.1 * uniformMass LeafRank z.2)
      (fun z => f (a₀ + ∑ a, if hit (z a) = some false then 1 else 0)
        (b₀ + ∑ a, if hit (z a) = some true then 1 else 0)) ≤
      pairAverage q (fun a => if cold a then tagBound / 32 else 1 / 32)
        (fun a b => f (a₀ + a) (b₀ + b)) := by
  let hit := distinctHit (nextOwner left leaf) (nextOwner right other)
  let threshold (a : Fin q) : ℚ := if cold a then tagBound / 32 else 1 / 32
  let mass (a : Fin q) (z : Owner × LeafRank) := p a z.1 * uniformMass LeafRank z.2
  have htag (a : Fin q) (target : Owner) (ht : target ∈ ({left, right} : Finset Owner)) :
      (∑ x : Owner, if OwnerTransition.tag x.val = OwnerTransition.tag target.val
        then p a x else 0) / 32 ≤ threshold a := by
    unfold threshold
    by_cases hc : cold a = true
    · rw [if_pos hc]
      have h := hCold a hc target ht
      linarith
    · rw [if_neg hc]
      have h := tagMass_bound (hp a) (hTotal a) target
      linarith
  change _ ≤ pairAverage q threshold _
  apply observed_pair_le mass (fun _ => hit) threshold
  · intro a z
    exact mul_nonneg (hp a z.1) (uniformLeafRank_nonneg z.2)
  · intro a
    exact productMass_total (p a) (hTotal a)
  · intro a
    simp only [observationMass, hit, distinctHit_left, mass]
    rw [tagMass_next]
    exact htag a left (by simp)
  · intro a
    simp only [observationMass, hit, distinctHit_right _ _ hDistinct, mass]
    rw [tagMass_next]
    exact htag a right (by simp)
  · intro a
    unfold threshold
    split_ifs <;> linarith
  · exact hf₁
  · exact hf₂

/-- After layer zero, cold priors enter each distinct successor with
    probability at most `1/124`. -/
theorem distinct_transitions_le {q : ℕ} (p : Fin q → Owner → ℚ)
    (hp : ∀ a x, 0 ≤ p a x) (hTotal : ∀ a, ∑ x, p a x = 1)
    (cold : Fin q → Bool) (left right : Owner) (leaf other : Fin 32)
    (hDistinct : nextOwner left leaf ≠ nextOwner right other)
    (hCold : ∀ a, cold a = true → ∀ t ∈ ({left, right} : Finset Owner),
      (∑ x : Owner, if OwnerTransition.tag x.val = OwnerTransition.tag t.val
        then p a x else 0) ≤ 8 / 31)
    (f : ℕ → ℕ → ℚ) (hf₁ : ∀ b, Monotone (fun a => f a b)) (hf₂ : ∀ a, Monotone (f a))
    (a₀ b₀ : ℕ) :
    let hit := distinctHit (nextOwner left leaf) (nextOwner right other)
    productMean (fun a (z : Owner × LeafRank) => p a z.1 * uniformMass LeafRank z.2)
      (fun z => f (a₀ + ∑ a, if hit (z a) = some false then 1 else 0)
        (b₀ + ∑ a, if hit (z a) = some true then 1 else 0)) ≤
      pairAverage q (fun a => if cold a then 1 / 124 else 1 / 32)
        (fun a b => f (a₀ + a) (b₀ + b)) := by
  have h := distinct_transitions_le_of_cold p hp hTotal cold left right leaf other hDistinct
    (8 / 31) (by norm_num) (by norm_num) hCold f hf₁ hf₂ a₀ b₀
  simpa only [show ((8 : ℚ) / 31) / 32 = 1 / 124 by norm_num] using h

/-- Count the free priors entering two distinct successors. Cold priors
    use the tag-dependent marginal, and hot priors use `1/32`. -/
theorem distinct_transitions_mixed_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Owner → ℚ) (hp : ∀ a x, 0 ≤ p a x) (hTotal : ∀ a, ∑ x, p a x = 1)
    (isHot : ι → Prop) [DecidablePred isHot] [Fintype {i // isHot i}] [Fintype {i // ¬ isHot i}]
    (left right : Owner) (leaf other : Fin 32) (hDistinct : nextOwner left leaf ≠ nextOwner right other)
    (tagBound : ℚ) (h0 : 0 ≤ tagBound) (h1 : tagBound ≤ 1)
    (hCold : ∀ a, ¬ isHot a → ∀ t ∈ ({left, right} : Finset Owner),
      (∑ x : Owner, if OwnerTransition.tag x.val = OwnerTransition.tag t.val then p a x else 0) ≤ tagBound)
    (f : ℕ → ℕ → ℚ) (hf₁ : ∀ b, Monotone (fun a => f a b)) (hf₂ : ∀ a, Monotone (f a))
    (a₀ b₀ : ℕ) :
    let hit := distinctHit (nextOwner left leaf) (nextOwner right other)
    productMean (fun a (z : Owner × LeafRank) => p a z.1 * uniformMass LeafRank z.2)
      (fun z => f (a₀ + ∑ a, if hit (z a) = some false then 1 else 0)
        (b₀ + ∑ a, if hit (z a) = some true then 1 else 0)) ≤
      pairAverage (Fintype.card {i // isHot i}) (fun _ => 1 / 32) (fun x y =>
        pairAverage (Fintype.card {i // ¬ isHot i}) (fun _ => tagBound / 32)
          (fun i j => f (a₀ + x + i) (b₀ + y + j))) := by
  let mass (a : ι) (z : Owner × LeafRank) := p a z.1 * uniformMass LeafRank z.2
  let hit := distinctHit (nextOwner left leaf) (nextOwner right other)
  have hTag (a : ι) (t : Owner) (ht : t ∈ ({left, right} : Finset Owner)) :
      (∑ x : Owner, if OwnerTransition.tag x.val = OwnerTransition.tag t.val then p a x else 0) / 32 ≤
        if isHot a then 1 / 32 else tagBound / 32 := by
    split_ifs with h
    · exact div_le_div_of_nonneg_right (tagMass_bound (hp a) (hTotal a) t) (by norm_num)
    · exact div_le_div_of_nonneg_right (hCold a h t ht) (by norm_num)
  apply observed_pair_mixed_le mass (fun _ => hit) isHot (1 / 32) (tagBound / 32)
    (by norm_num) (by constructor <;> linarith)
    (fun a z => mul_nonneg (hp a z.1) (uniformLeafRank_nonneg z.2))
    (fun a => productMass_total (p a) (hTotal a)) _ f hf₁ hf₂ a₀ b₀
  intro a bit
  cases bit
  · simp only [observationMass, hit, distinctHit_left, mass]
    rw [tagMass_next]
    exact hTag a left (by simp)
  · simp only [observationMass, hit, distinctHit_right _ _ hDistinct, mass]
    rw [tagMass_next]
    exact hTag a right (by simp)

/-- Count the free priors entering a single successor when the two
    target transitions coincide. -/
theorem coalesced_transitions_mixed_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Owner → ℚ) (hp : ∀ a x, 0 ≤ p a x) (hTotal : ∀ a, ∑ x, p a x = 1)
    (isHot : ι → Prop) [DecidablePred isHot] [Fintype {i // isHot i}] [Fintype {i // ¬ isHot i}]
    (target : Owner) (leaf : Fin 32) (tagBound : ℚ) (h0 : 0 ≤ tagBound) (h1 : tagBound ≤ 1)
    (hCold : ∀ a, ¬ isHot a →
      (∑ x : Owner, if OwnerTransition.tag x.val = OwnerTransition.tag target.val then p a x else 0) ≤ tagBound)
    (f : ℕ → ℚ) (hf : Monotone f) (offset : ℕ) :
    productMean (fun a (z : Owner × LeafRank) => p a z.1 * uniformMass LeafRank z.2)
      (fun z => f (offset + ∑ a, if nextOwner (z a).1 (z a).2.1 = nextOwner target leaf then 1 else 0)) ≤
      average (1 / 32) (Fintype.card {i // isHot i}) (fun x =>
        average (tagBound / 32) (Fintype.card {i // ¬ isHot i}) (fun y => f (offset + x + y))) := by
  let mass (a : ι) (z : Owner × LeafRank) := p a z.1 * uniformMass LeafRank z.2
  let hit (z : Owner × LeafRank) := decide (nextOwner z.1 z.2.1 = nextOwner target leaf)
  have hHit (a : ι) : (∑ z, if hit z then mass a z else 0) ≤
      if isHot a then 1 / 32 else tagBound / 32 := by
    simp only [hit, decide_eq_true_eq, mass]
    rw [tagMass_next]
    split_ifs with h
    · exact div_le_div_of_nonneg_right (tagMass_bound (hp a) (hTotal a) target) (by norm_num)
    · exact div_le_div_of_nonneg_right (hCold a h) (by norm_num)
  simpa only [hit, decide_eq_true_eq, mass] using
    independent_hits_mixed_le mass (fun _ => hit) isHot (1 / 32) (tagBound / 32)
      (by norm_num) (by constructor <;> linarith)
      (fun a z => mul_nonneg (hp a z.1) (uniformLeafRank_nonneg z.2))
      (fun a => productMass_total (p a) (hTotal a)) hHit f hf offset

/-- If coverage at both owners is relaxed, all the priors use the saturated
    marginal bound. When the successors coincide there is only one entry count. -/
theorem saturated_pair_transition_le {q : ℕ} (p : Fin q → Owner → ℚ)
    (hp : ∀ a x, 0 ≤ p a x) (hTotal : ∀ a, ∑ x, p a x = 1)
    (left right : Owner) (leaf other : Fin 32)
    (g : ℕ → ℚ) (hg : Monotone g)
    (f : ℕ → ℕ → ℚ) (hf₁ : ∀ b, Monotone (fun a => f a b)) (hf₂ : ∀ a, Monotone (f a)) :
    let l := nextOwner left leaf
    let r := nextOwner right other
    let hit := distinctHit l r
    productMean (fun a (z : Owner × LeafRank) => p a z.1 * uniformMass LeafRank z.2)
      (fun z =>
        if l = r then g (∑ a, if nextOwner (z a).1 (z a).2.1 = l then 1 else 0)
        else f (∑ a, if hit (z a) = some false then 1 else 0) (∑ a, if hit (z a) = some true then 1 else 0)) ≤
      if l = r then Occ.average (1 / 32) q g else pairAverage q (fun _ => 1 / 32) f := by
  let l := nextOwner left leaf
  let r := nextOwner right other
  let mass (a : Fin q) (z : Owner × LeafRank) := p a z.1 * uniformMass LeafRank z.2
  let value (z : Fin q → Owner × LeafRank) :=
    if l = r then g (∑ a, if nextOwner (z a).1 (z a).2.1 = l then (1 : ℕ) else 0)
    else f (∑ a, if distinctHit l r (z a) = some false then (1 : ℕ) else 0)
      (∑ a, if distinctHit l r (z a) = some true then (1 : ℕ) else 0)
  change productMean mass value ≤ if l = r then Occ.average (1 / 32) q g else pairAverage q (fun _ => 1 / 32) f
  by_cases h : l = r
  · simp only [value, if_pos h]
    let hit (z : Owner × LeafRank) := decide (nextOwner z.1 z.2.1 = l)
    have hb (a : Fin q) : (∑ z, if hit z then mass a z else 0) ≤ 1 / 32 := by
      simp only [hit, decide_eq_true_eq, mass, l]
      rw [tagMass_next]
      exact div_le_div_of_nonneg_right (tagMass_bound (hp a) (hTotal a) left) (by norm_num)
    have hs := independent_hits_le mass (fun _ => hit) (1 / 32)
      (fun a z => mul_nonneg (hp a z.1) (uniformLeafRank_nonneg z.2))
      (fun a => productMass_total (p a) (hTotal a)) hb (by norm_num) (by norm_num) g hg 0
    simpa only [hit, decide_eq_true_eq, zero_add, Fintype.card_fin] using hs
  · simp only [value, if_neg h]
    have hs := distinct_transitions_le p hp hTotal (fun _ => false) left right leaf other h
      (fun _ hfalse => (Bool.false_ne_true hfalse).elim) f hf₁ hf₂ 0 0
    simpa only [zero_add, Bool.false_eq_true, if_false] using hs

/-- A four-way relabeling preserving the observation mass bounds the
    conditional probability of equal target tags by a quarter. -/
theorem relabeling_event_le {α : Type*} [Fintype α] (mass : α → ℚ) (hm : ∀ a, 0 ≤ mass a)
    (relabel : Fin 4 → α ≃ α) (hInvariant : ∀ k a, mass (relabel k a) = mass a)
    (event : α → Prop) [DecidablePred event]
    (hCount : ∀ a, 0 < mass a → (Finset.univ.filter (fun k : Fin 4 => event (relabel k a))).card ≤ 1) :
    (∑ a, if event a then mass a else 0) ≤ (∑ a, mass a) / 4 := by
  have hEvent (k : Fin 4) :
      (∑ a, if event a then mass a else 0) = ∑ a, if event (relabel k a) then mass a else 0 := by
    symm
    apply Fintype.sum_equiv (relabel k)
    intro a
    rw [hInvariant k a]
  have hs : (∑ k : Fin 4, ∑ a, if event (relabel k a) then mass a else 0) =
      4 * (∑ a, if event a then mass a else 0) := by
    simp only [← hEvent, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
  apply (le_div_iff₀ (by norm_num : (0 : ℚ) < 4)).mpr
  rw [mul_comm, ← hs, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases ha : mass a = 0
  · simp [ha]
  have hc : ((Finset.univ.filter (fun k : Fin 4 => event (relabel k a))).card : ℚ) ≤ 1 := by
    exact_mod_cast hCount a (lt_of_le_of_ne (hm a) (fun h => ha h.symm))
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (hm a)

/-- Continuations with an equal-tag probability at most one quarter are
    bounded by the larger of the two endpoint mixtures. -/
theorem tag_mixture_le (p same distinct : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1 / 4) :
    p * same + (1 - p) * distinct ≤ max distinct ((same + 3 * distinct) / 4) := by
  by_cases h : same ≤ distinct
  · refine (show p * same + (1 - p) * distinct ≤ distinct by
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr h)]).trans (le_max_left _ _)
  · refine (show p * same + (1 - p) * distinct ≤ (same + 3 * distinct) / 4 by
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (le_of_not_ge h))]).trans (le_max_right _ _)

theorem weighted_tag_mixture_le {α : Type*} [Fintype α] (mass : α → ℚ) (hm : ∀ a, 0 ≤ mass a)
    (event : α → Prop) [DecidablePred event]
    (hEvent : (∑ a, if event a then mass a else 0) ≤ (∑ a, mass a) / 4)
    (same distinct : ℚ) :
    (∑ a, mass a * (if event a then same else distinct)) ≤
      (∑ a, mass a) * max distinct ((same + 3 * distinct) / 4) := by
  let W := ∑ a, mass a
  let A := ∑ a, if event a then mass a else 0
  have hW : 0 ≤ W := Finset.sum_nonneg fun a _ => hm a
  have hA : 0 ≤ A := Finset.sum_nonneg fun a _ => by split_ifs <;> first | exact hm a | exact le_rfl
  have hF : (∑ a, mass a * (if event a then same else distinct)) = A * (same - distinct) + W * distinct := by
    simp only [A, W, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  rw [hF]
  change A ≤ W / 4 at hEvent
  by_cases h : same ≤ distinct
  · refine (show A * (same - distinct) + W * distinct ≤ W * distinct by
      nlinarith [mul_nonneg hA (sub_nonneg.mpr h)]).trans ?_
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hW
  · refine (show A * (same - distinct) + W * distinct ≤ W * ((same + 3 * distinct) / 4) by
      nlinarith [mul_nonneg (sub_nonneg.mpr hEvent) (sub_nonneg.mpr (le_of_not_ge h))]).trans ?_
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hW

/-- Observe whether the prior missed both of the currently tracked owners. -/
def missesBoth (prior left right : Owner) (leaf other x : Fin 32) : Bool :=
  decide (x ∉ OwnerTransition.pairExcluded prior.val left.val right.val leaf other)

theorem missesBoth_comm (prior left right : Owner) (leaf other : Fin 32) :
    missesBoth prior left right leaf other = missesBoth prior right left other leaf := by
  funext x
  unfold missesBoth
  simp only [OwnerTransition.pairExcluded, Finset.mem_union, or_comm]

theorem missesBoth_spec (prior left right : Owner) (leaf other x : Fin 32) :
    missesBoth prior left right leaf other x = true ↔
      nextOwner prior x ≠ nextOwner left leaf ∧ nextOwner prior x ≠ nextOwner right other := by
  simp only [missesBoth, decide_eq_true_eq, OwnerTransition.mem_pairExcluded_iff, not_or, ne_eq, Fin.ext_iff]
  rfl

/-- Averaging over a cold posterior obtained by missing two owners leaves
    each of their next tags with conditional mass at most 8/31. -/
theorem missesBoth_conditional_tag_le (prior left right : Owner) (leaf other : Fin 32) :
    let M := uniformMass (Fin 32)
    let obs := missesBoth prior left right leaf other
    (∑ x : Fin 32, if OwnerTransition.tag (nextOwner prior x).val =
        OwnerTransition.tag (nextOwner left leaf).val
      then conditionalMass M obs true x else 0) ≤ 8 / 31 := by
  let excluded := OwnerTransition.pairExcluded prior.val left.val right.val leaf other
  let S := (Finset.univ : Finset (Fin 32)) \ excluded
  have ho : (Finset.univ.filter (fun x => missesBoth prior left right leaf other x = true)) = S := by
    ext x
    simp [S, excluded, missesBoth]
  have hmass :
      observationMass (uniformMass (Fin 32)) (missesBoth prior left right leaf other) true =
        (S.card : ℚ) / 32 := by
    unfold observationMass
    rw [uniformMass_event, ho, Fintype.card_fin]
    rfl
  have hS : 0 < (S.card : ℚ) := by
    have hn := OwnerTransition.card_pairExcluded_le prior.val left.val right.val leaf other
    have hcard : S.card = 32 - excluded.card := by
      unfold S
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    change excluded.card ≤ 2 at hn
    exact_mod_cast (show 0 < S.card by omega)
  let P (x : Fin 32) := OwnerTransition.tag x.val = OwnerTransition.tag leaf.val
  have hc : ∀ x : Fin 32,
      (if OwnerTransition.tag (nextOwner prior x).val = OwnerTransition.tag (nextOwner left leaf).val
        then conditionalMass (uniformMass (Fin 32)) (missesBoth prior left right leaf other) true x else 0) =
      (if x ∈ S.filter P then (S.card : ℚ)⁻¹ else 0) := by
    intro x
    have hobs : missesBoth prior left right leaf other x = true ↔ x ∈ S := by
      rw [← ho]
      simp
    simp only [nextOwner, OwnerTransition.tag_next, conditionalMass, hmass, hobs, Finset.mem_filter]
    by_cases h₁ : x ∈ S <;> by_cases h₂ : P x <;>
      simp [uniformMass, Fintype.card_fin, P, h₁, h₂] <;> field_simp [hS.ne']
  dsimp only
  simp_rw [hc]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
  have hfilter : Finset.univ.filter (fun x => x ∈ S.filter P) = S.filter P := by
    ext x
    simp
  rw [hfilter, div_le_iff₀ hS]
  have h := OwnerTransition.later_pair_miss_tag_bound prior.val left.val right.val leaf other
  change 31 * (S.filter P).card ≤ 8 * S.card at h
  have hq : (31 : ℚ) * (S.filter P).card ≤ 8 * S.card := by exact_mod_cast h
  linarith

end ShrincsGolfCandidate.Bgs4.Ext2899.D180
