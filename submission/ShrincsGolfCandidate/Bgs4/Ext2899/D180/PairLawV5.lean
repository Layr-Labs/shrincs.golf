import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairConditionV5

/-! Independent posterior owner laws for the two-target layer experiment. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open Occ TransitionAverage
open ShrincsGolfCandidate.RhoB2.DeBruijn
open scoped BigOperators

structure PairOwnerLaw (q : ℕ) (target : Fin 2 → Owner) (coldTag : ℚ) where
  mass : Fin q → Owner → ℚ
  mass_nonneg : ∀ a x, 0 ≤ mass a x
  mass_total : ∀ a, ∑ x, mass a x = 1
  active : Fin 2 → Finset (Fin q)
  hot : Finset (Fin q)
  support : ∀ a x, 0 < mass a x → ∀ i, (x = target i ↔ a ∈ active i)
  hot_outside : ∀ a ∈ hot, ∀ i, a ∉ active i
  cold_tag : ∀ a ∉ hot, (∀ i, a ∉ active i) → ∀ i : Fin 2,
    (∑ x : Owner, if OwnerTransition.tag x.val = OwnerTransition.tag (target i).val then mass a x else 0) ≤ coldTag

namespace PairOwnerLaw

variable {q : ℕ} {target : Fin 2 → Owner} {coldTag : ℚ} (law : PairOwnerLaw q target coldTag)

def weakenColdTag {upper : ℚ} (h : coldTag ≤ upper) : PairOwnerLaw q target upper where
  mass := law.mass
  mass_nonneg := law.mass_nonneg
  mass_total := law.mass_total
  active := law.active
  hot := law.hot
  support := law.support
  hot_outside := law.hot_outside
  cold_tag a hh ha i := (law.cold_tag a hh ha i).trans h

private theorem has_support (a : Fin q) : ∃ x, 0 < law.mass a x := by
  by_contra hn
  push_neg at hn
  have hz (x : Owner) : law.mass a x = 0 := le_antisymm (hn x) (law.mass_nonneg a x)
  simpa only [hz, Finset.sum_const_zero, zero_ne_one] using law.mass_total a

theorem active_eq_of_target_eq (h : target 0 = target 1) : law.active 0 = law.active 1 := by
  ext a
  obtain ⟨x, hx⟩ := law.has_support a
  rw [← law.support a x hx 0, ← law.support a x hx 1, h]

theorem active_disjoint_of_target_ne (h : target 0 ≠ target 1) : Disjoint (law.active 0) (law.active 1) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨x, hx⟩ := law.has_support a
  exact h (((law.support a x hx 0).mpr ha).symm.trans ((law.support a x hx 1).mpr hb))

theorem mass_of_active {a : Fin q} {i : Fin 2} (ha : a ∈ law.active i) (x : Owner) :
    law.mass a x = if x = target i then 1 else 0 := by
  have hzero (y : Owner) (hy : y ≠ target i) : law.mass a y = 0 := by
    refine le_antisymm (le_of_not_gt fun h => hy ((law.support a y h i).mpr ha)) (law.mass_nonneg _ _)
  by_cases h : x = target i
  · rw [if_pos h, ← law.mass_total a]
    exact (Finset.sum_eq_single_of_mem x (Finset.mem_univ _) fun y _ hy => hzero y (h ▸ hy)).symm
  · rw [if_neg h, hzero x h]

theorem active_hot_card_le (h : target 0 ≠ target 1) :
    (law.active 0).card + (law.active 1).card + law.hot.card ≤ q := by
  have hHot : Disjoint (law.active 0 ∪ law.active 1) law.hot := by
    rw [Finset.disjoint_left]
    intro a ha hh
    rcases Finset.mem_union.mp ha with ha | ha
    · exact law.hot_outside a hh 0 ha
    · exact law.hot_outside a hh 1 ha
  have hCard := Finset.card_le_univ ((law.active 0 ∪ law.active 1) ∪ law.hot)
  rwa [Finset.card_union_of_disjoint hHot, Finset.card_union_of_disjoint (law.active_disjoint_of_target_ne h),
    Fintype.card_fin] at hCard

/-- Separate the fresh leaf-rank draws at recorded owners from the
    independent owner and leaf-rank draws of the remaining priors. -/
theorem split_retained_prior_mean (S : Finset (Fin q)) (side : {a // a ∈ S} → Fin 2)
    (hActive : ∀ a : {a // a ∈ S}, a.val ∈ law.active (side a))
    (F : (Fin q → Owner × LeafRank) → ℚ) :
    productMean (fun a (z : Owner × LeafRank) => law.mass a z.1 * uniformMass LeafRank z.2) F =
      productMean (fun _ : {a // a ∈ S} => uniformMass LeafRank) (fun leaves =>
        productMean (fun a : {a // a ∉ S} => fun z : Owner × LeafRank =>
          law.mass a.val z.1 * uniformMass LeafRank z.2) (fun other =>
            F (fun a => if ha : a ∈ S then (target (side ⟨a, ha⟩), leaves ⟨a, ha⟩) else other ⟨a, ha⟩))) := by
  classical
  let embed (a : {a // a ∈ S}) (x : LeafRank) := (target (side a), x)
  have hMass (a : {a // a ∈ S}) (z : Owner × LeafRank) :
      law.mass a.val z.1 * uniformMass LeafRank z.2 = observationMass (uniformMass LeafRank) (embed a) z := by
    rw [law.mass_of_active (hActive a)]
    rcases z with ⟨owner, leaf⟩
    by_cases hz : owner = target (side a)
    · subst owner
      simp [observationMass, embed]
    · simp [observationMass, embed, hz, Ne.symm hz]
  rw [productMean_split (fun a => a ∈ S)]
  simp only [hMass]
  rw [← productMean_map_on (fun _ : {a // a ∈ S} => uniformMass LeafRank)
    (fun _ => uniformLeafRank_nonneg) embed]

theorem run_eq_zero_of_active_empty (digits : Fin BGS_NK → Codebook.BgsDigits) (r : ℕ)
    (i : Fin 2) (h : law.active i = ∅) :
    productMean law.mass (fun owners =>
      run digits (r + 1) (fun a => (owners a).val) (fun j => (target j).val)) = 0 := by
  let u := uniformMass LeafRank
  have ht : ∀ a, ∑ x, law.mass a x = 1 := law.mass_total
  refine (productMean_eq_on_support (g := fun _ => 0) law.mass_nonneg ?_).trans (productMean_const law.mass ht 0)
  intro owners hOwners
  have hMiss (a : Fin q) : (owners a).val ≠ (target i).val := by
    intro he
    have ha := (law.support a (owners a) (hOwners a) i).mp (Fin.ext he)
    rw [h] at ha
    exact Finset.notMem_empty a ha
  rw [run]
  change productMean (fun _ : Fin 2 => u) _ = 0
  have hu : ∑ x, u x = 1 := by
    letI : Nonempty LeafRank := ⟨(0, ⟨0, by decide⟩)⟩
    exact uniformMass_total
  refine (productMean_eq_on_support (g := fun _ => 0) (fun _ => uniformLeafRank_nonneg) ?_).trans
    (productMean_const (fun _ : Fin 2 => u) (fun _ => hu) 0)
  intro fresh _
  have hCover (samples : Fin q → LeafRank) :
      ¬ coversLayer digits (fun a => (owners a).val) (fun j => (target j).val) samples fresh := by
    intro hc
    obtain ⟨a, he, _⟩ := hc i 0
    exact hMiss a he
  simp only [hCover, if_false]
  exact productMean_const (fun _ : Fin q => u) (fun _ => hu) 0

end PairOwnerLaw

/-- A law for a common owner can be used for the two targets with a common
    active set and no hot priors. -/
def sharedPairOwnerLaw {q : ℕ} {target : Fin 2 → Owner} (h : target 0 = target 1)
    (law : OwnerLaw q (target 0)) : PairOwnerLaw q target (1 / 4) where
  mass := law.mass
  mass_nonneg := law.mass_nonneg
  mass_total := law.mass_sum
  active := fun _ => law.active
  hot := ∅
  support a x hx i := by
    have he : target i = target 0 := by fin_cases i <;> first | rfl | exact h.symm
    rw [he]
    exact law.support a x hx
  hot_outside a ha := (Finset.notMem_empty a ha).elim
  cold_tag a _ ha i := by
    have he : target i = target 0 := by fin_cases i <;> first | rfl | exact h.symm
    rw [he]
    exact law.tag_bound a (ha 0)

def pairActive {q : ℕ} (seen : Fin q → PairObservation) (i : Fin 2) : Finset (Fin q) :=
  observedHits (fun a => pairProjection i (seen a))

def pairHot {q : ℕ} (owners : Fin q → Owner) (target : Fin 2 → Owner)
    (seen : Fin q → PairObservation) : Finset (Fin q) :=
  Finset.univ.filter (fun a =>
    (owners a = target 0 ∨ owners a = target 1) ∧ a ∉ pairActive seen 0 ∧ a ∉ pairActive seen 1)

theorem coldObservation_eq {q : ℕ} (owners : Fin q → Owner) (target : Fin 2 → Owner)
    (fresh : Fin 2 → LeafRank) (seen : Fin q → PairObservation) (a : Fin q)
    (hseen : 0 < observationMass (uniformMass LeafRank) (observePair owners target fresh a) (seen a))
    (hout : ∀ i, a ∉ pairActive seen i) (hleft : owners a ≠ target 0) (hright : owners a ≠ target 1) :
    seen a = (.inr false, .inr false) := by
  classical
  have hs : ∃ x : LeafRank, observePair owners target fresh a x = seen a := by
    by_contra hn
    have hz : observationMass (uniformMass LeafRank) (observePair owners target fresh a) (seen a) = 0 := by
      unfold observationMass
      exact Finset.sum_eq_zero fun x _ => if_neg (fun hx => hn ⟨x, hx⟩)
    exact (ne_of_gt hseen) hz
  obtain ⟨x, hx⟩ := hs
  have h₀ : (pairProjection 0 (seen a)).hit = false := by
    have h := hout 0
    simpa only [pairActive, observedHits, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] using h
  have h₁ : (pairProjection 1 (seen a)).hit = false := by
    have h := hout 1
    simpa only [pairActive, observedHits, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] using h
  have hl : (seen a).1 = .inr false := by
    rw [← hx] at h₀ ⊢
    let b := decide (child (owners a).val x = OwnerTransition.next (target 0).val (fresh 0).1)
    have he : (observePair owners target fresh a x).1 = .inr b := by
      simp [observePair, observeAt, hleft, observe, b]
    change (observePair owners target fresh a x).1.hit = false at h₀
    rw [he] at h₀ ⊢
    exact congrArg Sum.inr h₀
  have hr : (seen a).2 = .inr false := by
    rw [← hx] at h₁ ⊢
    let b := decide (child (owners a).val x = OwnerTransition.next (target 1).val (fresh 1).1)
    have he : (observePair owners target fresh a x).2 = .inr b := by
      simp [observePair, observeAt, hright, observe, b]
    change (observePair owners target fresh a x).2.hit = false at h₁
    rw [he] at h₁ ⊢
    exact congrArg Sum.inr h₁
  exact Prod.ext hl hr

/-- Local observations keep the priors independent. A prior that was outside
    both active owners and misses both successors has the cold tag bound. -/
noncomputable def pairLaterLaw {q : ℕ} (owners : Fin q → Owner) (target : Fin 2 → Owner)
    (fresh : Fin 2 → LeafRank) (seen : Fin q → PairObservation)
    (hseen : ∀ a, 0 < observationMass (uniformMass LeafRank) (observePair owners target fresh a) (seen a)) :
    PairOwnerLaw q (fun i => nextOwner (target i) (fresh i).1) (8 / 31) where
  mass := pairPosterior owners target fresh seen
  mass_nonneg := pairPosterior_nonneg owners target fresh seen
  mass_total a := pairPosterior_total owners target fresh seen a (hseen a)
  active := pairActive seen
  hot := pairHot owners target seen
  support a x hx i := by
    rw [pairPosterior_support owners target fresh a seen x hx i]
    simp [pairActive, observedHits]
  hot_outside a ha i := by
    have hh := (Finset.mem_filter.mp ha).2.2
    exact Fin.cases hh.1 (fun j => by have hj : j = 0 := Fin.eq_zero j; subst j; exact hh.2) i
  cold_tag a hh ha i := by
    have hOutside : ¬(owners a = target 0 ∨ owners a = target 1) := by
      intro hc
      exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, ha 0, ha 1⟩)
    have hl := fun h => hOutside (.inl h)
    have hr := fun h => hOutside (.inr h)
    exact pairPosterior_cold_tag_le owners target fresh a seen
      (coldObservation_eq owners target fresh seen a (hseen a) ha hl hr) hl hr i

end ShrincsGolfCandidate.Bgs4.Ext2899.D180
