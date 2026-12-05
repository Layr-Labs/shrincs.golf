import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairLawV5

/-! Conditional owner distributions at the first layer of the V5 pair experiment. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open Occ TransitionAverage
open ShrincsGolfCandidate.RhoB2.DeBruijn
open scoped BigOperators

def pairInitialOwner (u : Fin 16) : Owner := ⟨u.val, by have := u.isLt; omega⟩

def initialPairMiss (left right : Fin 16) : Finset (Fin 16) :=
  (OwnerTransition.initialMiss left).erase right

theorem initialPairMiss_card (left right : Fin 16) :
    (initialPairMiss left right).card = if left = right then 15 else 14 := by
  by_cases h : left = right
  · subst right
    rw [initialPairMiss, Finset.erase_eq_of_notMem]
    · simp [OwnerTransition.card_initialMiss]
    · simp [OwnerTransition.initialMiss]
  · have hm : right ∈ OwnerTransition.initialMiss left := by
      have h' : right ≠ left := fun he => h he.symm
      simp [OwnerTransition.initialMiss, h']
    rw [initialPairMiss, Finset.card_erase_of_mem hm, OwnerTransition.card_initialMiss, if_neg h]

theorem initialPairMiss_comm (left right : Fin 16) :
    initialPairMiss left right = initialPairMiss right left := by
  ext x
  simp [initialPairMiss, OwnerTransition.initialMiss, and_comm]

/-- In the distinct-owner experiment the conditional chance of either
    requested tag is bounded by three of the fourteen remaining owners. -/
theorem initialPairMiss_cold (left right : Fin 16) :
    (((initialPairMiss left right).filter (fun u => OwnerTransition.tag u.val = OwnerTransition.tag left.val)).card : ℚ) /
      (initialPairMiss left right).card ≤ if left = right then 1 / 5 else 3 / 14 := by
  rw [initialPairMiss_card]
  by_cases h : left = right
  · subst right
    have he : initialPairMiss left left = OwnerTransition.initialMiss left := by
      apply Finset.erase_eq_of_notMem
      simp [OwnerTransition.initialMiss]
    rw [he, OwnerTransition.card_initialMiss_tag]
    norm_num
  · rw [if_neg h, if_neg h]
    have hc := OwnerTransition.initial_pair_miss_tag_bound left right
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by norm_num)

def observeInitialPair (left right owner : Fin 16) : Option Bool :=
  if owner = left then some false else if owner = right then some true else none

theorem observeInitialPair_miss_iff (left right owner : Fin 16) :
    observeInitialPair left right owner = none ↔ owner ∈ initialPairMiss left right := by
  unfold observeInitialPair initialPairMiss OwnerTransition.initialMiss
  split_ifs <;> simp_all

theorem observeInitialPair_missMass (left right : Fin 16) :
    observationMass (uniformMass (Fin 16)) (observeInitialPair left right) none =
      (initialPairMiss left right).card / (16 : ℚ) := by
  unfold observationMass
  have he : Finset.univ.filter (fun x => observeInitialPair left right x = none) = initialPairMiss left right := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, observeInitialPair_miss_iff]
  rw [uniformMass_event, he, Fintype.card_fin]
  rfl

theorem observeInitialPair_leftMass (left right : Fin 16) :
    observationMass (uniformMass (Fin 16)) (observeInitialPair left right) (some false) = 1 / 16 := by
  have he : Finset.univ.filter (fun x => observeInitialPair left right x = some false) = {left} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    unfold observeInitialPair
    split_ifs <;> simp_all
  unfold observationMass
  rw [uniformMass_event, he, Finset.card_singleton, Fintype.card_fin]
  rfl

theorem observeInitialPair_rightMass (left right : Fin 16) (h : left ≠ right) :
    observationMass (uniformMass (Fin 16)) (observeInitialPair left right) (some true) = 1 / 16 := by
  have he : Finset.univ.filter (fun x => observeInitialPair left right x = some true) = {right} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    unfold observeInitialPair
    split_ifs <;> simp_all
  unfold observationMass
  rw [uniformMass_event, he, Finset.card_singleton, Fintype.card_fin]
  rfl

theorem observeInitialPair_missConditional (left right owner : Fin 16) :
    conditionalMass (uniformMass (Fin 16)) (observeInitialPair left right) none owner =
      if owner ∈ initialPairMiss left right then ((initialPairMiss left right).card : ℚ)⁻¹ else 0 := by
  simp only [conditionalMass, observeInitialPair_miss_iff, observeInitialPair_missMass]
  by_cases h : owner ∈ initialPairMiss left right
  · rw [if_pos h, if_pos h]
    simp [uniformMass, Fintype.card_fin, div_eq_mul_inv, mul_inv, mul_assoc, mul_comm, mul_left_comm]
  · simp [h]

theorem observeInitialPair_cold_eq (left right : Fin 16) :
    (∑ u : Fin 16, if OwnerTransition.tag u.val = OwnerTransition.tag left.val
      then conditionalMass (uniformMass (Fin 16)) (observeInitialPair left right) none u else 0) =
      (((initialPairMiss left right).filter (fun u => OwnerTransition.tag u.val = OwnerTransition.tag left.val)).card : ℚ) /
        (initialPairMiss left right).card := by
  let S := (initialPairMiss left right).filter (fun u => OwnerTransition.tag u.val = OwnerTransition.tag left.val)
  let c : ℚ := ((initialPairMiss left right).card : ℚ)⁻¹
  have he (u : Fin 16) :
      (if OwnerTransition.tag u.val = OwnerTransition.tag left.val
        then conditionalMass (uniformMass (Fin 16)) (observeInitialPair left right) none u else 0) =
        if u ∈ S then c else 0 := by
    rw [observeInitialPair_missConditional]
    by_cases h₁ : u ∈ initialPairMiss left right <;>
      by_cases h₂ : OwnerTransition.tag u.val = OwnerTransition.tag left.val <;>
      simp [S, c, h₁, h₂]
  simp_rw [he]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hS : Finset.univ.filter (fun u => u ∈ S) = S := by ext u; simp
  rw [hS]
  rfl

theorem observeInitialPair_cold (left right : Fin 16) :
    (∑ u : Fin 16, if OwnerTransition.tag u.val = OwnerTransition.tag left.val
      then conditionalMass (uniformMass (Fin 16)) (observeInitialPair left right) none u else 0) ≤
      if left = right then 1 / 5 else 3 / 14 := by
  rw [observeInitialPair_cold_eq]
  exact initialPairMiss_cold left right

/-- Aligned initial targets leave at most a fifth of the cold owner law
    at their common tag. This also covers a common initial owner. -/
theorem observeInitialPair_cold_aligned (left right : Fin 16)
    (hTag : OwnerTransition.tag left.val = OwnerTransition.tag right.val) :
    (∑ u : Fin 16, if OwnerTransition.tag u.val = OwnerTransition.tag left.val
      then conditionalMass (uniformMass (Fin 16)) (observeInitialPair left right) none u else 0) ≤ 1 / 5 := by
  by_cases he : left = right
  · simpa only [he, ↓reduceIte] using observeInitialPair_cold left right
  · let S := (OwnerTransition.initialMiss left).filter (fun u => OwnerTransition.tag u.val = OwnerTransition.tag left.val)
    have hS : (initialPairMiss left right).filter (fun u => OwnerTransition.tag u.val = OwnerTransition.tag left.val) =
        S.erase right := by
      ext u
      simp [S, initialPairMiss, and_left_comm, and_assoc]
    have hMem : right ∈ S := by
      simp only [S, Finset.mem_filter, OwnerTransition.initialMiss, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => he h.symm, hTag.symm⟩
    rw [observeInitialPair_cold_eq, hS, Finset.card_erase_of_mem hMem,
      OwnerTransition.card_initialMiss_tag, initialPairMiss_card, if_neg he]
    norm_num

theorem observeInitialPair_cold_at (targets : Fin 2 → Fin 16) (i : Fin 2) :
    (∑ u : Fin 16, if OwnerTransition.tag u.val = OwnerTransition.tag (targets i).val
      then conditionalMass (uniformMass (Fin 16)) (observeInitialPair (targets 0) (targets 1)) none u else 0) ≤
      if targets 0 = targets 1 then 1 / 5 else 3 / 14 := by
  have he (u : Fin 16) :
      conditionalMass (uniformMass (Fin 16)) (observeInitialPair (targets 0) (targets 1)) none u =
      conditionalMass (uniformMass (Fin 16)) (observeInitialPair (targets 1) (targets 0)) none u := by
    rw [observeInitialPair_missConditional, observeInitialPair_missConditional, initialPairMiss_comm]
  fin_cases i
  · exact observeInitialPair_cold _ _
  · simp only [he]
    have hc := observeInitialPair_cold (targets 1) (targets 0)
    by_cases h : targets 0 = targets 1
    · rw [if_pos h]
      rw [if_pos h.symm] at hc
      exact hc
    · have h' : targets 1 ≠ targets 0 := fun he => h he.symm
      rw [if_neg h]
      rw [if_neg h'] at hc
      exact hc

def initialPairActive {q : ℕ} (targets : Fin 2 → Fin 16) (seen : Fin q → Option Bool)
    (i : Fin 2) : Finset (Fin q) :=
  Finset.univ.filter (fun a =>
    seen a = some (decide (i = 1 ∧ targets 0 ≠ targets 1)))

theorem observeInitialPair_hit_iff (targets : Fin 2 → Fin 16) (owner : Fin 16) (i : Fin 2) :
    observeInitialPair (targets 0) (targets 1) owner = some (decide (i = 1 ∧ targets 0 ≠ targets 1)) ↔
      owner = targets i := by
  fin_cases i
  · unfold observeInitialPair
    split_ifs <;> simp_all
  · by_cases h : targets 0 = targets 1
    · rw [← h]
      simp [observeInitialPair, h]
    · have h' : targets 1 ≠ targets 0 := fun he => h he.symm
      unfold observeInitialPair
      split_ifs <;> simp_all

private theorem initial_seen_none {q : ℕ} (targets : Fin 2 → Fin 16) (seen : Fin q → Option Bool)
    (a : Fin q) (hseen : 0 < observationMass (uniformMass (Fin 16)) (observeInitialPair (targets 0) (targets 1)) (seen a))
    (ha : ∀ i, a ∉ initialPairActive targets seen i) : seen a = none := by
  cases h : seen a with
  | none => rfl
  | some b =>
    cases b
    · have hm : a ∈ initialPairActive targets seen 0 := by simp [initialPairActive, h]
      exact (ha 0 hm).elim
    · by_cases hsame : targets 0 = targets 1
      · have hz : observationMass (uniformMass (Fin 16))
            (observeInitialPair (targets 0) (targets 1)) (seen a) = 0 := by
          rw [h]
          unfold observationMass
          apply Finset.sum_eq_zero
          intro u _
          have he : observeInitialPair (targets 0) (targets 1) u ≠ some true := by
            rw [← hsame]
            by_cases hu : u = targets 0 <;> simp [observeInitialPair, hu]
          exact if_neg he
        exact ((ne_of_gt hseen) hz).elim
      · have hm : a ∈ initialPairActive targets seen 1 := by simp [initialPairActive, h, hsame]
        exact (ha 1 hm).elim

/-- The first-layer priors are independent after observing which target
    owners they hit. Every outside prior starts cold. -/
noncomputable def pairInitialLaw {q : ℕ} (targets : Fin 2 → Fin 16) (seen : Fin q → Option Bool)
    (hseen : ∀ a, 0 < observationMass (uniformMass (Fin 16)) (observeInitialPair (targets 0) (targets 1)) (seen a)) :
    PairOwnerLaw q (fun i => pairInitialOwner (targets i)) (if targets 0 = targets 1 then 1 / 5 else 3 / 14) where
  mass a := observationMass
    (conditionalMass (uniformMass (Fin 16)) (observeInitialPair (targets 0) (targets 1)) (seen a)) pairInitialOwner
  mass_nonneg a :=
    observationMass_nonneg (conditionalMass_nonneg (fun _ => by unfold uniformMass; positivity) _ _) _
  mass_total a := by
    rw [observationMass_sum]
    exact conditionalMass_sum (fun _ => by unfold uniformMass; positivity) _ _ (hseen a)
  active := initialPairActive targets seen
  hot := ∅
  support a y hy i := by
    by_contra hn
    have hz : observationMass
        (conditionalMass (uniformMass (Fin 16)) (observeInitialPair (targets 0) (targets 1)) (seen a))
        pairInitialOwner y = 0 := by
      unfold observationMass
      apply Finset.sum_eq_zero
      intro u _
      unfold conditionalMass
      split_ifs with howner hobs
      · exfalso
        apply hn
        rw [← howner]
        simp only [initialPairActive, Finset.mem_filter, Finset.mem_univ, true_and, ← hobs, observeInitialPair_hit_iff]
        exact ⟨fun h => Fin.ext (congrArg (fun z : Owner => z.val) h), congrArg pairInitialOwner⟩
      · rfl
      · rfl
    rw [hz] at hy
    exact lt_irrefl _ hy
  hot_outside a ha := (Finset.notMem_empty a ha).elim
  cold_tag a _ ha i := by
    have hn := initial_seen_none targets seen a (hseen a) ha
    rw [observationMass_event, hn]
    exact observeInitialPair_cold_at targets i

/-- At layer zero, two targets with a common tag have the sharper
    cold-source bound needed by their common-successor branch. -/
noncomputable def pairInitialAlignedLaw {q : ℕ} (targets : Fin 2 → Fin 16) (seen : Fin q → Option Bool)
    (hseen : ∀ a, 0 < observationMass (uniformMass (Fin 16)) (observeInitialPair (targets 0) (targets 1)) (seen a))
    (htag : OwnerTransition.tag (targets 0).val = OwnerTransition.tag (targets 1).val) :
    PairOwnerLaw q (fun i => pairInitialOwner (targets i)) (1 / 5) := by
  let law := pairInitialLaw targets seen hseen
  refine ⟨law.mass, law.mass_nonneg, law.mass_total, law.active, law.hot, law.support, law.hot_outside, ?_⟩
  intro a _ ha i
  have hn := initial_seen_none targets seen a (hseen a) ha
  have ht : OwnerTransition.tag (targets i).val = OwnerTransition.tag (targets 0).val := by
    fin_cases i
    · rfl
    · exact htag.symm
  change (∑ y : Owner, if OwnerTransition.tag y.val = OwnerTransition.tag (targets i).val then
      observationMass (conditionalMass (uniformMass (Fin 16)) (observeInitialPair (targets 0) (targets 1)) (seen a))
        pairInitialOwner y else 0) ≤ 1 / 5
  rw [observationMass_event, hn, ht]
  exact observeInitialPair_cold_aligned (targets 0) (targets 1) htag

end ShrincsGolfCandidate.Bgs4.Ext2899.D180
