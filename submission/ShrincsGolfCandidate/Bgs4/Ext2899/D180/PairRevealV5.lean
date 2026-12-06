import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairRelabelV5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairLawV5

/-! Observations that forget local coverage in saturated owners. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open Occ TransitionAverage
open ShrincsGolfCandidate.RhoB2.DeBruijn
open scoped BigOperators

def keepHit (keep : Bool) (x : Observation) : Observation :=
  if keep then x else .inr x.hit

theorem keepHit_hit (keep : Bool) (x : Observation) : (keepHit keep x).hit = x.hit := by
  cases keep <;> rfl

def pairReveal (keep : Fin 2 → Bool) (seen : PairObservation) : PairObservation :=
  (keepHit (keep 0) seen.1, keepHit (keep 1) seen.2)

theorem pairReveal_hit (keep : Fin 2 → Bool) (seen : PairObservation) (i : Fin 2) :
    (pairProjection i (pairReveal keep seen)).hit = (pairProjection i seen).hit := by
  fin_cases i <;> simp [pairReveal, pairProjection, keepHit_hit]

private theorem pairProjection_reveal (keep : Fin 2 → Bool) (seen : PairObservation) (i : Fin 2) :
    pairProjection i (pairReveal keep seen) = keepHit (keep i) (pairProjection i seen) := by
  fin_cases i <;> simp [pairReveal, pairProjection]

noncomputable def revealPair {q : ℕ} (keep : Fin 2 → Bool) (owners : Fin q → Owner)
    (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank) (a : Fin q) (x : LeafRank) : PairObservation :=
  pairReveal keep (observePair owners target fresh a x)

theorem revealPair_hit {q : ℕ} (keep : Fin 2 → Bool) (owners : Fin q → Owner)
    (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank) (a : Fin q) (x : LeafRank) (i : Fin 2) :
    (pairProjection i (revealPair keep owners target fresh a x)).hit = true ↔
      nextOwner (owners a) x.1 = nextOwner (target i) (fresh i).1 := by
  rw [revealPair, pairReveal_hit, pairProjection_hit]

theorem revealPair_projection_eq {q : ℕ} (keep : Fin 2 → Bool) (owners : Fin q → Owner)
    (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank) (a : Fin q) (x : LeafRank) (i : Fin 2) :
    pairProjection i (revealPair keep owners target fresh a x) =
      observe (keep i && decide (owners a = target i)) (owners a).val (target i).val (fresh i).1 x := by
  have ho : pairProjection i (observePair owners target fresh a x) = observeAt owners (target i) (fresh i) a x := by
    fin_cases i <;> simp [pairProjection, observePair]
  rw [revealPair, pairProjection_reveal, ho]
  by_cases hk : keep i = true
  · simp [keepHit, hk, observeAt]
  · have hk' : keep i = false := Bool.eq_false_of_not_eq_true hk
    have h : (observeAt owners (target i) (fresh i) a x).hit =
        decide (nextOwner (owners a) x.1 = nextOwner (target i) (fresh i).1) := by
      have h' : (observeAt owners (target i) (fresh i) a x).hit = true ↔
          nextOwner (owners a) x.1 = nextOwner (target i) (fresh i).1 := by
        rw [← ho, pairProjection_hit]
      by_cases he : nextOwner (owners a) x.1 = nextOwner (target i) (fresh i).1
      · simp only [h'.mpr he, he, decide_true]
      · simp only [Bool.eq_false_of_not_eq_true (fun hn => he (h'.mp hn)), he, decide_false]
    simp [keepHit, hk', observe, h, nextOwner, child] <;>
      by_cases he : OwnerTransition.next (owners a).val x.1 = OwnerTransition.next (target i).val (fresh i).1 <;>
        simp only [he, decide_true, decide_false]

theorem revealPair_relabel {q : ℕ} (keep : Fin 2 → Bool) (owners : Fin q → Owner) (target : Fin 2 → Owner)
    (fresh : Fin 2 → LeafRank) (tag : ℕ) (block : Fin 8) (k : Fin 4) (a : Fin q) (x : LeafRank) :
    revealPair keep owners target (fun i => relabelByTag tag block k (target i) (fresh i))
        a (relabelByTag tag block k (owners a) x) =
      revealPair keep owners target fresh a x := by
  simp only [revealPair, observePair_relabel]

theorem revealed_distinct_successor_tag_mass_le {q : ℕ} (keep : Fin 2 → Bool)
    (owners : Fin q → Owner) (target : Fin 2 → Owner) (block : Fin 8)
    (weight : (Fin q → PairObservation) → (Fin 2 → Fin BGS_NK) → ℚ)
    (hweight : ∀ seen ranks, 0 ≤ weight seen ranks) :
    let M (z : PairStage q) :=
      if leafBlock (z.1 0).1 = block ∧ nextOwner (target 0) (z.1 0).1 ≠ nextOwner (target 1) (z.1 1).1 then
        weight (fun a => revealPair keep owners target z.1 a (z.2 a)) (fun i => (z.1 i).2) else 0
    (∑ z, if leafTag (z.1 0).1 = leafTag (z.1 1).1 then M z else 0) ≤ (∑ z, M z) / 4 := by
  refine distinct_successor_tag_mass_le_of_invariant owners target block
    (fun z a => revealPair keep owners target z.1 a (z.2 a)) (fun k z => ?_) weight hweight
  exact funext fun a => revealPair_relabel keep owners target z.1
    (OwnerTransition.tag (target 0).val) block k a (z.2 a)

/-- Bound a continuation that depends on whether the distinct successors
    share a tag, while allowing both continuation bounds to vary by observation. -/
theorem revealed_distinct_successor_expectation_le {q : ℕ} (keep : Fin 2 → Bool)
    (owners : Fin q → Owner) (target : Fin 2 → Owner) (block : Fin 8)
    (weight aligned separate : (Fin q → PairObservation) → (Fin 2 → Fin BGS_NK) → ℚ)
    (hweight : ∀ seen ranks, 0 ≤ weight seen ranks) :
    let seen (z : PairStage q) (a : Fin q) := revealPair keep owners target z.1 a (z.2 a)
    let ranks (z : PairStage q) (i : Fin 2) := (z.1 i).2
    let M (z : PairStage q) :=
      if leafBlock (z.1 0).1 = block ∧ nextOwner (target 0) (z.1 0).1 ≠ nextOwner (target 1) (z.1 1).1 then
        weight (seen z) (ranks z) else 0
    (∑ z, M z * (if leafTag (z.1 0).1 = leafTag (z.1 1).1 then aligned (seen z) (ranks z)
      else separate (seen z) (ranks z))) ≤
      ∑ z, M z * max (separate (seen z) (ranks z))
        ((aligned (seen z) (ranks z) + 3 * separate (seen z) (ranks z)) / 4) := by
  classical
  let seen (z : PairStage q) (a : Fin q) := revealPair keep owners target z.1 a (z.2 a)
  let ranks (z : PairStage q) (i : Fin 2) := (z.1 i).2
  let Q (z : PairStage q) := leafBlock (z.1 0).1 = block ∧
    nextOwner (target 0) (z.1 0).1 ≠ nextOwner (target 1) (z.1 1).1
  let isAligned (z : PairStage q) := leafTag (z.1 0).1 = leafTag (z.1 1).1
  let M (z : PairStage q) := if Q z then weight (seen z) (ranks z) else 0
  let A (z : PairStage q) := aligned (seen z) (ranks z)
  let B (z : PairStage q) := separate (seen z) (ranks z)
  let G (z : PairStage q) := max (A z - B z) 0
  have hm (z : PairStage q) : 0 ≤ M z := by unfold M; split_ifs <;> first | exact hweight _ _ | exact le_rfl
  have h := revealed_distinct_successor_tag_mass_le keep owners target block
    (fun s r => weight s r * max (aligned s r - separate s r) 0)
    (fun s r => mul_nonneg (hweight s r) (le_max_right _ _))
  have hGap (z : PairStage q) : (if Q z then weight (seen z) (ranks z) * G z else 0) = M z * G z := by
    unfold M
    split_ifs <;> simp only [zero_mul]
  change (∑ z, if isAligned z then (if Q z then weight (seen z) (ranks z) * G z else 0) else 0) ≤
    (∑ z, if Q z then weight (seen z) (ranks z) * G z else 0) / 4 at h
  simp only [hGap] at h
  change (∑ z, M z * (if isAligned z then A z else B z)) ≤ ∑ z, M z * max (B z) ((A z + 3 * B z) / 4)
  calc
    _ ≤ ∑ z, (M z * B z + if isAligned z then M z * G z else 0) := by
      apply Finset.sum_le_sum
      intro z _
      split_ifs
      · rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (by linarith [le_max_left (A z - B z) 0]) (hm z)
      · rw [add_zero]
    _ ≤ (∑ z, M z * B z) + (∑ z, M z * G z) / 4 := by
      rw [Finset.sum_add_distrib]
      exact add_le_add le_rfl h
    _ = _ := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      simp only [mul_div_assoc, ← mul_add, G]
      apply congrArg (M z * ·)
      by_cases hg : A z - B z ≤ 0
      · rw [max_eq_right hg, max_eq_left (by linarith)]
        ring
      · rw [max_eq_left (by linarith : 0 ≤ A z - B z), max_eq_right (by linarith)]
        ring

/-- Average the distinct-successor continuation over every target block. -/
theorem revealed_distinct_successor_mean_le {q : ℕ} (keep : Fin 2 → Bool)
    (owners : Fin q → Owner) (target : Fin 2 → Owner)
    (weight aligned separate : (Fin q → PairObservation) → (Fin 2 → Fin BGS_NK) → ℚ)
    (hweight : ∀ seen ranks, 0 ≤ weight seen ranks) :
    let seen (z : PairStage q) (a : Fin q) := revealPair keep owners target z.1 a (z.2 a)
    let ranks (z : PairStage q) (i : Fin 2) := (z.1 i).2
    let M (z : PairStage q) :=
      if nextOwner (target 0) (z.1 0).1 ≠ nextOwner (target 1) (z.1 1).1 then
        weight (seen z) (ranks z) else 0
    (∑ z, M z * (if leafTag (z.1 0).1 = leafTag (z.1 1).1 then aligned (seen z) (ranks z)
      else separate (seen z) (ranks z))) ≤
      ∑ z, M z * max (separate (seen z) (ranks z))
        ((aligned (seen z) (ranks z) + 3 * separate (seen z) (ranks z)) / 4) := by
  classical
  let seen (z : PairStage q) (a : Fin q) := revealPair keep owners target z.1 a (z.2 a)
  let ranks (z : PairStage q) (i : Fin 2) := (z.1 i).2
  let M (z : PairStage q) :=
    if nextOwner (target 0) (z.1 0).1 ≠ nextOwner (target 1) (z.1 1).1 then weight (seen z) (ranks z) else 0
  let V (z : PairStage q) := if leafTag (z.1 0).1 = leafTag (z.1 1).1 then aligned (seen z) (ranks z)
    else separate (seen z) (ranks z)
  let U (z : PairStage q) := max (separate (seen z) (ranks z))
    ((aligned (seen z) (ranks z) + 3 * separate (seen z) (ranks z)) / 4)
  let B (block : Fin 8) (z : PairStage q) := if leafBlock (z.1 0).1 = block then M z else 0
  have hBlock (block : Fin 8) : (∑ z, B block z * V z) ≤ ∑ z, B block z * U z := by
    exact (by
      simpa only [B, M, V, U, seen, ranks, ite_and] using
        revealed_distinct_successor_expectation_le keep owners target block weight aligned separate hweight)
  have hSum (F : PairStage q → ℚ) : (∑ z, M z * F z) = ∑ block : Fin 8, ∑ z, B block z * F z := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    simp only [B, ← Finset.sum_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  change (∑ z, M z * V z) ≤ ∑ z, M z * U z
  rw [hSum V, hSum U]
  exact Finset.sum_le_sum fun block _ => hBlock block

theorem revealPair_miss_iff {q : ℕ} (keep : Fin 2 → Bool) (owners : Fin q → Owner) (target : Fin 2 → Owner)
    (fresh : Fin 2 → LeafRank) (a : Fin q) (x : LeafRank)
    (hUnrecorded : ∀ i, keep i = true → owners a ≠ target i) :
    revealPair keep owners target fresh a x = (.inr false, .inr false) ↔
      missesBoth (owners a) (target 0) (target 1) (fresh 0).1 (fresh 1).1 x.1 = true := by
  have hr (i : Fin 2) : pairProjection i (revealPair keep owners target fresh a x) =
      .inr (pairProjection i (revealPair keep owners target fresh a x)).hit := by
    have he : pairProjection i (observePair owners target fresh a x) = observeAt owners (target i) (fresh i) a x := by
      fin_cases i <;> simp [pairProjection, observePair]
    rw [revealPair, pairProjection_reveal, he]
    by_cases h : keep i = true
    · have hne := hUnrecorded i h
      simp [observeAt, observe, keepHit, h, hne, Observation.hit]
    · simp [keepHit, h, Observation.hit]
  have hl : (revealPair keep owners target fresh a x).1 = .inr (pairProjection 0 (revealPair keep owners target fresh a x)).hit :=
    hr 0
  have hk : (revealPair keep owners target fresh a x).2 = .inr (pairProjection 1 (revealPair keep owners target fresh a x)).hit :=
    hr 1
  rw [Prod.ext_iff, hl, hk, Sum.inr.injEq, Sum.inr.injEq, missesBoth_spec]
  have h₀ := revealPair_hit keep owners target fresh a x 0
  have h₁ := revealPair_hit keep owners target fresh a x 1
  simp only [ne_eq, ← h₀, ← h₁, Bool.not_eq_true]

noncomputable def revealPosterior {q : ℕ} (keep : Fin 2 → Bool) (owners : Fin q → Owner)
    (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank) (seen : Fin q → PairObservation)
    (a : Fin q) (y : Owner) : ℚ :=
  observationMass (conditionalMass (uniformMass LeafRank) (revealPair keep owners target fresh a) (seen a))
    (fun x => nextOwner (owners a) x.1) y

def recordedHot {q : ℕ} (keep : Fin 2 → Bool) (owners : Fin q → Owner) (target : Fin 2 → Owner)
    (seen : Fin q → PairObservation) : Finset (Fin q) :=
  Finset.univ.filter (fun a =>
    (∃ i : Fin 2, keep i = true ∧ owners a = target i) ∧ ∀ i, a ∉ pairActive seen i)

def retainedPriors {q : ℕ} (keep : Fin 2 → Bool) (owners : Fin q → Owner) (target : Fin 2 → Owner) :
    Finset (Fin q) :=
  Finset.univ.filter (fun a => ∃ i : Fin 2, keep i = true ∧ owners a = target i)

theorem retainedPriors_eq {q : ℕ} {target : Fin 2 → Owner} {coldTag : ℚ}
    (law : PairOwnerLaw q target coldTag) (keep : Fin 2 → Bool) (owners : Fin q → Owner)
    (hs : ∀ a, 0 < law.mass a (owners a)) :
    retainedPriors keep owners target =
      (if keep 0 then law.active 0 else ∅) ∪ (if keep 1 then law.active 1 else ∅) := by
  have hSide (a : Fin q) (i : Fin 2) : a ∈ (if keep i then law.active i else ∅) ↔
      keep i = true ∧ owners a = target i := by
    by_cases h : keep i = true
    · simpa only [h, ↓reduceIte, true_and] using (law.support a (owners a) (hs a) i).symm
    · simp [h]
  ext a
  simp only [retainedPriors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hSide]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact .inl hi
    · exact .inr hi
  · rintro (hl | hr)
    · exact ⟨0, hl⟩
    · exact ⟨1, hr⟩

theorem retainedPriors_card_distinct {q : ℕ} {target : Fin 2 → Owner} {coldTag : ℚ}
    (law : PairOwnerLaw q target coldTag) (keep : Fin 2 → Bool) (owners : Fin q → Owner)
    (hs : ∀ a, 0 < law.mass a (owners a)) (hd : target 0 ≠ target 1) :
    (retainedPriors keep owners target).card =
      (if keep 0 then (law.active 0).card else 0) + (if keep 1 then (law.active 1).card else 0) := by
  rw [retainedPriors_eq law keep owners hs]
  by_cases h₀ : keep 0 = true <;> by_cases h₁ : keep 1 = true <;>
    simp [h₀, h₁, Finset.card_union_of_disjoint (law.active_disjoint_of_target_ne hd)]

/-- A missed retained prior is hot at the next distinct-owner state. Its
    count is the retained cohort size minus the two disjoint hit counts. -/
theorem recordedHot_card {q : ℕ} (keep : Fin 2 → Bool) (owners : Fin q → Owner) (target : Fin 2 → Owner)
    (seen : Fin q → PairObservation) (hd : Disjoint (pairActive seen 0) (pairActive seen 1)) :
    (recordedHot keep owners target seen).card =
      let S := retainedPriors keep owners target
      S.card - ((S ∩ pairActive seen 0).card + (S ∩ pairActive seen 1).card) := by
  let S := retainedPriors keep owners target
  let L := pairActive seen 0
  let R := pairActive seen 1
  have hHot : recordedHot keep owners target seen = S \ ((S ∩ L) ∪ (S ∩ R)) := by
    ext a
    simp only [recordedHot, S, retainedPriors, L, R, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Fin.forall_fin_two]
    constructor
    · rintro ⟨hs, hl, hr⟩
      exact ⟨hs, fun h => h.elim (fun h => hl h.2) (fun h => hr h.2)⟩
    · rintro ⟨hs, hm⟩
      exact ⟨hs, fun hl => hm (.inl ⟨hs, hl⟩), fun hr => hm (.inr ⟨hs, hr⟩)⟩
  have hDisjoint : Disjoint (S ∩ L) (S ∩ R) :=
    hd.mono Finset.inter_subset_right Finset.inter_subset_right
  have hSub : (S ∩ L) ∪ (S ∩ R) ⊆ S := Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  change _ = S.card - ((S ∩ L).card + (S ∩ R).card)
  rw [hHot, Finset.card_sdiff_of_subset hSub, Finset.card_union_of_disjoint hDisjoint]

/-- In a saturated branch, a missed prior whose leaf class is unobserved
    remains cold at the following distinct-owner state. -/
noncomputable def revealedPairLaw {q : ℕ} (keep : Fin 2 → Bool) (owners : Fin q → Owner)
    (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank) (seen : Fin q → PairObservation)
    (hseen : ∀ a, 0 < observationMass (uniformMass LeafRank) (revealPair keep owners target fresh a) (seen a)) :
    PairOwnerLaw q (fun i => nextOwner (target i) (fresh i).1) (8 / 31) where
  mass := revealPosterior keep owners target fresh seen
  mass_nonneg a y := observationMass_nonneg (conditionalMass_nonneg uniformLeafRank_nonneg _ _) _ _
  mass_total a := by
    simp only [revealPosterior, observationMass_sum]
    exact conditionalMass_sum uniformLeafRank_nonneg _ _ (hseen a)
  active := pairActive seen
  hot := recordedHot keep owners target seen
  support a y hy i := by
    have h := observedPosterior_support _ _ _ _
      (fun i x => revealPair_hit keep owners target fresh a x i) _ _ hy i
    simpa only [pairActive, observedHits, Finset.mem_filter, Finset.mem_univ, true_and] using h
  hot_outside a ha := (Finset.mem_filter.mp ha).2.2
  cold_tag a hh ha i := by
    have hr (j : Fin 2) (hk : keep j = true) : owners a ≠ target j := by
      intro he
      exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hk, he⟩, ha⟩)
    have he (x : LeafRank) := revealPair_miss_iff keep owners target fresh a x hr
    have hex : ∃ x, revealPair keep owners target fresh a x = seen a := by
      by_contra hn
      have hz : observationMass (uniformMass LeafRank) (revealPair keep owners target fresh a) (seen a) = 0 := by
        unfold observationMass
        exact Finset.sum_eq_zero fun x _ => if_neg (fun hx => hn ⟨x, hx⟩)
      exact (ne_of_gt (hseen a)) hz
    obtain ⟨x, hx⟩ := hex
    have hMiss : seen a = (.inr false, .inr false) := by
      rw [← hx, he x, missesBoth_spec]
      have hn (j : Fin 2) : nextOwner (owners a) x.1 ≠ nextOwner (target j) (fresh j).1 := by
        have h := ha j
        simpa only [pairActive, observedHits, Finset.mem_filter, Finset.mem_univ,
          true_and, ← hx, revealPair_hit] using h
      exact ⟨hn 0, hn 1⟩
    simp only [revealPosterior, observationMass_event, hMiss]
    exact pairMiss_cold_tag_le _ _ _ _ _ he i

def revealedCovers {q : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits) (keep : Fin 2 → Bool)
    (owners : Fin q → Owner) (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank)
    (seen : Fin q → PairObservation) : Prop :=
  ∀ i, keep i = true → coversObservation digits owners (target i) (fresh i).2 (fun a => pairProjection i (seen a))

theorem revealedCovers_actual_iff {q : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (keep : Fin 2 → Bool) (owners : Fin q → Owner) (target : Fin 2 → Owner)
    (fresh : Fin 2 → LeafRank) (xs : Fin q → LeafRank) :
    revealedCovers digits keep owners target fresh (fun a => revealPair keep owners target fresh a (xs a)) ↔
      ∀ i, keep i = true → coversOne digits owners (target i) (fresh i) xs := by
  unfold revealedCovers
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  have ho (a : Fin q) : pairProjection i (revealPair keep owners target fresh a (xs a)) =
      observeAt owners (target i) (fresh i) a (xs a) := by
    rw [revealPair_projection_eq]
    simp only [hi, Bool.true_and, observeAt]
  simp only [ho, coversObservation_iff]

theorem pairActive_card_of_reveal {q : ℕ} (keep : Fin 2 → Bool) (owners : Fin q → Owner)
    (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank) (xs : Fin q → LeafRank) (i : Fin 2) :
    (pairActive (fun a => revealPair keep owners target fresh a (xs a)) i).card =
      ∑ a, if nextOwner (owners a) (xs a).1 = nextOwner (target i) (fresh i).1 then (1 : ℕ) else 0 := by
  simp only [pairActive, observedHits, revealPair_hit, Finset.sum_boole]
  rfl

theorem recordedHot_card_of_reveal {q : ℕ} (keep : Fin 2 → Bool) (owners : Fin q → Owner)
    (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank) (xs : Fin q → LeafRank)
    (hd : nextOwner (target 0) (fresh 0).1 ≠ nextOwner (target 1) (fresh 1).1) :
    let S := retainedPriors keep owners target
    let hits (i : Fin 2) := ∑ a : {a // a ∈ S},
      if nextOwner (owners a.val) (xs a.val).1 = nextOwner (target i) (fresh i).1 then (1 : ℕ) else 0
    (recordedHot keep owners target (fun a => revealPair keep owners target fresh a (xs a))).card =
      S.card - (hits 0 + hits 1) := by
  let S := retainedPriors keep owners target
  let seen (a : Fin q) := revealPair keep owners target fresh a (xs a)
  have h (i : Fin 2) (a : Fin q) : a ∈ pairActive seen i ↔
      nextOwner (owners a) (xs a).1 = nextOwner (target i) (fresh i).1 := by
    simp only [pairActive, observedHits, Finset.mem_filter, Finset.mem_univ, true_and, seen, revealPair_hit]
  have hDisjoint : Disjoint (pairActive seen 0) (pairActive seen 1) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact hd (((h 0 a).mp ha).symm.trans ((h 1 a).mp hb))
  have he (i : Fin 2) : (S ∩ pairActive seen i).card =
      ∑ a : {a // a ∈ S}, if nextOwner (owners a.val) (xs a.val).1 = nextOwner (target i) (fresh i).1 then (1 : ℕ) else 0 := by
    rw [show S ∩ pairActive seen i = S.filter (fun a => nextOwner (owners a) (xs a).1 = nextOwner (target i) (fresh i).1) from by
      ext a
      simp only [Finset.mem_inter, Finset.mem_filter, h]]
    have hSum : (∑ a ∈ S, if nextOwner (owners a) (xs a).1 = nextOwner (target i) (fresh i).1 then (1 : ℕ) else 0) =
        (S.filter fun a => nextOwner (owners a) (xs a).1 = nextOwner (target i) (fresh i).1).card := by
      simp only [Finset.sum_boole, Nat.cast_id]
    rw [← Finset.sum_attach S] at hSum
    simpa only [Finset.attach_eq_univ, Nat.cast_id] using hSum.symm
  rw [recordedHot_card _ _ _ _ hDisjoint]
  change S.card - ((S ∩ pairActive seen 0).card + (S ∩ pairActive seen 1).card) = _
  rw [he 0, he 1]

noncomputable instance {q : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits) (keep : Fin 2 → Bool)
    (owners : Fin q → Owner) (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank)
    (seen : Fin q → PairObservation) : Decidable (revealedCovers digits keep owners target fresh seen) :=
  Classical.propDecidable _

def pairKeep {q : ℕ} {target : Fin 2 → Owner} {coldTag : ℚ}
    (law : PairOwnerLaw q target coldTag) (i : Fin 2) : Bool :=
  decide ((law.active i).card ≤ if target 0 = target 1 then 10 else 6)

private theorem kept_hit_nonempty {q : ℕ} {digits : Fin BGS_NK → Codebook.BgsDigits}
    {keep : Fin 2 → Bool} {owners : Fin q → Owner} {target : Fin 2 → Owner}
    {fresh : Fin 2 → LeafRank} {seen : Fin q → PairObservation}
    (h : revealedCovers digits keep owners target fresh seen) (i : Fin 2) (hk : keep i = true) :
    (retainedPriors keep owners target ∩ pairActive seen i).Nonempty := by
  obtain ⟨a, ha, hc⟩ := h i hk ⟨5, by decide⟩
  refine ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hk, ha⟩⟩, ?_⟩⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  cases he : pairProjection i (seen a) with
  | inl v =>
    obtain ⟨d, k⟩ := v
    cases d with
    | none => simp [he, Observation.hit]
    | some j =>
      have hj := j.isLt
      simp only [he, observationCovers] at hc
      omega
  | inr b => simp [he, observationCovers] at hc

/-- A retained cohort has at most ten missed priors after a successful
    coverage check. When twelve priors are retained, both distinct
    successor owners have a retained hit. -/
theorem pairKeep_hot_card_le {q : ℕ} {digits : Fin BGS_NK → Codebook.BgsDigits}
    {target : Fin 2 → Owner} {coldTag : ℚ} (law : PairOwnerLaw q target coldTag)
    (owners : Fin q → Owner) (ho : ∀ a, 0 < law.mass a (owners a))
    (fresh : Fin 2 → LeafRank) (seen : Fin q → PairObservation)
    (hs : ∀ a, 0 < observationMass (uniformMass LeafRank) (revealPair (pairKeep law) owners target fresh a) (seen a))
    (hd : nextOwner (target 0) (fresh 0).1 ≠ nextOwner (target 1) (fresh 1).1)
    (hc : revealedCovers digits (pairKeep law) owners target fresh seen) :
    (recordedHot (pairKeep law) owners target seen).card ≤ 10 := by
  let S := retainedPriors (pairKeep law) owners target
  have hSub : recordedHot (pairKeep law) owners target seen ⊆ S := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.1⟩
  have hk (i : Fin 2) : pairKeep law i = true ↔ (law.active i).card ≤ if target 0 = target 1 then 10 else 6 := by
    simp only [pairKeep, decide_eq_true_eq]
  by_cases he : target 0 = target 1
  · have hSets := law.active_eq_of_target_eq he
    have hKeep : pairKeep law 0 = pairKeep law 1 := by simp only [pairKeep, hSets]
    have hCard : S.card ≤ 10 := by
      unfold S
      rw [retainedPriors_eq law _ owners ho, ← hKeep, ← hSets]
      by_cases h : pairKeep law 0 = true
      · simpa only [h, ↓reduceIte, Finset.union_self, he] using (hk 0).mp h
      · simp [h]
    exact (Finset.card_le_card hSub).trans hCard
  · have hCard := retainedPriors_card_distinct law (pairKeep law) owners ho he
    have h₀ : pairKeep law 0 = true → (law.active 0).card ≤ 6 := by simpa only [he, ↓reduceIte] using (hk 0).mp
    have h₁ : pairKeep law 1 = true → (law.active 1).card ≤ 6 := by simpa only [he, ↓reduceIte] using (hk 1).mp
    have hCard' : S.card ≤ 12 := by
      change S.card = _ at hCard
      rw [hCard]
      by_cases hLeft : pairKeep law 0 = true <;> by_cases hRight : pairKeep law 1 = true
      · have hL := h₀ hLeft
        have hR := h₁ hRight
        simp [hLeft, hRight]
        omega
      · have hL := h₀ hLeft
        simp [hLeft, hRight]
        omega
      · have hR := h₁ hRight
        simp [hLeft, hRight]
        omega
      · simp [hLeft, hRight]
    by_cases hLeft : pairKeep law 0 = true
    · by_cases hRight : pairKeep law 1 = true
      · let next := revealedPairLaw (pairKeep law) owners target fresh seen hs
        have hDisjoint : Disjoint (pairActive seen 0) (pairActive seen 1) := next.active_disjoint_of_target_ne hd
        have hL : 0 < (S ∩ pairActive seen 0).card := Finset.card_pos.mpr (kept_hit_nonempty hc 0 hLeft)
        have hR : 0 < (S ∩ pairActive seen 1).card := Finset.card_pos.mpr (kept_hit_nonempty hc 1 hRight)
        rw [recordedHot_card _ _ _ _ hDisjoint]
        change S.card - ((S ∩ pairActive seen 0).card + (S ∩ pairActive seen 1).card) ≤ 10
        omega
      · have h : S.card ≤ 6 := by
          change S.card = _ at hCard
          rw [hCard, if_pos hLeft, if_neg hRight, Nat.add_zero]
          exact h₀ hLeft
        exact (Finset.card_le_card hSub).trans (h.trans (by decide))
    · have h : S.card ≤ 6 := by
        change S.card = _ at hCard
        rw [hCard, if_neg hLeft, Nat.zero_add]
        split_ifs with hRight
        · exact h₁ hRight
        · decide
      exact (Finset.card_le_card hSub).trans (h.trans (by decide))

private theorem revealedCovers_of_coversLayer {q : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (keep : Fin 2 → Bool) (owners : Fin q → Owner) (target : Fin 2 → Owner)
    (fresh : Fin 2 → LeafRank) (xs : Fin q → LeafRank)
    (hc : coversLayer digits (fun a => (owners a).val) (fun i => (target i).val) xs fresh) :
    revealedCovers digits keep owners target fresh (fun a => revealPair keep owners target fresh a (xs a)) := by
  intro i hi
  have ho (a : Fin q) : pairProjection i (observePair owners target fresh a (xs a)) =
      observeAt owners (target i) (fresh i) a (xs a) := by
    fin_cases i <;> simp [pairProjection, observePair]
  simp only [revealPair, pairProjection_reveal, keepHit, hi, ↓reduceIte, ho]
  apply (coversObservation_iff digits owners (target i) (fresh i) xs).mpr
  intro j
  obtain ⟨a, ha, hr⟩ := hc i j
  exact ⟨a, Fin.ext ha, hr⟩

/-- Conditioning on the recorded coverage classes and on all successor
    hits gives an upper bound after dropping tests in saturated owners. -/
theorem pair_revealed_step_le {q : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (keep : Fin 2 → Bool) (owners : Fin q → Owner) (target : Fin 2 → Owner)
    (fresh : Fin 2 → LeafRank) (G : (Fin q → Owner) → ℚ) (hG : ∀ ys, 0 ≤ G ys) :
    productMean (fun _ : Fin q => uniformMass LeafRank) (fun xs =>
      if coversLayer digits (fun a => (owners a).val) (fun i => (target i).val) xs fresh then
        G (fun a => nextOwner (owners a) (xs a).1) else 0) ≤
    productMean (fun a => observationMass (uniformMass LeafRank) (revealPair keep owners target fresh a))
      (fun seen => if revealedCovers digits keep owners target fresh seen then
        productMean (revealPosterior keep owners target fresh seen) G else 0) := by
  classical
  let obs := revealPair keep owners target fresh
  let p (_ : Fin q) := uniformMass LeafRank
  let next (a : Fin q) (x : LeafRank) := nextOwner (owners a) x.1
  let cover (seen : Fin q → PairObservation) := revealedCovers digits keep owners target fresh seen
  refine (productMean_mono (p := p) (fun _ => uniformLeafRank_nonneg)
    (g := fun xs => if cover (fun a => obs a (xs a)) then G (fun a => next a (xs a)) else 0) ?_).trans ?_
  · intro xs
    split_ifs with h hc
    · exact le_rfl
    · exact (hc (revealedCovers_of_coversLayer digits keep owners target fresh xs h)).elim
    · exact hG _
    · exact le_rfl
  · rw [productMean_condition p (fun _ => uniformLeafRank_nonneg) obs]
    apply productMean_le_on_support (fun a => observationMass_nonneg uniformLeafRank_nonneg (obs a))
    intro seen _
    let m (a : Fin q) := conditionalMass (p a) (obs a) (seen a)
    have hn (a : Fin q) : ∀ x, 0 ≤ m a x := conditionalMass_nonneg uniformLeafRank_nonneg (obs a) _
    have hObs (xs : Fin q → LeafRank) (hx : ∀ a, 0 < m a (xs a)) : (fun a => obs a (xs a)) = seen := by
      funext a
      by_contra he
      have h := hx a
      simp only [m, conditionalMass, if_neg he, lt_irrefl] at h
    rw [show productMean m (fun xs => if cover (fun a => obs a (xs a)) then G (fun a => next a (xs a)) else 0) =
        productMean m (fun xs => if cover seen then G (fun a => next a (xs a)) else 0) from
      productMean_eq_on_support hn (fun xs hx => by rw [hObs xs hx])]
    change productMean m _ ≤ if cover seen then productMean (revealPosterior keep owners target fresh seen) G else 0
    by_cases h : cover seen
    · simp only [h, ↓reduceIte]
      exact (productMean_map_on m hn next G).le
    · simp [h, productMean]

set_option maxRecDepth 8192 in
/-- Apply a continuation bound after revealing the local coverage classes
    that are still used and recording hits at both successor owners. -/
theorem pair_revealed_continuation_le {q : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (keep : Fin 2 → Bool) (owners : Fin q → Owner) (target : Fin 2 → Owner)
    (fresh : Fin 2 → LeafRank) (G : (Fin q → Owner) → ℚ) (hG : ∀ ys, 0 ≤ G ys)
    (F : ℕ → ℕ → ℕ → ℚ)
    (hBound : ∀ (seen : Fin q → PairObservation)
      (hs : ∀ a, 0 < observationMass (uniformMass LeafRank) (revealPair keep owners target fresh a) (seen a)),
      revealedCovers digits keep owners target fresh seen →
      productMean (revealedPairLaw keep owners target fresh seen hs).mass G ≤
        F (pairActive seen 0).card (pairActive seen 1).card (recordedHot keep owners target seen).card) :
    productMean (fun _ : Fin q => uniformMass LeafRank) (fun xs =>
      if coversLayer digits (fun a => (owners a).val) (fun i => (target i).val) xs fresh then
        G (fun a => nextOwner (owners a) (xs a).1) else 0) ≤
    productMean (fun a => observationMass (uniformMass LeafRank) (revealPair keep owners target fresh a))
      (fun seen => if revealedCovers digits keep owners target fresh seen then
        F (pairActive seen 0).card (pairActive seen 1).card (recordedHot keep owners target seen).card else 0) := by
  refine (pair_revealed_step_le digits keep owners target fresh G hG).trans ?_
  apply productMean_le_on_support (fun a => observationMass_nonneg uniformLeafRank_nonneg (revealPair keep owners target fresh a))
  intro seen hs
  split_ifs with h
  · exact hBound seen hs h
  · exact le_rfl

private theorem pair_run_nonneg {q : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits) (r : ℕ)
    (owners : Fin q → ℕ) (target : Fin 2 → ℕ) : 0 ≤ run digits r owners target := by
  induction r generalizing owners target with
  | zero => simp [run]
  | succ r ih =>
    rw [run, productMean]
    apply Finset.sum_nonneg
    intro fresh _
    apply mul_nonneg (Finset.prod_nonneg fun _ _ => uniformLeafRank_nonneg _)
    unfold productMean
    apply Finset.sum_nonneg
    intro xs _
    apply mul_nonneg (Finset.prod_nonneg fun _ _ => uniformLeafRank_nonneg _)
    by_cases h : coversLayer digits owners target xs fresh <;>
      simp only [h, ↓reduceIte] <;> first | apply ih | exact le_rfl

/-- A successor-layer bound can be applied after revealing the coverage
    classes and successor hits, under any independent prior-owner law. -/
theorem pair_owner_run_succ_le {q r : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (p : Fin q → Owner → ℚ) (hp : ∀ a x, 0 ≤ p a x) (target : Fin 2 → Owner) (keep : Fin 2 → Bool)
    (F : (Fin q → Owner) → (Fin 2 → LeafRank) → ℕ → ℕ → ℕ → ℚ)
    (hBound : ∀ (owners : Fin q → Owner), (∀ a, 0 < p a (owners a)) →
      ∀ (fresh : Fin 2 → LeafRank) (seen : Fin q → PairObservation)
      (hs : ∀ a, 0 < observationMass (uniformMass LeafRank) (revealPair keep owners target fresh a) (seen a)),
      revealedCovers digits keep owners target fresh seen →
      productMean (revealedPairLaw keep owners target fresh seen hs).mass (fun ys =>
        run digits r (fun a => (ys a).val) (fun i => (nextOwner (target i) (fresh i).1).val)) ≤
        F owners fresh (pairActive seen 0).card (pairActive seen 1).card (recordedHot keep owners target seen).card) :
    productMean p (fun owners => run digits (r + 1) (fun a => (owners a).val) (fun i => (target i).val)) ≤
      productMean (fun _ : Fin 2 => uniformMass LeafRank) (fun fresh => productMean p (fun owners =>
        productMean (fun a => observationMass (uniformMass LeafRank) (revealPair keep owners target fresh a))
          (fun seen => if revealedCovers digits keep owners target fresh seen then
            F owners fresh (pairActive seen 0).card (pairActive seen 1).card (recordedHot keep owners target seen).card
            else 0))) := by
  simp only [run]
  rw [productMean_comm]
  apply productMean_mono (fun _ => uniformLeafRank_nonneg)
  intro fresh
  apply productMean_le_on_support hp
  intro owners hOwners
  exact pair_revealed_continuation_le digits keep owners target fresh
    (fun ys => run digits r (fun a => (ys a).val) (fun i => (nextOwner (target i) (fresh i).1).val))
    (fun ys => pair_run_nonneg digits r _ _) (F owners fresh) (hBound owners hOwners fresh)

end ShrincsGolfCandidate.Bgs4.Ext2899.D180
