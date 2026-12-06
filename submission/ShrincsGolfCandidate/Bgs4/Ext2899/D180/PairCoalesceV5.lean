import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairRevealV5

/-! When two targets enter one successor, their conditional owner law has
    the single-target cold marginal. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open Occ TransitionAverage
open ShrincsGolfCandidate.RhoB2.DeBruijn
open scoped BigOperators

private theorem observeAt_hit_eq {q : ℕ} (owners : Fin q → Owner) (target : Owner)
    (t : LeafRank) (a : Fin q) (x : LeafRank) :
    (observeAt owners target t a x).hit = decide (child (owners a).val x = nextOwner target t.1) := by
  have h := observe_isHit (decide (owners a = target)) (owners a).val target.val t.1 x
    (fun h => congrArg Fin.val (of_decide_eq_true h))
  have h' : (observeAt owners target t a x).hit = true ↔
      child (owners a).val x = (nextOwner target t.1).val := h
  by_cases he : child (owners a).val x = (nextOwner target t.1).val
  · have hb := h'.mpr he
    simp only [hb, he, decide_true]
  · have hb : (observeAt owners target t a x).hit = false := Bool.eq_false_of_not_eq_true (fun h => he (h'.mp h))
    simp only [hb, he, decide_false]

private theorem observeAt_outside {q : ℕ} (owners : Fin q → Owner) (target : Owner)
    (t : LeafRank) (a : Fin q) (x : LeafRank) (h : owners a ≠ target) :
    observeAt owners target t a x = .inr (observeAt owners target t a x).hit := by
  simp [observeAt, observe, h, Observation.hit]

private theorem observePair_coalesced_fibers {q : ℕ} (owners : Fin q → Owner)
    (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank) (a : Fin q)
    (hNext : nextOwner (target 0) (fresh 0).1 = nextOwner (target 1) (fresh 1).1) :
    ∃ i : Fin 2, ∀ x y : LeafRank,
      observePair owners target fresh a x = observePair owners target fresh a y ↔
        observeAt owners (target i) (fresh i) a x = observeAt owners (target i) (fresh i) a y := by
  let l := observeAt owners (target 0) (fresh 0) a
  let r := observeAt owners (target 1) (fresh 1) a
  have hh (x : LeafRank) : (l x).hit = (r x).hit := by
    rw [observeAt_hit_eq, observeAt_hit_eq, hNext]
  by_cases hr : owners a = target 1
  · by_cases hl : owners a = target 0
    · refine ⟨0, fun x y => ?_⟩
      have ht := hl.symm.trans hr
      have hf : (fresh 0).1 = (fresh 1).1 :=
        (OwnerTransition.next_eq_iff.mp (congrArg Fin.val hNext)).2
      have he (z : LeafRank) : l z = r z := by
        simp only [l, r, observeAt, ht, hf]
      change (l x, r x) = (l y, r y) ↔ l x = l y
      simp only [Prod.mk.injEq, ← he, and_self]
    · refine ⟨1, fun x y => ?_⟩
      change (l x, r x) = (l y, r y) ↔ r x = r y
      rw [Prod.mk.injEq]
      apply and_iff_right_of_imp
      intro he
      have h' (z : LeafRank) : l z = .inr (r z).hit :=
        (observeAt_outside _ _ _ a z hl).trans (congrArg Sum.inr (hh z))
      rw [h' x, h' y, he]
  · refine ⟨0, fun x y => ?_⟩
    change (l x, r x) = (l y, r y) ↔ l x = l y
    rw [Prod.mk.injEq]
    apply and_iff_left_of_imp
    intro he
    have h' (z : LeafRank) : r z = .inr (l z).hit :=
      (observeAt_outside _ _ _ a z hr).trans (congrArg Sum.inr (hh z).symm)
    rw [h' x, h' y, he]

/-- In the coalesced successor, even a previously recorded prior has
    a cold tag distribution after missing the common successor. -/
theorem pairCoalesced_cold_tag_le {q : ℕ} (owners : Fin q → Owner)
    (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank) (a : Fin q)
    (hNext : nextOwner (target 0) (fresh 0).1 = nextOwner (target 1) (fresh 1).1)
    (seen : Fin q → PairObservation)
    (hseen : 0 < observationMass (uniformMass LeafRank) (observePair owners target fresh a) (seen a))
    (hCold : ∀ i, a ∉ pairActive seen i) :
    (∑ y : Owner, if OwnerTransition.tag y.val = OwnerTransition.tag (nextOwner (target 0) (fresh 0).1).val
      then pairPosterior owners target fresh seen a y else 0) ≤ 1 / 4 := by
  obtain ⟨i, hi⟩ := observePair_coalesced_fibers owners target fresh a hNext
  have hex : ∃ z, observePair owners target fresh a z = seen a := by
    by_contra hn
    have hz : observationMass (uniformMass LeafRank) (observePair owners target fresh a) (seen a) = 0 := by
      unfold observationMass
      exact Finset.sum_eq_zero fun x _ => if_neg (fun hx => hn ⟨x, hx⟩)
    exact (ne_of_gt hseen) hz
  obtain ⟨z, hz⟩ := hex
  let b := observeAt owners (target i) (fresh i) a z
  have hb (x : LeafRank) : observePair owners target fresh a x = seen a ↔
      observeAt owners (target i) (fresh i) a x = b := by rw [← hz]; exact hi x z
  have hm : observationMass (uniformMass LeafRank) (observePair owners target fresh a) (seen a) =
      observationMass (uniformMass LeafRank) (observeAt owners (target i) (fresh i) a) b := by
    simp only [observationMass, hb]
  have hc (x : LeafRank) : conditionalMass (uniformMass LeafRank) (observePair owners target fresh a) (seen a) x =
      conditionalMass (uniformMass LeafRank) (observeAt owners (target i) (fresh i) a) b x := by
    simp only [conditionalMass, hb, hm]
  have hMiss : b.hit = false := by
    have he : b = pairProjection i (seen a) := by
      rw [← hz]
      fin_cases i <;> simp [b, pairProjection, observePair]
    rw [he]
    simpa only [pairActive, observedHits, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] using hCold i
  have hiNext : nextOwner (target i) (fresh i).1 = nextOwner (target 0) (fresh 0).1 := by
    fin_cases i
    · rfl
    · exact hNext.symm
  rw [← hiNext]
  simp only [pairPosterior, observationMass_event, hc]
  exact conditional_cold_tag_le (decide (owners a = target i)) (owners a).val (target i).val
    (fresh i).1 b hMiss (hm ▸ hseen)

/-- There are no hot priors to retain when the two successors coincide. -/
noncomputable def pairCoalescedLaw {q : ℕ} (owners : Fin q → Owner)
    (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank)
    (hNext : nextOwner (target 0) (fresh 0).1 = nextOwner (target 1) (fresh 1).1)
    (seen : Fin q → PairObservation)
    (hseen : ∀ a, 0 < observationMass (uniformMass LeafRank) (observePair owners target fresh a) (seen a)) :
    OwnerLaw q (nextOwner (target 0) (fresh 0).1) where
  active := pairActive seen 0
  mass := pairPosterior owners target fresh seen
  mass_nonneg := pairPosterior_nonneg owners target fresh seen
  mass_sum a := pairPosterior_total owners target fresh seen a (hseen a)
  support a y hy := by
    rw [pairPosterior_support owners target fresh a seen y hy 0]
    simp [pairActive, observedHits]
  tag_bound a ha := by
    have hex : ∃ z, observePair owners target fresh a z = seen a := by
      by_contra hn
      have hz : observationMass (uniformMass LeafRank) (observePair owners target fresh a) (seen a) = 0 := by
        unfold observationMass
        exact Finset.sum_eq_zero fun x _ => if_neg (fun hx => hn ⟨x, hx⟩)
      exact (ne_of_gt (hseen a)) hz
    obtain ⟨z, hz⟩ := hex
    have hi (i : Fin 2) : nextOwner (target i) (fresh i).1 = nextOwner (target 0) (fresh 0).1 := by
      fin_cases i
      · rfl
      · exact hNext.symm
    have hout (i : Fin 2) : a ∉ pairActive seen i := by
      intro he
      apply ha
      simp only [pairActive, observedHits, Finset.mem_filter, Finset.mem_univ, true_and, ← hz, pairProjection_hit] at he ⊢
      exact he.trans (hi i)
    exact pairCoalesced_cold_tag_le owners target fresh a hNext seen (hseen a) hout

private theorem revealPair_coalesced_fibers {q : ℕ} (keep : Fin 2 → Bool) (owners : Fin q → Owner)
    (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank) (a : Fin q)
    (hNext : nextOwner (target 0) (fresh 0).1 = nextOwner (target 1) (fresh 1).1) :
    ∃ i : Fin 2, ∀ x y : LeafRank,
      revealPair keep owners target fresh a x = revealPair keep owners target fresh a y ↔
        pairProjection i (revealPair keep owners target fresh a x) =
          pairProjection i (revealPair keep owners target fresh a y) := by
  let recorded (i : Fin 2) := keep i && decide (owners a = target i)
  let z (x : LeafRank) := revealPair keep owners target fresh a x
  let obs (i : Fin 2) (x : LeafRank) := pairProjection i (z x)
  have ho (i : Fin 2) (x : LeafRank) :
      obs i x = observe (recorded i) (owners a).val (target i).val (fresh i).1 x :=
    revealPair_projection_eq keep owners target fresh a x i
  have hPair (x y : LeafRank) : z x = z y ↔ obs 0 x = obs 0 y ∧ obs 1 x = obs 1 y := by
    simp [obs, pairProjection, Prod.ext_iff]
  have hHit (x : LeafRank) : (obs 0 x).hit = (obs 1 x).hit := by
    apply Bool.eq_iff_iff.mpr
    simp only [obs, z, revealPair_hit, hNext]
  have hUnrecorded (i : Fin 2) (hi : recorded i = false) (x : LeafRank) :
      obs i x = .inr (obs i x).hit := by
    rw [ho]
    simp [observe, hi, Observation.hit]
  by_cases hr : recorded 1 = true
  · by_cases hl : recorded 0 = true
    · refine ⟨0, fun x y => ?_⟩
      have hA (i : Fin 2) (hi : recorded i = true) : owners a = target i := by
        simp only [recorded, Bool.and_eq_true, decide_eq_true_eq] at hi
        exact hi.2
      have hT := (hA 0 hl).symm.trans (hA 1 hr)
      have hL := (OwnerTransition.next_eq_iff.mp (congrArg Fin.val hNext)).2
      have he (v : LeafRank) : obs 0 v = obs 1 v := by rw [ho, ho, hl, hr, hT, hL]
      change z x = z y ↔ obs 0 x = obs 0 y
      rw [hPair, ← he x, ← he y, and_self]
    · refine ⟨1, fun x y => ?_⟩
      have h' (v : LeafRank) : obs 0 v = .inr (obs 1 v).hit :=
        (hUnrecorded 0 (Bool.eq_false_of_not_eq_true hl) v).trans (congrArg Sum.inr (hHit v))
      change z x = z y ↔ obs 1 x = obs 1 y
      rw [hPair]
      exact and_iff_right_of_imp fun he => by rw [h' x, h' y, he]
  · refine ⟨0, fun x y => ?_⟩
    have h' (v : LeafRank) : obs 1 v = .inr (obs 0 v).hit :=
      (hUnrecorded 1 (Bool.eq_false_of_not_eq_true hr) v).trans (congrArg Sum.inr (hHit v).symm)
    change z x = z y ↔ obs 0 x = obs 0 y
    rw [hPair]
    exact and_iff_left_of_imp fun he => by rw [h' x, h' y, he]

/-- After two successor owners coincide, a prior that missed them has
    cold tag mass even if its local observation was retained. -/
theorem revealed_coalesced_cold_tag_le {q : ℕ} (keep : Fin 2 → Bool) (owners : Fin q → Owner)
    (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank) (a : Fin q)
    (hNext : nextOwner (target 0) (fresh 0).1 = nextOwner (target 1) (fresh 1).1)
    (seen : Fin q → PairObservation)
    (hseen : 0 < observationMass (uniformMass LeafRank) (revealPair keep owners target fresh a) (seen a))
    (hCold : ∀ i, a ∉ pairActive seen i) :
    (∑ y : Owner, if OwnerTransition.tag y.val = OwnerTransition.tag (nextOwner (target 0) (fresh 0).1).val
      then revealPosterior keep owners target fresh seen a y else 0) ≤ 1 / 4 := by
  obtain ⟨i, hi⟩ := revealPair_coalesced_fibers keep owners target fresh a hNext
  have hex : ∃ z, revealPair keep owners target fresh a z = seen a := by
    by_contra hn
    have hz : observationMass (uniformMass LeafRank) (revealPair keep owners target fresh a) (seen a) = 0 := by
      unfold observationMass
      exact Finset.sum_eq_zero fun x _ => if_neg (fun hx => hn ⟨x, hx⟩)
    exact (ne_of_gt hseen) hz
  obtain ⟨z, hz⟩ := hex
  let record := keep i && decide (owners a = target i)
  let obs := observe record (owners a).val (target i).val (fresh i).1
  let b := pairProjection i (seen a)
  have hb (x : LeafRank) : revealPair keep owners target fresh a x = seen a ↔ obs x = b := by
    change _ ↔ obs x = pairProjection i (seen a)
    rw [← hz, hi, revealPair_projection_eq, revealPair_projection_eq]
  have hm : observationMass (uniformMass LeafRank) (revealPair keep owners target fresh a) (seen a) =
      observationMass (uniformMass LeafRank) obs b := by
    simp only [observationMass, hb]
  have hc (x : LeafRank) : conditionalMass (uniformMass LeafRank) (revealPair keep owners target fresh a) (seen a) x =
      conditionalMass (uniformMass LeafRank) obs b x := by
    simp only [conditionalMass, hb, hm]
  have hMiss : b.hit = false := by
    simpa only [b, pairActive, observedHits, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] using hCold i
  have hiNext : nextOwner (target i) (fresh i).1 = nextOwner (target 0) (fresh 0).1 := by
    fin_cases i
    · rfl
    · exact hNext.symm
  rw [← hiNext]
  simp only [revealPosterior, observationMass_event, hc]
  exact conditional_cold_tag_le record (owners a).val (target i).val
    (fresh i).1 b hMiss (hm ▸ hseen)

set_option maxRecDepth 8192 in
/-- Restrict the posterior from a coalesced successor to its common
    owner and a single active set. -/
noncomputable def revealedCoalescedLaw {q : ℕ} (keep : Fin 2 → Bool) (owners : Fin q → Owner)
    (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank)
    (hNext : nextOwner (target 0) (fresh 0).1 = nextOwner (target 1) (fresh 1).1)
    (seen : Fin q → PairObservation)
    (hseen : ∀ a, 0 < observationMass (uniformMass LeafRank) (revealPair keep owners target fresh a) (seen a)) :
    OwnerLaw q (nextOwner (target 0) (fresh 0).1) := by
  let law := revealedPairLaw keep owners target fresh seen hseen
  refine {
    active := law.active 0
    mass := law.mass
    mass_nonneg := law.mass_nonneg
    mass_sum := law.mass_total
    support := fun a y hy => law.support a y hy 0
    tag_bound := ?_ }
  intro a ha
  have he : law.active 0 = law.active 1 := law.active_eq_of_target_eq hNext
  have hout (i : Fin 2) : a ∉ pairActive seen i := by
    fin_cases i
    · exact ha
    · change a ∉ law.active 1
      rwa [← he]
  change (∑ y : Owner, if OwnerTransition.tag y.val = OwnerTransition.tag (nextOwner (target 0) (fresh 0).1).val
    then revealPosterior keep owners target fresh seen a y else 0) ≤ 1 / 4
  exact revealed_coalesced_cold_tag_le keep owners target fresh a hNext seen (hseen a) hout

end ShrincsGolfCandidate.Bgs4.Ext2899.D180
