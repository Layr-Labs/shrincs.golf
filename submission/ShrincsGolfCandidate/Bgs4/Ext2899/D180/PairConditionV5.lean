import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairObservationsV5

/-! Conditional reduction of the exact two-target recurrence. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open Occ TransitionAverage
open ShrincsGolfCandidate.RhoB2.DeBruijn
open scoped BigOperators

noncomputable def pairPosterior {q : ℕ} (owners : Fin q → Owner)
    (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank)
    (seen : Fin q → PairObservation) (a : Fin q) (y : Owner) : ℚ :=
  observationMass (conditionalMass (uniformMass LeafRank) (observePair owners target fresh a) (seen a))
    (fun x => nextOwner (owners a) x.1) y

theorem pairPosterior_nonneg {q : ℕ} (owners : Fin q → Owner)
    (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank)
    (seen : Fin q → PairObservation) (a : Fin q) (y : Owner) :
    0 ≤ pairPosterior owners target fresh seen a y :=
  observationMass_nonneg (conditionalMass_nonneg uniformLeafRank_nonneg _ _) _ _

theorem pairPosterior_total {q : ℕ} (owners : Fin q → Owner)
    (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank)
    (seen : Fin q → PairObservation) (a : Fin q)
    (h : 0 < observationMass (uniformMass LeafRank) (observePair owners target fresh a) (seen a)) :
    ∑ y, pairPosterior owners target fresh seen a y = 1 := by
  simp only [pairPosterior, observationMass_sum]
  exact conditionalMass_sum uniformLeafRank_nonneg _ _ h

theorem pairPosterior_cold_tag_le {q : ℕ} (owners : Fin q → Owner)
    (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank) (a : Fin q)
    (seen : Fin q → PairObservation) (hc : seen a = (.inr false, .inr false))
    (hl : owners a ≠ target 0) (hr : owners a ≠ target 1) (i : Fin 2) :
    (∑ y : Owner, if OwnerTransition.tag y.val =
        OwnerTransition.tag (nextOwner (target i) (fresh i).1).val
      then pairPosterior owners target fresh seen a y else 0) ≤ 8 / 31 := by
  simp only [pairPosterior, hc, observationMass_event]
  exact observePair_cold_tag_le owners target fresh a hl hr i

def pairProjection (i : Fin 2) (seen : PairObservation) : Observation :=
  if i = 0 then seen.1 else seen.2

theorem pairProjection_hit {q : ℕ} (owners : Fin q → Owner)
    (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank) (a : Fin q) (x : LeafRank) (i : Fin 2) :
    (pairProjection i (observePair owners target fresh a x)).hit = true ↔
      nextOwner (owners a) x.1 = nextOwner (target i) (fresh i).1 := by
  have ho : pairProjection i (observePair owners target fresh a x) = observeAt owners (target i) (fresh i) a x := by
    fin_cases i <;> simp [pairProjection, observePair]
  rw [ho, observeAt, observe_isHit]
  · exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  · exact fun h => congrArg Fin.val (of_decide_eq_true h)

theorem observedPosterior_support (p : LeafRank → ℚ) (obs : LeafRank → PairObservation)
    (priorNext : LeafRank → Owner) (targetNext : Fin 2 → Owner)
    (hHit : ∀ i x, (pairProjection i (obs x)).hit = true ↔ priorNext x = targetNext i)
    (seen : PairObservation) (y : Owner)
    (hy : 0 < observationMass (conditionalMass p obs seen) priorNext y) (i : Fin 2) :
    y = targetNext i ↔ (pairProjection i seen).hit = true := by
  classical
  by_contra hn
  have hz : observationMass (conditionalMass p obs seen) priorNext y = 0 := by
    unfold observationMass
    refine Finset.sum_eq_zero fun x _ => ?_
    unfold conditionalMass
    split_ifs with hnext hseen
    · exfalso
      apply hn
      rw [← hseen, hHit, hnext]
    · rfl
    · rfl
  rw [hz] at hy
  exact (lt_irrefl _ hy)

theorem pairPosterior_support {q : ℕ} (owners : Fin q → Owner)
    (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank) (a : Fin q)
    (seen : Fin q → PairObservation) (y : Owner)
    (hy : 0 < pairPosterior owners target fresh seen a y) (i : Fin 2) :
    y = nextOwner (target i) (fresh i).1 ↔ (pairProjection i (seen a)).hit = true :=
  observedPosterior_support _ _ _ _ (fun j x => pairProjection_hit owners target fresh a x j) _ _ hy i

/-- Revealing one observation per prior keeps the successor-owner posterior
    independent. The observation also determines whether both targets were covered. -/
theorem pair_conditional_step_eq {q r : ℕ}
    (digits : Fin BGS_NK → Codebook.BgsDigits) (owners : Fin q → Owner)
    (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank) :
    productMean (fun _ : Fin q => uniformMass LeafRank) (fun priors =>
      if coversLayer digits (fun a => (owners a).val) (fun t => (target t).val) priors fresh then
        run digits r (fun a => child (owners a).val (priors a)) (fun t => child (target t).val (fresh t))
      else 0) =
    productMean (fun a => observationMass (uniformMass LeafRank) (observePair owners target fresh a)) (fun seen =>
      if pairObservationCovers digits owners target fresh seen then
        productMean (pairPosterior owners target fresh seen) (fun ys =>
          run digits r (fun a => (ys a).val) (fun t => (nextOwner (target t) (fresh t).1).val)) else 0) := by
  classical
  let obs := observePair owners target fresh
  let p (_ : Fin q) := uniformMass LeafRank
  let m (seen : Fin q → PairObservation) (a : Fin q) := conditionalMass (p a) (obs a) (seen a)
  let cover (seen : Fin q → PairObservation) := pairObservationCovers digits owners target fresh seen
  let cont (ys : Fin q → Owner) :=
    run digits r (fun a => (ys a).val) (fun t => (nextOwner (target t) (fresh t).1).val)
  let next (a : Fin q) (x : LeafRank) := nextOwner (owners a) x.1
  let layer (xs : Fin q → LeafRank) :=
    if coversLayer digits (fun a => (owners a).val) (fun t => (target t).val) xs fresh
    then cont (fun a => next a (xs a)) else 0
  change productMean p layer = _
  rw [productMean_condition p (fun _ => uniformLeafRank_nonneg) obs layer]
  apply productMean_eq_on_support (fun a => observationMass_nonneg uniformLeafRank_nonneg (obs a))
  intro seen _
  have hn : ∀ a x, 0 ≤ m seen a x := fun a => conditionalMass_nonneg uniformLeafRank_nonneg (obs a) _
  have hs : ∀ xs : Fin q → LeafRank, (∀ a, 0 < m seen a (xs a)) → (fun a => obs a (xs a)) = seen := by
    intro xs hx
    funext a
    by_contra he
    have h := hx a
    simp only [m, conditionalMass, if_neg he, lt_irrefl] at h
  have he : productMean (m seen) layer = productMean (m seen)
      (fun xs => if cover seen then cont (fun a => next a (xs a)) else 0) := by
    refine productMean_eq_on_support hn fun xs hx => ?_
    have h := (pairObservationCovers_iff digits owners target fresh xs).symm.trans
      (Iff.of_eq (congrArg cover (hs xs hx)))
    simp only [layer, h]
  change productMean (m seen) layer =
    if cover seen then productMean (pairPosterior owners target fresh seen) cont else 0
  rw [he]
  by_cases hc : cover seen
  · simp only [hc, if_true]
    exact productMean_map_on (m seen) hn next cont
  · simp [hc, productMean]

end ShrincsGolfCandidate.Bgs4.Ext2899.D180
