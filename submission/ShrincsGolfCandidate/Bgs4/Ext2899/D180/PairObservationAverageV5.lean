import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairRevealV5

/-! Averaging the successor tag classes in an observed pair layer. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open Occ TransitionAverage
open ShrincsGolfCandidate.RhoB2.DeBruijn
open scoped BigOperators
set_option maxRecDepth 8192

noncomputable def pairStageMean {q : ℕ} (f : PairStage q → ℚ) : ℚ :=
  productMean (fun _ : Fin 2 => uniformMass LeafRank) (fun fresh =>
    productMean (fun _ : Fin q => uniformMass LeafRank) (fun xs => f (fresh, xs)))

theorem pairStageMean_eq {q : ℕ} (f : PairStage q → ℚ) :
    pairStageMean f = (Fintype.card (PairStage q) : ℚ)⁻¹ * ∑ z, f z := by
  unfold pairStageMean
  simp only [uniformMass_vec, uniformMass, Finset.mul_sum, Fintype.card_prod, Nat.cast_mul, mul_inv,
    ← mul_assoc, Fintype.sum_prod_type]

set_option maxHeartbeats 800000 in
/-- The probability of equal successor tags can be bounded after recording
    coverage classes and hits. A common successor keeps its single count. -/
theorem pair_observed_mean_le {q : ℕ} (keep : Fin 2 → Bool) (owners : Fin q → Owner)
    (target : Fin 2 → Owner)
    (weight shared aligned separate : (Fin q → PairObservation) → (Fin 2 → Fin BGS_NK) → ℚ)
    (hWeight : ∀ seen ranks, 0 ≤ weight seen ranks) :
    let seen (z : PairStage q) (a : Fin q) := revealPair keep owners target z.1 a (z.2 a)
    let ranks (z : PairStage q) (i : Fin 2) := (z.1 i).2
    let distinct (z : PairStage q) := nextOwner (target 0) (z.1 0).1 ≠ nextOwner (target 1) (z.1 1).1
    pairStageMean (fun z => weight (seen z) (ranks z) *
      (if distinct z then
        if leafTag (z.1 0).1 = leafTag (z.1 1).1 then aligned (seen z) (ranks z) else separate (seen z) (ranks z)
       else shared (seen z) (ranks z))) ≤
    pairStageMean (fun z => weight (seen z) (ranks z) *
      (if distinct z then max (separate (seen z) (ranks z))
        ((aligned (seen z) (ranks z) + 3 * separate (seen z) (ranks z)) / 4)
       else shared (seen z) (ranks z))) := by
  classical
  let seen (z : PairStage q) (a : Fin q) := revealPair keep owners target z.1 a (z.2 a)
  let ranks (z : PairStage q) (i : Fin 2) := (z.1 i).2
  let distinct (z : PairStage q) := nextOwner (target 0) (z.1 0).1 ≠ nextOwner (target 1) (z.1 1).1
  let W (z : PairStage q) := weight (seen z) (ranks z)
  let M (z : PairStage q) := if distinct z then W z else 0
  let D (z : PairStage q) := if leafTag (z.1 0).1 = leafTag (z.1 1).1 then aligned (seen z) (ranks z)
    else separate (seen z) (ranks z)
  let U (z : PairStage q) := max (separate (seen z) (ranks z)) ((aligned (seen z) (ranks z) + 3 * separate (seen z) (ranks z)) / 4)
  let S (z : PairStage q) := if distinct z then 0 else W z * shared (seen z) (ranks z)
  have he (f : PairStage q → ℚ) (z : PairStage q) :
      W z * (if distinct z then f z else shared (seen z) (ranks z)) = M z * f z + S z := by
    simp only [M, S]
    split_ifs <;> simp only [add_zero, zero_mul, zero_add]
  change pairStageMean (fun z => W z * (if distinct z then D z else shared (seen z) (ranks z))) ≤
    pairStageMean (fun z => W z * (if distinct z then U z else shared (seen z) (ranks z)))
  simp only [he, pairStageMean_eq, Finset.sum_add_distrib]
  have h := revealed_distinct_successor_mean_le keep owners target weight aligned separate hWeight
  exact mul_le_mul_of_nonneg_left (add_le_add h (le_refl _)) (inv_nonneg.mpr (Nat.cast_nonneg _))

def distinctNext (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank) : Prop :=
  nextOwner (target 0) (fresh 0).1 ≠ nextOwner (target 1) (fresh 1).1

instance (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank) : Decidable (distinctNext target fresh) :=
  inferInstanceAs (Decidable (_ ≠ _))

def observedPairValue (shared : ℕ → ℚ) (two : ℕ → ℕ → ℕ → ℚ)
    (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank) (left right hot : ℕ) : ℚ :=
  if distinctNext target fresh then two left right hot else shared left

theorem pairStageMean_owner_comm {q : ℕ} (p : Fin q → Owner → ℚ)
    (f : (Fin 2 → LeafRank) → (Fin q → Owner × LeafRank) → ℚ) :
    productMean p (fun owners => pairStageMean (fun z => f z.1 (fun a => (owners a, z.2 a)))) =
      productMean (fun _ : Fin 2 => uniformMass LeafRank) (fun fresh =>
        productMean (fun a (z : Owner × LeafRank) => p a z.1 * uniformMass LeafRank z.2) (f fresh)) := by
  unfold pairStageMean
  rw [productMean_comm]
  congr 1
  funext fresh
  exact productMean_product p (fun _ => uniformMass LeafRank) (f fresh)

set_option maxHeartbeats 800000 in
/-- Transfer a bound on the posterior continuations to a bound involving
    only successor counts, with the distinct tag classes averaged. -/
theorem pair_owner_run_mixed_le {q r : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (p : Fin q → Owner → ℚ) (hp : ∀ a x, 0 ≤ p a x) (target : Fin 2 → Owner) (keep : Fin 2 → Bool)
    (shared : ℕ → ℚ) (aligned separate : ℕ → ℕ → ℕ → ℚ)
    (hBound : ∀ (owners : Fin q → Owner), (∀ a, 0 < p a (owners a)) →
      ∀ (fresh : Fin 2 → LeafRank) (seen : Fin q → PairObservation)
      (hs : ∀ a, 0 < observationMass (uniformMass LeafRank) (revealPair keep owners target fresh a) (seen a)),
      revealedCovers digits keep owners target fresh seen →
      productMean (revealedPairLaw keep owners target fresh seen hs).mass (fun ys =>
        run digits r (fun a => (ys a).val) (fun i => (nextOwner (target i) (fresh i).1).val)) ≤
        observedPairValue shared (if leafTag (fresh 0).1 = leafTag (fresh 1).1 then aligned else separate) target fresh
          (pairActive seen 0).card (pairActive seen 1).card (recordedHot keep owners target seen).card) :
    let mix (l r h : ℕ) := max (separate l r h) ((aligned l r h + 3 * separate l r h) / 4)
    productMean p (fun owners => run digits (r + 1) (fun a => (owners a).val) (fun i => (target i).val)) ≤
      productMean p (fun owners => pairStageMean (fun z =>
        let seen := fun a => revealPair keep owners target z.1 a (z.2 a)
        if revealedCovers digits keep owners target z.1 seen then
          observedPairValue shared mix target z.1 (pairActive seen 0).card (pairActive seen 1).card
            (recordedHot keep owners target seen).card else 0)) := by
  classical
  let F (_ : Fin q → Owner) (fresh : Fin 2 → LeafRank) :=
    observedPairValue shared (if leafTag (fresh 0).1 = leafTag (fresh 1).1 then aligned else separate) target fresh
  have h := pair_owner_run_succ_le digits p hp target keep F hBound
  refine h.trans ?_
  rw [productMean_comm]
  apply productMean_mono hp
  intro owners
  let obs (fresh : Fin 2 → LeafRank) (a : Fin q) := revealPair keep owners target fresh a
  let expr (fresh : Fin 2 → LeafRank) (seen : Fin q → PairObservation) :=
    if revealedCovers digits keep owners target fresh seen then
      F owners fresh (pairActive seen 0).card (pairActive seen 1).card (recordedHot keep owners target seen).card else 0
  change productMean (fun _ : Fin 2 => uniformMass LeafRank) (fun fresh =>
    productMean (fun a => observationMass (uniformMass LeafRank) (obs fresh a)) (expr fresh)) ≤ _
  have hMap (fresh : Fin 2 → LeafRank) :
      productMean (fun a => observationMass (uniformMass LeafRank) (obs fresh a)) (expr fresh) =
        productMean (fun _ : Fin q => uniformMass LeafRank) (fun xs => expr fresh (fun a => obs fresh a (xs a))) :=
    (productMean_map_on (fun _ : Fin q => uniformMass LeafRank) (fun _ => uniformLeafRank_nonneg) (obs fresh) (expr fresh)).symm
  simp only [hMap]
  change pairStageMean (fun z => expr z.1 (fun a => obs z.1 a (z.2 a))) ≤ _
  let W (seen : Fin q → PairObservation) (k : Fin 2 → Fin BGS_NK) : ℚ :=
    if revealedCovers digits keep owners target (fun i => (0, k i)) seen then 1 else 0
  let S (seen : Fin q → PairObservation) (_ : Fin 2 → Fin BGS_NK) := shared (pairActive seen 0).card
  let A (seen : Fin q → PairObservation) (_ : Fin 2 → Fin BGS_NK) :=
    aligned (pairActive seen 0).card (pairActive seen 1).card (recordedHot keep owners target seen).card
  let B (seen : Fin q → PairObservation) (_ : Fin 2 → Fin BGS_NK) :=
    separate (pairActive seen 0).card (pairActive seen 1).card (recordedHot keep owners target seen).card
  let rnk (z : PairStage q) (i : Fin 2) := (z.1 i).2
  let seen (z : PairStage q) (a : Fin q) := obs z.1 a (z.2 a)
  have hW (fresh : Fin 2 → LeafRank) (seen : Fin q → PairObservation) :
      (if revealedCovers digits keep owners target fresh seen then (1 : ℚ) else 0) = W seen (fun i => (fresh i).2) := rfl
  have htag := pair_observed_mean_le keep owners target W S A B (fun s r => by unfold W; split_ifs <;> norm_num)
  have hL (z : PairStage q) : expr z.1 (seen z) = W (seen z) (rnk z) *
      (if distinctNext target z.1 then
        if leafTag (z.1 0).1 = leafTag (z.1 1).1 then A (seen z) (rnk z) else B (seen z) (rnk z)
       else S (seen z) (rnk z)) := by
    rw [← hW z.1 (seen z)]
    simp only [expr, F, observedPairValue, A, B, S]
    split_ifs <;> simp only [one_mul, zero_mul]
  have hR (z : PairStage q) : (if revealedCovers digits keep owners target z.1 (seen z) then
      observedPairValue shared (fun l r h => max (separate l r h) ((aligned l r h + 3 * separate l r h) / 4)) target z.1
        (pairActive (seen z) 0).card (pairActive (seen z) 1).card (recordedHot keep owners target (seen z)).card else 0) =
      W (seen z) (rnk z) * (if distinctNext target z.1 then max (B (seen z) (rnk z))
        ((A (seen z) (rnk z) + 3 * B (seen z) (rnk z)) / 4) else S (seen z) (rnk z)) := by
    rw [← hW z.1 (seen z)]
    simp only [observedPairValue, A, B, S]
    split_ifs <;> simp only [one_mul, zero_mul]
  change pairStageMean (fun z => expr z.1 (seen z)) ≤ pairStageMean (fun z =>
    if revealedCovers digits keep owners target z.1 (seen z) then
      observedPairValue shared (fun l r h => max (separate l r h) ((aligned l r h + 3 * separate l r h) / 4)) target z.1
        (pairActive (seen z) 0).card (pairActive (seen z) 1).card (recordedHot keep owners target (seen z)).card else 0)
  simp only [hL, hR]
  exact htag

def pairHitCount {q : ℕ} (target : Owner) (leaf : Fin 32) (xs : Fin q → Owner × LeafRank) : ℕ :=
  ∑ a, if nextOwner (xs a).1 (xs a).2.1 = nextOwner target leaf then 1 else 0

noncomputable def maskedActualValue {q : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (keep : Fin 2 → Bool) (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank)
    (g : ℕ → ℚ) (f : ℕ → ℕ → ℕ → ℚ) (xs : Fin q → Owner × LeafRank) : ℚ := by
  classical
  let owners (a : Fin q) := (xs a).1
  let leaves (a : Fin q) := (xs a).2
  let S := retainedPriors keep owners target
  let hits (i : Fin 2) := ∑ a : {a // a ∈ S},
    if nextOwner (owners a.val) (leaves a.val).1 = nextOwner (target i) (fresh i).1 then (1 : ℕ) else 0
  exact if ∀ i, keep i = true → coversOne digits owners (target i) (fresh i) leaves then
    observedPairValue g f target fresh (pairHitCount (target 0) (fresh 0).1 xs)
      (pairHitCount (target 1) (fresh 1).1 xs) (S.card - (hits 0 + hits 1))
    else 0

theorem maskedActualValue_eq {q : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (keep : Fin 2 → Bool) (target : Fin 2 → Owner) (fresh : Fin 2 → LeafRank)
    (g : ℕ → ℚ) (f : ℕ → ℕ → ℕ → ℚ) (xs : Fin q → Owner × LeafRank) :
    let owners (a : Fin q) := (xs a).1
    let seen (a : Fin q) := revealPair keep owners target fresh a (xs a).2
    maskedActualValue digits keep target fresh g f xs =
      if revealedCovers digits keep owners target fresh seen then
        observedPairValue g f target fresh (pairActive seen 0).card (pairActive seen 1).card
          (recordedHot keep owners target seen).card else 0 := by
  classical
  let owners (a : Fin q) := (xs a).1
  let samp (a : Fin q) := (xs a).2
  let seen (a : Fin q) := revealPair keep owners target fresh a (samp a)
  have hCover := revealedCovers_actual_iff digits keep owners target fresh samp
  by_cases hc : revealedCovers digits keep owners target fresh seen
  · have hc' : ∀ i, keep i = true → coversOne digits owners (target i) (fresh i) samp := hCover.mp hc
    change maskedActualValue digits keep target fresh g f xs = (if _ then _ else _)
    rw [if_pos hc]
    simp only [maskedActualValue, if_pos hc', pairActive_card_of_reveal, pairHitCount, owners, samp, seen]
    by_cases h : distinctNext target fresh
    · have hHot := recordedHot_card_of_reveal keep owners target fresh samp h
      simp only [observedPairValue, if_pos h]
      exact congrArg (f _ _) hHot.symm
    · simp only [observedPairValue, if_neg h]
  · have hc' : ¬ ∀ i, keep i = true → coversOne digits owners (target i) (fresh i) samp :=
      fun h => hc (hCover.mpr h)
    change maskedActualValue digits keep target fresh g f xs = (if _ then _ else _)
    unfold maskedActualValue
    rw [if_neg hc', if_neg hc]

set_option maxHeartbeats 800000 in
/-- The observed-layer reduction can be evaluated from the independent
    owner and leaf-rank draws and their exact successor counts. -/
theorem pair_owner_run_mixed_joint_le {q r : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (p : Fin q → Owner → ℚ) (hp : ∀ a x, 0 ≤ p a x) (target : Fin 2 → Owner) (keep : Fin 2 → Bool)
    (shared : ℕ → ℚ) (aligned separate : ℕ → ℕ → ℕ → ℚ)
    (hBound : ∀ (owners : Fin q → Owner), (∀ a, 0 < p a (owners a)) →
      ∀ (fresh : Fin 2 → LeafRank) (seen : Fin q → PairObservation)
      (hs : ∀ a, 0 < observationMass (uniformMass LeafRank) (revealPair keep owners target fresh a) (seen a)),
      revealedCovers digits keep owners target fresh seen →
      productMean (revealedPairLaw keep owners target fresh seen hs).mass (fun ys =>
        run digits r (fun a => (ys a).val) (fun i => (nextOwner (target i) (fresh i).1).val)) ≤
        observedPairValue shared (if leafTag (fresh 0).1 = leafTag (fresh 1).1 then aligned else separate) target fresh
          (pairActive seen 0).card (pairActive seen 1).card (recordedHot keep owners target seen).card) :
    let mix (l r h : ℕ) := max (separate l r h) ((aligned l r h + 3 * separate l r h) / 4)
    productMean p (fun owners => run digits (r + 1) (fun a => (owners a).val) (fun i => (target i).val)) ≤
      productMean (fun _ : Fin 2 => uniformMass LeafRank) (fun fresh =>
        productMean (fun a (z : Owner × LeafRank) => p a z.1 * uniformMass LeafRank z.2)
          (maskedActualValue digits keep target fresh shared mix)) := by
  let mix (l r h : ℕ) := max (separate l r h) ((aligned l r h + 3 * separate l r h) / 4)
  refine (pair_owner_run_mixed_le digits p hp target keep shared aligned separate hBound).trans_eq ?_
  rw [← pairStageMean_owner_comm p (fun fresh => maskedActualValue digits keep target fresh shared mix)]
  simp only [maskedActualValue_eq]
  rfl

end ShrincsGolfCandidate.Bgs4.Ext2899.D180
