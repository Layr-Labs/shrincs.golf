import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairObservationAverageV5

/-! Target averaging for the branches that relax coverage at both owners. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open Occ TransitionAverage
open ShrincsGolfCandidate.RhoB2.DeBruijn
open scoped BigOperators

private theorem uniform_match_leaf (leaf : Fin 32) :
    (∑ x : LeafRank, if x.1 = leaf then uniformMass LeafRank x else 0) = 1 / 32 := by
  have hset : Finset.univ.filter (fun x : LeafRank => x.1 = leaf) =
      {leaf} ×ˢ (Finset.univ : Finset (Fin BGS_NK)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_singleton, and_true]
  rw [uniformMass_event, hset, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ,
    Fintype.card_fin]
  have hc : Fintype.card LeafRank = 32 * 1120 := by
    change Fintype.card (Fin 32 × Fin 1120) = _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [hc]
  norm_num [BGS_NK]

/-- In the saturated experiment, averaging both targets chooses the
    coalesced continuation with probability 1/32 for aligned source tags. -/
theorem saturated_pair_target_average_le {q : ℕ} (p : Fin q → Owner → ℚ)
    (hp : ∀ a x, 0 ≤ p a x) (hTotal : ∀ a, ∑ x, p a x = 1)
    (left right : Owner) (g : ℕ → ℚ) (hg : Monotone g)
    (f : ℕ → ℕ → ℚ) (hf₁ : ∀ b, Monotone (fun a => f a b)) (hf₂ : ∀ a, Monotone (f a)) :
    let c := average (1 / 32) q g
    let v := pairAverage q (fun _ => 1 / 32) f
    (∑ t : LeafRank, uniformMass LeafRank t *
      ∑ u : LeafRank, uniformMass LeafRank u *
        productMean (fun a (z : Owner × LeafRank) => p a z.1 * uniformMass LeafRank z.2)
          (fun xs =>
            let l := nextOwner left t.1
            let r := nextOwner right u.1
            let hit := distinctHit l r
            if l = r then g (∑ a, if nextOwner (xs a).1 (xs a).2.1 = l then 1 else 0)
            else f (∑ a, if hit (xs a) = some false then 1 else 0) (∑ a, if hit (xs a) = some true then 1 else 0))) ≤
      if OwnerTransition.tag left.val = OwnerTransition.tag right.val then (c + 31 * v) / 32 else v := by
  let c := average (1 / 32) q g
  let v := pairAverage q (fun _ => 1 / 32) f
  let bound (t u : LeafRank) := if nextOwner left t.1 = nextOwner right u.1 then c else v
  letI : Nonempty LeafRank := ⟨(0, ⟨0, by decide⟩)⟩
  refine (Finset.sum_le_sum (g := fun t => uniformMass LeafRank t *
      ∑ u, uniformMass LeafRank u * bound t u) fun t _ => ?_).trans_eq ?_
  · apply mul_le_mul_of_nonneg_left _ (uniformLeafRank_nonneg t)
    exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
      (saturated_pair_transition_le p hp hTotal left right t.1 u.1 g hg f hf₁ hf₂) (uniformLeafRank_nonneg u)
  · let targetBound := if OwnerTransition.tag left.val = OwnerTransition.tag right.val then (c + 31 * v) / 32 else v
    change _ = targetBound
    have hsum (t : LeafRank) : (∑ u, uniformMass LeafRank u * bound t u) = targetBound := by
      have he (u : LeafRank) : nextOwner left t.1 = nextOwner right u.1 ↔
          OwnerTransition.tag left.val = OwnerTransition.tag right.val ∧ u.1 = t.1 := by
        simp only [nextOwner, Fin.mk.injEq, OwnerTransition.next_eq_iff, eq_comm]
      by_cases htag : OwnerTransition.tag left.val = OwnerTransition.tag right.val
      · have hb (u : LeafRank) : bound t u = if u.1 = t.1 then c else v := by
          simp only [bound, he, htag, true_and]
        rw [show (∑ u, uniformMass LeafRank u * bound t u) =
            (∑ u, if u.1 = t.1 then uniformMass LeafRank u else 0) * (c - v) +
              (∑ u, uniformMass LeafRank u) * v from by
          simp only [Finset.sum_mul, ← Finset.sum_add_distrib, hb]
          exact Finset.sum_congr rfl fun u _ => by split_ifs <;> ring]
        rw [uniform_match_leaf, uniformMass_total]
        simp only [targetBound, htag, ↓reduceIte]
        ring
      · have hb (u : LeafRank) : bound t u = v := by simp only [bound, he, htag, false_and, if_false]
        simp only [hb, ← Finset.sum_mul, uniformMass_total, one_mul, targetBound, htag, ↓reduceIte]
    simp only [hsum, ← Finset.sum_mul, uniformMass_total, one_mul]

/-- Bound the exact layer by relaxing both local coverage tests. The
    continuation then depends only on the two next-owner counts. -/
theorem saturated_pair_run_le {q r : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (p : Fin q → Owner → ℚ) (hp : ∀ a x, 0 ≤ p a x) (hTotal : ∀ a, ∑ x, p a x = 1)
    (target : Fin 2 → Owner) (g : ℕ → ℚ) (hg : Monotone g) (hg0 : ∀ a, 0 ≤ g a)
    (f : ℕ → ℕ → ℚ) (hf₁ : ∀ b, Monotone (fun a => f a b))
    (hf₂ : ∀ a, Monotone (f a)) (hf0 : ∀ a b, 0 ≤ f a b)
    (hBound : ∀ (owners : Fin q → Owner) (targets : Fin 2 → Owner),
      run digits r (fun a => (owners a).val) (fun i => (targets i).val) ≤
        if targets 0 = targets 1 then g (∑ a, if owners a = targets 0 then 1 else 0)
        else f (∑ a, if owners a = targets 0 then 1 else 0) (∑ a, if owners a = targets 1 then 1 else 0)) :
    let c := average (1 / 32) q g
    let v := pairAverage q (fun _ => 1 / 32) f
    productMean p (fun owners =>
      run digits (r + 1) (fun a => (owners a).val) (fun i => (target i).val)) ≤
      if OwnerTransition.tag (target 0).val = OwnerTransition.tag (target 1).val then (c + 31 * v) / 32 else v := by
  let u := uniformMass LeafRank
  let nextP (xs : Fin q → Owner × LeafRank) (a : Fin q) := nextOwner (xs a).1 (xs a).2.1
  let nextT (fresh : Fin 2 → LeafRank) (i : Fin 2) := nextOwner (target i) (fresh i).1
  let G (fresh : Fin 2 → LeafRank) (xs : Fin q → Owner × LeafRank) :=
    if nextT fresh 0 = nextT fresh 1 then g (∑ a, if nextP xs a = nextT fresh 0 then 1 else 0)
    else f (∑ a, if distinctHit (nextT fresh 0) (nextT fresh 1) (xs a) = some false then 1 else 0)
      (∑ a, if distinctHit (nextT fresh 0) (nextT fresh 1) (xs a) = some true then 1 else 0)
  have hG (fresh : Fin 2 → LeafRank) (xs : Fin q → Owner × LeafRank) : 0 ≤ G fresh xs := by
    unfold G
    split_ifs
    · apply hg0
    · apply hf0
  have hCont (fresh : Fin 2 → LeafRank) (xs : Fin q → Owner × LeafRank) :
      run digits r (fun a => (nextP xs a).val) (fun i => (nextT fresh i).val) ≤ G fresh xs := by
    refine (hBound (nextP xs) (nextT fresh)).trans_eq ?_
    unfold G
    split_ifs with h
    · rfl
    · simp only [distinctHit_left, distinctHit_right _ _ h, nextP]
  have hStep : productMean p (fun owners =>
      run digits (r + 1) (fun a => (owners a).val) (fun i => (target i).val)) ≤
      productMean (fun _ : Fin 2 => u) (fun fresh =>
        productMean (fun a (z : Owner × LeafRank) => p a z.1 * u z.2) (G fresh)) := by
    simp only [run]
    rw [productMean_comm]
    apply productMean_mono (fun _ => uniformLeafRank_nonneg)
    intro fresh
    rw [← productMean_product]
    apply productMean_mono hp
    intro owners
    apply productMean_mono (fun _ => uniformLeafRank_nonneg)
    intro samples
    split_ifs
    · exact hCont fresh (fun a => (owners a, samples a))
    · exact hG fresh (fun a => (owners a, samples a))
  refine hStep.trans ?_
  rw [productMean_succ]
  simp_rw [productMean_succ, productMean_zero]
  have hOne (x y : LeafRank) : Fin.cons (α := fun _ => LeafRank) x (Fin.cons y Fin.elim0) 1 = y := by rfl
  simpa only [G, nextT, nextP, u, Fin.cons_zero, hOne] using
    saturated_pair_target_average_le p hp hTotal (target 0) (target 1) g hg f hf₁ hf₂

set_option maxHeartbeats 800000 in
/-- The fully saturated recurrence accepts posterior continuation bounds.
    Unrecorded priors use the leaf marginal `1/32` for both successors. -/
theorem saturated_pair_observed_le {q r : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (p : Fin q → Owner → ℚ) (hp : ∀ a x, 0 ≤ p a x) (hTotal : ∀ a, ∑ x, p a x = 1)
    (target : Fin 2 → Owner) (g : ℕ → ℚ) (hg : Monotone g)
    (A B : ℕ → ℕ → ℚ)
    (hf₁ : ∀ b, Monotone (fun a => max (B a b) ((A a b + 3 * B a b) / 4)))
    (hf₂ : ∀ a, Monotone (fun b => max (B a b) ((A a b + 3 * B a b) / 4)))
    (hBound : ∀ (owners : Fin q → Owner), (∀ a, 0 < p a (owners a)) →
      ∀ (fresh : Fin 2 → LeafRank) (seen : Fin q → PairObservation)
      (hs : ∀ a, 0 < observationMass (uniformMass LeafRank) (revealPair (fun _ => false) owners target fresh a) (seen a)),
      productMean (revealedPairLaw (fun _ => false) owners target fresh seen hs).mass (fun ys =>
        run digits r (fun a => (ys a).val) (fun i => (nextOwner (target i) (fresh i).1).val)) ≤
        observedPairValue g (fun l r _ => if leafTag (fresh 0).1 = leafTag (fresh 1).1 then A l r else B l r)
          target fresh (pairActive seen 0).card (pairActive seen 1).card 0) :
    let c := average (1 / 32) q g
    let v := pairAverage q (fun _ => 1 / 32) (fun l r => max (B l r) ((A l r + 3 * B l r) / 4))
    productMean p (fun owners => run digits (r + 1) (fun a => (owners a).val) (fun i => (target i).val)) ≤
      if OwnerTransition.tag (target 0).val = OwnerTransition.tag (target 1).val then (c + 31 * v) / 32 else v := by
  let f (l r : ℕ) := max (B l r) ((A l r + 3 * B l r) / 4)
  refine (pair_owner_run_mixed_le digits p hp target (fun _ => false) g
    (fun l r _ => A l r) (fun l r _ => B l r) ?_).trans ?_
  · intro owners ho fresh seen hs _
    have hh : recordedHot (fun _ => false) owners target seen = ∅ := by
      ext a
      simp [recordedHot]
    simp only [hh, Finset.card_empty]
    have h := hBound owners ho fresh seen hs
    by_cases he : leafTag (fresh 0).1 = leafTag (fresh 1).1 <;> simpa only [he, ↓reduceIte] using h
  ·
    let G (fresh : Fin 2 → LeafRank) (xs : Fin q → Owner × LeafRank) :=
      let l := nextOwner (target 0) (fresh 0).1
      let r := nextOwner (target 1) (fresh 1).1
      let hit := distinctHit l r
      if l = r then g (∑ a, if nextOwner (xs a).1 (xs a).2.1 = l then 1 else 0)
      else f (∑ a, if hit (xs a) = some false then 1 else 0) (∑ a, if hit (xs a) = some true then 1 else 0)
    have hG (owners : Fin q → Owner) (z : PairStage q) :
        (let seen := fun a => revealPair (fun _ => false) owners target z.1 a (z.2 a)
         if revealedCovers digits (fun _ => false) owners target z.1 seen then
           observedPairValue g (fun l r _ => f l r) target z.1
             (pairActive seen 0).card (pairActive seen 1).card (recordedHot (fun _ => false) owners target seen).card
         else 0) = G z.1 (fun a => (owners a, z.2 a)) := by
      have hCov : revealedCovers digits (fun _ => false) owners target z.1
          (fun a => revealPair (fun _ => false) owners target z.1 a (z.2 a)) := by
        simp [revealedCovers]
      simp only [hCov, ↓reduceIte, pairActive_card_of_reveal, observedPairValue, distinctNext, G]
      by_cases h : nextOwner (target 0) (z.1 0).1 = nextOwner (target 1) (z.1 1).1
      · simp [h]
      · simp only [if_pos h, if_neg h, distinctHit_left, distinctHit_right _ _ h]
    change (productMean p (fun owners => pairStageMean (fun z =>
      let seen := fun a => revealPair (fun _ => false) owners target z.1 a (z.2 a)
      if revealedCovers digits (fun _ => false) owners target z.1 seen then
        observedPairValue g (fun l r _ => f l r) target z.1
          (pairActive seen 0).card (pairActive seen 1).card (recordedHot (fun _ => false) owners target seen).card
      else 0))) ≤ _
    simp only [hG]
    rw [pairStageMean_owner_comm p G, productMean_succ]
    simp_rw [productMean_succ, productMean_zero]
    have hOne (x y : LeafRank) : Fin.cons (α := fun _ => LeafRank) x (Fin.cons y Fin.elim0) 1 = y := by rfl
    simpa only [G, Fin.cons_zero, hOne] using
      saturated_pair_target_average_le p hp hTotal (target 0) (target 1) g hg f hf₁ hf₂

end ShrincsGolfCandidate.Bgs4.Ext2899.D180
