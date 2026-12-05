import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairRetainedV5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairRowSoundV5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairInitialAverageV5

/-! The retained cohort in the nonsaturated common-owner case. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open Occ TransitionAverage
open ShrincsGolfCandidate.RhoB2.DeBruijn
open ShrincsGolfCandidate.Fable.T1.PairDP (iter)
open ShrincsGolfCandidate.Fable.T1.PairDP.V5
open ShrincsGolfCandidate.Fable.T1.BgsRhoTables (v5LocalTables)
open scoped BigOperators
set_option maxRecDepth 8192

set_option maxHeartbeats 1200000 in
/-- Resolve all free-prior hits from a common owner and keep precisely
    the two local coverage tests on its retained cohort. -/
theorem commonOwner_cohort_le {q : ℕ} {target : Fin 2 → Owner} {coldTag : ℚ}
    (law : PairOwnerLaw q target coldTag) (h0 : 0 ≤ coldTag) (h1 : coldTag ≤ 1)
    (he : target 0 = target 1) (hHot : law.hot = ∅)
    (fresh : Fin 2 → LeafRank) (g : ℕ → ℚ) (f : ℕ → ℕ → ℕ → ℚ)
    (hg : Monotone g) (hf₁ : ∀ b k, Monotone (fun a => f a b k)) (hf₂ : ∀ a k, Monotone (fun b => f a b k))
    (G : ℕ → ℚ) (H : ℕ → ℕ → ℚ)
    (hSingle : ∀ v ≤ (law.active 0).card, average (coldTag / 32) (q - (law.active 0).card) (fun x => g (v + x)) ≤ G v)
    (hPair : ∀ v w, v + w ≤ (law.active 0).card → pairAverage (q - (law.active 0).card) (fun _ => coldTag / 32)
      (fun x y => f (v + x) (w + y) ((law.active 0).card - (v + w))) ≤ H v w) :
    let S := retainedIndices law (fun _ => true)
    let count (ls : S → LeafRank) (leaf : Fin 32) := ∑ a : S, if (ls a).1 = leaf then (1 : ℕ) else 0
    productMean (fun a (z : Owner × LeafRank) => law.mass a z.1 * uniformMass LeafRank z.2)
      (maskedActualValue Occ2899.bodyDigits (fun _ => true) target fresh g f) ≤
      productMean (fun _ : S => uniformMass LeafRank) (fun ls =>
        if sameOwnerCoverage (fresh 0).1 (fresh 1).1 (fresh 0).2 (fresh 1).2 ls then
          if (fresh 0).1 = (fresh 1).1 then G (count ls (fresh 0).1) else H (count ls (fresh 0).1) (count ls (fresh 1).1)
        else 0) := by
  classical
  let S := retainedIndices law (fun _ => true)
  let C := {a : Fin q // a ∉ S}
  let side := retainedSide law (keep := fun _ => true)
  let n := (law.active 0).card
  let count (ls : S → LeafRank) (leaf : Fin 32) := ∑ a : S, if (ls a).1 = leaf then (1 : ℕ) else 0
  let hit (ls : S → LeafRank) (i : Fin 2) := ∑ a : S,
    if nextOwner (target (side a)) (ls a).1 = nextOwner (target i) (fresh i).1 then (1 : ℕ) else 0
  have hA := law.active_eq_of_target_eq he
  have hS : S = law.active 0 := by simp only [S, retainedIndices, ↓reduceIte, ← hA, Finset.union_self]
  have hCard : Fintype.card S = n := by rw [Fintype.card_coe, hS]
  have hCount (ls : S → LeafRank) (l : Fin 32) : count ls l ≤ n := by
    calc
      _ ≤ ∑ _a : S, (1 : ℕ) := Finset.sum_le_sum fun a _ => by split_ifs <;> omega
      _ = _ := by simpa using hCard
  have hPairCount (ls : S → LeafRank) {l l' : Fin 32} (hd : l ≠ l') : count ls l + count ls l' ≤ n := by
    unfold count
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _a : S, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro a _
        split_ifs with h h'
        · exact (hd (h.symm.trans h')).elim
        · decide
        · decide
        · decide
      _ = _ := by simpa using hCard
  have hT (i : Fin 2) : target i = target 0 := by fin_cases i <;> first | rfl | exact he.symm
  have hHit (ls : S → LeafRank) (i : Fin 2) : hit ls i = count ls (fresh i).1 := by
    apply Finset.sum_congr rfl
    intro a _
    simp only [hT, nextOwner, Fin.mk.injEq, OwnerTransition.next_eq_iff, true_and]
  have hDist : distinctNext target fresh ↔ (fresh 0).1 ≠ (fresh 1).1 := by
    unfold distinctNext
    rw [← he]
    apply not_congr
    simp only [nextOwner, Fin.mk.injEq, OwnerTransition.next_eq_iff, true_and]
  have hCov (ls : S → LeafRank) : retainedCovers Occ2899.bodyDigits (fun _ => true) target side fresh ls ↔
      sameOwnerCoverage (fresh 0).1 (fresh 1).1 (fresh 0).2 (fresh 1).2 ls := by
    simp only [retainedCovers, sameOwnerCoverage, oneOwnerCoverage, hT, true_and, true_implies, Fin.forall_fin_two]
    rfl
  have hOutside (a : C) : a.val ∉ law.hot ∧ ∀ i, a.val ∉ law.active i := by
    refine ⟨by simp [hHot], ?_⟩
    have he : (a.val ∈ S) = (a.val ∈ law.active 0) := congrArg (fun T => a.val ∈ T) hS
    have ha : a.val ∉ law.active 0 := fun hm => a.property (he.mpr hm)
    intro i
    fin_cases i
    · exact ha
    · change a.val ∉ law.active 1
      rwa [← hA]
  let noHot (_ : C) := False
  have hNoHot [Fintype {a // noHot a}] : Fintype.card {a // noHot a} = 0 := by
    haveI : IsEmpty {a // noHot a} := ⟨fun a => a.property⟩
    exact Fintype.card_of_isEmpty
  have hCold [Fintype {a // ¬ noHot a}] : Fintype.card {a // ¬ noHot a} = q - n := by
    let e : {a // ¬ noHot a} ≃ C := ⟨Subtype.val, fun a => ⟨a, id⟩, fun _ => rfl, fun _ => rfl⟩
    let e' : C ≃ {a // a ∈ (Finset.univ : Finset (Fin q)) \ S} := Equiv.subtypeEquivRight (fun _ => by simp)
    rw [Fintype.card_congr (e.trans e'), Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hS]
  refine (maskedActualValue_cohort_le law h0 h1 Occ2899.bodyDigits (fun _ => true) fresh g f hg hf₁ hf₂ noHot
    (fun a _ => hOutside a)).trans ?_
  apply productMean_mono (fun _ => uniformLeafRank_nonneg)
  intro ls
  change (if retainedCovers Occ2899.bodyDigits (fun _ => true) target side fresh ls then
    (if distinctNext target fresh then _ else _) else 0) ≤ _
  by_cases hc : retainedCovers Occ2899.bodyDigits (fun _ => true) target side fresh ls
  · have hc' := (hCov ls).mp hc
    simp only [if_pos hc, if_pos hc']
    by_cases hd : (fresh 0).1 = (fresh 1).1
    · rw [if_neg (fun h => (hDist.mp h) hd), if_pos hd]
      change (average (1 / 32) (Fintype.card {a // noHot a}) (fun x =>
        average (coldTag / 32) (Fintype.card {a // ¬ noHot a}) (fun y => g (hit ls 0 + x + y)))) ≤ G (count ls (fresh 0).1)
      rw [hNoHot, hCold, hHit]
      simpa only [average, Nat.add_zero] using hSingle (count ls (fresh 0).1) (hCount ls (fresh 0).1)
    · rw [if_pos (hDist.mpr hd), if_neg hd]
      change (pairAverage (Fintype.card {a // noHot a}) (fun _ => 1 / 32) (fun x y =>
        pairAverage (Fintype.card {a // ¬ noHot a}) (fun _ => coldTag / 32) (fun i j =>
          f (hit ls 0 + x + i) (hit ls 1 + y + j) (S.card - (hit ls 0 + hit ls 1))))) ≤
        H (count ls (fresh 0).1) (count ls (fresh 1).1)
      rw [hNoHot, hCold, hHit, hHit, hS]
      simpa only [pairAverage, Nat.add_zero] using hPair (count ls (fresh 0).1) (count ls (fresh 1).1) (hPairCount ls hd)
  · have hc' : ¬ sameOwnerCoverage (fresh 0).1 (fresh 1).1 (fresh 0).2 (fresh 1).2 ls := fun h => hc ((hCov ls).mpr h)
    simp only [if_neg hc, if_neg hc']
    exact le_rfl

set_option maxHeartbeats 1200000 in
/-- The nonsaturated common-owner row bounds one full coverage layer
    once the posterior continuations and free-prior windows are bounded. -/
theorem commonOwner_run_row_le {q r : ℕ} {target : Fin 2 → Owner} {coldTag : ℚ}
    (law : PairOwnerLaw q target coldTag) (h0 : 0 ≤ coldTag) (h1 : coldTag ≤ 1)
    (he : target 0 = target 1) (hHot : law.hot = ∅)
    (hn : 0 < (law.active 0).card) (hnMax : (law.active 0).card ≤ 10)
    (g : ℕ → ℚ) (A B : ℕ → ℕ → ℕ → ℚ) (hg : Monotone g)
    (hf₁ : ∀ b k, Monotone (fun a => max (B a b k) ((A a b k + 3 * B a b k) / 4)))
    (hf₂ : ∀ a k, Monotone (fun b => max (B a b k) ((A a b k + 3 * B a b k) / 4)))
    (W : Windows)
    (hSingle : ∀ v ≤ (law.active 0).card, average (coldTag / 32) (q - (law.active 0).card) (fun x => g (v + x)) ≤
      (W.extraSingle (law.active 0).card 0 v : ℚ) / scale)
    (hPair : ∀ v w, v + w ≤ (law.active 0).card →
      let n := (law.active 0).card
      let f (a b k : ℕ) := max (B a b k) ((A a b k + 3 * B a b k) / 4)
      pairAverage (q - n) (fun _ => coldTag / 32) (fun x y => f (v + x) (w + y) (n - (v + w))) ≤
        (W.extraPair (n - v - w) n 0 v w : ℚ) / scale)
    (hBound : ∀ (owners : Fin q → Owner), (∀ a, 0 < law.mass a (owners a)) →
      ∀ (fresh : Fin 2 → LeafRank) (seen : Fin q → PairObservation)
      (hs : ∀ a, 0 < observationMass (uniformMass LeafRank) (revealPair (fun _ => true) owners target fresh a) (seen a)),
      revealedCovers Occ2899.bodyDigits (fun _ => true) owners target fresh seen →
      productMean (revealedPairLaw (fun _ => true) owners target fresh seen hs).mass (fun ys =>
        run Occ2899.bodyDigits r (fun a => (ys a).val) (fun i => (nextOwner (target i) (fresh i).1).val)) ≤
        observedPairValue g (if leafTag (fresh 0).1 = leafTag (fresh 1).1 then A else B) target fresh
          (pairActive seen 0).card (pairActive seen 1).card (recordedHot (fun _ => true) owners target seen).card) :
    productMean law.mass (fun owners =>
      run Occ2899.bodyDigits (r + 1) (fun a => (owners a).val) (fun i => (target i).val)) ≤
      (layerSharedEntry v5LocalTables q W (law.active 0).card : ℚ) / scale := by
  classical
  let f (a b k : ℕ) := max (B a b k) ((A a b k + 3 * B a b k) / 4)
  let S := retainedIndices law (fun _ => true)
  let n := (law.active 0).card
  let G (v : ℕ) := (W.extraSingle n 0 v : ℚ) / scale
  let H (v w : ℕ) := (W.extraPair (n - v - w) n 0 v w : ℚ) / scale
  let count (ls : S → LeafRank) (leaf : Fin 32) := ∑ a : S, if (ls a).1 = leaf then (1 : ℕ) else 0
  let K (t u : LeafRank) := productMean (fun _ : S => uniformMass LeafRank) (fun ls =>
    if sameOwnerCoverage t.1 u.1 t.2 u.2 ls then
      if t.1 = u.1 then G (count ls t.1) else H (count ls t.1) (count ls u.1) else 0)
  refine (pair_owner_run_mixed_joint_le Occ2899.bodyDigits law.mass law.mass_nonneg target (fun _ => true) g A B hBound).trans ?_
  refine (productMean_mono (g := fun fresh : Fin 2 → LeafRank => K (fresh 0) (fresh 1))
      (fun _ => uniformLeafRank_nonneg) ?_).trans ?_
  · intro fresh
    exact commonOwner_cohort_le law h0 h1 he hHot fresh g f hg hf₁ hf₂ G H hSingle hPair
  · have hSets := law.active_eq_of_target_eq he
    have hS : S = law.active 0 := by simp only [S, retainedIndices, ↓reduceIte, ← hSets, Finset.union_self]
    have hn' : Fintype.card S = n := by rw [Fintype.card_coe, hS]
    have hq : n ≤ q := by
      simpa only [n, Fintype.card_fin] using Finset.card_le_univ (law.active 0)
    rw [targetPairMean_eq]
    refine le_trans ?_ (commonOwner_local_row_le (ι := S) q n hn' hn hq hnMax W)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Finset.sum_le_sum
    intro l _
    apply Finset.sum_le_sum
    intro l' _
    by_cases h : l = l'
    · subst l'
      simp only [K, sameOwnerCoverageMean, ↓reduceIte]
      exact le_rfl
    · simp only [K, sameOwnerCoverageMean, h, ↓reduceIte]
      exact le_rfl

set_option maxHeartbeats 1200000 in
/-- The nonsaturated common-owner transition with the evaluator's exact
    windows. Its continuation comparisons only need feasible counts. -/
theorem commonOwner_run_exact_row_le {q r s : ℕ} {target : Fin 2 → Owner} {coldTag : ℚ}
    (law : PairOwnerLaw q target coldTag) (h0 : 0 ≤ coldTag)
    (hCold : coldTag ≤ if s = 0 then 1 / 5 else 8 / 31)
    (he : target 0 = target 1) (hHot : law.hot = ∅)
    (hn : 0 < (law.active 0).card) (hnMax : (law.active 0).card ≤ 10)
    (V : Values) (hV : V.pair.size = 11)
    (g : ℕ → ℚ) (A B : ℕ → ℕ → ℕ → ℚ) (hg : Monotone g)
    (hf₁ : ∀ b k, Monotone (fun a => max (B a b k) ((A a b k + 3 * B a b k) / 4)))
    (hf₂ : ∀ a k, Monotone (fun b => max (B a b k) ((A a b k + 3 * B a b k) / 4)))
    (hgV : ∀ a ≤ q, g a ≤ (value1 V.single a : ℚ) / scale)
    (hfV : ∀ a b k, a + b + k ≤ q →
      max (B a b k) ((A a b k + 3 * B a b k) / 4) ≤ (value2 (V.atHot k) a b : ℚ) / scale)
    (hBound : ∀ (owners : Fin q → Owner), (∀ a, 0 < law.mass a (owners a)) →
      ∀ (fresh : Fin 2 → LeafRank) (seen : Fin q → PairObservation)
      (hs : ∀ a, 0 < observationMass (uniformMass LeafRank) (revealPair (fun _ => true) owners target fresh a) (seen a)),
      revealedCovers Occ2899.bodyDigits (fun _ => true) owners target fresh seen →
      productMean (revealedPairLaw (fun _ => true) owners target fresh seen hs).mass (fun ys =>
        run Occ2899.bodyDigits r (fun a => (ys a).val) (fun i => (nextOwner (target i) (fresh i).1).val)) ≤
        observedPairValue g (if leafTag (fresh 0).1 = leafTag (fresh 1).1 then A else B) target fresh
          (pairActive seen 0).card (pairActive seen 1).card (recordedHot (fun _ => true) owners target seen).card) :
    productMean law.mass (fun owners =>
      run Occ2899.bodyDigits (r + 1) (fun a => (owners a).val) (fun i => (target i).val)) ≤
      (layerSharedEntry v5LocalTables q (exactWindows q s V) (law.active 0).card : ℚ) / scale := by
  let n := (law.active 0).card
  have hq : n ≤ q := by simpa only [n, Fintype.card_fin] using Finset.card_le_univ (law.active 0)
  have h1 : coldTag ≤ 1 := hCold.trans (by split_ifs <;> norm_num)
  have hp0 : 0 ≤ coldTag / 32 := by positivity
  refine commonOwner_run_row_le law h0 h1 he hHot hn hnMax g A B hg hf₁ hf₂ (exactWindows q s V) ?_ ?_ hBound
  · intro a ha
    let d : ℕ := if s = 0 then 160 else 124
    let p : ℚ := 1 / (d : ℚ)
    have hd : 1 ≤ d := by unfold d; split_ifs <;> decide
    have hp : coldTag / 32 ≤ p := by
      unfold p d
      by_cases hs : s = 0 <;> simp only [hs, ↓reduceIte, Nat.cast_ofNat] at hCold ⊢ <;> linarith
    have hp₁ : p ≤ 1 := by
      unfold p d
      split_ifs <;> norm_num
    refine (average_marginal_mono _ p hp0 hp hp₁ (q - n) _ (fun _ _ h => hg (by omega))).trans ?_
    refine (average_mono_range (le_trans hp0 hp) hp₁ (q - n) (fun x hx => hgV (a + x) (by omega))).trans ?_
    rw [exact_extraSingle_eq q s V n 0 a (by omega) (Nat.zero_le _)]
    simpa only [p, d, iter, Nat.sub_zero] using iter_addSingle_bounds d (q - n) hd V.single a
  · intro a b hab
    let p : ℚ := if s = 0 then 3 / 448 else 1 / 124
    let k := n - (a + b)
    let f (v w : ℕ) := max (B v w k) ((A v w k + 3 * B v w k) / 4)
    have hp : coldTag / 32 ≤ p := by
      unfold p
      by_cases hs : s = 0 <;> simp only [hs, ↓reduceIte] at hCold ⊢ <;> linarith
    have hp₁ : p ≤ 1 / 2 := by unfold p; split_ifs <;> norm_num
    refine (pairAverage_marginal_mono _ p hp0 hp hp₁ (q - n) _
      (fun y _ _ h => hf₁ (b + y) k (by omega)) (fun x _ _ h => hf₂ (a + x) k (by omega))).trans ?_
    refine (pairAverage_mono_triangle (fun _ => p) (fun _ => ⟨le_trans hp0 hp, hp₁⟩)
      (fun x y h => hfV (a + x) (b + y) k (by unfold k; omega))).trans ?_
    have hk : n - a - b = k := by unfold k; omega
    rw [hk, exact_extraPair_eq q s V hV k n 0 a b (by omega) (Nat.zero_le _)]
    by_cases hs : s = 0
    · simpa only [p, hs, ↓reduceIte, iter, Nat.sub_zero, Nat.cast_ofNat] using
        iter_addWeightedPair_bounds 3 448 (by decide) (by decide) (q - n) (V.atHot k) a b
    · simpa only [p, hs, ↓reduceIte, iter, Nat.sub_zero, Nat.cast_ofNat] using
        iter_addPair_bounds 124 (by decide) (q - n) (V.atHot k) a b

end ShrincsGolfCandidate.Bgs4.Ext2899.D180
