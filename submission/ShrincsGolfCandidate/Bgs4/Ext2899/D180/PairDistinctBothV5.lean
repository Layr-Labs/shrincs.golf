import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairDisjointV5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairDistinctLocalV5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairFreeWindowsV5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairPosteriorV5

/-! Distinct source owners with both local coverage tests retained. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open Occ TransitionAverage
open ShrincsGolfCandidate.RhoB2.DeBruijn
open ShrincsGolfCandidate.Fable.T1.PairDP.V5
open ShrincsGolfCandidate.Fable.T1.BgsRhoTables (v5LocalTables)
open scoped BigOperators
set_option maxRecDepth 8192

set_option maxHeartbeats 1400000 in
theorem distinctBoth_cohort_le {q s : ℕ} {target : Fin 2 → Owner} {p : ℚ}
    (law : PairOwnerLaw q target p) (hne : target 0 ≠ target 1) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hColdS : tagsMatch target → p / 32 ≤ if s = 0 then 1 / 160 else 1 / 124)
    (hColdP : p / 32 ≤ if s = 0 then 3 / 448 else 1 / 124)
    (hn : (law.active 0).card ≤ 6) (hm : (law.active 1).card ≤ 6)
    (hHot : law.hot.card ≤ if s = 0 then 0 else 10)
    (fresh : Fin 2 → LeafRank) (g : ℕ → ℚ) (f : ℕ → ℕ → ℕ → ℚ)
    (hg : Monotone g) (hf₁ : ∀ b k, Monotone (fun a => f a b k)) (hf₂ : ∀ a k, Monotone (fun b => f a b k))
    (V : Values) (hV : V.pair.size = 11)
    (hgV : ∀ a ≤ q, g a ≤ (value1 V.single a : ℚ) / scale)
    (hfV : ∀ a b k, a + b + k ≤ q → f a b k ≤ (value2 (V.atHot k) a b : ℚ) / scale) :
    let d := (law.active 0).card + (law.active 1).card
    let S := retainedIndices law (fun _ => true)
    let side := retainedSide law (keep := fun _ => true)
    productMean (fun a (z : Owner × LeafRank) => law.mass a z.1 * uniformMass LeafRank z.2)
      (maskedActualValue Occ2899.bodyDigits (fun _ => true) target fresh g f) ≤
      productMean (fun _ : S => uniformMass LeafRank) (fun ls =>
        if retainedCovers Occ2899.bodyDigits (fun _ => true) target side fresh ls then
          let l := (fresh 0).1
          let l' := (fresh 1).1
          let L (a : {a : S // side a = 0}) := ls a.val
          let R (a : {a : S // side a ≠ 0}) := ls a.val
          distinctLocalTerm (exactWindows q s V) d law.hot.card (tagsMatch target) l l'
            (cohortHits L l) (cohortHits L l') (cohortHits R l') (cohortHits R l) else 0) := by
  classical
  let d := (law.active 0).card + (law.active 1).card
  let S := retainedIndices law (fun _ => true)
  let C := {a // a ∉ S}
  let side := retainedSide law (keep := fun _ => true)
  let isHot (a : C) := a.val ∈ law.hot
  let k := law.hot.card
  let l := (fresh 0).1
  let l' := (fresh 1).1
  have hS : S = law.active 0 ∪ law.active 1 := rfl
  have hSd : S.card = d := by rw [hS, Finset.card_union_of_disjoint (law.active_disjoint_of_target_ne hne)]
  have hSize : d + k ≤ q := law.active_hot_card_le hne
  have hd : d ≤ 12 := by unfold d; omega
  have hh : k ≤ if s = 0 then 0 else min 10 (q - d) := by
    by_cases h : s = 0
    · simpa only [h, ↓reduceIte] using hHot
    · rw [if_neg h]
      simpa only [h, ↓reduceIte, le_min_iff] using And.intro
        (show k ≤ 10 by simpa only [h, ↓reduceIte] using hHot) (show k ≤ q - d by omega)
  have hOutside (a : C) (ha : ¬ isHot a) : a.val ∉ law.hot ∧ ∀ i, a.val ∉ law.active i := by
    have he := congrArg (fun T : Finset (Fin q) => a.val ∈ T) hS
    have h : ¬ (a.val ∈ law.active 0 ∨ a.val ∈ law.active 1) :=
      fun h => a.property (he.mpr (Finset.mem_union.mpr h))
    rw [not_or] at h
    exact ⟨ha, fun i => by fin_cases i <;> first | exact h.1 | exact h.2⟩
  have hNext : distinctNext target fresh ↔ ¬ (tagsMatch target ∧ l = l') := by
    unfold distinctNext tagsMatch
    apply not_congr
    simp only [nextOwner, Fin.mk.injEq, OwnerTransition.next_eq_iff, l, l']
  have hCounts : Fintype.card {a : C // isHot a} = k ∧ Fintype.card {a : C // ¬ isHot a} = q - d - k := by
    obtain ⟨hLeft, hRight⟩ := retainedHot_card_both law
    refine ⟨hLeft, ?_⟩
    rw [← hSd]
    exact hRight
  have hSides := retainedSide_card_both law hne
  refine (maskedActualValue_cohort_le law hp hp₁ Occ2899.bodyDigits (fun _ => true) fresh g f hg hf₁ hf₂ isHot hOutside).trans ?_
  apply productMean_mono (fun _ => uniformLeafRank_nonneg)
  intro ls
  let L (a : {a : S // side a = 0}) := ls a.val
  let R (a : {a : S // side a ≠ 0}) := ls a.val
  let v := cohortHits L l
  let x := cohortHits L l'
  let w := cohortHits R l'
  let y := cohortHits R l
  let hits (i : Fin 2) := ∑ a : S,
    if nextOwner (target (side a)) (ls a).1 = nextOwner (target i) (fresh i).1 then (1 : ℕ) else 0
  have hHits : hits 0 = v + (if tagsMatch target then y else 0) ∧
      hits 1 = (if tagsMatch target then x else 0) + w := split_retained_hits target side ls l l'
  have hv : v ≤ (law.active 0).card := (cohortHits_le L l).trans_eq hSides.1
  have hw : w ≤ (law.active 1).card := (cohortHits_le R l').trans_eq hSides.2
  have hp₀ : 0 ≤ p / 32 := by positivity
  let nc := Fintype.card {a : C // ¬ isHot a}
  let nh := Fintype.card {a : C // isHot a}
  change (if retainedCovers Occ2899.bodyDigits (fun _ => true) target side fresh ls then
    (if distinctNext target fresh then pairAverage nh (fun _ => 1 / 32) (fun i j =>
      pairAverage nc (fun _ => p / 32) (fun a b =>
        f (hits 0 + i + a) (hits 1 + j + b) (S.card - (hits 0 + hits 1))))
     else average (1 / 32) nh (fun i => average (p / 32) nc (fun a => g (hits 0 + i + a)))) else 0) ≤
    (if retainedCovers Occ2899.bodyDigits (fun _ => true) target side fresh ls then
      distinctLocalTerm (exactWindows q s V) d k (tagsMatch target) l l' v x w y else 0)
  have hnh : nh = k := hCounts.1
  have hnc : nc = q - d - k := hCounts.2
  by_cases hc : retainedCovers Occ2899.bodyDigits (fun _ => true) target side fresh ls
  · rw [if_pos hc, if_pos hc, hnh, hnc, hHits.1, hHits.2, hSd]
    by_cases ht : tagsMatch target
    · by_cases hl : l = l'
      · have he : ¬ distinctNext target fresh := fun h => (hNext.mp h) ⟨ht, hl⟩
        simp only [if_neg he, distinctLocalTerm, if_pos ht, if_pos hl]
        have hy : y = w := by simp only [y, w, hl]
        rw [hy]
        exact mixedSingle_exact_le hd hSize hh (by unfold d; omega) hp₀ (hColdS ht) g hg V hgV
      · have he : distinctNext target fresh := hNext.mpr fun h => hl h.2
        simp only [if_pos he, distinctLocalTerm, if_pos ht, if_neg hl]
        have hx := (cohortHits_add_le L hl).trans_eq hSides.1
        have hy := (cohortHits_add_le R (Ne.symm hl)).trans_eq hSides.2
        have hSum : v + y + (w + x) ≤ d := by unfold d; omega
        have heK : d - (v + y + (w + x)) = d - v - w - x - y := by omega
        rw [← heK]
        simpa only [Nat.add_comm x w] using mixedPair_exact_le hd hSize hh hSum hp₀ hColdP
          (fun a b => f a b (d - (v + y + (w + x)))) (fun b => hf₁ b _) (fun a => hf₂ a _) V hV
          (fun a b hab => hfV a b _ hab)
    · have he : distinctNext target fresh := hNext.mpr fun h => ht h.1
      simp only [if_pos he, distinctLocalTerm, if_neg ht, Nat.add_zero, Nat.zero_add]
      have hSum : v + w ≤ d := by unfold d; omega
      have hStep := mixedPair_exact_le hd hSize hh hSum hp₀ hColdP (fun a b => f a b (d - (v + w)))
        (fun b => hf₁ b _) (fun a => hf₂ a _) V hV (fun a b hab => hfV a b _ hab)
      have heK : d - v - w = d - (v + w) := by omega
      rwa [heK]
  · rw [if_neg hc, if_neg hc]

set_option maxHeartbeats 1500000 in
theorem distinctBoth_run_row_le {q r s : ℕ} {target : Fin 2 → Owner} {p : ℚ}
    (law : PairOwnerLaw q target p) (hne : target 0 ≠ target 1) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hColdS : tagsMatch target → p / 32 ≤ if s = 0 then 1 / 160 else 1 / 124)
    (hColdP : p / 32 ≤ if s = 0 then 3 / 448 else 1 / 124)
    (hn₀ : 0 < (law.active 0).card) (hm₀ : 0 < (law.active 1).card)
    (hn : (law.active 0).card ≤ 6) (hm : (law.active 1).card ≤ 6)
    (hHot : law.hot.card ≤ if s = 0 then 0 else 10)
    (g : ℕ → ℚ) (A B : ℕ → ℕ → ℕ → ℚ) (hg : Monotone g)
    (hf₁ : ∀ b k, Monotone (fun a => max (B a b k) ((A a b k + 3 * B a b k) / 4)))
    (hf₂ : ∀ a k, Monotone (fun b => max (B a b k) ((A a b k + 3 * B a b k) / 4)))
    (V : Values) (hV : V.pair.size = 11)
    (hgV : ∀ a ≤ q, g a ≤ (value1 V.single a : ℚ) / scale)
    (hfV : ∀ a b k, a + b + k ≤ q →
      max (B a b k) ((A a b k + 3 * B a b k) / 4) ≤ (value2 (V.atHot k) a b : ℚ) / scale)
    (hRun : ∀ (next : Fin 2 → Owner) (post : PairOwnerLaw q next (8 / 31)),
      (next 0 = next 1 → post.hot = ∅) → post.hot.card ≤ 10 →
      pairLawRun Occ2899.bodyDigits r post ≤
        ownerContinuationValue g A B next (post.active 0).card (post.active 1).card post.hot.card) :
    let e := layerPairBranches v5LocalTables q s (exactWindows q s V) law.hot.card (law.active 0).card (law.active 1).card
    pairLawRun Occ2899.bodyDigits (r + 1) law ≤ (if tagsMatch target then (e.1 : ℚ) else (e.2 : ℚ)) / scale := by
  classical
  let k := law.hot.card
  let n := (law.active 0).card
  let m := (law.active 1).card
  let d := n + m
  let S := retainedIndices law (fun _ => true)
  let side := retainedSide law (keep := fun _ => true)
  let W := exactWindows q s V
  let f (a b k : ℕ) := max (B a b k) ((A a b k + 3 * B a b k) / 4)
  let L := {a : S // side a = 0}
  let R := {a : S // side a ≠ 0}
  let K (t u : LeafRank) := productMean (fun _ : S => uniformMass LeafRank) (fun ls =>
    if retainedCovers Occ2899.bodyDigits (fun _ => true) target side (Fin.cases t (fun _ => u)) ls then
      let left (a : L) := ls a.val
      let right (a : R) := ls a.val
      distinctLocalTerm W d k (tagsMatch target) t.1 u.1
        (cohortHits left t.1) (cohortHits left u.1) (cohortHits right u.1) (cohortHits right t.1)
    else 0)
  have hKeep : pairKeep law = fun _ => true := by
    funext i
    fin_cases i
    · rw [pairKeep, if_neg hne]
      exact decide_eq_true hn
    · rw [pairKeep, if_neg hne]
      exact decide_eq_true hm
  have hK (t u : LeafRank) :
      productMean (fun a (z : Owner × LeafRank) => law.mass a z.1 * uniformMass LeafRank z.2)
        (maskedActualValue Occ2899.bodyDigits (fun _ => true) target (Fin.cases t (fun _ => u)) g f) ≤ K t u :=
    distinctBoth_cohort_le law hne hp hp₁ hColdS hColdP hn hm hHot _ g f hg hf₁ hf₂ V hV hgV hfV
  have hBound := posterior_pair_bound Occ2899.bodyDigits law g A B hRun
  rw [hKeep] at hBound
  refine (pair_owner_run_mixed_joint_le Occ2899.bodyDigits law.mass law.mass_nonneg target (fun _ => true) g A B hBound).trans ?_
  refine (productMean_mono (g := fun fresh : Fin 2 → LeafRank => K (fresh 0) (fresh 1))
    (fun _ => uniformLeafRank_nonneg) ?_).trans ?_
  · intro fresh
    have he : Fin.cases (fresh 0) (fun _ => fresh 1) = fresh := by
      funext i
      fin_cases i <;> rfl
    simpa only [he] using hK (fresh 0) (fresh 1)
  · have hCard := retainedSide_card_both law hne
    have hSize : n + m + k ≤ q := law.active_hot_card_le hne
    have hk : (if s = 0 then 0 else min k (q - d)) = k := by
      by_cases hs : s = 0
      · have hk₀ : k ≤ 0 := by simpa only [hs, ↓reduceIte] using hHot
        simp only [hs, ↓reduceIte, Nat.eq_zero_of_le_zero hk₀]
      · rw [if_neg hs, Nat.min_eq_left (by unfold d; omega)]
    have hLocal := distinctBoth_local_row_le (ι := L) (κ := R) q s n m k hCard.1 hCard.2 hn₀ hm₀ hn hm
      (Nat.le_of_add_right_le hSize) W (tagsMatch target)
    rw [targetPairMean_eq K]
    refine le_trans ?_ hLocal
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Finset.sum_le_sum
    intro l _
    apply Finset.sum_le_sum
    intro l' _
    have he := retained_both_average_eq hne side l l' (distinctLocalTerm W d k (tagsMatch target) l l')
    change (∑ rank : Fin BGS_NK, uniformMass (Fin BGS_NK) rank * ∑ rank' : Fin BGS_NK,
      uniformMass (Fin BGS_NK) rank' * K (l, rank) (l', rank')) ≤
        oneOwnerCoverageMean (ι := L) l l' (fun v x => oneOwnerCoverageMean (ι := R) l' l
          (distinctLocalTerm W d (if s = 0 then 0 else min k (q - d)) (tagsMatch target) l l' v x))
    rw [hk]
    exact he.le

end ShrincsGolfCandidate.Bgs4.Ext2899.D180
