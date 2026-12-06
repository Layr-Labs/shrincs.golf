import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairBackwardV5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairCommonOwnerV5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairDistinctBothV5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairOneSaturatedLocalV5

/-! Assemble the zero, nonsaturated, and saturated pair transitions. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open Occ TransitionAverage
open ShrincsGolfCandidate.RhoB2.DeBruijn
open ShrincsGolfCandidate.Fable.T1.PairDP.V5
open ShrincsGolfCandidate.Fable.T1.BgsRhoTables (v5LocalTables)
open scoped BigOperators
set_option maxRecDepth 8192

set_option maxHeartbeats 1500000 in
theorem pairRows_of_continuation {q r s : ℕ} (V : Values) (hV : V.pair.size = 11)
    (g : ℕ → ℚ) (A B : ℕ → ℕ → ℕ → ℚ) (hg : Monotone g)
    (hf₁ : ∀ b k, Monotone (fun a => max (B a b k) ((A a b k + 3 * B a b k) / 4)))
    (hf₂ : ∀ a k, Monotone (fun b => max (B a b k) ((A a b k + 3 * B a b k) / 4)))
    (hgV : ∀ a ≤ q, g a ≤ (value1 V.single a : ℚ) / scale)
    (hfV : ∀ a b k, a + b + k ≤ q →
      max (B a b k) ((A a b k + 3 * B a b k) / 4) ≤ (value2 (V.atHot k) a b : ℚ) / scale)
    (hRun : ∀ (next : Fin 2 → Owner) (post : PairOwnerLaw q next (8 / 31)),
      (next 0 = next 1 → post.hot = ∅) → post.hot.card ≤ 10 →
      pairLawRun Occ2899.bodyDigits r post ≤
        ownerContinuationValue g A B next (post.active 0).card (post.active 1).card post.hot.card) :
    pairRowSound q r s V := by
  intro target p law hp hp₁ hpc hHot hk
  let n := (law.active 0).card
  let m := (law.active 1).card
  let k := law.hot.card
  let W := exactWindows q s V
  have hpOne : p ≤ 1 := hp₁.trans (by split_ifs <;> norm_num)
  have hkMax : k ≤ 10 := hk.trans (by split_ifs <;> decide)
  have hColdS (ht : tagsMatch target) : p / 32 ≤ if s = 0 then 1 / 160 else 1 / 124 := by
    have h := hpc ht
    by_cases hs : s = 0 <;> simp only [hs, ↓reduceIte] at h ⊢ <;> linarith
  have hColdP : p / 32 ≤ if s = 0 then 3 / 448 else 1 / 124 := by
    by_cases hs : s = 0 <;> simp only [hs, ↓reduceIte] at hp₁ ⊢ <;> linarith
  have hKeep (i : Fin 2) : pairKeep law i = true ↔ (law.active i).card ≤ if target 0 = target 1 then 10 else 6 := by
    simp only [pairKeep, decide_eq_true_eq]
  have hNonneg : 0 ≤ rowContinuation q s W target n m k := by
    unfold rowContinuation
    split_ifs <;> positivity
  have hZero (i : Fin 2) (hi : (law.active i).card = 0) :
      pairLawRun Occ2899.bodyDigits (r + 1) law ≤ rowContinuation q s W target n m k := by
    rw [pairLawRun, law.run_eq_zero_of_active_empty Occ2899.bodyDigits r i (Finset.card_eq_zero.mp hi)]
    exact hNonneg
  change pairLawRun Occ2899.bodyDigits (r + 1) law ≤ rowContinuation q s W target n m k
  by_cases hn₀ : n = 0
  · exact hZero 0 hn₀
  by_cases hm₀ : m = 0
  · exact hZero 1 hm₀
  let u := W.saturatedSingle q 0
  let v := W.saturatedPair 0 q 0 0
  have hSat (keep : pairKeep law = fun _ => false) : pairLawRun Occ2899.bodyDigits (r + 1) law ≤
      if tagsMatch target then (mixture 32 u v : ℚ) / scale else (v : ℚ) / scale := by
    have hB := posterior_pair_bound Occ2899.bodyDigits law g A B hRun
    rw [keep] at hB
    refine saturated_pair_fixed_point_le Occ2899.bodyDigits law.mass law.mass_nonneg law.mass_total target V hV
      g hg (fun a b => A a b 0) (fun a b => B a b 0) (fun b => hf₁ b 0) (fun a => hf₂ a 0) hgV
      (fun a b hab => hfV a b 0 (by omega)) ?_
    intro owners ho fresh seen hs
    have hCov : revealedCovers Occ2899.bodyDigits (fun _ => false) owners target fresh seen := by simp [revealedCovers]
    have hMiss : recordedHot (fun _ => false) owners target seen = ∅ := by
      ext a
      simp [recordedHot]
    have h := hB owners ho fresh seen hs hCov
    change pairLawRun Occ2899.bodyDigits r (revealedPairLaw (fun _ => false) owners target fresh seen hs) ≤ _
    by_cases ht : leafTag (fresh 0).1 = leafTag (fresh 1).1
    · simpa only [hMiss, Finset.card_empty, if_pos ht, observedPairValue] using h
    · simpa only [hMiss, Finset.card_empty, if_neg ht, observedPairValue] using h
  have hnq : n ≤ q := by simpa only [n, Fintype.card_fin] using Finset.card_le_univ (law.active 0)
  by_cases he : target 0 = target 1
  · have hSets := law.active_eq_of_target_eq he
    have ht : tagsMatch target := by unfold tagsMatch; rw [he]
    have hK : pairKeep law 0 = pairKeep law 1 := by simp only [pairKeep, hSets]
    by_cases hn : n ≤ 10
    · have hKeep' : pairKeep law = fun _ => true := by
        have h₀ : pairKeep law 0 = true := (hKeep 0).mpr (by simpa only [if_pos he] using hn)
        funext i
        fin_cases i
        · exact h₀
        · exact hK.symm.trans h₀
      have hB := posterior_pair_bound Occ2899.bodyDigits law g A B hRun
      rw [hKeep'] at hB
      have hCold : p ≤ if s = 0 then 1 / 5 else 8 / 31 := hpc ht
      have h := commonOwner_run_exact_row_le law hp hCold he (hHot he) (Nat.pos_of_ne_zero hn₀) hn V hV
        g A B hg hf₁ hf₂ hgV hfV hB
      simpa only [rowContinuation, if_pos he, Nat.min_eq_left (show n ≤ 11 by omega), pairLawRun] using h
    · have h₀ : pairKeep law 0 = false := Bool.eq_false_iff.mpr (fun hh => hn (by simpa only [if_pos he] using (hKeep 0).mp hh))
      have hKeep' : pairKeep law = fun _ => false := by
        funext i
        fin_cases i
        · exact h₀
        · exact hK.symm.trans h₀
      have h := hSat hKeep'
      rw [if_pos ht] at h
      have hc : min n 11 = 11 := Nat.min_eq_right (by omega)
      simpa only [rowContinuation, if_pos he, hc, layerSharedEntry, Nat.reduceEqDiff, false_or,
        if_neg (by omega : ¬ q < 11), ↓reduceIte, u, v] using h
  · have hSize : n + m + k ≤ q := law.active_hot_card_le he
    have hClampK : min k 10 = k := Nat.min_eq_left hkMax
    by_cases hn : n ≤ 6
    · by_cases hm : m ≤ 6
      · have h := distinctBoth_run_row_le law he hp hpOne hColdS hColdP (Nat.pos_of_ne_zero hn₀)
          (Nat.pos_of_ne_zero hm₀) hn hm hk g A B hg hf₁ hf₂ V hV hgV hfV hRun
        simpa only [rowContinuation, if_neg he, hClampK, Nat.min_eq_left (show n ≤ 7 by omega),
          Nat.min_eq_left (show m ≤ 7 by omega)] using h
      · have h := oneSaturated_run_row_le (s := s) law he hp hpOne 0 1 Fin.zero_ne_one (Nat.pos_of_ne_zero hn₀) hn
          (by omega : 7 ≤ m) g A B hg hf₁ hf₂ V hV hgV hfV hRun
        simpa only [rowContinuation, if_neg he, hClampK] using h
    · by_cases hm : m ≤ 6
      · have h := oneSaturated_run_row_le (s := s) law he hp hpOne 1 0 (Ne.symm Fin.zero_ne_one) (Nat.pos_of_ne_zero hm₀) hm
          (by omega : 7 ≤ n) g A B hg hf₁ hf₂ V hV hgV hfV hRun
        simpa only [rowContinuation, if_neg he, hClampK] using h
      · have hKeep' : pairKeep law = fun _ => false := by
          funext i
          apply Bool.eq_false_iff.mpr
          intro hh
          have h := (hKeep i).mp hh
          rw [if_neg he] at h
          fin_cases i
          · exact hn h
          · exact hm h
        have h := hSat hKeep'
        have hN : min n 7 = 7 := Nat.min_eq_right (by omega)
        have hM : min m 7 = 7 := Nat.min_eq_right (by omega)
        have hq : ¬ q < 7 + 7 := by omega
        simp only [rowContinuation, if_neg he, hN, hM, layerPairBranches, Nat.reduceEqDiff, false_or,
          if_neg hq, and_self, ↓reduceIte, u, v]
        split_ifs with ht
        · exact h.trans_eq (if_pos ht)
        · exact h.trans_eq (if_neg ht)

theorem initialRun_le_pairNum_v5 {q : ℕ} (hMono : ∀ r ≤ 9, SuffixMonotone q r) :
    initialRun q 2 Occ2899.bodyDigits ≤ (pairNum v5LocalTables q : ℚ) / scale := by
  refine initialRun_le_pairNum_of_rows q hMono ?_
  intro r hr ih
  let g := suffixSingle q r
  let A := suffixPair q r true
  let B := suffixPair q r false
  have hA := suffixPair_mono_left q r true
  have hB := suffixPair_mono_left q r false
  have hA' := suffixPair_mono_right q r true
  have hB' := suffixPair_mono_right q r false
  have mixMono {f g : ℕ → ℚ} (hf : Monotone f) (hg : Monotone g) : Monotone (fun a => max (g a) ((f a + 3 * g a) / 4)) := by
    intro a b hab
    apply max_le_max (hg hab)
    exact div_le_div_of_nonneg_right (add_le_add (hf hab) (mul_le_mul_of_nonneg_left (hg hab) (by norm_num))) (by norm_num)
  refine pairRows_of_continuation (pairSuffix q r) (pairSuffix_pair_size q r (by omega)) g A B (suffixSingle_mono q r)
    (fun b k => mixMono (hA b k) (hB b k)) (fun a k => mixMono (hA' a k) (hB' a k))
    (fun a ha => (suffixSingle_eq_of_supported (hMono r (by omega)) ha).le)
    (fun _ _ _ hab => suffixMix_later hr (hMono r (by omega)) hab) ?_
  intro next post hh hk
  simp only [pairSuffixBound] at ih
  have hr' : r ≠ 9 := by omega
  exact ih next _ post (by norm_num) (by simp only [hr', if_false, le_refl])
    (fun _ => by simp only [hr', if_false, le_refl]) hh (by simpa only [hr', if_false] using hk)

end ShrincsGolfCandidate.Bgs4.Ext2899.D180
