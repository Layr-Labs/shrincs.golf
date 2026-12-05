import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairSuffixV5
import ShrincsGolfCandidate.Bgs4.Ext2899.OccTraceBridgeV5

/-! Backward induction for the nine coverage layers. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open Occ TransitionAverage
open ShrincsGolfCandidate.RhoB2.DeBruijn
open ShrincsGolfCandidate.Fable.T1.PairDP.V5
open ShrincsGolfCandidate.Fable.T1.BgsRhoTables (v5LocalTables)

def pairSuffixBound (q r : ℕ) : Prop :=
  ∀ (target : Fin 2 → Owner) (p : ℚ) (law : PairOwnerLaw q target p),
    0 ≤ p → p ≤ (if r = 9 then 3 / 14 else 8 / 31) →
    (tagsMatch target → p ≤ (if r = 9 then 1 / 5 else 8 / 31)) →
    (target 0 = target 1 → law.hot = ∅) → law.hot.card ≤ (if r = 9 then 0 else 10) →
    pairLawRun Occ2899.bodyDigits r law ≤ ownerContinuationValue (suffixSingle q r)
      (suffixPair q r true) (suffixPair q r false) target (law.active 0).card (law.active 1).card law.hot.card

theorem pairSuffixBound_zero (q : ℕ) : pairSuffixBound q 0 := by
  intro target p law _ _ _ _ _
  have ho : pairLawRun Occ2899.bodyDigits 0 law = 1 := productMean_const law.mass law.mass_total 1
  rw [ho, ownerContinuationValue]
  by_cases h : target 0 = target 1
  · rw [if_pos h]
    have ha : (law.active 0).card ≤ q := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ (law.active 0)
    rw [suffixSingle_zero ha]
  · rw [if_neg h]
    have ha := law.active_hot_card_le h
    rw [suffixPair_zero true ha, suffixPair_zero false ha]
    simp

def rowContinuation (q s : ℕ) (W : Windows) (target : Fin 2 → Owner) (a b k : ℕ) : ℚ :=
  let e := layerPairBranches v5LocalTables q s W (min k 10) (min a 7) (min b 7)
  if target 0 = target 1 then (layerSharedEntry v5LocalTables q W (min a 11) : ℚ) / scale
  else (if tagsMatch target then (e.1 : ℚ) else (e.2 : ℚ)) / scale

def pairRowSound (q r s : ℕ) (V : Values) : Prop :=
  ∀ (target : Fin 2 → Owner) (p : ℚ) (law : PairOwnerLaw q target p),
    0 ≤ p → p ≤ (if s = 0 then 3 / 14 else 8 / 31) →
    (tagsMatch target → p ≤ (if s = 0 then 1 / 5 else 8 / 31)) →
    (target 0 = target 1 → law.hot = ∅) → law.hot.card ≤ (if s = 0 then 0 else 10) →
    pairLawRun Occ2899.bodyDigits (r + 1) law ≤
      rowContinuation q s (exactWindows q s V) target (law.active 0).card (law.active 1).card law.hot.card

theorem pairSuffixBound_succ {q r : ℕ} (hr : r < 9) (hMono : SuffixMonotone q (r + 1))
    (hStep : pairRowSound q r (8 - r) (pairSuffix q r)) : pairSuffixBound q (r + 1) := by
  intro target p law hp hp₁ hpc hHot hk
  have he : (r + 1 = 9) = (8 - r = 0) := propext (by omega)
  simp only [he] at hp₁ hpc hk
  refine (hStep target p law hp hp₁ hpc hHot hk).trans_eq ?_
  have ha : (law.active 0).card ≤ q := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (law.active 0)
  unfold rowContinuation ownerContinuationValue
  by_cases ht : target 0 = target 1
  · simp only [if_pos ht]
    rw [suffixSingle_eq_of_supported hMono ha, pairSuffix_succ q r hr, layer, value1_layerFromWindows]
  · simp only [if_neg ht]
    have hab := law.active_hot_card_le ht
    rw [suffixPair_eq_of_supported hMono true hab, suffixPair_eq_of_supported hMono false hab]
    simp only [suffixBranch, value2_branchMatrix]
    by_cases h : tagsMatch target
    · simp only [if_pos h, Bool.true_eq, if_true]
    · simp only [if_neg h, Bool.false_eq_true, if_false]

/-- It suffices to establish each local row bound from the next posterior
    continuation. The induction then averages the validated first layer. -/
theorem initialRun_le_pairNum_of_rows (q : ℕ)
    (hMono : ∀ r ≤ 9, SuffixMonotone q r)
    (hRows : ∀ r < 9, pairSuffixBound q r → pairRowSound q r (8 - r) (pairSuffix q r)) :
    initialRun q 2 Occ2899.bodyDigits ≤ (pairNum v5LocalTables q : ℚ) / scale := by
  have hRun : ∀ r ≤ 9, pairSuffixBound q r := by
    intro r hr
    induction r with
    | zero => exact pairSuffixBound_zero q
    | succ r ih =>
      exact pairSuffixBound_succ (by omega) (hMono (r + 1) hr) (hRows r (by omega) (ih (by omega)))
  rw [pairNum_eq_suffix]
  refine initialRun_le_of_ownerContinuation q Occ2899.bodyDigits (pairSuffix q 9) (suffixSingle q 9)
    (suffixSingle_mono q 9) (fun a ha => (suffixSingle_eq_of_supported (hMono 9 le_rfl) ha).le)
    (fun t a b => suffixPair q 9 t a b 0) (fun t b => suffixPair_mono_left q 9 t b 0)
    (fun t a => suffixPair_mono_right q 9 t a 0) (fun a b hab => suffixMix_initial (hMono 9 le_rfl) hab) ?_
  intro target p law hp hpp hCold hHot
  have hk : law.hot.card = 0 := by rw [hHot, Finset.card_empty]
  have h := hRun 9 le_rfl target p law hp (by simpa only [if_true] using hpp)
    (fun hx => by simpa only [if_true] using hCold hx) (fun _ => hHot) (by simp [hk])
  rw [hk] at h
  exact h

end ShrincsGolfCandidate.Bgs4.Ext2899.D180
