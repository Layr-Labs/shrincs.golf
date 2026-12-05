import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairStartV5
import ShrincsGolfCandidate.Fable.T1.PairMonotonicityV5
import ShrincsGolfCandidate.Fable.T1.BgsRhoTables

/-! Suffix continuations and their monotone extensions on feasible counts. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open Occ TransitionAverage
open ShrincsGolfCandidate.RhoB2.DeBruijn
open ShrincsGolfCandidate.Fable.T1.PairDP.V5
open ShrincsGolfCandidate.Fable.T1.BgsRhoTables (v5LocalTables)

def pairSuffix (q r : ℕ) : Values := ((List.range' (9 - r) r).foldr (layer v5LocalTables q) initial)

theorem pairSuffix_succ (q r : ℕ) (hr : r < 9) :
    pairSuffix q (r + 1) = layer v5LocalTables q (8 - r) (pairSuffix q r) := by
  have h₀ : 9 - (r + 1) = 8 - r := by omega
  have h₁ : 8 - r + 1 = 9 - r := by omega
  simp only [pairSuffix, h₀, List.range'_succ, h₁, List.foldr_cons]

theorem pairNum_eq_suffix (q : ℕ) : pairNum v5LocalTables q = fromInitialOwners q (pairSuffix q 9) := by
  simp only [pairNum, pairSuffix, List.range_eq_range']

def suffixBranch (q r : ℕ) (aligned : Bool) (k : ℕ) : PairValues :=
  match r with
  | 0 => initial.atHot 0
  | t + 1 => branchMatrix v5LocalTables q (8 - t) (exactWindows q (8 - t) (pairSuffix q t)) aligned k

structure SuffixMonotone (q r : ℕ) : Prop where
  single : feasibleSingleMonotone q (pairSuffix q r).single
  branch : ∀ t k, k ≤ 10 → feasiblePairMonotone q k (suffixBranch q r t k)

def suffixSingle (q r a : ℕ) : ℚ := (singleEnvelope q (pairSuffix q r).single a : ℚ) / scale

def suffixPair (q r : ℕ) (tag : Bool) (a b k : ℕ) : ℚ :=
  (pairEnvelope q (min k 10) (suffixBranch q r tag k) a b : ℚ) / scale

theorem suffixSingle_mono (q r : ℕ) : Monotone (suffixSingle q r) := fun _ _ hab =>
  div_le_div_of_nonneg_right (by exact_mod_cast singleEnvelope_mono q (pairSuffix q r).single hab) (by positivity)

theorem suffixPair_mono_left (q r : ℕ) (tag : Bool) (b k : ℕ) : Monotone (fun a => suffixPair q r tag a b k) :=
  fun _ _ hab => div_le_div_of_nonneg_right
    (by exact_mod_cast pairEnvelope_mono_left q (min k 10) (suffixBranch q r tag k) b hab) (by positivity)

theorem suffixPair_mono_right (q r : ℕ) (tag : Bool) (a k : ℕ) : Monotone (fun b => suffixPair q r tag a b k) :=
  fun _ _ hab => div_le_div_of_nonneg_right
    (by exact_mod_cast pairEnvelope_mono_right q (min k 10) (suffixBranch q r tag k) a hab) (by positivity)

theorem suffixSingle_eq_of_supported {q r a : ℕ} (h : SuffixMonotone q r) (ha : a ≤ q) :
    suffixSingle q r a = (value1 (pairSuffix q r).single a : ℚ) / scale := by
  rw [suffixSingle, singleEnvelope_eq_of_feasible _ _ h.single _ ha]

theorem suffixBranch_clamp (q r : ℕ) (tag : Bool) (k : ℕ) :
    suffixBranch q r tag (min k 10) = suffixBranch q r tag k := by
  cases r <;> simp only [suffixBranch, branchMatrix, Nat.min_assoc, Nat.min_self]

theorem suffixPair_eq_of_supported {q r a b k : ℕ} (h : SuffixMonotone q r) (t : Bool) (hab : a + b + k ≤ q) :
    suffixPair q r t a b k = (value2 (suffixBranch q r t k) a b : ℚ) / scale := by
  have hm := h.branch t (min k 10) (Nat.min_le_right _ _)
  rw [suffixBranch_clamp] at hm
  rw [suffixPair, pairEnvelope_eq_of_feasible _ _ _ hm _ _ (by omega)]

theorem pairSuffix_mix_succ (q r k a b : ℕ) (hr : r < 9) :
    value2 ((pairSuffix q (r + 1)).atHot k) a b = tagMixture (8 - r)
      (value2 (suffixBranch q (r + 1) true k) a b) (value2 (suffixBranch q (r + 1) false k) a b) := by
  rw [pairSuffix_succ q r hr]
  exact value2_layer_branchMatrix v5LocalTables q (8 - r) (exactWindows q (8 - r) (pairSuffix q r)) k a b

theorem pairSuffix_mix_later {q r a b k : ℕ} (hr : r < 8) (hMono : SuffixMonotone q (r + 1)) (h : a + b + k ≤ q) :
    let A := suffixPair q (r + 1) true a b k
    let B := suffixPair q (r + 1) false a b k
    max B ((A + 3 * B) / 4) ≤ (value2 ((pairSuffix q (r + 1)).atHot k) a b : ℚ) / scale := by
  rw [pairSuffix_mix_succ q r k a b (by omega)]
  simp only [suffixPair_eq_of_supported hMono _ h, tagMixture, if_neg (by omega : 8 - r ≠ 0)]
  apply max_le
  · exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) (by positivity)
  · let A := value2 (suffixBranch q (r + 1) true k) a b
    let B := value2 (suffixBranch q (r + 1) false k) a b
    change ((A : ℚ) / scale + 3 * ((B : ℚ) / scale)) / 4 ≤ ((max B (mixture 4 A B) : ℕ) : ℚ) / scale
    calc
      _ = (1 / 4 : ℚ) * ((A : ℚ) / scale) + (1 - 1 / 4) * ((B : ℚ) / scale) := by ring
      _ ≤ (mixture 4 A B : ℚ) / scale := mixture_bounds 4 A B (by decide)
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) (by positivity)

private theorem value1_initial (a : ℕ) : value1 initial.single a = scale := by
  have ha : min a 11 < 12 := by omega
  simp only [value1, initial, Array.getElem?_replicate, ha, ↓reduceIte, Option.getD_some]

theorem value2_initial (k a b : ℕ) : value2 (initial.atHot k) a b = scale := by
  have hk : min k 10 < 11 := by omega
  have ha : min a 7 < 8 := by omega
  have hb : min b 7 < 8 := by omega
  simp only [Values.atHot, value2, initial, Array.getElem?_replicate, ha, hb, hk, ↓reduceIte, Option.getD_some]

theorem pairSuffix_mono_zero (q : ℕ) : SuffixMonotone q 0 := by
  constructor
  · intro a b _ _
    change value1 initial.single a ≤ value1 initial.single b
    rw [value1_initial, value1_initial]
  · intro t k _ a b c d _ _ _ _ _
    change value2 (initial.atHot 0) a b ≤ value2 (initial.atHot 0) c d
    rw [value2_initial, value2_initial]

theorem suffixSingle_zero {q a : ℕ} (ha : a ≤ q) : suffixSingle q 0 a = 1 := by
  rw [suffixSingle_eq_of_supported (pairSuffix_mono_zero q) ha]
  change (value1 initial.single a : ℚ) / scale = _
  rw [value1_initial, div_self (by unfold scale; positivity)]

theorem suffixPair_zero {q a b k : ℕ} (t : Bool) (hab : a + b + k ≤ q) : suffixPair q 0 t a b k = 1 := by
  rw [suffixPair_eq_of_supported (pairSuffix_mono_zero q) t hab]
  change (value2 (initial.atHot 0) a b : ℚ) / scale = _
  rw [value2_initial, div_self (by unfold scale; positivity)]

theorem suffixMix_initial {q a b : ℕ} (hMono : SuffixMonotone q 9) (hab : a + b ≤ q) :
    (1 / 5 : ℚ) * suffixPair q 9 true a b 0 + (4 / 5 : ℚ) * suffixPair q 9 false a b 0 ≤
      (value2 ((pairSuffix q 9).atHot 0) a b : ℚ) / scale := by
  have h : a + b + 0 ≤ q := by simpa only [Nat.add_zero] using hab
  rw [pairSuffix_mix_succ q 8 0 a b (by decide), suffixPair_eq_of_supported hMono true h, suffixPair_eq_of_supported hMono false h]
  have he : (4 / 5 : ℚ) = 1 - 1 / (5 : ℕ) := by norm_num
  rw [he]
  exact mixture_bounds 5 (value2 (suffixBranch q 9 true 0) a b) (value2 (suffixBranch q 9 false 0) a b) (by decide)

theorem suffixMix_later {q r a b k : ℕ} (hr : r < 9) (hMono : SuffixMonotone q r) (hab : a + b + k ≤ q) :
    let A := suffixPair q r true a b k
    let B := suffixPair q r false a b k
    max B ((A + 3 * B) / 4) ≤ (value2 ((pairSuffix q r).atHot k) a b : ℚ) / scale := by
  cases r with
  | zero =>
    change max (suffixPair q 0 false a b k) ((suffixPair q 0 true a b k + 3 * suffixPair q 0 false a b k) / 4) ≤
      (value2 (initial.atHot k) a b : ℚ) / scale
    rw [suffixPair_zero true hab, suffixPair_zero false hab, value2_initial, div_self (by unfold scale; positivity)]
    norm_num
  | succ r => exact pairSuffix_mix_later (by omega) hMono hab

theorem pairSuffix_pair_size (q r : ℕ) (hr : r ≤ 9) : (pairSuffix q r).pair.size = 11 := by
  cases r with
  | zero => rfl
  | succ r => rw [pairSuffix_succ q r (by omega), layer_pair_size]

def suffixAdjacencyCheck (q r : ℕ) : Bool :=
  match r with
  | 0 => true
  | t + 1 => singleAdjacencyCheck q (pairSuffix q (t + 1)).single &&
    branchAdjacencyCheck v5LocalTables q (8 - t) (exactWindows q (8 - t) (pairSuffix q t))

theorem suffixMonotone_of_check (q r : ℕ) (h : suffixAdjacencyCheck q r = true) : SuffixMonotone q r := by
  cases r with
  | zero => exact pairSuffix_mono_zero q
  | succ r =>
    simp only [suffixAdjacencyCheck, Bool.and_eq_true] at h
    constructor
    · exact feasibleSingleMonotone_of_check _ _ h.1
    · intro t k hk
      exact branchMonotone_of_check _ _ _ _ h.2 t k hk

end ShrincsGolfCandidate.Bgs4.Ext2899.D180
