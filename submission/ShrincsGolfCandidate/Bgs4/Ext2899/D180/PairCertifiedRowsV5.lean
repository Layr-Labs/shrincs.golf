import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairRowsV5
import ShrincsGolfCandidate.Fable.T1.PairRowTableV5

/-! The coverage induction also accepts window bounds certified by the
    accelerated recurrence. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open Occ TransitionAverage
open ShrincsGolfCandidate.RhoB2.DeBruijn
open ShrincsGolfCandidate.Fable.T1.PairDP.V5
open ShrincsGolfCandidate.Fable.T1.BgsRhoTables (v5LocalTables)

def certifiedValues (rows : ℕ → RowTable) : ℕ → Values
  | 0 => initial
  | r + 1 => (rows r).values (8 - r)

structure PairRowsCertified (q : ℕ) (rows : ℕ → RowTable) : Prop where
  window : ∀ r < 9, ∃ W, WindowLE q (8 - r) (exactWindows q (8 - r) (certifiedValues rows r)) W ∧
    computeRowTable q (8 - r) W = rows r
  adjacent : ∀ r < 9, (rows r).adjacencyCheck q = true

private def g (q : ℕ) (rows : ℕ → RowTable) (r a : ℕ) : ℚ :=
  (singleEnvelope q (certifiedValues rows r).single a : ℚ) / scale

private def branch (rows : ℕ → RowTable) (t : Bool) (k : ℕ) : ℕ → PairValues
  | 0 => initial.atHot 0
  | r + 1 => (rows r).branch t k

private def f (q : ℕ) (rows : ℕ → RowTable) (r : ℕ) (t : Bool) (a b k : ℕ) : ℚ :=
  (pairEnvelope q (min k 10) (branch rows t k r) a b : ℚ) / scale

private theorem gMono (q : ℕ) (rows : ℕ → RowTable) (r : ℕ) : Monotone (g q rows r) := fun _ _ hab =>
  div_le_div_of_nonneg_right (by exact_mod_cast singleEnvelope_mono q (certifiedValues rows r).single hab) (by positivity)

private theorem fMonoL (q : ℕ) (rows : ℕ → RowTable) (r : ℕ) (t : Bool) (b k : ℕ) :
    Monotone (fun a => f q rows r t a b k) := fun _ _ hab => div_le_div_of_nonneg_right
  (by exact_mod_cast pairEnvelope_mono_left q (min k 10) (branch rows t k r) b hab) (by positivity)

private theorem fMonoR (q : ℕ) (rows : ℕ → RowTable) (r : ℕ) (t : Bool) (a k : ℕ) :
    Monotone (fun b => f q rows r t a b k) := fun _ _ hab => div_le_div_of_nonneg_right
  (by exact_mod_cast pairEnvelope_mono_right q (min k 10) (branch rows t k r) a hab) (by positivity)

private theorem gExact {q : ℕ} {rows : ℕ → RowTable} (h : PairRowsCertified q rows) {r a : ℕ} (hr : r ≤ 9) (ha : a ≤ q) :
    g q rows r a = (value1 (certifiedValues rows r).single a : ℚ) / scale := by
  unfold g
  cases r with
  | zero =>
    change (singleEnvelope q initial.single a : ℚ) / scale = (value1 initial.single a : ℚ) / scale
    have hMono : feasibleSingleMonotone q initial.single := (pairSuffix_mono_zero q).single
    rw [singleEnvelope_eq_of_feasible _ _ hMono _ ha]
  | succ r =>
    change (singleEnvelope q (rows r).single a : ℚ) / scale = (value1 (rows r).single a : ℚ) / scale
    rw [singleEnvelope_eq_of_feasible _ _ ((rows r).singleMonotone_of_check q (h.adjacent r (by omega))) _ ha]

private theorem fExact {q : ℕ} {rows : ℕ → RowTable} (h : PairRowsCertified q rows) {r a b k : ℕ}
    (hr : r ≤ 9) (t : Bool) (hab : a + b + k ≤ q) :
    f q rows r t a b k = (value2 (branch rows t k r) a b : ℚ) / scale := by
  have hK : min k 10 ≤ 10 := Nat.min_le_right _ _
  have hCount : a + b + min k 10 ≤ q := by omega
  unfold f
  cases r with
  | zero =>
    have hMono : feasiblePairMonotone q (min k 10) (initial.atHot 0) := (pairSuffix_mono_zero q).branch t _ hK
    change (pairEnvelope q (min k 10) (initial.atHot 0) a b : ℚ) / scale = (value2 (initial.atHot 0) a b : ℚ) / scale
    rw [pairEnvelope_eq_of_feasible _ _ _ hMono _ _ hCount]
  | succ r =>
    have hMono := (rows r).branchMonotone_of_check q (min k 10) hK t (h.adjacent r (by omega))
    rw [RowTable.branch_clamp] at hMono
    change (pairEnvelope q (min k 10) ((rows r).branch t k) a b : ℚ) / scale = (value2 ((rows r).branch t k) a b : ℚ) / scale
    rw [pairEnvelope_eq_of_feasible _ _ _ hMono _ _ hCount]

private theorem fMixed {q : ℕ} {rows : ℕ → RowTable} (h : PairRowsCertified q rows) {r a b k : ℕ}
    (hr : r < 9) (hab : a + b + k ≤ q) :
    max (f q rows r false a b k) ((f q rows r true a b k + 3 * f q rows r false a b k) / 4) ≤
      (value2 ((certifiedValues rows r).atHot k) a b : ℚ) / scale := by
  rw [fExact h (by omega) true hab, fExact h (by omega) false hab]
  cases r with
  | zero =>
    simp only [branch, certifiedValues, value2_initial]
    rw [div_self (by unfold scale; positivity)]
    norm_num
  | succ r =>
    simp only [branch, certifiedValues, RowTable.value_atHot, RowTable.value_branch, Bool.true_eq, Bool.false_eq_true, if_true, if_false]
    let e := (rows r).get k a b
    have hs : 8 - r ≠ 0 := by omega
    apply max_le
    · rw [tagMixture, if_neg hs]
      exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) (by positivity)
    · calc
        _ = (1 / 4 : ℚ) * ((e.1 : ℚ) / scale) + (1 - 1 / 4) * ((e.2 : ℚ) / scale) := by ring
        _ ≤ _ := tagMixture_bounds (8 - r) e.1 e.2 (1 / 4) (by norm_num) (fun he => (hs he).elim) (fun _ => le_rfl)

private theorem rowContinuation_le {q s a b k : ℕ} {target : Fin 2 → Owner} {A B : Windows} (h : WindowLE q s A B) :
    rowContinuation q s A target a b k ≤ rowContinuation q s B target a b k := by
  have h1 := layerSharedEntry_mono v5LocalTables h (min a 11) (Nat.min_le_right _ _)
  have h2 := layerPairBranches_mono v5LocalTables h (min k 10) (min a 7) (min b 7)
    (Nat.min_le_right _ _) (Nat.min_le_right _ _) (Nat.min_le_right _ _)
  unfold rowContinuation
  by_cases ht : target 0 = target 1
  · simp only [if_pos ht]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h1) (by positivity)
  · simp only [if_neg ht]
    by_cases htag : tagsMatch target
    · simp only [if_pos htag]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h2.1) (by positivity)
    · simp only [if_neg htag]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h2.2) (by positivity)

private def runBound (q : ℕ) (rows : ℕ → RowTable) (r : ℕ) : Prop :=
  ∀ (target : Fin 2 → Owner) (p : ℚ) (law : PairOwnerLaw q target p),
    0 ≤ p → p ≤ (if r = 9 then 3 / 14 else 8 / 31) →
    (tagsMatch target → p ≤ (if r = 9 then 1 / 5 else 8 / 31)) →
    (target 0 = target 1 → law.hot = ∅) → law.hot.card ≤ (if r = 9 then 0 else 10) →
    pairLawRun Occ2899.bodyDigits r law ≤ ownerContinuationValue (g q rows r) (f q rows r true) (f q rows r false)
      target (law.active 0).card (law.active 1).card law.hot.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem initialRun_le_certifiedRows {q : ℕ} {rows : ℕ → RowTable} (h : PairRowsCertified q rows) :
    initialRun q 2 Occ2899.bodyDigits ≤ (fromInitialOwners q (certifiedValues rows 9) : ℚ) / scale := by
  have hSize (r : ℕ) : (certifiedValues rows r).pair.size = 11 := by
    cases r with
    | zero => rfl
    | succ r => simp only [certifiedValues, RowTable.values, Array.size_ofFn]
  have hMix {p q : ℕ → ℚ} (hp : Monotone p) (hq : Monotone q) : Monotone (fun a => max (q a) ((p a + 3 * q a) / 4)) := by
    intro a b hab
    exact max_le_max (hq hab) (div_le_div_of_nonneg_right
      (add_le_add (hp hab) (mul_le_mul_of_nonneg_left (hq hab) (by norm_num))) (by norm_num))
  have hRun : ∀ r ≤ 9, runBound q rows r := by
    intro r hr
    induction r with
    | zero => exact pairSuffixBound_zero q
    | succ r ih =>
      have hr' : r < 9 := by omega
      have hR : r ≠ 9 := by omega
      obtain ⟨W, hW, hRows⟩ := h.window r hr'
      have hPrev := ih (by omega)
      have hStep := pairRows_of_continuation (s := 8 - r) (certifiedValues rows r) (hSize r) (g q rows r)
        (f q rows r true) (f q rows r false) (gMono q rows r)
        (fun b k => hMix (fMonoL q rows r true b k) (fMonoL q rows r false b k))
        (fun a k => hMix (fMonoR q rows r true a k) (fMonoR q rows r false a k))
        (fun _ ha => (gExact h (by omega) ha).le) (fun _ _ _ hab => fMixed h hr' hab)
        (fun next post hh hk => hPrev next _ post (by norm_num) (by simp [hR]) (fun _ => by simp [hR]) hh (by simpa [hR] using hk))
      intro target p law hp hp₁ hpc hHot hk
      have he : (r + 1 = 9) = (8 - r = 0) := propext (by omega)
      simp only [he] at hp₁ hpc hk
      refine ((hStep target p law hp hp₁ hpc hHot hk).trans (rowContinuation_le hW)).trans_eq ?_
      have hCard : (law.active 0).card ≤ q := by simpa only [Fintype.card_fin] using Finset.card_le_univ (law.active 0)
      unfold rowContinuation ownerContinuationValue
      by_cases ht : target 0 = target 1
      · rw [if_pos ht, if_pos ht, gExact h hr hCard, certifiedValues, ← hRows, computeRowTable_values, value1_layerFromWindows]
      · have hab := law.active_hot_card_le ht
        rw [if_neg ht, if_neg ht, fExact h hr true hab, fExact h hr false hab]
        simp only [branch, ← hRows, RowTable.value_branch, computeRowTable_get]
        by_cases hTag : tagsMatch target
        · simp only [if_pos hTag, if_true, Bool.true_eq]
        · simp only [if_neg hTag, if_false, Bool.false_eq_true]
  refine initialRun_le_of_ownerContinuation q Occ2899.bodyDigits (certifiedValues rows 9) (g q rows 9)
    (gMono q rows 9) (fun _ ha => (gExact h le_rfl ha).le) (fun t a b => f q rows 9 t a b 0)
    (fun t b => fMonoL q rows 9 t b 0) (fun t a => fMonoR q rows 9 t a 0) ?_ ?_
  · intro a b hab
    have hab' : a + b + 0 ≤ q := by simpa only [Nat.add_zero] using hab
    rw [fExact h le_rfl true hab', fExact h le_rfl false hab']
    simp only [branch, certifiedValues, RowTable.value_atHot, RowTable.value_branch, if_true, if_false,
      Bool.true_eq, Bool.false_eq_true, Nat.reduceSub]
    have he : (4 / 5 : ℚ) = 1 - 1 / (5 : ℕ) := by norm_num
    rw [he]
    exact mixture_bounds 5 ((rows 8).get 0 a b).1 ((rows 8).get 0 a b).2 (by decide)
  · intro target p law hp hp₁ hpc hHot
    have hK : law.hot.card = 0 := by rw [hHot, Finset.card_empty]
    have hO := hRun 9 le_rfl target p law hp hp₁ hpc (fun _ => hHot) (by simp [hK])
    rw [hK] at hO
    unfold ownerContinuationValue at hO ⊢
    by_cases ht : target 0 = target 1
    · simpa only [if_pos ht] using hO
    · simpa only [if_neg ht] using hO

end ShrincsGolfCandidate.Bgs4.Ext2899.D180
