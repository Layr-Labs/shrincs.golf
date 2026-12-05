import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairDisjointV5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairFreeWindowsV5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairPosteriorV5

/-! Retain only the nonsaturated owner in a one-sided saturated transition. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open Occ TransitionAverage
open ShrincsGolfCandidate.RhoB2.DeBruijn
open ShrincsGolfCandidate.Fable.T1.PairDP.V5
open scoped BigOperators
set_option maxRecDepth 8192

def onlyKeep (i j : Fin 2) : Bool := decide (j = i)

def oneSaturatedTerm (W : Windows) (q d : ℕ) (i : Fin 2) (aligned : Prop) [Decidable aligned]
    (l l' : Fin 32) (v x : ℕ) : ℚ :=
  let pair (x : ℕ) := if i = 0 then W.saturatedPair (d - (v + x)) (q - d) v x
    else W.saturatedPair (d - (x + v)) (q - d) x v
  if aligned then
    if l = l' then (W.saturatedSingle (q - d) v : ℚ) / scale
    else (pair x : ℚ) / scale
  else (pair 0 : ℚ) / scale

theorem retainedIndices_onlyKeep {q : ℕ} {target : Fin 2 → Owner} {p : ℚ}
    (law : PairOwnerLaw q target p) (i : Fin 2) : retainedIndices law (onlyKeep i) = law.active i := by
  fin_cases i <;> simp [retainedIndices, onlyKeep, Fin.zero_ne_one, Ne.symm Fin.zero_ne_one]

theorem retainedSide_onlyKeep {q : ℕ} {target : Fin 2 → Owner} {p : ℚ}
    (law : PairOwnerLaw q target p) (h : target 0 ≠ target 1) (i : Fin 2) (a : retainedIndices law (onlyKeep i)) :
    retainedSide law a = i := by
  have ha : a.val ∈ law.active i := (congrArg (fun T => a.val ∈ T) (retainedIndices_onlyKeep law i)).mp a.property
  fin_cases i
  · exact (retainedSide_eq_zero_iff law a).mpr ha
  · have hn := fun h₀ => Finset.disjoint_left.mp (law.active_disjoint_of_target_ne h) h₀ ha
    exact if_neg hn

theorem retainedCovers_onlyKeep {q : ℕ} {target : Fin 2 → Owner} {p : ℚ}
    (law : PairOwnerLaw q target p) (hne : target 0 ≠ target 1) (i : Fin 2) (fresh : Fin 2 → LeafRank)
    (xs : retainedIndices law (onlyKeep i) → LeafRank) :
    retainedCovers Occ2899.bodyDigits (onlyKeep i) target (retainedSide law) fresh xs ↔
      oneOwnerCoverage (fresh i).1 (fresh i).2 xs := by
  simp only [retainedCovers, onlyKeep, decide_eq_true_eq, forall_eq, retainedSide_onlyKeep law hne, true_and, oneOwnerCoverage]

set_option maxHeartbeats 1500000 in
theorem oneSaturated_cohort_le {q s : ℕ} {target : Fin 2 → Owner} {p : ℚ}
    (law : PairOwnerLaw q target p) (hne : target 0 ≠ target 1) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (i j : Fin 2) (hij : i ≠ j) (fresh : Fin 2 → LeafRank)
    (g : ℕ → ℚ) (f : ℕ → ℕ → ℕ → ℚ) (hg : Monotone g)
    (hf₁ : ∀ b k, Monotone (fun a => f a b k)) (hf₂ : ∀ a k, Monotone (fun b => f a b k))
    (V : Values) (hV : V.pair.size = 11)
    (hgV : ∀ a ≤ q, g a ≤ (value1 V.single a : ℚ) / scale)
    (hfV : ∀ a b k, a + b + k ≤ q → f a b k ≤ (value2 (V.atHot k) a b : ℚ) / scale) :
    let d := (law.active i).card
    let S := retainedIndices law (onlyKeep i)
    productMean (fun a (z : Owner × LeafRank) => law.mass a z.1 * uniformMass LeafRank z.2)
      (maskedActualValue Occ2899.bodyDigits (onlyKeep i) target fresh g f) ≤
      productMean (fun _ : S => uniformMass LeafRank) (fun ls =>
        if oneOwnerCoverage (fresh i).1 (fresh i).2 ls then
          oneSaturatedTerm (exactWindows q s V) q d i (tagsMatch target) (fresh i).1 (fresh j).1
            (cohortHits ls (fresh i).1) (cohortHits ls (fresh j).1) else 0) := by
  classical
  let S := retainedIndices law (onlyKeep i)
  let d := (law.active i).card
  let C := {a // a ∉ S}
  let side := retainedSide law (keep := onlyKeep i)
  let l := (fresh i).1
  let l' := (fresh j).1
  let hot (_ : C) := True
  have hS : S = law.active i := retainedIndices_onlyKeep law i
  have hSd : S.card = d := congrArg Finset.card hS
  have hq : d ≤ q := by simpa only [d, Fintype.card_fin] using Finset.card_le_univ (law.active i)
  have hCard [Fintype {a : C // hot a}] : Fintype.card {a : C // hot a} = q - d := by
    let e : {a : C // hot a} ≃ {a // a ∈ (Finset.univ : Finset (Fin q)) \ S} :=
      ⟨fun a => ⟨a.val.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, a.val.property⟩⟩,
        fun a => ⟨⟨a.val, (Finset.mem_sdiff.mp a.property).2⟩, trivial⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hSd]
  have hZero [Fintype {a : C // ¬ hot a}] : Fintype.card {a : C // ¬ hot a} = 0 := by
    letI : IsEmpty {a : C // ¬ hot a} := ⟨fun a => a.property trivial⟩
    exact Fintype.card_of_isEmpty
  refine (maskedActualValue_cohort_le law hp hp₁ Occ2899.bodyDigits (onlyKeep i) fresh g f hg hf₁ hf₂ hot
    (fun _ h => (h trivial).elim)).trans ?_
  apply productMean_mono (fun _ => uniformLeafRank_nonneg)
  intro ls
  let v := cohortHits ls l
  let x := cohortHits ls l'
  let hit (j : Fin 2) := ∑ a : S,
    if nextOwner (target (side a)) (ls a).1 = nextOwner (target j) (fresh j).1 then (1 : ℕ) else 0
  have hHits (t : Fin 2) : hit t = if OwnerTransition.tag (target i).val = OwnerTransition.tag (target t).val then
      cohortHits ls (fresh t).1 else 0 := by
    by_cases h : OwnerTransition.tag (target i).val = OwnerTransition.tag (target t).val
    · rw [if_pos h]
      exact Finset.sum_congr rfl fun a _ => by
        simp only [side, retainedSide_onlyKeep law hne i a, nextOwner, Fin.mk.injEq, OwnerTransition.next_eq_iff, h, true_and]
    · rw [if_neg h]
      exact Finset.sum_eq_zero fun a _ => by
        simp only [side, retainedSide_onlyKeep law hne i a, nextOwner, Fin.mk.injEq, OwnerTransition.next_eq_iff, h, false_and, if_false]
  have hv : v ≤ d := (cohortHits_le ls l).trans_eq ((Fintype.card_coe S).trans hSd)
  have hSides : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (hij rfl).elim
  let hc := retainedCovers Occ2899.bodyDigits (onlyKeep i) target side fresh ls
  have hCov : hc ↔ oneOwnerCoverage l (fresh i).2 ls := retainedCovers_onlyKeep law hne i fresh ls
  change (if hc then
    (if distinctNext target fresh then pairAverage (Fintype.card {a : C // hot a}) (fun _ => 1 / 32) (fun ix jx =>
      pairAverage (Fintype.card {a : C // ¬ hot a}) (fun _ => p / 32) (fun a b =>
        f (hit 0 + ix + a) (hit 1 + jx + b) (S.card - (hit 0 + hit 1))))
     else average (1 / 32) (Fintype.card {a : C // hot a}) (fun ix =>
        average (p / 32) (Fintype.card {a : C // ¬ hot a}) (fun a => g (hit 0 + ix + a)))) else 0) ≤
    (if oneOwnerCoverage l (fresh i).2 ls then oneSaturatedTerm (exactWindows q s V) q d i (tagsMatch target) l l' v x else 0)
  by_cases h : hc
  · rw [if_pos h, if_pos (hCov.mp h), hCard, hZero, hSd, hHits 0, hHits 1]
    simp only [average, pairAverage, Nat.add_zero]
    have hNext : distinctNext target fresh ↔ ¬ (tagsMatch target ∧ (fresh 0).1 = (fresh 1).1) := by
      unfold distinctNext tagsMatch
      apply not_congr
      simp only [nextOwner, Fin.mk.injEq, OwnerTransition.next_eq_iff]
    by_cases ht : tagsMatch target
    · by_cases hl : l = l'
      · have he : ¬ distinctNext target fresh := by
          intro he
          apply (hNext.mp he)
          refine ⟨ht, ?_⟩
          rcases hSides with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hl
          · exact hl.symm
        rw [if_neg he]
        simp only [oneSaturatedTerm, if_pos ht, if_pos hl]
        have hTag : OwnerTransition.tag (target i).val = OwnerTransition.tag (target 0).val := by
          rcases hSides with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · rfl
          · exact ht.symm
        have hLeaf : (fresh 0).1 = l := by
          rcases hSides with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact hl.symm
        rw [if_pos hTag, hLeaf]
        exact saturatedSingle_exact_le hq hv g V hgV
      · have he : distinctNext target fresh := by
          apply hNext.mpr
          intro heq
          apply hl
          rcases hSides with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact heq.2
          · exact heq.2.symm
        rw [if_pos he]
        have hvx : v + x ≤ d := (cohortHits_add_le ls hl).trans_eq ((Fintype.card_coe S).trans hSd)
        simp only [oneSaturatedTerm, if_pos ht, if_neg hl]
        rcases hSides with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · unfold tagsMatch at ht
          simp only [if_true, if_pos ht]
          exact saturatedPair_exact_le (s := s) hq hvx (fun a b => f a b (d - (v + x))) V hV (fun a b hab => hfV a b _ hab)
        · unfold tagsMatch at ht
          simp only [if_neg (Ne.symm (Fin.zero_ne_one : (0 : Fin 2) ≠ 1)), if_true, if_pos ht.symm]
          exact saturatedPair_exact_le (s := s) hq (by omega : x + v ≤ d) (fun a b => f a b (d - (x + v))) V hV (fun a b hab => hfV a b _ hab)
    · have he : distinctNext target fresh := hNext.mpr fun h => ht h.1
      rw [if_pos he]
      simp only [oneSaturatedTerm, if_neg ht]
      rcases hSides with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · unfold tagsMatch at ht
        simp only [if_true, if_neg ht]
        exact saturatedPair_exact_le (s := s) hq (by simpa only [Nat.add_zero] using hv : v + 0 ≤ d)
          (fun a b => f a b (d - (v + 0))) V hV (fun a b hab => hfV a b _ hab)
      · unfold tagsMatch at ht
        simp only [if_neg (Ne.symm (Fin.zero_ne_one : (0 : Fin 2) ≠ 1)), if_true, if_neg (Ne.symm ht)]
        exact saturatedPair_exact_le (s := s) hq (by simpa only [Nat.zero_add] using hv : 0 + v ≤ d)
          (fun a b => f a b (d - (0 + v))) V hV (fun a b hab => hfV a b _ hab)
  · rw [if_neg h, if_neg (fun hn => h (hCov.mpr hn))]

end ShrincsGolfCandidate.Bgs4.Ext2899.D180
