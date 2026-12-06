import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairInitialAverageV5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairPosteriorV5

/-! Start the pair induction under the initial owner law. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open Occ TransitionAverage
open ShrincsGolfCandidate.RhoB2.DeBruijn
open ShrincsGolfCandidate.Fable.T1.PairDP.V5
open scoped BigOperators

theorem initialPairActive_card_left {q : ℕ} (targets : Fin 2 → Fin 16) (seen : Fin q → Option Bool) :
    (initialPairActive targets seen 0).card = countInitial seen false := by
  simp only [initialPairActive, countInitial, Fin.zero_ne_one, false_and, decide_false, Finset.sum_boole, Nat.cast_id]

theorem initialPairActive_card_right {q : ℕ} (targets : Fin 2 → Fin 16) (seen : Fin q → Option Bool)
    (hne : targets 0 ≠ targets 1) :
    (initialPairActive targets seen 1).card = countInitial seen true := by
  simp only [initialPairActive, countInitial, Finset.sum_boole, Nat.cast_id, true_and, eq_self, decide_eq_true hne]

set_option maxRecDepth 8192 in
/-- The first-layer laws with equal source tags use the stronger initial
    cold bound. Initial owner averaging combines the two tag branches. -/
theorem initialRun_le_of_ownerContinuation (q : ℕ) (digits : Fin BGS_NK → Codebook.BgsDigits)
    (V : Values) (g : ℕ → ℚ) (hg : Monotone g)
    (hSingle : ∀ a ≤ q, g a ≤ (value1 V.single a : ℚ) / scale)
    (f : Bool → ℕ → ℕ → ℚ) (hf₁ : ∀ t b, Monotone (fun a => f t a b))
    (hf₂ : ∀ t a, Monotone (f t a))
    (hMerge : ∀ a b, a + b ≤ q → (1 / 5 : ℚ) * f true a b + (4 / 5 : ℚ) * f false a b ≤
      (value2 (V.atHot 0) a b : ℚ) / scale)
    (hRun : ∀ (target : Fin 2 → Owner) (p : ℚ) (law : PairOwnerLaw q target p),
      0 ≤ p → p ≤ 3 / 14 → (tagsMatch target → p ≤ 1 / 5) → law.hot = ∅ →
      pairLawRun digits 9 law ≤ ownerContinuationValue g (fun a b _ => f true a b)
        (fun a b _ => f false a b) target (law.active 0).card (law.active 1).card 0) :
    initialRun q 2 digits ≤ (fromInitialOwners q V : ℚ) / scale := by
  refine fromInitialOwners_tags_bounds_of_support q digits V g hg hSingle f hf₁ hf₂ hMerge ?_
  intro targets seen hs
  let t (i : Fin 2) := pairInitialOwner (targets i)
  let law := pairInitialLaw targets seen hs
  have hSame : t 0 = t 1 ↔ targets 0 = targets 1 := by
    exact ⟨fun h => Fin.ext (congrArg (fun x : Owner => x.val) h), congrArg pairInitialOwner⟩
  have hTag : tagsMatch t ↔ OwnerTransition.tag (targets 0).val = OwnerTransition.tag (targets 1).val := Iff.rfl
  have hL : (law.active 0).card = countInitial seen false := initialPairActive_card_left targets seen
  change pairLawRun digits 9 law ≤ _
  by_cases ht : tagsMatch t
  · let A := pairInitialAlignedLaw targets seen hs (hTag.mp ht)
    have h := hRun t (1 / 5) A (by norm_num) (by norm_num) (fun _ => le_rfl) rfl
    have h₀ : A.active 0 = law.active 0 := rfl
    have h₁ : A.active 1 = law.active 1 := rfl
    change pairLawRun digits 9 law ≤ _ at h
    rw [h₀, h₁, hL, ownerContinuationValue, if_pos ht] at h
    by_cases he : targets 0 = targets 1
    · simpa only [if_pos he, if_pos (hSame.mpr he)] using h
    · have hR : (law.active 1).card = countInitial seen true := initialPairActive_card_right targets seen he
      simpa only [if_neg he, if_neg (fun h => he (hSame.mp h)), hR, hTag.mp ht, decide_true] using h
  · have he : targets 0 ≠ targets 1 := fun h => ht (hTag.mpr (congrArg (fun x : Fin 16 => OwnerTransition.tag x.val) h))
    have hR : (law.active 1).card = countInitial seen true := initialPairActive_card_right targets seen he
    have h := hRun t (if targets 0 = targets 1 then 1 / 5 else 3 / 14) law
      (by rw [if_neg he]; norm_num) (by rw [if_neg he]) (fun h => (ht h).elim) rfl
    rw [ownerContinuationValue, if_neg (fun h => he (hSame.mp h)), if_neg ht, hL, hR] at h
    simpa only [if_neg he, show ¬ OwnerTransition.tag (targets 0).val = OwnerTransition.tag (targets 1).val from
      fun h => ht (hTag.mpr h), decide_false] using h

end ShrincsGolfCandidate.Bgs4.Ext2899.D180
