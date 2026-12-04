/-
PLANNING SKELETON, integration step (INT stream, l1/b-int). No `sorry` in this file.

Connections between the finished streams' theorems and the hypotheses other streams stated against the
skeleton:

* `rateFacts : Prob.RateFacts` — PROB's exact counts (`AdmissibleCount`, `LayerAcceptCount lowerLayer`,
  `LayerAcceptCount topLayer`) from SPEC-A's `admissible_density` and `card_accepted_answers`, with NUM's
  `lowerLayer_count` / `topLayer_count` for PROB's `layerCount`;
* `layerMessageLocal : Prob.LayerMessageLocal` — SPEC-B's `layerMessage_local'`.
-/
import ShrincsGolfCandidate.BigRung.Prob.M2
import ShrincsGolfCandidate.BigRung.Spec.Correct
import ShrincsGolfCandidate.BigRung.Spec.Digest
import ShrincsGolfCandidate.BigRung.Spec.Bridge

namespace ShrincsGolfCandidate.BigRung.Skeleton

open ShrincsGolf

theorem card_filter_eq_natCard {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = Nat.card {a // p a} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- PROB's `AdmissibleCount` from SPEC-A's `admissible_density`. -/
theorem admissibleCount : Prob.AdmissibleCount := by
  unfold Prob.AdmissibleCount
  rw [card_filter_eq_natCard]
  have h := Spec.admissible_density
  have hden : ADMISSIBLE_DEN = 2 ^ 180 := by decide
  rw [hden, show (2 : ℕ) ^ 256 = 2 ^ 76 * 2 ^ 180 by norm_num, ← mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_right (by positivity) h

/-- PROB's `LayerAcceptCount` for layer `i` from SPEC-A's `card_accepted_answers`. -/
theorem layerAcceptCount_of (i : Fin LAYERS) (hc : Num.layerCount (layer i) = layerCodewords i) :
    Prob.LayerAcceptCount (layer i) := by
  unfold Prob.LayerAcceptCount
  rw [card_filter_eq_natCard, Spec.card_accepted_answers, hc]

/-- **The rate facts** (PROB's `RateFacts`), now a theorem. -/
theorem rateFacts : Prob.RateFacts where
  digest := admissibleCount
  lower := layerAcceptCount_of 0 Num.lowerLayer_count
  top := layerAcceptCount_of 3 Num.topLayer_count

/-- **Layer messages read no layer-digest answer** (PROB's `LayerMessageLocal`), from SPEC-B. -/
theorem layerMessageLocal : Prob.LayerMessageLocal := by
  intro hash hash' sk key h
  exact Spec.layerMessage_local' hash hash' sk key h

end ShrincsGolfCandidate.BigRung.Skeleton

#print axioms ShrincsGolfCandidate.BigRung.Skeleton.rateFacts
#print axioms ShrincsGolfCandidate.BigRung.Skeleton.layerMessageLocal
