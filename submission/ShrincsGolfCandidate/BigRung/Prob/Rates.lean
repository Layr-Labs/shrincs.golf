/-
Stream PROB. The per-try acceptance probabilities of the five searches, from counting statements about the
codecs (to be discharged by SPEC-A, `Spec.Digest` and `Spec.LayerCodec`, against the skeleton's `Admissible`
and `LayerAccept`):

* `AdmissibleCount`: exactly `τ |C|^4 · 2^76` digests of 256 bits are admissible (the gate field and the four
  rank fields are disjoint bit ranges of total width 180; bits 247-255 and the index and child fields are
  free);
* `LayerAcceptCount L`: exactly `layerCount L · 2^128` answers are accepted by `DECODE` of the layer (bytes
  0..15 decode bijectively onto the exact-sum codewords, bytes 16..31 are free).

From these and `Num.LayerCount` (the codeword counts, kernel-checked): `rejectRate` of each search equals
the bound the certificate uses (`rate_digest`, `rate_layer`), hence the field `SearchFacts.rate`.
-/
import ShrincsGolfCandidate.BigRung.Num.LayerCount
import ShrincsGolfCandidate.BigRung.Num.CompletenessNumeric

namespace ShrincsGolfCandidate.BigRung.Prob

open ShrincsGolf ENNReal ShrincsGolfCandidate.BigRung.Skeleton ShrincsGolfCandidate.BigRung.Num
open ShrincsGolfCandidate.BigRung.Grind (rejectRate)

/-- The admissible digests: `τ |C|^4 · 2^76` of the `2^256`. Owner: SPEC-A (`Spec.Digest`). -/
def AdmissibleCount : Prop :=
  (Finset.univ.filter Admissible).card = ADMISSIBLE_NUM * 2 ^ 76

/-- The answers `DECODE` of layer type `L` accepts: `layerCount L · 2^128` of the `2^256`.
Owner: SPEC-A (`Spec.LayerCodec`). -/
def LayerAcceptCount (L : Layer) : Prop :=
  (Finset.univ.filter (LayerAccept L)).card = layerCount L * 2 ^ 128

/-- The codec facts the rates need. -/
structure RateFacts : Prop where
  digest : AdmissibleCount
  lower : LayerAcceptCount lowerLayer
  top : LayerAcceptCount topLayer

theorem RateFacts.layer (h : RateFacts) (i : Fin LAYERS) : LayerAcceptCount (layer i) := by
  fin_cases i
  · exact h.lower
  · exact h.lower
  · exact h.lower
  · exact h.top

/-- Rejection rate from the number of accepted answers, `c · 2^k` of `2^(n + k)`. -/
theorem rejectRate_of_count (accept : BitVec 256 → Prop) [DecidablePred accept] (c n k : ℕ)
    (hc : (Finset.univ.filter accept).card = c * 2 ^ k) (hk : n + k = 256) (hcn : c ≤ 2 ^ n) :
    rejectRate accept = 1 - (c : ℝ≥0∞) / 2 ^ n := by
  have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ) accept
  rw [Finset.card_univ, card_bitVec, hc] at htot
  have hle : c * 2 ^ k ≤ 2 ^ 256 := by
    rw [← hk, pow_add]
    exact Nat.mul_le_mul_right _ hcn
  have hrej : (Finset.univ.filter fun r => ¬ accept r).card = 2 ^ 256 - c * 2 ^ k := by omega
  unfold rejectRate
  rw [hrej, Fintype.card_congr (⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩ :
    BitVec 256 ≃ Fin (2 ^ 256)), Fintype.card_fin]
  have hcast : ((2 ^ 256 - c * 2 ^ k : ℕ) : ℝ≥0∞) = 2 ^ 256 - (c : ℝ≥0∞) * 2 ^ k := by
    rw [ENNReal.natCast_sub, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hcast2 : ((2 ^ 256 : ℕ) : ℝ≥0∞) = 2 ^ 256 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [hcast, hcast2]
  have h0 : (2 : ℝ≥0∞) ^ 256 ≠ 0 := by simp
  have ht : (2 : ℝ≥0∞) ^ 256 ≠ ⊤ := by simp
  rw [ENNReal.sub_div (fun _ _ => h0), ENNReal.div_self h0 ht, ← hk, pow_add,
    ENNReal.mul_div_mul_right _ _ (by simp) (by simp)]

/-- The digest rate. -/
theorem rate_digest (h : AdmissibleCount) : rejectRate Admissible = digestRejectBound := by
  rw [rejectRate_of_count Admissible ADMISSIBLE_NUM 180 76 h (by decide)
    (admissible_range.2.le.trans' (Nat.le_mul_of_pos_left _ (by decide)))]
  unfold digestRejectBound ADMISSIBLE_DEN
  push_cast
  rfl

/-- The layer rates. -/
theorem rate_layer (h : RateFacts) (i : Fin LAYERS) :
    rejectRate (LayerAccept (layer i)) = layerRejectBound i := by
  have hc := h.layer i
  unfold LayerAcceptCount at hc
  rw [layerCount_eq] at hc
  rw [rejectRate_of_count _ (layerCodewords i) 128 128 hc (by decide)
    ((layer_codewords_range i).2.le.trans (Nat.pow_le_pow_right (by decide) (by decide)))]
  rfl

/-- The field `SearchFacts.rate`. -/
theorem rate_le (h : RateFacts) (s : SearchId) : rejectRate (Accepts s) ≤ rejectBound s := by
  cases s with
  | inl _ => exact (rate_digest h.digest).le
  | inr key => exact (rate_layer h key.1).le

end ShrincsGolfCandidate.BigRung.Prob

#print axioms ShrincsGolfCandidate.BigRung.Prob.rate_le
