/-
Stream NUM (in PROB). The number of exact-sum codewords of each layer type, by Kronecker substitution
(`BigRung/Cover/Kron`): `#{v ∈ [0, w)^l : Σ v = V} = [X^V] (1 + X + ... + X^(w-1))^l`, and that coefficient
is digit `V` in base `2^128` of `(Σ_{i<w} 2^(128 i))^l` (valid since `w^l < 2^128`): one GMP power, one
shift, one remainder in the kernel.

* layers 0-2: 23 digits below 37 with sum 414: `LOWER_CODEWORDS`;
* layer 3: 24 digits below 31 with sum 360: `TOP_CODEWORDS`.
-/
import ShrincsGolfCandidate.BigRung.Cover.Kron
import ShrincsGolfCandidate.BigRung.Skeleton.Params

namespace ShrincsGolfCandidate.BigRung.Num

open Finset ShrincsGolfCandidate.BigRung.Skeleton ShrincsGolfCandidate.BigRung.Cover

/-- Exact-sum codewords of a layer: `l`-tuples of digits in `[0, w)` with sum `V`. -/
def layerCount (L : Layer) : ℕ := #(sumSet (fun _ : Fin L.chains => range L.radix) L.digitSum)

theorem layerCount_eq_digit (L : Layer) (hB : L.radix ^ L.chains < 2 ^ 128) :
    layerCount L = digit2 128 L.digitSum (geomN (2 ^ 128) L.radix ^ L.chains) := by
  unfold layerCount
  rw [card_sumSet, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show gf (range L.radix) = geom L.radix from rfl, coeff_geom_pow _ _ _ _ hB, digit_two_pow]

theorem lowerLayer_count : layerCount lowerLayer = LOWER_CODEWORDS := by
  rw [layerCount_eq_digit _ (by decide +kernel)]
  decide +kernel

theorem topLayer_count : layerCount topLayer = TOP_CODEWORDS := by
  rw [layerCount_eq_digit _ (by decide +kernel)]
  decide +kernel

/-- **Codewords of every layer.** -/
theorem layerCount_eq (i : Fin LAYERS) : layerCount (layer i) = layerCodewords i := by
  fin_cases i
  · exact lowerLayer_count
  · exact lowerLayer_count
  · exact lowerLayer_count
  · exact topLayer_count

end ShrincsGolfCandidate.BigRung.Num

#print axioms ShrincsGolfCandidate.BigRung.Num.layerCount_eq
