import ShrincsGolfCandidate.F5_2871.Digits

/-!
# F5d · dense layer labels: the width gate

FF-GardenFn's file of the same name (Apache 2.0; submissions 8e750bc8 and c25fe452), ported to the radix-35
tree of submission ecf9306b (`F5_2871`, Merkle words below `35 * 2^122`). It imports that tree's `Digits` and
changes nothing in it; the target sums are whatever that `Digits` states (444, 517, 610, 851 in this entry).
Changed from the template: the range of `merkleWords` is `35 * 2^122` (was `5 * 2^125`) and the heavy Merkle
words (top digit `< 11`, one extra preimage) are the words below `11 * 2^122` (was `2^125`), so the gate and
the label-block quotient below are restated with `122` and `11 * 2^122`.

The dense decoder reads a layer digest pair as one number `X` and accepts `1 ≤ X ≤ T * C`, where
`C = layerCount l` is the base's exact count of digit tuples and `T` is the number of labels.
S 2843 change: `T = 2^15` is replaced by the mixed-radix counts `T_l = floor(35 * 2^122 / C_l)`
(`52640, 48960, 52751, 43224`), not powers of two; `denseP` and the power-of-two lemmas are removed.
This file proves the gate the decoder's design requires: for every layer `11 * 2^122 < T * C < 35 * 2^122`. The lower inequality makes every label
reach the light Merkle words `X ≥ 11 * 2^122`; the upper one keeps every accepted `X` below the range of
`merkleWords` (`< 35 * 2^122`).
-/

namespace ShrincsGolfCandidate.F5d

open ShrincsGolfCandidate.F5_2871.Digits

/-- Number of labels per layer (S 2843 mixed radix): `T_l = floor(35 * 2^122 / C_l)`. -/
def denseT : Fin 4 → Nat
  | ⟨0, _⟩ => 52640
  | ⟨1, _⟩ => 48960
  | ⟨2, _⟩ => 52751
  | _ => 43224

/-- The width gate: `11 * 2^122 < T * C < 35 * 2^122` on every layer. -/
theorem dense_gate (l : Fin 4) :
    11 * 2 ^ 122 < denseT l * layerCount l ∧ denseT l * layerCount l < 35 * 2 ^ 122 := by
  fin_cases l <;> decide

/-- `T` is the largest label count: one more label would leave the range `35 * 2^122`. -/
theorem dense_gate_max (l : Fin 4) : 35 * 2 ^ 122 < (denseT l + 1) * layerCount l := by
  fin_cases l <;> decide

theorem denseT_pos (l : Fin 4) : 0 < denseT l := by
  fin_cases l <;> decide

theorem denseT_le (l : Fin 4) : denseT l ≤ 2 ^ 16 := by
  fin_cases l <;> decide

theorem dense_layerCount_pos (l : Fin 4) : 0 < layerCount l := by
  fin_cases l <;> decide

theorem denseTC_pos (l : Fin 4) : 0 < denseT l * layerCount l :=
  Nat.mul_pos (denseT_pos l) (dense_layerCount_pos l)

theorem denseTC_lt_pow128 (l : Fin 4) : denseT l * layerCount l < 2 ^ 128 :=
  lt_of_lt_of_le (dense_gate l).2 (by decide)

end ShrincsGolfCandidate.F5d

#print axioms ShrincsGolfCandidate.F5d.dense_gate
#print axioms ShrincsGolfCandidate.F5d.dense_gate_max
#print axioms ShrincsGolfCandidate.F5d.denseTC_lt_pow128
