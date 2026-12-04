/-
MIX stream: the interface in `ℝ≥0∞`, in the shape of an expected value under the uniform tape.

`VCVio`'s `expectedValue mx g = ∑' x, Pr[= x | mx] * g x`; for a tape sampled uniformly, `Pr[= T] = 1 / #tapes`.
`mean_price_le_ennreal` is `Mix.mean_price_le` in that shape, with the price `ENNReal.ofReal (price tau T)` in
units of `2^-128`:

    ∑_T (#tapes)⁻¹ · price(T) ≤ 1 - 1/36        (hence `≤ 1 - 1/64`, the slack of the planning skeleton)

Mathlib only; nothing numeric.
-/
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.Rat.Cast.Order
import ShrincsGolfCandidate.BigRung.Mix.Interface

namespace ShrincsGolfCandidate.BigRung.Mix

open Finset Cover
open scoped ENNReal

section

variable {ι κ τ : Type}

theorem coverage_nonneg {ρ : Type} (T : ρ → Selection ι κ τ) : 0 ≤ coverage T := by
  unfold coverage
  positivity

theorem price_nonneg (tau : ℕ) {ρ : Type} (T : ρ → Selection ι κ τ) : 0 ≤ price tau T :=
  mul_nonneg (mul_nonneg (by positivity) (gate_nonneg tau)) (coverage_nonneg T)

variable [Finite ι] [Finite κ] [Finite τ]

/-- **Interface in `ℝ≥0∞`.**  Under the uniform law on the tapes `ρ → Selection ι κ τ` (`2^39` instances, 128
children, 4 trees, at most `2^40` rows) and a gate threshold `tau ≤ 119,008`, the expected price of the tape,
in units of `2^-128`, is at most `1 - 1/36`. -/
theorem mean_price_le_ennreal {ρ : Type} [Finite ρ] [Fintype (ρ → Selection ι κ τ)]
    (hι : Nat.card ι = 2 ^ 39) (hκ : Nat.card κ = 128) (hτ : Nat.card τ = 4)
    (hρ : Nat.card ρ ≤ 2 ^ 40) {tau : ℕ} (htau : tau ≤ tauFrozen) :
    ∑ T : ρ → Selection ι κ τ,
        (Fintype.card (ρ → Selection ι κ τ) : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((price tau T : ℚ) : ℝ)
      ≤ 1 - (36 : ℝ≥0∞)⁻¹ := by
  have h := mean_price_le hι hκ hτ hρ htau
  have hR : (∑ T : ρ → Selection ι κ τ, ((price tau T : ℚ) : ℝ))
      / (Fintype.card (ρ → Selection ι κ τ) : ℝ) ≤ 35 / 36 := by
    have := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at this
    exact this
  have hsum0 : (0 : ℝ) ≤ ∑ T : ρ → Selection ι κ τ, ((price tau T : ℚ) : ℝ) :=
    Finset.sum_nonneg fun T _ => by exact_mod_cast price_nonneg tau T
  have h36 : ENNReal.ofReal (35 / 36) = 1 - (36 : ℝ≥0∞)⁻¹ := by
    rw [show (35 : ℝ) / 36 = 1 - 36⁻¹ by norm_num, ENNReal.ofReal_sub 1 (by norm_num),
      ENNReal.ofReal_one, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun T _ => by exact_mod_cast price_nonneg tau T,
    ← h36]
  rcases Nat.eq_zero_or_pos (Fintype.card (ρ → Selection ι κ τ)) with hc | hc
  · -- no tape at all: the sum is empty
    have hempty : IsEmpty (ρ → Selection ι κ τ) := Fintype.card_eq_zero_iff.mp hc
    rw [Finset.univ_eq_empty, Finset.sum_empty, ENNReal.ofReal_zero, mul_zero]
    exact zero_le
  · have hc' : (0 : ℝ) < (Fintype.card (ρ → Selection ι κ τ) : ℝ) := by exact_mod_cast hc
    have e : (Fintype.card (ρ → Selection ι κ τ) : ℝ≥0∞)⁻¹
          * ENNReal.ofReal (∑ T : ρ → Selection ι κ τ, ((price tau T : ℚ) : ℝ))
        = ENNReal.ofReal ((∑ T : ρ → Selection ι κ τ, ((price tau T : ℚ) : ℝ))
            / (Fintype.card (ρ → Selection ι κ τ) : ℝ)) := by
      rw [ENNReal.ofReal_div_of_pos hc', ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]
    rw [e]
    exact ENNReal.ofReal_le_ofReal hR

/-- The same against the slack `1/64` of the planning skeleton (`Skeleton/SecurityPlan.lean`, `priceSlack`). -/
theorem mean_price_le_ennreal_64 {ρ : Type} [Finite ρ] [Fintype (ρ → Selection ι κ τ)]
    (hι : Nat.card ι = 2 ^ 39) (hκ : Nat.card κ = 128) (hτ : Nat.card τ = 4)
    (hρ : Nat.card ρ ≤ 2 ^ 40) {tau : ℕ} (htau : tau ≤ tauFrozen) :
    ∑ T : ρ → Selection ι κ τ,
        (Fintype.card (ρ → Selection ι κ τ) : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((price tau T : ℚ) : ℝ)
      ≤ 1 - (64 : ℝ≥0∞)⁻¹ :=
  (mean_price_le_ennreal hι hκ hτ hρ htau).trans
    (tsub_le_tsub_left (ENNReal.inv_le_inv.mpr (by norm_num)) 1)

end

end ShrincsGolfCandidate.BigRung.Mix
