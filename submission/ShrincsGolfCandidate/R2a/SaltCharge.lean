import ShrincsGolfCandidate.R2a.BgsCode
import ShrincsGolfCandidate.R2a.R2aRates

/-!
# R2a selective-salt charge

With a 112-bit public salt, a fresh `H_MSG` prequery costs `gateRate * 2^-112`, where `gateRate` is
the probability that a uniform answer passes the R2a gate (`delta = 182018`, 448 top trees, V3
codebooks). Here `gateRate * 2^-112 = 1.147 * 2^-128 <= rHi`, because
`HMSG_ACCEPT_COUNT <= (q5 + 1) 2^179` (ratio 0.717). This is the `charge_fits` hypothesis of the
generic selective-salt ledger, instantiated with `charge = rHi`.
-/

namespace ShrincsGolfCandidate.R2a.SaltCharge

open ShrincsGolf BgsCode R2aRates
open scoped ENNReal

/-- `2^-112`, one guess of the 112-bit salt. -/
noncomputable abbrev saltRisk : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 112)⁻¹

/-- Probability that a uniform answer passes the R2a `H_MSG` gate. -/
noncomputable def gateRate : ℝ≥0∞ := (HMSG_ACCEPT_COUNT : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256

theorem count_le : HMSG_ACCEPT_COUNT ≤ (q5 + 1) * 2 ^ 179 := by
  unfold HMSG_ACCEPT_COUNT BGS_DELTA BGS_N6_4 BGS_N6_3_N5 BGS_N6 BGS_N5 q5
  norm_num

private theorem inv_pow_368 :
    ((2 : ℝ≥0∞) ^ 256)⁻¹ * ((2 : ℝ≥0∞) ^ 112)⁻¹ = ((2 : ℝ≥0∞) ^ 368)⁻¹ := by
  rw [← ENNReal.mul_inv (Or.inl (pow_ne_zero _ (by norm_num))) (Or.inl (ENNReal.pow_ne_top (by norm_num))),
    ← pow_add]

private theorem rHi_eq : rHi = (((q5 + 1) * 2 ^ 179 : Nat) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 368)⁻¹ := by
  have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have ht : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h112 : (2 : ℝ≥0∞) ^ 112 * ((2 : ℝ≥0∞) ^ 112)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (pow_ne_zero _ h2) (ENNReal.pow_ne_top ht)
  unfold rHi unitRisk
  rw [show (2 : ℝ≥0∞) ^ 368 = 2 ^ 256 * 2 ^ 112 by rw [← pow_add],
    ENNReal.mul_inv (Or.inl (pow_ne_zero _ h2)) (Or.inl (ENNReal.pow_ne_top ht))]
  calc _ = (((q5 + 1) * 2 ^ 67 : Nat) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ *
        (2 ^ 112 * ((2 : ℝ≥0∞) ^ 112)⁻¹) := by rw [h112, mul_one]
    _ = _ := by
        rw [show (q5 + 1) * 2 ^ 179 = (q5 + 1) * 2 ^ 67 * 2 ^ 112 by ring,
          Nat.cast_mul ((q5 + 1) * 2 ^ 67) (2 ^ 112), Nat.cast_pow, Nat.cast_ofNat]
        ring

/-- The R2a advance charge: a fresh `H_MSG` prequery against a future 112-bit salt costs at most `rHi`. -/
theorem charge_fits : gateRate * saltRisk ≤ rHi := by
  rw [rHi_eq, gateRate, div_eq_mul_inv, mul_assoc, inv_pow_368]
  exact mul_le_mul' (by exact_mod_cast count_le) le_rfl

end ShrincsGolfCandidate.R2a.SaltCharge
