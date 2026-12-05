import ShrincsGolfCandidate.R2a.BgsCode
import ShrincsGolfCandidate.R2a.R2aRates

/-!
# R2a folded-salt charge

The salt has 129 bits: 112 in the salt node and 17 in the counter field. The signer's digest search
walks 2^24 salt values, so one raw `H_MSG` prequery can lie on the search path of many start
salts. The ledger (`R2a.SaltLedger`) charges every fresh prequery `2^-129`, and an accepting one
`2^-129 / gateRate` more; the expected charge of a prequery is therefore `2 * 2^-129 = 2^-128`,
which is below the advance fee `rHi` (`charge_fits`).
-/

namespace ShrincsGolfCandidate.R2a.SaltCharge

open ShrincsGolf BgsCode R2aRates
open scoped ENNReal

/-- `2^-129`, one guess of the 129-bit salt. -/
noncomputable abbrev saltRisk : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 129)⁻¹

/-- Probability that a uniform answer passes the R2a `H_MSG` gate. -/
noncomputable def gateRate : ℝ≥0∞ := (HMSG_ACCEPT_COUNT : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256

theorem count_pos : 0 < HMSG_ACCEPT_COUNT := by
  unfold HMSG_ACCEPT_COUNT BGS_DELTA BGS_N6_4 BGS_N6_3_N5 BGS_N6 BGS_N5
  norm_num

theorem gateRate_ne_zero : gateRate ≠ 0 := by
  unfold gateRate
  have pos : (HMSG_ACCEPT_COUNT : ℝ≥0∞) ≠ 0 := by exact_mod_cast count_pos.ne'
  exact ENNReal.div_ne_zero.mpr ⟨pos, ENNReal.pow_ne_top (by norm_num)⟩

theorem gateRate_ne_top : gateRate ≠ ⊤ := by
  unfold gateRate
  exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (pow_ne_zero _ (by norm_num))

theorem fee_floor : 2 ^ 128 ≤ (q5 + 1) * 2 ^ 67 := by
  unfold q5
  norm_num

/-- Two guesses of the 129-bit salt fit the advance fee: `2 * 2^-129 = 2^-128 ≤ rHi`. -/
theorem charge_fits : 2 * saltRisk ≤ rHi := by
  have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have ht : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have p0 : (2 : ℝ≥0∞) ^ 128 ≠ 0 := pow_ne_zero _ h2
  have pt : (2 : ℝ≥0∞) ^ 128 ≠ ⊤ := ENNReal.pow_ne_top ht
  have left : 2 * saltRisk = ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
    change 2 * ((2 : ℝ≥0∞) ^ 129)⁻¹ = _
    rw [show (2 : ℝ≥0∞) ^ 129 = 2 ^ 128 * 2 from pow_succ 2 128,
      ENNReal.mul_inv (Or.inl p0) (Or.inl pt), mul_comm, mul_assoc,
      ENNReal.inv_mul_cancel h2 ht, mul_one]
  have right : ((2 : ℝ≥0∞) ^ 128)⁻¹ = ((2 ^ 128 : Nat) : ℝ≥0∞) * unitRisk := by
    change _ = ((2 ^ 128 : Nat) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹
    rw [show (2 : ℝ≥0∞) ^ 256 = 2 ^ 128 * 2 ^ 128 by rw [← pow_add],
      ENNReal.mul_inv (Or.inl p0) (Or.inl pt), Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
      ENNReal.mul_inv_cancel p0 pt, one_mul]
  rw [left, right]
  unfold rHi
  exact mul_le_mul' (by exact_mod_cast fee_floor) le_rfl

end ShrincsGolfCandidate.R2a.SaltCharge
