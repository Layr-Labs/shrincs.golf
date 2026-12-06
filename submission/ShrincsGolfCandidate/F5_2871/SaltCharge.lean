import ShrincsGolfCandidate.F5_2871.BgsCode
import ShrincsGolfCandidate.F5_2871.Rates

set_option Elab.async false

/-!
# F5_2871 folded-salt charge

The salt has 129 bits (`Salt = BitVec 129`, XOR-folded across `2^25` steps). The ledger
(`F5_2871.SaltLedger`) charges every fresh prequery `2^-129`, and an accepting one
`2^-129 / gateRate` more; the expected charge is `2 * 2^-129 = 2^-128 ≤ rHi` (`charge_fits`).
-/

namespace ShrincsGolfCandidate.F5_2871.SaltCharge

open ShrincsGolf BgsCode Rates
open scoped ENNReal

/-- `2^-129`, one guess of the 129-bit salt. -/
noncomputable abbrev saltRisk : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 129)⁻¹

/-- Probability that a uniform answer passes the `F5_2871` `H_MSG` gate. -/
noncomputable def gateRate : ℝ≥0∞ := (HMSG_ACCEPT_COUNT : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256

theorem count_pos : 0 < HMSG_ACCEPT_COUNT := by decide

theorem gateRate_ne_zero : gateRate ≠ 0 := by
  unfold gateRate
  have pos : (HMSG_ACCEPT_COUNT : ℝ≥0∞) ≠ 0 := by exact_mod_cast count_pos.ne'
  exact ENNReal.div_ne_zero.mpr ⟨pos, ENNReal.pow_ne_top (by norm_num)⟩

theorem gateRate_ne_top : gateRate ≠ ⊤ := by
  unfold gateRate
  exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (pow_ne_zero _ (by norm_num))

/-- Two guesses of the 129-bit salt fit the advance fee: `2 * 2^-129 = 2^-128 ≤ rHi`. -/
theorem charge_fits : 2 * saltRisk ≤ rHi := by
  have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have ht : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have p0 : (2 : ℝ≥0∞) ^ 128 ≠ 0 := pow_ne_zero _ h2
  have pt : (2 : ℝ≥0∞) ^ 128 ≠ ⊤ := ENNReal.pow_ne_top ht
  have left : 2 * saltRisk = risk := by
    change 2 * ((2 : ℝ≥0∞) ^ 129)⁻¹ = ((2 : ℝ≥0∞) ^ 128)⁻¹
    rw [show (2 : ℝ≥0∞) ^ 129 = 2 ^ 128 * 2 from pow_succ 2 128,
      ENNReal.mul_inv (Or.inl p0) (Or.inl pt), mul_comm, mul_assoc,
      ENNReal.inv_mul_cancel h2 ht, mul_one]
  rw [left]
  exact risk_le_rHi

end ShrincsGolfCandidate.F5_2871.SaltCharge
