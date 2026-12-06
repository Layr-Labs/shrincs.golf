import ShrincsGolfCandidate.F139_2846.BgsCode
import ShrincsGolfCandidate.F139_2846.Rates

/-!
# F139_2846 folded-salt charge

The salt is a radix-139 chain node with an XOR-folded low word. The ledger charges
`saltRisk` for each fresh prequery and another `saltRisk / gateRate` for an accepting answer.
-/

namespace ShrincsGolfCandidate.F139_2846.SaltCharge

open ShrincsGolf BgsCode Rates
open scoped ENNReal

/-- Upper bound on one guess of an extracted radix-139 salt. -/
noncomputable abbrev saltRisk : ℝ≥0∞ := chainMass

/-- Probability that a uniform answer passes the `F139_2846` `H_MSG` gate. -/
noncomputable def gateRate : ℝ≥0∞ := (HMSG_ACCEPT_COUNT : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256

theorem count_pos : 0 < HMSG_ACCEPT_COUNT := by decide

theorem gateRate_ne_zero : gateRate ≠ 0 := by
  unfold gateRate
  have pos : (HMSG_ACCEPT_COUNT : ℝ≥0∞) ≠ 0 := by exact_mod_cast count_pos.ne'
  exact ENNReal.div_ne_zero.mpr ⟨pos, ENNReal.pow_ne_top (by norm_num)⟩

theorem gateRate_ne_top : gateRate ≠ ⊤ := by
  unfold gateRate
  exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (pow_ne_zero _ (by norm_num))

/-- The two salt-guess charges fit within the public query budget. -/
theorem charge_fits : 2 * saltRisk ≤ rHi := by
  rw [two_mul]
  exact chainMass_add_le_rHi

end ShrincsGolfCandidate.F139_2846.SaltCharge
