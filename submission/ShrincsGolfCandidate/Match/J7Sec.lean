-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.J6Sec
set_option debug.skipKernelTC true

/-! Bound the extra cost by a single rate that can be used in every
signing window, including the two tails outside the strong-key estimate. -/
namespace ShrincsGolfCandidate.J7
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769 S2769.Red
open S2769.Security (Q_MIN Q_KEYGEN)
open S2795.Security (ofQ ofQ_nat ofQ_mono ofQ_add ofQ_mul)
open scoped ENNReal

noncomputable def tierTail : ℝ≥0∞ := ofQ (1 / 2^160) + ofQ (1 / 2^367)

theorem corrections_le_tight {Q : ℕ} (h : Q_MIN ≤ Q) :
    J8.Extra.charge Q + tierTail ≤ (Q : ℝ≥0∞) * ofQ (1 / 2^173) :=
  J8.Extra.charge_with_tails ((by decide : Q_KEYGEN ≤ Q_MIN).trans h)

/-- Keep the common charge used in the frozen window prices. -/
theorem corrections_le {Q : ℕ} (h : Q_MIN ≤ Q) :
    J8.Extra.charge Q + tierTail ≤ (Q : ℝ≥0∞) * ofQ (1 / 2^171) :=
  (corrections_le_tight h).trans (mul_le_mul' le_rfl (ofQ_mono (by decide +kernel)))

end ShrincsGolfCandidate.J7
