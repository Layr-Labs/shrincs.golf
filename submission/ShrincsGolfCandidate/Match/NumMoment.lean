import ShrincsGolfCandidate.Match.NumSheet
import ShrincsGolfCandidate.S2795.BudVNum
/-! Keygen rate. No layer sends a counter; the signing moment is in `UnsentBudSheet.lean`. -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
set_option linter.all false
namespace Match2769
open ShrincsGolf
open ShrincsGolfCandidate.S2795.Sheet (FS slot ZR)
open ShrincsGolfCandidate.S2795.Budgets (zSign)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE qE_mul qE_mono pow_grid)
open scoped ENNReal

/-- Rate of the keygen budget. -/
noncomputable def zKey : ℝ≥0∞ := (2 : ℝ≥0∞) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / BUDGET_KEYGEN)
end Match2769
