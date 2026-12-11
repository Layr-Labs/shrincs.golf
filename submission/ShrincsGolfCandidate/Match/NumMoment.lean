import ShrincsGolfCandidate.Match.NumSheet
import ShrincsGolfCandidate.S2795.BudVNum
/-! Counter search and keygen rate. The signing moment is in `BudNum.lean`. -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
set_option linter.all false
namespace Match2769
open ShrincsGolf
open ShrincsGolfCandidate.S2795.Sheet (FS slot ZR)
open ShrincsGolfCandidate.S2795.Budgets (zSign)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE qE_mul qE_mono pow_grid)
open scoped ENNReal

def Sr (l : Nat) : ℚ := SrN l / 10^10
/-- `Sheet.Sr_ok`; `Sheet.ZR` and `BudVNum.zSign_le` hold for every design. -/
theorem Sr_ok : ∀ l < 4, let x : ℚ := (KH * NS l : Nat) / 2^144; 0 < 1 - ZR * (1 - x) ∧ ZR * x ≤ Sr l * (1 - ZR * (1 - x)) ∧ x ≤ 1 := by decide +kernel

/-- Rate of the keygen budget. -/
noncomputable def zKey : ℝ≥0∞ := (2 : ℝ≥0∞) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / BUDGET_KEYGEN)
end Match2769
