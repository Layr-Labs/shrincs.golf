-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.NumSheet
import ShrincsGolfCandidate.S2795.BudVNum
/-! Counter search and keygen rate. The two rate numerators use the same denominator as the stopped lists. -/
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

def signRate : ℚ := 18446798701602677395 / 2^64
def keyRate : ℚ := 18447261662779191468 / 2^64
def hitRate (l : Nat) : ℚ := (KH * NS l : Nat) / 2^144
def geom (l : Nat) : ℚ := signRate * hitRate l / (1 - signRate * (1 - hitRate l))
theorem geom_ok : ∀ l < 4, 0 < hitRate l ∧ hitRate l ≤ 1 ∧
    0 < 1 - signRate * (1 - hitRate l) ∧ 1 ≤ geom l ∧ geom l ≤ Sr l := by
  intro l hl
  interval_cases l <;> decide +kernel

/-- Rate of the keygen budget. -/
noncomputable def zKey : ℝ≥0∞ := (2 : ℝ≥0∞) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / BUDGET_KEYGEN)
end Match2769
