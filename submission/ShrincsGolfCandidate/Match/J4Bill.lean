-- Modified 2026-12-18 by Kasimir for paired history and actual rank decisions.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.J4Cert
import ShrincsGolfCandidate.Match.J4Early
set_option debug.skipKernelTC true

/-! The survival term includes the guess floor on each digest tape. -/
namespace ShrincsGolfCandidate.J4
open OracleComp.EvalDist Bgs4.Ext2899.R97
open S2769 S2769.Red
local notation "cE" => PkE.circuitCharge
local notation "covL" => J3.rowCovered
open scoped ENNReal

theorem cE_lt_one : cE < 1 := by
  have h : Match2769.c < 1 := by decide +kernel
  change ENNReal.ofReal ((Match2769.c : ℚ) : ℝ) < 1
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by exact_mod_cast h)

/-- Bernoulli's inequality in `ℝ≥0∞`: `1 - (1 - x)^Q ≤ Q * x`. -/
theorem one_sub_pow_le_mul (x : ℝ≥0∞) (Q : ℕ) : 1 - (1 - x) ^ Q ≤ (Q : ℝ≥0∞) * x := by
  have h1 : ∀ n : ℕ, 1 ≤ (1 - x) ^ n + (n : ℝ≥0∞) * x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rcases le_total x 1 with hx | hx
      · have hstep : (1 - x) ^ n ≤ (1 - x) ^ (n + 1) + x := by
          have hp : (1 - x) ^ n ≤ 1 := pow_le_one₀ (by simp) tsub_le_self
          calc (1 - x) ^ n = (1 - x) ^ n * ((1 - x) + x) := by rw [tsub_add_cancel_of_le hx, mul_one]
            _ = (1 - x) ^ (n + 1) + (1 - x) ^ n * x := by rw [mul_add, pow_succ]
            _ ≤ (1 - x) ^ (n + 1) + x := add_le_add le_rfl (mul_le_of_le_one_left' hp)
        calc 1 ≤ (1 - x) ^ n + (n : ℝ≥0∞) * x := ih
          _ ≤ ((1 - x) ^ (n + 1) + x) + (n : ℝ≥0∞) * x := add_le_add hstep le_rfl
          _ = (1 - x) ^ (n + 1) + ((n + 1 : ℕ) : ℝ≥0∞) * x := by push_cast; ring
      · have hnx : 1 ≤ ((n + 1 : ℕ) : ℝ≥0∞) * x := by
          calc 1 = 1 * 1 := (one_mul 1).symm
            _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) * x := mul_le_mul' (by exact_mod_cast Nat.succ_pos n) hx
        exact hnx.trans le_add_self
  exact tsub_le_iff_left.2 (h1 Q)


noncomputable def survival (P : Params) (Q : ℕ) (t : List PairedVerify.Item) : ℝ≥0∞ :=
  PkE.nS * (Q : ℝ≥0∞) + (1 - (1 - (max cE (Ycov P covL t) - PkE.nS)) ^ Q)

noncomputable def tapeMean (Q cap : ℕ) (P : Params) :=
  expectedValue (sampleList P.dist (ShrincsGolf.LIFETIME + cap)) (survival P Q)

end ShrincsGolfCandidate.J4
