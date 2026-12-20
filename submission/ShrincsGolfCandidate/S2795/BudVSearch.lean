-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.BudVNum
import ShrincsGolfCandidate.S2795.BudVSkip

/-! # Signing moment: the counter search (`BudVSearch.lean`). Ported from `BudgetsSign.lean` of the 2,803 entry. -/

namespace ShrincsGolfCandidate.S2795.Budgets.SignV

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open scoped BigOperators ENNReal

set_option maxHeartbeats 800000

/-! ### The masses of layer `l` -/

theorem pr_unif (E : BitVec 256 → Prop) [DecidablePred E] : Pr[E | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = ((Finset.univ.filter E).card : ℝ≥0∞) / 2 ^ 256 := by
  rw [probEvent_uniformSample, card_bitVec_any, Nat.cast_pow, Nat.cast_ofNat]

theorem two256 (a : Nat) : ((a * 2 ^ 112 : Nat) : ℝ≥0∞) / 2 ^ 256 = (a : ℝ≥0∞) / 2 ^ 144 := by
  rw [show (256 : Nat) = 144 + 112 from rfl, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.mul_div_mul_right _ _ (ENNReal.pow_ne_zero (by norm_num) _) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]

end ShrincsGolfCandidate.S2795.Budgets.SignV
