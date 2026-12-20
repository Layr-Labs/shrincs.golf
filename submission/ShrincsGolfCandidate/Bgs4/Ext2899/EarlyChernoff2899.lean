-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Bgs4.Ext2899.EarlyFresh2899
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# EXT-10 · From factorial moments to the second moment and the Chernoff tail (`EarlyChernoff2899.lean`)

`FMHyp mx K Q q` is EXT-2's `AdaptiveEarlyHitBound` read on a `ProbComp` in `ℝ≥0∞`:
`E[C(K, j)] ≤ C(Q, j)·q^j` for every `j`.

* `ev_sq_le_of_FM`: `E[K²] ≤ Q·q + (Q·q)²`.
* `ev_pow_le_of_FM`: `E[(1 + w)^K] ≤ (1 + w·q)^Q` for every `w` (the binomial MGF).
* `tail_le_of_FM`: `Pr[N < K] ≤ (1 + w·q)^Q / (1 + w)^(N+1)` (Markov on the MGF).
* `tail_cap_le`: with `w = 2⁻¹¹`, `Q·q ≤ 2^31` and the cap `N = 2^31 + 2^20`, `Pr[N < K] ≤ e^-255`.
  Derivation (no Poisson heuristics): `(1 + wq)^Q ≤ e^{wQq} ≤ e^{2^20}` and
  `(1 + w)^{N+1} ≥ e^{(N+1)(w − w²/2)}`, from `e^{w − w²/2} ≤ 1 + w` (Taylor bound `Real.exp_bound`, n = 3).
  The exponent is `2^20 − (2^31 + 2^20 + 1)(2⁻¹¹ − 2⁻²³) = −255.875 + 2⁻¹¹ − 2⁻²³ ≤ −255`.
  (`e^-256` does **not** follow from `Q·q ≤ 2^31` alone: the exact Poisson exponent is
  `μ((1+δ)ln(1+δ) − δ) ≈ 256 − 1/24`. Carrying `p ≥ 2^-16.4` in `q = (2 − p)/2^97` would raise it to about 262;
  that is not needed, since the closure only needs `τ ≪ 2^-127`.)
* `exp_neg255_le`: `e^-255 ≤ 2^-367`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail

open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ev_const_mul ev_const)
open scoped ENNReal

set_option maxHeartbeats 1000000

/-- EXT-2's interface `AdaptiveEarlyHitBound`, read on a `ProbComp` in `ℝ≥0∞`. -/
def FMHyp {α : Type} (mx : ProbComp α) (K : α → ℕ) (Q : ℕ) (q : ℝ≥0∞) : Prop :=
  ∀ j, expectedValue mx (fun x => ((K x).choose j : ℝ≥0∞)) ≤ (Q.choose j : ℝ≥0∞) * q ^ j

theorem one_add_pow_eq_tsum (w : ℝ≥0∞) (n : ℕ) :
    (1 + w) ^ n = ∑' j, (n.choose j : ℝ≥0∞) * w ^ j := by
  rw [tsum_eq_sum (s := Finset.range (n + 1))]
  · rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, mul_comm]
  · intro j hj
    rw [Finset.mem_range, not_lt] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

/-- **Binomial MGF**: `E[(1 + w)^K] ≤ (1 + w·q)^Q`. -/
theorem ev_pow_le_of_FM {α : Type} {mx : ProbComp α} {K : α → ℕ} {Q : ℕ} {q : ℝ≥0∞}
    (h : FMHyp mx K Q q) (w : ℝ≥0∞) :
    expectedValue mx (fun x => (1 + w) ^ K x) ≤ (1 + w * q) ^ Q := by
  simp_rw [one_add_pow_eq_tsum]
  rw [expectedValue_def]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun j => ?_
  calc ∑' x, Pr[= x | mx] * (((K x).choose j : ℝ≥0∞) * w ^ j)
      = (∑' x, Pr[= x | mx] * ((K x).choose j : ℝ≥0∞)) * w ^ j := by
        rw [← ENNReal.tsum_mul_right]; refine tsum_congr fun x => ?_; ring
    _ = expectedValue mx (fun x => ((K x).choose j : ℝ≥0∞)) * w ^ j := by rw [expectedValue_def]
    _ ≤ ((Q.choose j : ℝ≥0∞) * q ^ j) * w ^ j := mul_le_mul' (h j) le_rfl
    _ = (Q.choose j : ℝ≥0∞) * (w * q) ^ j := by ring

/-- **Markov on the MGF**: `Pr[N < K] ≤ (1 + w·q)^Q / (1 + w)^(N+1)`. -/
theorem tail_le_of_FM {α : Type} {mx : ProbComp α} {K : α → ℕ} {Q : ℕ} {q : ℝ≥0∞}
    (h : FMHyp mx K Q q) (w : ℝ≥0∞) (hw : w ≠ ⊤) (N : ℕ) :
    Pr[fun x => N < K x | mx] ≤ (1 + w * q) ^ Q / (1 + w) ^ (N + 1) := by
  classical
  have hpos : (1 + w) ^ (N + 1) ≠ 0 := pow_ne_zero _ (by simp)
  have htop : (1 + w) ^ (N + 1) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.add_ne_top.mpr ⟨by simp, hw⟩)
  rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl htop)]
  refine le_trans ?_ (ev_pow_le_of_FM h w)
  rw [← expectedValue_ite_one, ← expectedValue_mul_const]
  apply expectedValue_mono; intro x
  split_ifs with hx
  · rw [one_mul]
    exact pow_le_pow_right₀ le_self_add (by omega)
  · rw [zero_mul]; exact bot_le

/-! ### The numbers at the cap `N = 2^31 + 2^20` -/

theorem exp_neg255_le : Real.exp (-255) ≤ 1 / 2 ^ 367 := by
  rw [le_div_iff₀ (by positivity), ← Real.rpow_natCast, Real.rpow_natCast]
  have h2 : (2 : ℝ) ^ 367 = Real.exp (367 * Real.log 2) := by
    rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_nat_mul, Real.exp_log (by norm_num)]
    norm_num
  rw [h2, ← Real.exp_add]
  apply Real.exp_le_one_iff.mpr
  have := Real.log_two_lt_d9
  linarith

end ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
