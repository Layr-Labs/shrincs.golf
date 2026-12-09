import ShrincsGolfCandidate.M167_2832.SecProjHBound

/-!
# Numbers of the key-failure tail (`KeyTail.lean`, `CHAMP_A` `S = 2,802 B`)

Per-layer `B = [15, 20, 27, 33]`, `cntStrong = ![18534240, 620, 3, 1]`, `cntWeak = ![18534240, 760, 14, 7]`.
* `tail_strong`: `Pr[|survivingPos| < M_PR] ≤ 2^-24` (`0.861 * 2^-24`);
* `tail_weak`: `Pr[|survivingPos| < M_WK] ≤ epsPR = 2^-160`.
-/

namespace ShrincsGolfCandidate.M167_2832.KeyTail

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.PRTail (epsPR tail_stirling_ratio tail_num)
open ShrincsGolfCandidate.M167_2832.TwoTier (M_WK)
open ShrincsGolfCandidate.M167_2832.Budgets (nL bwL)
open ShrincsGolfCandidate.M167_2832.SecProjH
open ShrincsGolfCandidate.M167_2832.WotsSkip (SKIP_K)
open scoped BigOperators

set_option maxRecDepth 65536
set_option exponentiation.threshold 1000
set_option autoImplicit false

/-- Bound on the key-failure tail for the per-layer counts `t`. -/
noncomputable def tailSum (t : Fin 4 → Nat) : ℝ :=
  ∑ l : Fin 4, ((nL l.val).choose (t l) : ℝ) * pLeafR l.val ^ t l

theorem one_add_pow_le_two {x : ℝ} (hx : 0 ≤ x) {k : Nat} (hk : (k : ℝ) * x ≤ 1 / 2) :
    (1 + x) ^ k ≤ 2 := by
  have h1 : (1 + x) ^ k ≤ Real.exp x ^ k :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) k
  have h2 : Real.exp x ^ k = Real.exp (k * x) := by rw [← Real.exp_nat_mul]
  have h3 : Real.exp (k * x) ≤ Real.exp (Real.log 2) :=
    Real.exp_le_exp.mpr (hk.trans (by have := Real.log_two_gt_d9; linarith))
  rw [Real.exp_log (by norm_num)] at h3
  calc (1 + x) ^ k ≤ Real.exp x ^ k := h1
    _ = Real.exp (k * x) := h2
    _ ≤ 2 := h3

/-- A skip-cap term `x` far below `2^-B` costs at most a factor `2`. -/
theorem tail_with_cap {n k B E : Nat} {x : ℝ} (hx : 0 ≤ x)
    (htail : (n.choose k : ℝ) * (((2 : ℝ) ^ B)⁻¹) ^ k ≤ ((2 : ℝ) ^ E)⁻¹)
    (hsmall : (k : ℝ) * ((2 : ℝ) ^ B * x) ≤ 1 / 2) :
    (n.choose k : ℝ) * (((2 : ℝ) ^ B)⁻¹ + x) ^ k ≤ 2 * ((2 : ℝ) ^ E)⁻¹ := by
  have hs : ((2 : ℝ) ^ B)⁻¹ + x = ((2 : ℝ) ^ B)⁻¹ * (1 + (2 : ℝ) ^ B * x) := by
    rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rw [hs, mul_pow, ← mul_assoc, mul_comm 2]
  exact mul_le_mul htail (one_add_pow_le_two (by positivity) hsmall) (by positivity) (by positivity)

/-! ### The numbers for `B = 15 / 20 / 27 / 33` (`CHAMP_A`) -/

def cntStrong : Fin 4 → Nat := ![18534240, 620, 3, 1]

def cntWeak : Fin 4 → Nat := ![18534240, 760, 14, 7]

theorem loss_strong : M_PR + ∑ l : Fin 4, bwL l.val * (cntStrong l - 1) ≤ HT_INST := by decide

theorem loss_weak : M_WK + ∑ l : Fin 4, bwL l.val * (cntWeak l - 1) ≤ HT_INST := by decide

/-- Layer 3 decides the strong tail: `422 / 2^33 = 0.824 · 2^-24`. -/
theorem tail_strong : tailSum cntStrong ≤ ((2 : ℝ) ^ 24)⁻¹ := by
  have h0 : ((199124582400 : Nat).choose 18534240 : ℝ) *
      (((2 : ℝ) ^ 15)⁻¹ + (((708 : ℕ) : ℝ) / ((10000000 : ℕ) : ℝ)) ^ (SKIP_K + 1)) ^ 18534240 ≤ 2 * ((2 : ℝ) ^ 164)⁻¹ :=
    tail_with_cap (by positivity) (tail_stirling_ratio (a := 9837) (d := 10000) (m := 43)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by norm_num [SKIP_K])
  have h1 : ((207421440 : Nat).choose 620 : ℝ) *
      (((2 : ℝ) ^ 20)⁻¹ + (((708 : ℕ) : ℝ) / ((10000000 : ℕ) : ℝ)) ^ (SKIP_K + 1)) ^ 620 ≤ 2 * ((2 : ℝ) ^ 38)⁻¹ :=
    tail_with_cap (by positivity) (tail_stirling_ratio (a := 9572) (d := 10000) (m := 16)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by norm_num [SKIP_K])
  have h2 : ((216064 : Nat).choose 3 : ℝ) *
      (((2 : ℝ) ^ 27)⁻¹ + (((29 : ℕ) : ℝ) / ((10000000 : ℕ) : ℝ)) ^ (SKIP_K + 1)) ^ 3 ≤ 2 * ((2 : ℝ) ^ 30)⁻¹ :=
    tail_with_cap (by positivity) (tail_num (by decide +kernel)) (by norm_num [SKIP_K])
  have h3 : ((422 : Nat).choose 1 : ℝ) *
      (((2 : ℝ) ^ 33)⁻¹ + (((708 : ℕ) : ℝ) / ((10000000 : ℕ) : ℝ)) ^ (SKIP_K + 1)) ^ 1 ≤ 83 / 100 * ((2 : ℝ) ^ 24)⁻¹ := by
    norm_num [SKIP_K, Nat.choose_one_right]
  have hn : 2 * ((2 : ℝ) ^ 164)⁻¹ + 2 * ((2 : ℝ) ^ 38)⁻¹ + 2 * ((2 : ℝ) ^ 30)⁻¹ + 83 / 100 * ((2 : ℝ) ^ 24)⁻¹ ≤
      ((2 : ℝ) ^ 24)⁻¹ := by norm_num
  unfold tailSum
  rw [Fin.sum_univ_four]
  exact (add_le_add (add_le_add (add_le_add h0 h1) h2) h3).trans hn

theorem tail_weak : tailSum cntWeak ≤ epsPR := by
  have h0 : ((199124582400 : Nat).choose 18534240 : ℝ) *
      (((2 : ℝ) ^ 15)⁻¹ + (((708 : ℕ) : ℝ) / ((10000000 : ℕ) : ℝ)) ^ (SKIP_K + 1)) ^ 18534240 ≤ 2 * ((2 : ℝ) ^ 164)⁻¹ :=
    tail_with_cap (by positivity) (tail_stirling_ratio (a := 9837) (d := 10000) (m := 43)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by norm_num [SKIP_K])
  have h1 : ((207421440 : Nat).choose 760 : ℝ) *
      (((2 : ℝ) ^ 20)⁻¹ + (((708 : ℕ) : ℝ) / ((10000000 : ℕ) : ℝ)) ^ (SKIP_K + 1)) ^ 760 ≤ 2 * ((2 : ℝ) ^ 164)⁻¹ :=
    tail_with_cap (by positivity) (tail_stirling_ratio (a := 7809) (d := 10000) (m := 3)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by norm_num [SKIP_K])
  have h2 : ((216064 : Nat).choose 14 : ℝ) *
      (((2 : ℝ) ^ 27)⁻¹ + (((29 : ℕ) : ℝ) / ((10000000 : ℕ) : ℝ)) ^ (SKIP_K + 1)) ^ 14 ≤ 2 * ((2 : ℝ) ^ 166)⁻¹ :=
    tail_with_cap (by positivity) (tail_num (by decide +kernel)) (by norm_num [SKIP_K])
  have h3 : ((422 : Nat).choose 7 : ℝ) *
      (((2 : ℝ) ^ 33)⁻¹ + (((708 : ℕ) : ℝ) / ((10000000 : ℕ) : ℝ)) ^ (SKIP_K + 1)) ^ 7 ≤ 2 * ((2 : ℝ) ^ 182)⁻¹ :=
    tail_with_cap (by positivity) (tail_num (by decide +kernel)) (by norm_num [SKIP_K])
  have hn : 2 * ((2 : ℝ) ^ 164)⁻¹ + 2 * ((2 : ℝ) ^ 164)⁻¹ + 2 * ((2 : ℝ) ^ 166)⁻¹ + 2 * ((2 : ℝ) ^ 182)⁻¹ ≤ epsPR := by
    unfold epsPR; norm_num
  unfold tailSum
  rw [Fin.sum_univ_four]
  exact (add_le_add (add_le_add (add_le_add h0 h1) h2) h3).trans hn

end ShrincsGolfCandidate.M167_2832.KeyTail
