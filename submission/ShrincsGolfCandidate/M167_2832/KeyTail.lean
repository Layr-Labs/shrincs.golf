import ShrincsGolfCandidate.M167_2832.SecProjHBound

/-!
# Numbers of the key-failure tail (`KeyTail.lean`)

The tail numbers that depend on `htPrBits = B`. After a change of `B`, choose the failed-leaf counts
`cntStrong` and `cntWeak` and prove again the two losses and the two tails:

* `tail_strong`: `Pr[|survivingPos| < M_PR] ≤ 2^-19`;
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

/-! ### The numbers for `B = 16 / 19 / 25 / 29` -/

def cntStrong : Fin 4 → Nat := ![9500000, 1500, 3, 1]

def cntWeak : Fin 4 → Nat := ![9500000, 1500, 17, 8]

theorem loss_strong : M_PR + ∑ l : Fin 4, bwL l.val * (cntStrong l - 1) ≤ HT_INST := by decide

theorem loss_weak : M_WK + ∑ l : Fin 4, bwL l.val * (cntWeak l - 1) ≤ HT_INST := by decide

/-- Layer 3 decides the strong tail: `422 / 2^29 = 0.83 · 2^-20`. -/
theorem tail_strong : tailSum cntStrong ≤ ((2 : ℝ) ^ 19)⁻¹ := by
  have h0 : ((199124582400 : Nat).choose 9500000 : ℝ) *
      (((2 : ℝ) ^ 16)⁻¹ + (((1609 : ℕ) : ℝ) / ((10000000 : ℕ) : ℝ)) ^ (SKIP_K + 1)) ^ 9500000 ≤ 2 * ((2 : ℝ) ^ 164)⁻¹ :=
    tail_with_cap (by positivity) (tail_stirling_ratio (a := 96) (d := 100) (m := 17)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by norm_num [SKIP_K])
  have h1 : ((207421440 : Nat).choose 1500 : ℝ) *
      (((2 : ℝ) ^ 19)⁻¹ + (((1609 : ℕ) : ℝ) / ((10000000 : ℕ) : ℝ)) ^ (SKIP_K + 1)) ^ 1500 ≤ 2 * ((2 : ℝ) ^ 164)⁻¹ :=
    tail_with_cap (by positivity) (tail_stirling_ratio (a := 4) (d := 5) (m := 4)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by norm_num [SKIP_K])
  have h2 : ((216064 : Nat).choose 3 : ℝ) *
      (((2 : ℝ) ^ 25)⁻¹ + (((23 : ℕ) : ℝ) / ((1000000 : ℕ) : ℝ)) ^ (SKIP_K + 1)) ^ 3 ≤ 2 * ((2 : ℝ) ^ 24)⁻¹ :=
    tail_with_cap (by positivity) (tail_num (by decide +kernel)) (by norm_num [SKIP_K])
  have h3 : ((422 : Nat).choose 1 : ℝ) *
      (((2 : ℝ) ^ 29)⁻¹ + (((1609 : ℕ) : ℝ) / ((10000000 : ℕ) : ℝ)) ^ (SKIP_K + 1)) ^ 1 ≤ 27 / 32 * ((2 : ℝ) ^ 20)⁻¹ := by
    norm_num [SKIP_K, Nat.choose_one_right]
  have hn : 2 * ((2 : ℝ) ^ 164)⁻¹ + 2 * ((2 : ℝ) ^ 164)⁻¹ + 2 * ((2 : ℝ) ^ 24)⁻¹ + 27 / 32 * ((2 : ℝ) ^ 20)⁻¹ ≤
      ((2 : ℝ) ^ 19)⁻¹ := by norm_num
  unfold tailSum
  rw [Fin.sum_univ_four]
  exact (add_le_add (add_le_add (add_le_add h0 h1) h2) h3).trans hn

theorem tail_weak : tailSum cntWeak ≤ epsPR := by
  have h0 : ((199124582400 : Nat).choose 9500000 : ℝ) *
      (((2 : ℝ) ^ 16)⁻¹ + (((1609 : ℕ) : ℝ) / ((10000000 : ℕ) : ℝ)) ^ (SKIP_K + 1)) ^ 9500000 ≤ 2 * ((2 : ℝ) ^ 164)⁻¹ :=
    tail_with_cap (by positivity) (tail_stirling_ratio (a := 96) (d := 100) (m := 17)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by norm_num [SKIP_K])
  have h1 : ((207421440 : Nat).choose 1500 : ℝ) *
      (((2 : ℝ) ^ 19)⁻¹ + (((1609 : ℕ) : ℝ) / ((10000000 : ℕ) : ℝ)) ^ (SKIP_K + 1)) ^ 1500 ≤ 2 * ((2 : ℝ) ^ 164)⁻¹ :=
    tail_with_cap (by positivity) (tail_stirling_ratio (a := 4) (d := 5) (m := 4)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by norm_num [SKIP_K])
  have h2 : ((216064 : Nat).choose 17 : ℝ) *
      (((2 : ℝ) ^ 25)⁻¹ + (((23 : ℕ) : ℝ) / ((1000000 : ℕ) : ℝ)) ^ (SKIP_K + 1)) ^ 17 ≤ 2 * ((2 : ℝ) ^ 164)⁻¹ :=
    tail_with_cap (by positivity) (tail_num (by decide +kernel)) (by norm_num [SKIP_K])
  have h3 : ((422 : Nat).choose 8 : ℝ) *
      (((2 : ℝ) ^ 29)⁻¹ + (((1609 : ℕ) : ℝ) / ((10000000 : ℕ) : ℝ)) ^ (SKIP_K + 1)) ^ 8 ≤ ((2 : ℝ) ^ 161)⁻¹ := by
    rw [show (422 : Nat).choose 8 = 23334102475589620 from by norm_num [Nat.choose]]
    norm_num [SKIP_K]
  have hn : 2 * ((2 : ℝ) ^ 164)⁻¹ + 2 * ((2 : ℝ) ^ 164)⁻¹ + 2 * ((2 : ℝ) ^ 164)⁻¹ + ((2 : ℝ) ^ 161)⁻¹ ≤ epsPR := by
    unfold epsPR; norm_num
  unfold tailSum
  rw [Fin.sum_univ_four]
  exact (add_le_add (add_le_add (add_le_add h0 h1) h2) h3).trans hn

end ShrincsGolfCandidate.M167_2832.KeyTail
