import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Binomial Falling Moments and the FORS Coverage Rate (Touchard Bound)

Lightweight Wave 2 port of `ProbTouchard.lean` (targeted Mathlib imports, fast build).
-/

namespace ShrincsGolfCandidate.W2.Prob

open Finset

/-- Exact falling moments of the binomial distribution. -/
theorem binomial_falling_moment (r j : ℕ) (q : ℝ) :
    ∑ γ ∈ range (r + 1), (r.choose γ : ℝ) * q ^ γ * (1 - q) ^ (r - γ) * (γ.descFactorial j : ℝ)
      = (r.descFactorial j : ℝ) * q ^ j := by
  by_cases hjr : j ≤ r
  · rw [← Finset.sum_range_add_sum_Ico _ (show j ≤ r + 1 by omega)]
    have hlow : ∑ γ ∈ range j, (r.choose γ : ℝ) * q ^ γ * (1 - q) ^ (r - γ) *
        (γ.descFactorial j : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun γ hγ => ?_
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hγ)]; simp
    rw [hlow, zero_add, Finset.sum_Ico_eq_sum_range]
    have hterm : ∀ i ∈ range (r + 1 - j),
        (r.choose (j + i) : ℝ) * q ^ (j + i) * (1 - q) ^ (r - (j + i)) *
          ((j + i).descFactorial j : ℝ)
          = (r.descFactorial j : ℝ) * q ^ j *
            ((r - j).choose i * q ^ i * (1 - q) ^ (r - j - i)) := by
      intro i hi
      have hi' : i ≤ r - j := by have := Finset.mem_range.mp hi; omega
      have hc : r.choose (j + i) * (j + i).descFactorial j =
          r.descFactorial j * (r - j).choose i := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
        have := Nat.choose_mul (n := r) (k := j + i) (s := j) (by omega)
        rw [show j + i - j = i by omega] at this
        calc r.choose (j + i) * (j.factorial * (j + i).choose j)
            = j.factorial * (r.choose (j + i) * (j + i).choose j) := by ring
          _ = j.factorial * (r.choose j * (r - j).choose i) := by rw [this]
          _ = j.factorial * r.choose j * (r - j).choose i := by ring
      have hc' : (r.choose (j + i) : ℝ) * ((j + i).descFactorial j : ℝ) =
          (r.descFactorial j : ℝ) * ((r - j).choose i : ℝ) := by exact_mod_cast hc
      rw [show r - (j + i) = r - j - i by omega, pow_add]
      calc (r.choose (j + i) : ℝ) * (q ^ j * q ^ i) * (1 - q) ^ (r - j - i) *
            ((j + i).descFactorial j : ℝ)
          = ((r.choose (j + i) : ℝ) * ((j + i).descFactorial j : ℝ)) * q ^ j * q ^ i *
              (1 - q) ^ (r - j - i) := by ring
        _ = _ := by rw [hc']; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hbin : ∑ i ∈ range (r + 1 - j), ((r - j).choose i : ℝ) * q ^ i * (1 - q) ^ (r - j - i)
        = 1 := by
      have h := add_pow q (1 - q) (r - j)
      rw [add_sub_cancel, one_pow] at h
      rw [show r + 1 - j = r - j + 1 by omega]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans h.symm
      ring
    rw [hbin, mul_one]
  · push Not at hjr
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hjr]
    simp only [Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun γ hγ => ?_
    have : γ < j := by have := Finset.mem_range.mp hγ; omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr this]; simp

/-- `γ^8` in the falling-factorial basis (Stirling numbers of the second kind). -/
theorem pow_eight_stirling (γ : ℕ) :
    γ ^ 8 = γ.descFactorial 1 + 127 * γ.descFactorial 2 + 966 * γ.descFactorial 3 +
      1701 * γ.descFactorial 4 + 1050 * γ.descFactorial 5 + 266 * γ.descFactorial 6 +
      28 * γ.descFactorial 7 + γ.descFactorial 8 := by
  rcases Nat.lt_or_ge γ 8 with h | h
  · interval_cases γ <;> rfl
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
    have e : ∀ i, i ≤ 8 → 8 + n - i = (8 - i) + n := fun i hi => by omega
    simp only [e _ (by norm_num : 0 ≤ 8), e _ (by norm_num : 1 ≤ 8), e _ (by norm_num : 2 ≤ 8),
      e _ (by norm_num : 3 ≤ 8), e _ (by norm_num : 4 ≤ 8), e _ (by norm_num : 5 ≤ 8),
      e _ (by norm_num : 6 ≤ 8), e _ (by norm_num : 7 ≤ 8)]
    norm_num
    ring

/-- Touchard polynomial `T₈(x) = ∑ S(8, j) x^j`. -/
def touchard8 (x : ℝ) : ℝ :=
  x + 127 * x ^ 2 + 966 * x ^ 3 + 1701 * x ^ 4 + 1050 * x ^ 5 + 266 * x ^ 6 + 28 * x ^ 7 + x ^ 8

/-- **Touchard bound** for the eighth binomial moment. -/
theorem binomial_pow8_moment_le (r : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (_hq1 : q ≤ 1) :
    ∑ γ ∈ range (r + 1), (r.choose γ : ℝ) * q ^ γ * (1 - q) ^ (r - γ) * (γ : ℝ) ^ 8
      ≤ touchard8 (r * q) := by
  have hpow : ∀ γ : ℕ, (γ : ℝ) ^ 8 = (γ.descFactorial 1 : ℝ) + 127 * γ.descFactorial 2 +
      966 * γ.descFactorial 3 + 1701 * γ.descFactorial 4 + 1050 * γ.descFactorial 5 +
      266 * γ.descFactorial 6 + 28 * γ.descFactorial 7 + γ.descFactorial 8 := by
    intro γ; exact_mod_cast pow_eight_stirling γ
  have hfall : ∀ j : ℕ, (r.descFactorial j : ℝ) * q ^ j ≤ ((r : ℝ) * q) ^ j := by
    intro j
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow r j)
      (pow_nonneg hq0 j)
  simp_rw [hpow, mul_add, Finset.sum_add_distrib]
  have m := fun j => binomial_falling_moment r j q
  have e : ∀ (c : ℝ) (j : ℕ), ∑ γ ∈ range (r + 1),
      (r.choose γ : ℝ) * q ^ γ * (1 - q) ^ (r - γ) * (c * (γ.descFactorial j : ℝ)) =
      c * ((r.descFactorial j : ℝ) * q ^ j) := by
    intro c j; rw [← m j, Finset.mul_sum]; exact Finset.sum_congr rfl fun γ _ => by ring
  rw [e 127 2, e 966 3, e 1701 4, e 1050 5, e 266 6, e 28 7, m 1, m 8]
  unfold touchard8
  have h1 := hfall 1; have h2 := hfall 2; have h3 := hfall 3; have h4 := hfall 4
  have h5 := hfall 5; have h6 := hfall 6; have h7 := hfall 7; have h8 := hfall 8
  rw [pow_one] at h1
  linarith [mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 127),
    mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 966),
    mul_le_mul_of_nonneg_left h4 (by norm_num : (0:ℝ) ≤ 1701),
    mul_le_mul_of_nonneg_left h5 (by norm_num : (0:ℝ) ≤ 1050),
    mul_le_mul_of_nonneg_left h6 (by norm_num : (0:ℝ) ≤ 266),
    mul_le_mul_of_nonneg_left h7 (by norm_num : (0:ℝ) ≤ 28)]

/-- **Wave 2A `H_msg` rate** (FORS index bits `6 · 14 + 2 · 13 = 110`, occupancy `1/16`, PoW
`150 / 2^24`, 134-bit randomizer): `2^-110 · T₈(1/16) · 150/2^24 + 2^-134 ≤ 2^-127`. -/
theorem wave2_hmsg_rate :
    (2 : ℝ)⁻¹ ^ 110 * touchard8 (1 / 16) * (150 / 2 ^ 24) + (2 : ℝ)⁻¹ ^ 134 ≤ (2 : ℝ)⁻¹ ^ 127 := by
  unfold touchard8; norm_num

/-- Wave 2A per-instance occupancy: `2^40 / 2^44 = 1/16`. -/
theorem wave2_occupancy : ((2 : ℕ) ^ 40 : ℝ) * (2 : ℝ)⁻¹ ^ 44 = 1 / 16 := by norm_num

end ShrincsGolfCandidate.W2.Prob
