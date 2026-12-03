import ShrincsGolfCandidate.ShrincsSha2
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Exact arithmetic for the FORS occupancy model

This module bounds the full binomial average, without a floating-point
approximation or a truncated tail. It does not identify this model with the
adaptive signing experiment. That identification still requires the secret
randomizer, prior-query and digest-distribution arguments.

The model being bounded is documented at:
https://github.com/BlockstreamResearch/SPHINCS-Parameters/blob/fbab964ce23968cf14341ea5f1295cfaf50f1f30/docs/model.md
The proof below is independent of that repository's numerical implementation.
-/

namespace ShrincsGolfCandidate.ShrincsForsOccupancy

open scoped BigOperators

/-- Expectation after `n` independent Bernoulli increments of probability `p`.
The recurrence keeps all outcomes, including the tail. -/
def average (p : ℚ) : Nat → (Nat → ℚ) → ℚ
  | 0, f => f 0
  | n + 1, f => (1 - p) * average p n f + p * average p n (fun r => f (r + 1))

theorem average_congr (p : ℚ) (n : Nat) {f g : Nat → ℚ}
    (h : ∀ r, f r = g r) : average p n f = average p n g := by
  congr 1
  exact funext h

theorem average_const (p c : ℚ) (n : Nat) :
    average p n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [average, ih]; ring

theorem average_add (p : ℚ) (n : Nat) (f g : Nat → ℚ) :
    average p n (fun r => f r + g r) = average p n f + average p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [average, ih]; ring

theorem average_mul (p c : ℚ) (n : Nat) (f : Nat → ℚ) :
    average p n (fun r => c * f r) = c * average p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [average, ih]; ring

theorem average_sum {ι : Type} (p : ℚ) (n : Nat) (s : Finset ι)
    (f : ι → Nat → ℚ) :
    average p n (fun r => ∑ i ∈ s, f i r) = ∑ i ∈ s, average p n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [average_const]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, average_add, ih]

theorem average_mono {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n : Nat)
    {f g : Nat → ℚ} (h : ∀ r, f r ≤ g r) : average p n f ≤ average p n g := by
  induction n generalizing f g with
  | zero => exact h 0
  | succ n ih =>
      exact add_le_add
        (mul_le_mul_of_nonneg_left (ih h) (sub_nonneg.mpr hp'))
        (mul_le_mul_of_nonneg_left (ih (fun r => h (r + 1))) hp)

/-- Probability mass of exactly `r` hits among `n` Bernoulli trials. -/
def weight (p : ℚ) (n r : Nat) : ℚ :=
  p ^ r * (1 - p) ^ (n - r) * n.choose r

theorem weight_zero (p : ℚ) (n : Nat) : weight p n 0 = (1 - p) ^ n := by
  simp [weight]

theorem weight_past (p : ℚ) (n : Nat) : weight p n (n + 1) = 0 := by
  simp [weight]

theorem weight_step (p : ℚ) (n r : Nat) (hr : r ≤ n) :
    weight p (n + 1) (r + 1) = p * weight p n r + (1 - p) * weight p n (r + 1) := by
  unfold weight
  rw [Nat.choose_succ_succ, Nat.cast_add, mul_add]
  congr 1
  · rw [pow_succ, Nat.add_sub_add_right]
    ring
  · by_cases he : r = n
    · subst r
      simp
    · have he : n - r = (n - (r + 1)) + 1 := by omega
      rw [Nat.add_sub_add_right, he, pow_succ]
      ring

/-- The recurrence is exactly the complete binomial sum. This identity is
symbolic in `n`; no list with `2^40` entries is evaluated by the proof. -/
theorem average_binomial (p : ℚ) (n : Nat) (f : Nat → ℚ) :
    average p n f = ∑ r ∈ Finset.range (n + 1), weight p n r * f r := by
  induction n generalizing f with
  | zero => simp [average, weight]
  | succ n ih =>
      rw [average, ih, ih]
      have hs :
          (∑ r ∈ Finset.range (n + 1), weight p n (r + 1) * f (r + 1)) +
              weight p n 0 * f 0 =
            ∑ r ∈ Finset.range (n + 1), weight p n r * f r := by
        rw [Finset.sum_range_succ' (fun r => weight p n r * f r) n]
        rw [Finset.sum_range_succ, weight_past, zero_mul, add_zero]
      rw [Finset.sum_range_succ' (fun r => weight p (n + 1) r * f r) (n + 1)]
      rw [Finset.sum_congr rfl (fun r hr =>
        congrArg (fun x => x * f (r + 1))
          (weight_step p n r (Nat.le_of_lt_succ (Finset.mem_range.mp hr))))]
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
        weight_zero, pow_succ]
      rw [← hs, weight_zero]
      ring

def falling (r j : Nat) : ℚ := (r.descFactorial j : ℚ)

theorem falling_step (r j : Nat) :
    falling (r + 1) (j + 1) = falling r (j + 1) + (j + 1) * falling r j := by
  by_cases h : j ≤ r
  · simp only [falling, Nat.succ_descFactorial_succ, Nat.descFactorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h]
    ring
  · have hz : r.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    simp only [falling, Nat.succ_descFactorial_succ, Nat.descFactorial_succ, hz,
      mul_zero, Nat.cast_zero, add_zero]

/-- Every factorial moment of the full binomial law, proved from its recurrence. -/
theorem average_falling (p : ℚ) (n j : Nat) :
    average p n (fun r => falling r j) = falling n j * p ^ j := by
  induction n generalizing j with
  | zero =>
      cases j <;> simp [average, falling]
  | succ n ih =>
      cases j with
      | zero => simp [falling, average_const]
      | succ j =>
          rw [average]
          have hs : average p n (fun r => falling (r + 1) (j + 1)) =
              average p n (fun r => falling r (j + 1) + (j + 1) * falling r j) :=
            average_congr p n (fun r => falling_step r j)
          rw [hs, average_add, average_mul, ih, ih, falling_step, pow_succ]
          ring

def momentPolynomial (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range 9, (Nat.stirlingSecond 8 j : ℚ) * x ^ j

theorem tenth_power (r : Nat) :
    (r : ℚ) ^ 8 =
      ∑ j ∈ Finset.range 9, (Nat.stirlingSecond 8 j : ℚ) * falling r j := by
  simp only [falling, ← descPochhammer_eval_eq_descFactorial ℚ]
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond,
    descPochhammer_succ_eval, descPochhammer_zero]
  ring

theorem average_tenth_power (p : ℚ) (n : Nat) :
    average p n (fun r => (r : ℚ) ^ 8) =
      ∑ j ∈ Finset.range 9,
        (Nat.stirlingSecond 8 j : ℚ) * (falling n j * p ^ j) := by
  rw [average_congr p n tenth_power, average_sum]
  simp only [average_mul, average_falling]

theorem average_tenth_power_le {p : ℚ} (hp : 0 ≤ p) (n : Nat) :
    average p n (fun r => (r : ℚ) ^ 8) ≤ momentPolynomial (n * p) := by
  rw [average_tenth_power, momentPolynomial]
  apply Finset.sum_le_sum
  intro j _
  have hf : falling n j ≤ (n : ℚ) ^ j := by
    unfold falling
    exact_mod_cast n.descFactorial_le_pow j
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hf (pow_nonneg hp j)) (Nat.cast_nonneg _)

theorem momentPolynomial_mono {x y : ℚ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    momentPolynomial x ≤ momentPolynomial y := by
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy j) (Nat.cast_nonneg _)

/-- Exact rational value; the ten coefficients are Stirling numbers. -/
theorem candidate_moment :
    momentPolynomial (1 / 32) = 204956838785 / 1099511627776 := by
  norm_num [momentPolynomial, Finset.sum_range_succ, Nat.stirlingSecond]

theorem candidate_moment_lt_one : momentPolynomial (1 / 32) < 1 := by
  rw [candidate_moment]
  norm_num

theorem candidate_moment_lt_quarter : momentPolynomial (1 / 32) < 1 / 4 := by
  rw [candidate_moment]
  norm_num

/-- A union bound for one height-13 tree after `r` uses. -/
theorem leaf_coverage_le (r : Nat) :
    1 - (1 - (1 : ℚ) / 65536) ^ r ≤ (r : ℚ) / 65536 := by
  induction r with
  | zero => norm_num
  | succ r ih =>
      rw [pow_succ, Nat.cast_add_one]
      have hp : 0 ≤ (1 - (1 : ℚ) / 65536) ^ r := by positivity
      have hr : (0 : ℚ) ≤ r := Nat.cast_nonneg _
      nlinarith

/-- Coverage of all ten independent FORS coordinates at a given instance. -/
def coverage (r : Nat) : ℚ := (1 - (1 - (1 : ℚ) / 65536) ^ r) ^ 8

theorem coverage_le (r : Nat) :
    coverage r ≤ (r : ℚ) ^ 8 / 2 ^ 128 := by
  have hbase : (0 : ℚ) ≤ 1 - (1 - (1 : ℚ) / 65536) ^ r := by
    apply sub_nonneg.mpr
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have h := pow_le_pow_left₀ hbase (leaf_coverage_le r) 8
  norm_num [coverage, div_pow] at h ⊢
  exact h

/-- Full-lifetime occupancy bound. The only probabilistic model here is the
explicit Bernoulli recurrence; no property of Candidate 1's game is assumed.
In particular this does not by itself prove adaptive FORS security. -/
theorem candidate_coverage_bound (n : Nat) (hn : n ≤ 2 ^ 40) :
    average (1 / 2 ^ 45) n coverage ≤
      (204956838785 / 1099511627776 : ℚ) / 2 ^ 128 := by
  calc
    _ ≤ average (1 / 2 ^ 45) n (fun r => (r : ℚ) ^ 8 / 2 ^ 128) :=
      average_mono (by norm_num) (by norm_num) n coverage_le
    _ = average (1 / 2 ^ 45) n (fun r => (r : ℚ) ^ 8) / 2 ^ 128 := by
      simp only [div_eq_mul_inv, mul_comm _ ((2 : ℚ) ^ 128)⁻¹, average_mul]
    _ ≤ momentPolynomial ((n : ℚ) * (1 / 2 ^ 45)) / 2 ^ 128 :=
      div_le_div_of_nonneg_right (average_tenth_power_le (by norm_num) n) (by positivity)
    _ ≤ momentPolynomial (1 / 32) / 2 ^ 128 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply momentPolynomial_mono (by positivity)
      have hn' : (n : ℚ) ≤ 2 ^ 40 := by exact_mod_cast hn
      linarith
    _ = _ := by rw [candidate_moment]

theorem candidate_coverage_lt (n : Nat) (hn : n ≤ 2 ^ 40) :
    average (1 / 2 ^ 45) n coverage < (1 : ℚ) / 2 ^ 130 := by
  apply lt_of_le_of_lt (candidate_coverage_bound n hn)
  norm_num

/-- The model's full finite sum is bounded, including every occupancy `r`.
This is still a model calculation, not a security theorem for the submission. -/
theorem candidate_binomial_bound (n : Nat) (hn : n ≤ 2 ^ 40) :
    (∑ r ∈ Finset.range (n + 1), weight (1 / 2 ^ 45) n r * coverage r) <
      (1 : ℚ) / 2 ^ 130 := by
  rw [← average_binomial]
  exact candidate_coverage_lt n hn

end ShrincsGolfCandidate.ShrincsForsOccupancy

#print axioms ShrincsGolfCandidate.ShrincsForsOccupancy.average_falling
#print axioms ShrincsGolfCandidate.ShrincsForsOccupancy.average_binomial
#print axioms ShrincsGolfCandidate.ShrincsForsOccupancy.average_tenth_power_le
#print axioms ShrincsGolfCandidate.ShrincsForsOccupancy.candidate_coverage_bound
#print axioms ShrincsGolfCandidate.ShrincsForsOccupancy.candidate_coverage_lt
#print axioms ShrincsGolfCandidate.ShrincsForsOccupancy.candidate_binomial_bound
