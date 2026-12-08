import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic
set_option debug.skipKernelTC true

/-! # Digits of packed integers (`MeanDig.lean`) -/

namespace ShrincsGolfCandidate.S2795.Mean

open Finset Polynomial

/-- Digit `i` of `N` in base `B`. -/
def dg (B N i : ℕ) : ℕ := N / B ^ i % B

theorem dg_sum {B : ℕ} (hB : 0 < B) (f : ℕ → ℕ) (hf : ∀ i, f i < B) : ∀ (n k : ℕ), dg B (∑ i ∈ range n, f i * B ^ i) k = if k < n then f k else 0
  | 0, k => by simp [dg]
  | n + 1, 0 => by
    rw [sum_range_succ', dg, pow_zero, Nat.div_one, if_pos n.succ_pos, mul_one, Nat.add_mod]
    have : (∑ i ∈ range n, f (i + 1) * B ^ (i + 1)) % B = 0 := Nat.mod_eq_zero_of_dvd (dvd_sum fun i _ => Dvd.dvd.mul_left (dvd_pow_self B i.succ_ne_zero) _)
    rw [this, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (hf 0)]
  | n + 1, k + 1 => by
    have h := dg_sum hB (fun i => f (i + 1)) (fun i => hf _) n k
    have e : (∑ i ∈ range (n + 1), f i * B ^ i) / B = ∑ i ∈ range n, f (i + 1) * B ^ i := by
      rw [sum_range_succ', pow_zero, mul_one]
      have : ∑ i ∈ range n, f (i + 1) * B ^ (i + 1) = B * ∑ i ∈ range n, f (i + 1) * B ^ i := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      rw [this, Nat.mul_add_div hB, Nat.div_eq_of_lt (hf 0), add_zero]
    unfold dg at h ⊢
    rw [pow_succ', ← Nat.div_div_eq_div_mul, e, h]
    simp only [Nat.add_lt_add_iff_right]

theorem dg_eval {B : ℕ} (hB : 0 < B) (p : ℕ[X]) (h : ∀ i, p.coeff i < B) (i : ℕ) : dg B (p.eval B) i = p.coeff i := by
  rw [eval_eq_sum_range, dg_sum hB _ h]
  split_ifs with h'
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem exp_dg {B : ℕ} (hB : 0 < B) : ∀ (n N : ℕ), N < B ^ n → ∑ i ∈ range n, dg B N i * B ^ i = N
  | 0, N, h => by simp at h ⊢; omega
  | n + 1, N, h => by
    have h' := exp_dg hB n (N / B) (Nat.div_lt_of_lt_mul (by rwa [← pow_succ']))
    rw [sum_range_succ']
    have : ∑ i ∈ range n, dg B N (i + 1) * B ^ (i + 1) = B * (N / B) := by
      conv_rhs => rw [← h', mul_sum]
      exact sum_congr rfl fun i _ => by rw [dg, dg, pow_succ', Nat.div_div_eq_div_mul]; ring
    rw [this, dg, pow_zero, Nat.div_one, mul_one, Nat.div_add_mod]

/-- `N` as a polynomial in the base. -/
noncomputable def toP (B N : ℕ) : ℕ[X] := ∑ i ∈ range (N + 1), monomial i (dg B N i)

theorem dg_big {B : ℕ} (hB : 1 < B) {N i : ℕ} (h : N < i) : dg B N i = 0 := by
  rw [dg, Nat.div_eq_of_lt ((h.trans (Nat.lt_pow_self hB))), Nat.zero_mod]
theorem toP_coeff {B : ℕ} (hB : 1 < B) (N i : ℕ) : (toP B N).coeff i = dg B N i := by
  rw [toP, finsetSum_coeff]
  simp only [coeff_monomial, sum_ite_eq', mem_range]
  split_ifs with h
  · rfl
  · exact (dg_big hB (by omega)).symm
theorem toP_eval {B : ℕ} (hB : 1 < B) (N : ℕ) : (toP B N).eval B = N := by
  rw [toP, eval_finsetSum]
  simp only [eval_monomial]
  exact exp_dg (by omega) _ _ ((Nat.lt_succ_self N).trans (Nat.lt_pow_self hB))

/-- Digits of `c * P + d * Q`. -/
theorem dg_lin {B : ℕ} (hB : 1 < B) (c d P Q : ℕ) (h : ∀ i, c * dg B P i + d * dg B Q i < B) (i : ℕ) :
    dg B (c * P + d * Q) i = c * dg B P i + d * dg B Q i := by
  have e : ∀ i, (C c * toP B P + C d * toP B Q).coeff i = c * dg B P i + d * dg B Q i := fun i => by
    rw [coeff_add, coeff_C_mul, coeff_C_mul, toP_coeff hB, toP_coeff hB]
  have := dg_eval (B := B) (by omega) (C c * toP B P + C d * toP B Q) (fun i => by rw [e]; exact h i) i
  rw [e, eval_add, eval_mul, eval_mul, eval_C, eval_C, toP_eval hB, toP_eval hB] at this
  exact this

theorem dg_shift (B N n i : ℕ) : dg B (N / B ^ n) i = dg B N (i + n) := by
  unfold dg; rw [Nat.div_div_eq_div_mul, ← pow_add, add_comm]

theorem dg_zero (B i : ℕ) : dg B 0 i = 0 := by simp [dg]

/-- Digits of a low part and a shifted high part. -/
theorem dg_join {B : ℕ} (hB : 1 < B) (P Q n i : ℕ) : dg B (P % B ^ n + Q * B ^ n) i = if i < n then dg B P i else dg B Q (i - n) := by
  have hp : 0 < B ^ n := by positivity
  split_ifs with h
  · have d : B ^ i * B ∣ B ^ n := by rw [← pow_succ]; exact pow_dvd_pow B h
    unfold dg
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, Nat.add_mod, Nat.mod_mod_of_dvd _ d, Nat.mod_eq_zero_of_dvd (d.mul_left Q), add_zero,
      Nat.mod_mod]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
    rw [Nat.add_sub_cancel_left, dg, dg, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp), zero_add]

/-- Digits of a product. -/
theorem dg_mul {B : ℕ} (hB : 1 < B) (p : ℕ[X]) (Q : ℕ) (h : ∀ i, (p * toP B Q).coeff i < B) (s : ℕ) :
    dg B (p.eval B * Q) s = ∑ x ∈ range (s + 1), p.coeff (s - x) * dg B Q x := by
  have := dg_eval (by omega) _ h s
  rw [eval_mul, toP_eval hB] at this
  rw [this, coeff_mul, ← Nat.sum_antidiagonal_swap, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Prod.swap, toP_coeff hB]

/-- Coefficients of a product are at most (sum of coefficients) times (largest digit). -/
theorem coeff_mul_le {B Q D : ℕ} (hB : 1 < B) (p : ℕ[X]) (h : ∀ i, dg B Q i ≤ D) (s : ℕ) : (p * toP B Q).coeff s ≤ p.eval 1 * D := by
  rw [coeff_mul, eval_eq_sum_range, sum_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [one_pow, mul_one, toP_coeff hB]
  refine (sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h _)).trans ?_
  rcases le_total (s + 1) (p.natDegree + 1) with h' | h'
  · exact sum_le_sum_of_subset (range_subset_range.mpr h')
  · refine (sum_subset (range_subset_range.mpr h') fun i _ hi => ?_).ge
    rw [coeff_eq_zero_of_natDegree_lt (by simpa using hi), zero_mul]

end ShrincsGolfCandidate.S2795.Mean
