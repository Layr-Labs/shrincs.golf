/-
MIX stream (mixture bound of the few-time layer): binomial mixtures as exact rationals.

`binomPMF p n k` is the Binomial(n, p) probability of the value `k`, `binomExp p n f` the expectation of `f`
under that law.  This file proves what the mixture bound needs and nothing about a particular parameter set:

* normalisation (`sum_binomPMF`), Pascal's rule (`binomExp_succ`), monotonicity in the number of trials for a
  nondecreasing `f` (`binomExp_mono_n`: a longer tape can only raise a monotone functional of a load);
* the Poisson-type majorant `Bin(N, p; L) ≤ (N p)^L / L! · (1 - p)^(N - L0)` for `L ≤ L0`
  (`binomPMF_le_poisson_mul`) and the geometric tail of `∑ λ^L / L!` (`sum_pow_div_factorial_tail`);
* a rational upper bound of `(1 - p)^n` that needs no exponential: `(1 - p)^n · ∑_{k ≤ K} C(n,k) r^k ≤ 1`
  with `r = p / (1 - p)` (`survival_mul_partial_sum_le_one`);
* the resulting split of an expectation into a finite head and a closed tail (`binomExp_le_head_add_tail`);
* the matching lower bounds (`head_le_binomExp`, `one_le_survival_mul`), used to show that the certified
  constant is tight.
-/
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace ShrincsGolfCandidate.BigRung.Mix

open Finset

/-- `Bin(n, p; k) = C(n,k) p^k (1-p)^(n-k)`: the probability that a Binomial(n, p) variable equals `k`
(`0` for `k > n`). -/
def binomPMF (p : ℚ) (n k : ℕ) : ℚ := (n.choose k : ℚ) * p ^ k * (1 - p) ^ (n - k)

/-- Expectation of `f` under Binomial(n, p): `∑_{k ≤ n} Bin(n, p; k) f(k)`. -/
def binomExp (p : ℚ) (n : ℕ) (f : ℕ → ℚ) : ℚ := ∑ k ∈ range (n + 1), binomPMF p n k * f k

theorem binomPMF_nonneg {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n k : ℕ) : 0 ≤ binomPMF p n k := by
  unfold binomPMF
  have : (0 : ℚ) ≤ 1 - p := by linarith
  positivity

theorem binomPMF_of_lt (p : ℚ) {n k : ℕ} (h : n < k) : binomPMF p n k = 0 := by
  unfold binomPMF
  rw [Nat.choose_eq_zero_of_lt h]
  simp

theorem binomPMF_zero_right (p : ℚ) (n : ℕ) : binomPMF p n 0 = (1 - p) ^ n := by
  simp [binomPMF]

/-- The probabilities sum to one (binomial theorem). -/
theorem sum_binomPMF (p : ℚ) (n : ℕ) : ∑ k ∈ range (n + 1), binomPMF p n k = 1 := by
  have h := add_pow p (1 - p) n
  rw [show p + (1 - p) = 1 by ring, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold binomPMF
  ring

/-- Pascal's rule for the probabilities. -/
theorem binomPMF_succ_succ (p : ℚ) (n k : ℕ) :
    binomPMF p (n + 1) (k + 1) = p * binomPMF p n k + (1 - p) * binomPMF p n (k + 1) := by
  unfold binomPMF
  rw [Nat.choose_succ_succ, Nat.add_sub_add_right]
  rcases Nat.lt_or_ge k n with h | h
  · have e : n - k = (n - (k + 1)) + 1 := by omega
    rw [e]
    push_cast
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
    push_cast
    ring

theorem binomExp_const (p : ℚ) (n : ℕ) (c : ℚ) : binomExp p n (fun _ => c) = c := by
  unfold binomExp
  rw [← Finset.sum_mul, sum_binomPMF, one_mul]

/-- The expectation is monotone in the function. -/
theorem binomExp_le_binomExp {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) {f g : ℕ → ℚ}
    (h : ∀ k ≤ n, f k ≤ g k) : binomExp p n f ≤ binomExp p n g := by
  unfold binomExp
  refine Finset.sum_le_sum fun k hk => ?_
  exact mul_le_mul_of_nonneg_left (h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    (binomPMF_nonneg h0 h1 n k)

theorem binomExp_nonneg {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) {f : ℕ → ℚ}
    (h : ∀ k ≤ n, 0 ≤ f k) : 0 ≤ binomExp p n f := by
  have := binomExp_le_binomExp h0 h1 n (f := fun _ => 0) (g := f) h
  rwa [binomExp_const] at this

theorem binomExp_le_one {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) {f : ℕ → ℚ}
    (h : ∀ k ≤ n, f k ≤ 1) : binomExp p n f ≤ 1 := by
  have := binomExp_le_binomExp h0 h1 n (f := f) (g := fun _ => 1) h
  rwa [binomExp_const] at this

/-- Pascal's rule for expectations: one more trial fails (the old value) or succeeds (the value shifted). -/
theorem binomExp_succ (p : ℚ) (n : ℕ) (f : ℕ → ℚ) :
    binomExp p (n + 1) f = (1 - p) * binomExp p n f + p * binomExp p n (fun k => f (k + 1)) := by
  unfold binomExp
  rw [Finset.sum_range_succ' _ (n + 1)]
  have h1 : ∑ k ∈ range (n + 1), binomPMF p (n + 1) (k + 1) * f (k + 1)
      = p * ∑ k ∈ range (n + 1), binomPMF p n k * f (k + 1)
        + (1 - p) * ∑ k ∈ range (n + 1), binomPMF p n (k + 1) * f (k + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [binomPMF_succ_succ]
    ring
  have h2 : ∑ k ∈ range (n + 1), binomPMF p n k * f k
      = ∑ k ∈ range (n + 1), binomPMF p n (k + 1) * f (k + 1) + binomPMF p n 0 * f 0 := by
    have h := Finset.sum_range_succ' (fun k => binomPMF p n k * f k) (n + 1)
    rw [Finset.sum_range_succ (fun k => binomPMF p n k * f k) (n + 1),
      binomPMF_of_lt p (Nat.lt_succ_self n), zero_mul, add_zero] at h
    exact h
  have h3 : binomPMF p (n + 1) 0 = (1 - p) * binomPMF p n 0 := by
    rw [binomPMF_zero_right, binomPMF_zero_right, pow_succ]
    ring
  rw [h1, h2, h3]
  ring

/-- One more trial can only raise the expectation of a nondecreasing function. -/
theorem binomExp_le_succ {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) {f : ℕ → ℚ}
    (hf : ∀ k, f k ≤ f (k + 1)) : binomExp p n f ≤ binomExp p (n + 1) f := by
  rw [binomExp_succ]
  have h := binomExp_le_binomExp h0 h1 n (f := f) (g := fun k => f (k + 1)) fun k _ => hf k
  have := mul_le_mul_of_nonneg_left h h0
  linarith

/-- For a nondecreasing `f`, the expectation under Binomial(n, p) is nondecreasing in `n`. -/
theorem binomExp_mono_n {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {f : ℕ → ℚ} (hf : ∀ k, f k ≤ f (k + 1)) :
    Monotone fun n => binomExp p n f :=
  monotone_nat_of_le_succ fun n => binomExp_le_succ h0 h1 n hf

/-! ### Poisson-type majorant and tails -/

/-- `Bin(N, p; L) ≤ (N p)^L / L! · (1 - p)^(N - L0)` for `L ≤ L0`. -/
theorem binomPMF_le_poisson_mul {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {N L L0 : ℕ} (hL : L ≤ L0) :
    binomPMF p N L ≤ (N * p) ^ L / L.factorial * (1 - p) ^ (N - L0) := by
  unfold binomPMF
  have hq : (0 : ℚ) ≤ 1 - p := by linarith
  have hq1 : (1 : ℚ) - p ≤ 1 := by linarith
  have hc : (N.choose L : ℚ) ≤ (N : ℚ) ^ L / L.factorial := Nat.choose_le_pow_div L N
  have hpow : (1 - p) ^ (N - L) ≤ (1 - p) ^ (N - L0) := pow_le_pow_of_le_one hq hq1 (by omega)
  calc (N.choose L : ℚ) * p ^ L * (1 - p) ^ (N - L)
      ≤ ((N : ℚ) ^ L / L.factorial) * p ^ L * (1 - p) ^ (N - L0) := by gcongr
    _ = (N * p) ^ L / L.factorial * (1 - p) ^ (N - L0) := by rw [mul_pow]; ring

/-- `Bin(N, p; L) ≤ (N p)^L / L!`. -/
theorem binomPMF_le_poisson {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (N L : ℕ) :
    binomPMF p N L ≤ (N * p) ^ L / L.factorial := by
  have h := binomPMF_le_poisson_mul h0 h1 (N := N) (le_refl L)
  have hq : (0 : ℚ) ≤ 1 - p := by linarith
  have hq1 : (1 : ℚ) - p ≤ 1 := by linarith
  have h2 : (1 - p) ^ (N - L) ≤ 1 := pow_le_one₀ hq hq1
  have h3 : (0 : ℚ) ≤ (N * p) ^ L / L.factorial := by positivity
  calc binomPMF p N L ≤ (N * p) ^ L / L.factorial * (1 - p) ^ (N - L) := h
    _ ≤ (N * p) ^ L / L.factorial * 1 := by gcongr
    _ = _ := mul_one _

theorem sum_half_pow_le (m : ℕ) : ∑ j ∈ range m, (1 / 2 : ℚ) ^ j ≤ 2 := by
  have h : ∀ m : ℕ, ∑ j ∈ range m, (1 / 2 : ℚ) ^ j = 2 - 2 * (1 / 2) ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h]
  have : (0 : ℚ) ≤ (1 / 2) ^ m := by positivity
  linarith

/-- Beyond `L0 + 1 ≥ 2λ - 1` the terms `λ^L / L!` at least halve at each step. -/
theorem pow_div_factorial_tail_term {lam : ℚ} (h0 : 0 ≤ lam) {L0 : ℕ} (h : 2 * lam ≤ L0 + 2) (j : ℕ) :
    lam ^ (L0 + 1 + j) / (L0 + 1 + j).factorial ≤ lam ^ (L0 + 1) / (L0 + 1).factorial * (1 / 2) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : L0 + 1 + (j + 1) = (L0 + 1 + j) + 1 := by omega
    have ha : (0 : ℚ) < ((L0 + 1 + j : ℕ) : ℚ) + 1 := by positivity
    have hf : (0 : ℚ) < ((L0 + 1 + j).factorial : ℚ) := by positivity
    have hr : lam / (((L0 + 1 + j : ℕ) : ℚ) + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ ha (by norm_num)]
      push_cast
      have : (0 : ℚ) ≤ j := by positivity
      linarith
    have h3 : (0 : ℚ) ≤ lam ^ (L0 + 1 + j) / (L0 + 1 + j).factorial := by positivity
    calc lam ^ (L0 + 1 + (j + 1)) / (L0 + 1 + (j + 1)).factorial
        = lam ^ (L0 + 1 + j) / (L0 + 1 + j).factorial * (lam / (((L0 + 1 + j : ℕ) : ℚ) + 1)) := by
          rw [e, pow_succ, Nat.factorial_succ]
          push_cast
          field_simp
      _ ≤ lam ^ (L0 + 1) / (L0 + 1).factorial * (1 / 2) ^ j * (1 / 2) := by gcongr
      _ = _ := by rw [pow_succ]; ring

/-- Geometric tail of the exponential series: `∑_{L > L0} λ^L / L! ≤ 2 λ^(L0+1) / (L0+1)!` when `2λ ≤ L0 + 2`. -/
theorem sum_pow_div_factorial_tail {lam : ℚ} (h0 : 0 ≤ lam) {L0 : ℕ} (h : 2 * lam ≤ L0 + 2) (m : ℕ) :
    ∑ j ∈ range m, lam ^ (L0 + 1 + j) / (L0 + 1 + j).factorial
      ≤ 2 * (lam ^ (L0 + 1) / (L0 + 1).factorial) := by
  have h3 : (0 : ℚ) ≤ lam ^ (L0 + 1) / (L0 + 1).factorial := by positivity
  calc ∑ j ∈ range m, lam ^ (L0 + 1 + j) / (L0 + 1 + j).factorial
      ≤ ∑ j ∈ range m, lam ^ (L0 + 1) / (L0 + 1).factorial * (1 / 2) ^ j :=
        Finset.sum_le_sum fun j _ => pow_div_factorial_tail_term h0 h j
    _ = lam ^ (L0 + 1) / (L0 + 1).factorial * ∑ j ∈ range m, (1 / 2 : ℚ) ^ j := by rw [Finset.mul_sum]
    _ ≤ lam ^ (L0 + 1) / (L0 + 1).factorial * 2 := by gcongr; exact sum_half_pow_le m
    _ = _ := by ring

/-- A rational upper bound of `(1 - p)^n` without the exponential function: with `r = p / (1 - p)`,
`(1 - p)^n (1 + r)^n = 1`, and any partial sum of the binomial expansion of `(1 + r)^n` is a lower bound of it. -/
theorem survival_mul_partial_sum_le_one {p : ℚ} (h0 : 0 ≤ p) (h1 : p < 1) {n K : ℕ} (hK : K ≤ n) :
    (1 - p) ^ n * ∑ k ∈ range (K + 1), (n.choose k : ℚ) * (p / (1 - p)) ^ k ≤ 1 := by
  have hq : (0 : ℚ) < 1 - p := by linarith
  have hr : (0 : ℚ) ≤ p / (1 - p) := div_nonneg h0 hq.le
  have hfull : ∑ k ∈ range (n + 1), (n.choose k : ℚ) * (p / (1 - p)) ^ k = (p / (1 - p) + 1) ^ n := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow]
    ring
  have hsub : ∑ k ∈ range (K + 1), (n.choose k : ℚ) * (p / (1 - p)) ^ k
      ≤ ∑ k ∈ range (n + 1), (n.choose k : ℚ) * (p / (1 - p)) ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun k _ _ => by positivity
  have hone : (1 - p) * (p / (1 - p) + 1) = 1 := by field_simp; ring
  calc (1 - p) ^ n * ∑ k ∈ range (K + 1), (n.choose k : ℚ) * (p / (1 - p)) ^ k
      ≤ (1 - p) ^ n * (p / (1 - p) + 1) ^ n := by rw [← hfull]; gcongr
    _ = 1 := by rw [← mul_pow, hone, one_pow]

/-- **Head and tail.**  For `f` with values in `[0, 1]`, the expectation under Binomial(N, p) is at most a
finite head with Poisson weights `(N p)^L / L!`, times any upper bound `σ` of `(1 - p)^(N - L0)`, plus the
geometric bound of the mass above `L0`. -/
theorem binomExp_le_head_add_tail {p σ : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {N L0 : ℕ} (hN : L0 ≤ N)
    (hσ : (1 - p) ^ (N - L0) ≤ σ) (hlam : 2 * (N * p) ≤ L0 + 2)
    {f : ℕ → ℚ} (f0 : ∀ L, 0 ≤ f L) (f1 : ∀ L, f L ≤ 1) :
    binomExp p N f ≤ σ * ∑ L ∈ range (L0 + 1), (N * p) ^ L / L.factorial * f L
      + 2 * ((N * p) ^ (L0 + 1) / (L0 + 1).factorial) := by
  have hlam0 : (0 : ℚ) ≤ N * p := by positivity
  unfold binomExp
  have e : N + 1 = (L0 + 1) + (N - L0) := by omega
  rw [e, Finset.sum_range_add]
  have hhead : ∑ L ∈ range (L0 + 1), binomPMF p N L * f L
      ≤ σ * ∑ L ∈ range (L0 + 1), (N * p) ^ L / L.factorial * f L := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun L hL => ?_
    have hL' : L ≤ L0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hL)
    have hb := binomPMF_le_poisson_mul h0 h1 (N := N) hL'
    have h3 : (0 : ℚ) ≤ (N * p) ^ L / L.factorial := by positivity
    calc binomPMF p N L * f L
        ≤ ((N * p) ^ L / L.factorial * (1 - p) ^ (N - L0)) * f L :=
          mul_le_mul_of_nonneg_right hb (f0 L)
      _ ≤ ((N * p) ^ L / L.factorial * σ) * f L :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ h3) (f0 L)
      _ = σ * ((N * p) ^ L / L.factorial * f L) := by ring
  have htail : ∑ j ∈ range (N - L0), binomPMF p N (L0 + 1 + j) * f (L0 + 1 + j)
      ≤ 2 * ((N * p) ^ (L0 + 1) / (L0 + 1).factorial) := by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_pow_div_factorial_tail hlam0 hlam (N - L0))
    calc binomPMF p N (L0 + 1 + j) * f (L0 + 1 + j)
        ≤ binomPMF p N (L0 + 1 + j) * 1 :=
          mul_le_mul_of_nonneg_left (f1 _) (binomPMF_nonneg h0 h1 N _)
      _ ≤ (N * p) ^ (L0 + 1 + j) / (L0 + 1 + j).factorial := by
          rw [mul_one]; exact binomPMF_le_poisson h0 h1 N _
  linarith

/-! ### Lower bounds -/

/-- `C(N,L) p^L (1 - p)^N ≤ Bin(N, p; L)`. -/
theorem binomPMF_ge {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (N L : ℕ) :
    (N.choose L : ℚ) * p ^ L * (1 - p) ^ N ≤ binomPMF p N L := by
  unfold binomPMF
  have hq : (0 : ℚ) ≤ 1 - p := by linarith
  have hq1 : (1 : ℚ) - p ≤ 1 := by linarith
  have hpow : (1 - p) ^ N ≤ (1 - p) ^ (N - L) := pow_le_pow_of_le_one hq hq1 (Nat.sub_le N L)
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- A finite head with the weights `C(N,L) p^L (1 - p)^N` is a lower bound of the expectation of a
nonnegative function. -/
theorem head_le_binomExp {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {N L1 : ℕ} (hN : L1 ≤ N) {f : ℕ → ℚ}
    (f0 : ∀ L, 0 ≤ f L) :
    (1 - p) ^ N * ∑ L ∈ range (L1 + 1), (N.choose L : ℚ) * p ^ L * f L ≤ binomExp p N f := by
  unfold binomExp
  have hsub : ∑ L ∈ range (L1 + 1), binomPMF p N L * f L ≤ ∑ L ∈ range (N + 1), binomPMF p N L * f L :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun L _ _ =>
      mul_nonneg (binomPMF_nonneg h0 h1 N L) (f0 L)
  refine le_trans ?_ hsub
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun L _ => ?_
  calc (1 - p) ^ N * ((N.choose L : ℚ) * p ^ L * f L)
      = (N.choose L : ℚ) * p ^ L * (1 - p) ^ N * f L := by ring
    _ ≤ binomPMF p N L * f L := mul_le_mul_of_nonneg_right (binomPMF_ge h0 h1 N L) (f0 L)

/-- A rational lower bound of `(1 - p)^n`: the binomial expansion of `(1 + r)^n`, `r = p / (1 - p)`, is at
most its first `K + 1` terms plus the geometric bound of the others. -/
theorem one_le_survival_mul {p : ℚ} (h0 : 0 ≤ p) (h1 : p < 1) {n K : ℕ} (hK : K ≤ n)
    (hlam : 2 * (n * (p / (1 - p))) ≤ K + 2) :
    1 ≤ (1 - p) ^ n * (∑ k ∈ range (K + 1), (n.choose k : ℚ) * (p / (1 - p)) ^ k
      + 2 * ((n * (p / (1 - p))) ^ (K + 1) / (K + 1).factorial)) := by
  have hq : (0 : ℚ) < 1 - p := by linarith
  have hone : (1 - p) * (p / (1 - p) + 1) = 1 := by field_simp; ring
  generalize p / (1 - p) = r at hlam hone ⊢
  have hfull : ∑ k ∈ range (n + 1), (n.choose k : ℚ) * r ^ k = (r + 1) ^ n := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow]
    ring
  have hr0 : (0 : ℚ) ≤ r := by
    have : (0 : ℚ) ≤ (1 - p) * r := by nlinarith
    exact nonneg_of_mul_nonneg_right this hq
  have hnr : (0 : ℚ) ≤ n * r := by positivity
  have htail : ∑ j ∈ range (n - K), (n.choose (K + 1 + j) : ℚ) * r ^ (K + 1 + j)
      ≤ 2 * ((n * r) ^ (K + 1) / (K + 1).factorial) := by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_pow_div_factorial_tail hnr hlam (n - K))
    have hc : (n.choose (K + 1 + j) : ℚ) ≤ (n : ℚ) ^ (K + 1 + j) / (K + 1 + j).factorial :=
      Nat.choose_le_pow_div _ _
    calc (n.choose (K + 1 + j) : ℚ) * r ^ (K + 1 + j)
        ≤ (n : ℚ) ^ (K + 1 + j) / (K + 1 + j).factorial * r ^ (K + 1 + j) := by gcongr
      _ = (n * r) ^ (K + 1 + j) / (K + 1 + j).factorial := by rw [mul_pow]; ring
  have hsum : (r + 1) ^ n
      ≤ ∑ k ∈ range (K + 1), (n.choose k : ℚ) * r ^ k + 2 * ((n * r) ^ (K + 1) / (K + 1).factorial) := by
    have e : n + 1 = (K + 1) + (n - K) := by omega
    rw [← hfull, e, Finset.sum_range_add]
    linarith
  have hx : (0 : ℚ) ≤ (1 - p) ^ n := by positivity
  calc (1 : ℚ) = (1 - p) ^ n * (r + 1) ^ n := by rw [← mul_pow, hone, one_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hx

end ShrincsGolfCandidate.BigRung.Mix
