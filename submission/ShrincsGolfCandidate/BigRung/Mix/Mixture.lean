/-
MIX stream: the coverage mixture of a forest of few-time trees, as an exact rational.

For a cover law `c : ℕ → ℚ` (`c x` = probability that a fresh codeword is derivable from `x` earlier codewords
of the same child), a forest of `kt` trees with `1 / q` children each, and a tape whose rows land in a given
hypertree instance with probability `p` each:

* `instCov c q kt L = (∑_{x ≤ L} Bin(L, q; x) c x)^kt` is the probability that a fresh digest landing in an
  instance that already received `L` rows is covered: in each tree the child it selects was selected by
  `X ~ Binomial(L, q)` of the `L` rows, independently across the trees;
* `expCov c q kt p N = ∑_{L ≤ N} Bin(N, p; L) · instCov c q kt L` is its expectation over a tape of `N` rows.

General facts only: bounds, monotonicity in the cover law and in the tape length, and two rewriting lemmas used
by the numeric certificate.
-/
import ShrincsGolfCandidate.BigRung.Mix.Binomial

namespace ShrincsGolfCandidate.BigRung.Mix

open Finset

/-- Coverage of an instance of load `L`: `(∑_{x ≤ L} Bin(L, q; x) c x)^kt`. -/
def instCov (c : ℕ → ℚ) (q : ℚ) (kt L : ℕ) : ℚ := binomExp q L c ^ kt

/-- Expected coverage of an instance under a tape of `N` rows, each landing in it with probability `p`:
`∑_{L ≤ N} Bin(N, p; L) (∑_{x ≤ L} Bin(L, q; x) c x)^kt`. -/
def expCov (c : ℕ → ℚ) (q : ℚ) (kt : ℕ) (p : ℚ) (N : ℕ) : ℚ := binomExp p N (instCov c q kt)

section

variable {c c' : ℕ → ℚ} {q p : ℚ}

theorem instCov_nonneg (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc0 : ∀ x, 0 ≤ c x) (kt L : ℕ) :
    0 ≤ instCov c q kt L :=
  pow_nonneg (binomExp_nonneg hq0 hq1 L fun x _ => hc0 x) kt

theorem instCov_le_one (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc0 : ∀ x, 0 ≤ c x) (hc1 : ∀ x, c x ≤ 1)
    (kt L : ℕ) : instCov c q kt L ≤ 1 :=
  pow_le_one₀ (binomExp_nonneg hq0 hq1 L fun x _ => hc0 x) (binomExp_le_one hq0 hq1 L fun x _ => hc1 x)

/-- A larger cover law gives a larger instance coverage. -/
theorem instCov_le_instCov (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc0 : ∀ x, 0 ≤ c x) (hcc : ∀ x, c x ≤ c' x)
    (kt L : ℕ) : instCov c q kt L ≤ instCov c' q kt L :=
  pow_le_pow_left₀ (binomExp_nonneg hq0 hq1 L fun x _ => hc0 x)
    (binomExp_le_binomExp hq0 hq1 L fun x _ => hcc x) kt

/-- For a nondecreasing cover law, a heavier instance is covered more. -/
theorem instCov_le_succ (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc0 : ∀ x, 0 ≤ c x) (hmono : ∀ x, c x ≤ c (x + 1))
    (kt L : ℕ) : instCov c q kt L ≤ instCov c q kt (L + 1) :=
  pow_le_pow_left₀ (binomExp_nonneg hq0 hq1 L fun x _ => hc0 x) (binomExp_le_succ hq0 hq1 L hmono) kt

/-- The expected coverage is monotone in the cover law. -/
theorem expCov_le_expCov (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc0 : ∀ x, 0 ≤ c x)
    (hcc : ∀ x, c x ≤ c' x) (kt N : ℕ) : expCov c q kt p N ≤ expCov c' q kt p N :=
  binomExp_le_binomExp hp0 hp1 N fun L _ => instCov_le_instCov hq0 hq1 hc0 hcc kt L

/-- For a nondecreasing cover law, the expected coverage is nondecreasing in the tape length. -/
theorem expCov_mono_n (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc0 : ∀ x, 0 ≤ c x)
    (hmono : ∀ x, c x ≤ c (x + 1)) (kt : ℕ) {n N : ℕ} (h : n ≤ N) :
    expCov c q kt p n ≤ expCov c q kt p N :=
  binomExp_mono_n hp0 hp1 (fun L => instCov_le_succ hq0 hq1 hc0 hmono kt L) h

end

/-- `Bin(L, 1/n; x) = C(L,x) (n-1)^(L-x) / n^L`. -/
theorem binomPMF_one_div (n : ℕ) (hn : 0 < n) (L x : ℕ) :
    binomPMF (1 / (n : ℚ)) L x = ((L.choose x * (n - 1) ^ (L - x) : ℕ) : ℚ) / (n : ℚ) ^ L := by
  rcases Nat.lt_or_ge L x with h | h
  · rw [binomPMF_of_lt _ h, Nat.choose_eq_zero_of_lt h]
    simp
  · unfold binomPMF
    have hn' : (n : ℚ) ≠ 0 := by positivity
    have e1 : (1 : ℚ) - 1 / n = ((n - 1 : ℕ) : ℚ) / n := by
      rw [Nat.cast_sub hn, Nat.cast_one]
      field_simp
    have e2 : (n : ℚ) ^ L = (n : ℚ) ^ x * (n : ℚ) ^ (L - x) := by
      rw [← pow_add, Nat.add_sub_cancel' h]
    rw [e1, e2, div_pow, div_pow, one_pow]
    push_cast
    field_simp

/-- If `f x = 1` for every `x ≥ m`, the expectation of `f` is `1 - ∑_{x<m} Bin(L, q; x) (1 - f x)`: only
the first `m` values of `f` are needed, whatever `L`. -/
theorem binomExp_eq_one_sub (q : ℚ) (L m : ℕ) (f : ℕ → ℚ) (hf : ∀ x, m ≤ x → f x = 1) :
    binomExp q L f = 1 - ∑ x ∈ range m, binomPMF q L x * (1 - f x) := by
  have h1 : binomExp q L f = 1 - ∑ x ∈ range (L + 1), binomPMF q L x * (1 - f x) := by
    have h : ∑ x ∈ range (L + 1), binomPMF q L x * (1 - f x)
        = ∑ x ∈ range (L + 1), binomPMF q L x - ∑ x ∈ range (L + 1), binomPMF q L x * f x := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h, sum_binomPMF]
    unfold binomExp
    ring
  have ha : ∑ x ∈ range (L + 1), binomPMF q L x * (1 - f x)
      = ∑ x ∈ range (L + 1 + m), binomPMF q L x * (1 - f x) :=
    Finset.sum_subset (Finset.range_mono (by omega)) fun x _ hx => by
      rw [binomPMF_of_lt q (by simpa using hx), zero_mul]
  have hb : ∑ x ∈ range m, binomPMF q L x * (1 - f x)
      = ∑ x ∈ range (L + 1 + m), binomPMF q L x * (1 - f x) :=
    Finset.sum_subset (Finset.range_mono (by omega)) fun x _ hx => by
      rw [hf x (by simpa using hx), sub_self, mul_zero]
  rw [h1, ha, hb]

end ShrincsGolfCandidate.BigRung.Mix
