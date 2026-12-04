/-
K3 kill test (cover certificate), kernel-evaluable twins of the canonical sums.

Polynomials in `ℕ[X]` are replaced by their value at a large base `B` (Kronecker substitution): one polynomial is
one `Nat` literal, a product of polynomials is one GMP multiplication in the kernel, and a coefficient is a digit.
`Acanon_eq_aN` is the soundness statement; it needs only that `B` exceeds the sum of the coefficients of every
polynomial that occurs (`w ^ n < B`).

The definitions `geomN`, `sumGeom`, `digit`, `hN`, `aN` are plain structural recursion on `Nat`, so that
`decide +kernel` evaluates them.
-/
import Mathlib.Algebra.Polynomial.Eval.Degree
import ShrincsGolfCandidate.BigRung.Cover.Count

namespace ShrincsGolfCandidate.BigRung.Cover

open Finset Polynomial

/-! ### Kernel-evaluable definitions -/

/-- `[b]_X` at `X = B`: `∑_{i < b} B^i`. -/
def geomN (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => geomN B b + B ^ b

/-- `∑_{i < fuel} f (b + i) (geomN B (b + i))`, given `g = geomN B b`. -/
def sumGeom (B : ℕ) (f : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, b, g => f b g + sumGeom B f fuel (b + 1) (g + B ^ b)

/-- Digit `d` of `N` in base `B`. -/
def digit (B d N : ℕ) : ℕ := N / B ^ d % B

/-- Twin of `Hm`: `qr` is the value of `[w]_X ^ r` at `B`, `P` the value of the polynomial `P` at `B`. -/
def hN (B w d c qr : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, σ, P => digit B d (B ^ σ * qr) * digit B d (P * qr) ^ c
  | m + 1, σ, P => sumGeom B (fun b g => hN B w d c qr m (σ + b) (P * g)) w 0 0

/-- Twin of `Acanon`. -/
def aN (B n w d m c : ℕ) : ℕ := hN B w d c (geomN B w ^ (n - m)) m 0 1

/-! ### Soundness -/

theorem eval_geom (B b : ℕ) : (geom b).eval B = ∑ i ∈ range b, B ^ i := by
  simp [geom, gf, eval_finsetSum]

theorem eval_geom_one (b : ℕ) : (geom b).eval 1 = b := by
  simp [eval_geom]

theorem geomN_eq (B b : ℕ) : geomN B b = (geom b).eval B := by
  rw [eval_geom]
  induction b with
  | zero => simp [geomN]
  | succ b ih => rw [geomN, ih, Finset.sum_range_succ]

theorem sumGeom_eq (B : ℕ) (f : ℕ → ℕ → ℕ) (fuel b : ℕ) :
    sumGeom B f fuel b (geomN B b) = ∑ i ∈ range fuel, f (b + i) (geomN B (b + i)) := by
  induction fuel generalizing b with
  | zero => simp [sumGeom]
  | succ fuel ih =>
    rw [sumGeom, Finset.sum_range_succ']
    have h : geomN B b + B ^ b = geomN B (b + 1) := rfl
    rw [h, ih (b + 1), add_zero, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show b + 1 + i = b + (i + 1) by omega]

/-- Digits of a sum `∑_{i < n} f i * B^i` with all `f i < B`. -/
theorem digit_sum (B : ℕ) (hB : 0 < B) : ∀ (d n : ℕ) (f : ℕ → ℕ), (∀ i, f i < B) →
    digit B d (∑ i ∈ range n, f i * B ^ i) = if d < n then f d else 0 := by
  have hstep : ∀ (n : ℕ) (f : ℕ → ℕ),
      ∑ i ∈ range (n + 1), f i * B ^ i = f 0 + B * ∑ i ∈ range n, f (i + 1) * B ^ i := by
    intro n f
    rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ]
    ring
  intro d
  induction d with
  | zero =>
    intro n f hf
    cases n with
    | zero => simp [digit]
    | succ n =>
      rw [hstep]
      simp only [digit, pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0), if_pos (Nat.succ_pos n)]
  | succ d ih =>
    intro n f hf
    cases n with
    | zero => simp [digit]
    | succ n =>
      have h2 : (f 0 + B * ∑ i ∈ range n, f (i + 1) * B ^ i) / B ^ (d + 1)
          = (∑ i ∈ range n, f (i + 1) * B ^ i) / B ^ d := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
          Nat.div_eq_of_lt (hf 0), zero_add]
      have h3 := ih n (fun i => f (i + 1)) (fun i => hf (i + 1))
      unfold digit at h3 ⊢
      rw [hstep, h2, h3]
      by_cases h : d < n
      · rw [if_pos h, if_pos (Nat.succ_lt_succ h)]
      · rw [if_neg h, if_neg (fun h' => h (Nat.lt_of_succ_lt_succ h'))]

theorem coeff_le_eval_one (p : ℕ[X]) (i : ℕ) : p.coeff i ≤ p.eval 1 := by
  rw [Polynomial.eval_eq_sum_range]
  simp only [one_pow, mul_one]
  by_cases hi : i ∈ range (p.natDegree + 1)
  · exact Finset.single_le_sum (f := fun i => p.coeff i) (fun _ _ => Nat.zero_le _) hi
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
      rw [Finset.mem_range] at hi
      omega)]
    exact Nat.zero_le _

/-- A coefficient of a polynomial with natural coefficients is a digit of its value at `B`, as soon as `B`
exceeds the sum of the coefficients. -/
theorem digit_eval (B : ℕ) (p : ℕ[X]) (hp : p.eval 1 < B) (d : ℕ) :
    digit B d (p.eval B) = p.coeff d := by
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hp
  rw [Polynomial.eval_eq_sum_range,
    digit_sum B hB d _ (fun i => p.coeff i) (fun i => lt_of_le_of_lt (coeff_le_eval_one p i) hp)]
  by_cases h : d < p.natDegree + 1
  · rw [if_pos h]
  · rw [if_neg h]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem hN_eq (B w r d c : ℕ) (hr : w ^ r < B) :
    ∀ (m σ : ℕ) (P : ℕ[X]), P.eval 1 * w ^ m * w ^ r < B →
      hN B w d c ((geom w ^ r).eval B) m σ (P.eval B) = Hm w r d c m σ P := by
  intro m
  induction m with
  | zero =>
    intro σ P hP
    rw [hN, Hm]
    have e1 : B ^ σ * (geom w ^ r).eval B = (X ^ σ * geom w ^ r).eval B := by simp
    have e2 : P.eval B * (geom w ^ r).eval B = (P * geom w ^ r).eval B := by simp
    have b1 : (X ^ σ * geom w ^ r : ℕ[X]).eval 1 < B := by simpa [eval_geom_one] using hr
    have b2 : (P * geom w ^ r).eval 1 < B := by simpa [eval_geom_one] using hP
    rw [e1, e2, digit_eval B _ b1, digit_eval B _ b2]
  | succ m ih =>
    intro σ P hP
    rw [hN, Hm]
    have h := sumGeom_eq B (fun b g => hN B w d c ((geom w ^ r).eval B) m (σ + b) (P.eval B * g)) w 0
    have h0 : geomN B 0 = 0 := rfl
    rw [h0] at h
    rw [h]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [zero_add, geomN_eq, ← eval_mul]
    apply ih
    rw [eval_mul, eval_geom_one]
    have hbw : b ≤ w := (Finset.mem_range.1 hb).le
    calc P.eval 1 * b * w ^ m * w ^ r ≤ P.eval 1 * w * w ^ m * w ^ r := by gcongr
      _ = P.eval 1 * w ^ (m + 1) * w ^ r := by ring
      _ < B := hP

/-- **Soundness of the Kronecker evaluation.** -/
theorem Acanon_eq_aN (B n w d m c : ℕ) (hB : w ^ m * w ^ (n - m) < B) (hB' : w ^ (n - m) < B) :
    Acanon n w d m c = aN B n w d m c := by
  unfold Acanon aN
  have h := hN_eq B w (n - m) d c hB' m 0 1 (by simpa using hB)
  rw [← h]
  simp [geomN_eq]

/-- The size of a tuple table as a digit: `[X^d] [w]_X^r` is digit `d` of `geomN B w ^ r`. -/
theorem coeff_geom_pow (B w r d : ℕ) (hB : w ^ r < B) :
    (geom w ^ r).coeff d = digit B d (geomN B w ^ r) := by
  rw [geomN_eq, ← eval_pow, digit_eval]
  simpa [eval_geom_one] using hB

/-- Digit `d` in base `2^b`, by a shift (linear time for the kernel's GMP arithmetic, where the division in
`digit` is not). -/
def digit2 (b d N : ℕ) : ℕ := (N >>> (b * d)) % 2 ^ b

theorem digit_two_pow (b d N : ℕ) : digit (2 ^ b) d N = digit2 b d N := by
  unfold digit digit2
  rw [Nat.shiftRight_eq_div_pow, ← pow_mul]

end ShrincsGolfCandidate.BigRung.Cover
