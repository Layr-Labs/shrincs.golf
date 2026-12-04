import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.BgsLocal
import Mathlib.RingTheory.Polynomial.Pochhammer
import VCVio.EvalDist.Expectation

/-!
# Exact Wave B (`Bgs4_S1_H37_b0_2998`) BGS-CC Occupancy Bound (`E[coverageDensity] ≤ 1 / 2^129`)

Proves the exact occupancy security bound for Wave B `Bgs4_S1_H37_b0_2998` (`S = 2,998` B):
- `LIFETIME = 2^40`, `H = 37`, `b = 0` (`p = 2^-37`, `λ = n * p ≤ 8`).
- BGS-CC few-time signature: `r = 8` layers, `L = 6` (`t = 64`), `u = 6` (`O = 64`),
  caps `c = [2, 4, 4, 4, 4, 4, 5]`, `E = 11`, `N = 4,814`, 1-block 4×64-bit `H_msg`
  (`T_GATE = 1384`, `BGS_Q4 = 34347`, `HMSG_MULT = 1384 * 2^10 * 34347^2`).
- Bridges the exact `r = 8`-layer BGS-CC DAG coverage process (`ProbComp`) to:
  1. `BgsLocal.ieLocalSum` / `BgsLocal.fUb160` via exact inclusion-exclusion on `Fin 7`
     and `Codebook.bgsUnrankEquiv`.
  2. Clamped-state `Vec8` (`m_cut = 6`, `B = 160` fixed-point `Nat`) layer-by-layer Markov
     upper bound over `q = 1..75` (with zero monotonicity hypothesis on `vec`, using the
     exact Binomial convolution identity `average_add_n`).
  3. 40 repeated ceiling squarings for `(1 - 2^-37)^(2^40)` + exact `average_falling`
     Markov tail for `q > 75`, yielding exact `Nat` certificate
       `HMSG_MULT * BGS_N^8 * 2^91 * evalBgsTot160 * 2^129 ≤ 2^256 * 2^160`
     (`≈ 0.9956296 ≤ 1`), fully kernel-checked (no proof holes, no SAT/bit-blasting oracle,
     no compiled-code evaluation) and with zero floating-point arithmetic.
-/

namespace ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open scoped BigOperators ENNReal

set_option maxHeartbeats 800000
attribute [local irreducible] bgsUnrank

/-! ### 1. Exact Binomial Expectation, Falling Factorials, Convolution & Tail Bounds -/

/-- Exact expectation under `Bin(n, p)` in `ℚ`. -/
def average (p : ℚ) : Nat → (Nat → ℚ) → ℚ
  | 0, f => f 0
  | n + 1, f => (1 - p) * average p n f + p * average p n (fun r => f (r + 1))

theorem average_congr (p : ℚ) (n : Nat) {f g : Nat → ℚ}
    (h : ∀ r, f r = g r) : average p n f = average p n g := by
  congr 1; exact funext h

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

theorem average_mono {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n : Nat)
    {f g : Nat → ℚ} (h : ∀ r, f r ≤ g r) : average p n f ≤ average p n g := by
  induction n generalizing f g with
  | zero => exact h 0
  | succ n ih =>
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih h) (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left (ih (fun r => h (r + 1))) hp)

theorem average_nonneg {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n : Nat)
    {f : Nat → ℚ} (hf : ∀ r, 0 ≤ f r) : 0 ≤ average p n f := by
  rw [← average_const p 0 n]
  exact average_mono hp hp' n hf

/-- Exact Binomial convolution identity: `E_{V ~ Bin(d1, p), E ~ Bin(d2, p)}[f(V + E)] = E_{K ~ Bin(d1 + d2, p)}[f(K)]`. -/
theorem average_add_n (p : ℚ) (d1 d2 : Nat) (f : Nat → ℚ) :
    average p d1 (fun v => average p d2 (fun e => f (v + e))) = average p (d1 + d2) f := by
  induction d1 generalizing f with
  | zero => simp [average]
  | succ d1 ih =>
    simp only [average, Nat.succ_add]
    rw [ih f, ih (fun r => f (r + 1))]

/-- Exact Binomial PMF `C(n, k) * p^k * (1 - p)^(n - k)`. -/
def binomPmf (p : ℚ) (n k : Nat) : ℚ :=
  (Nat.choose n k : ℚ) * p ^ k * (1 - p) ^ (n - k)

theorem binomPmf_nonneg {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n k : Nat) :
    0 ≤ binomPmf p n k := by
  unfold binomPmf
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp k))
    (pow_nonneg (sub_nonneg.mpr hp') (n - k))

theorem average_eq_sum_binom (p : ℚ) (n : Nat) (f : Nat → ℚ) :
    average p n f = ∑ k ∈ Finset.range (n + 1), binomPmf p n k * f k := by
  induction n generalizing f with
  | zero => simp [average, binomPmf]
  | succ n ih =>
    rw [average, ih f, ih (fun r => f (r + 1)), Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_range_succ' (fun k => (1 - p) * (binomPmf p n k * f k)) n]
    rw [Finset.sum_range_succ (fun k => p * (binomPmf p n k * f (k + 1))) n]
    rw [Finset.sum_range_succ' (fun k => binomPmf p (n + 1) k * f k) (n + 1)]
    rw [Finset.sum_range_succ (fun k => binomPmf p (n + 1) (k + 1) * f (k + 1)) n]
    have h0 : (1 - p) * (binomPmf p n 0 * f 0) = binomPmf p (n + 1) 0 * f 0 := by
      simp only [binomPmf, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul,
        Nat.sub_zero, pow_succ]
      ring
    have hn : p * (binomPmf p n n * f (n + 1)) = binomPmf p (n + 1) (n + 1) * f (n + 1) := by
      simp only [binomPmf, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero,
        mul_one, pow_succ]
      ring
    have hmid :
        (∑ k ∈ Finset.range n, (1 - p) * (binomPmf p n (k + 1) * f (k + 1))) +
        (∑ k ∈ Finset.range n, p * (binomPmf p n k * f (k + 1))) =
        ∑ k ∈ Finset.range n, binomPmf p (n + 1) (k + 1) * f (k + 1) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k hk
      have hkn : k < n := Finset.mem_range.mp hk
      unfold binomPmf
      have hsub1 : n - k = (n - (k + 1)) + 1 := by omega
      have hsub2 : n + 1 - (k + 1) = n - k := by omega
      rw [Nat.choose_succ_succ n k, hsub2, hsub1, pow_succ, pow_succ]
      push_cast; ring
    linarith

def falling (r j : Nat) : ℚ := (r.descFactorial j : ℚ)

theorem falling_zero_right (r : Nat) : falling r 0 = 1 := by simp [falling]

theorem falling_zero_left (j : Nat) : falling 0 (j + 1) = 0 := by
  simp [falling, Nat.descFactorial_succ]

theorem falling_step (r j : Nat) :
    falling (r + 1) (j + 1) = falling r (j + 1) + (j + 1) * falling r j := by
  unfold falling
  by_cases h : j ≤ r
  · rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
    have hsub : ((r - j : Nat) : ℚ) = (r : ℚ) - (j : ℚ) := Nat.cast_sub h
    push_cast; rw [hsub]; ring
  · have h1 : r.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    have h2 : r.descFactorial (j + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    have h3 : (r + 1).descFactorial (j + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [h1, h2, h3]; norm_num

theorem average_falling (p : ℚ) (n j : Nat) :
    average p n (fun r => falling r j) = falling n j * p ^ j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp [average, falling]
    | succ j => simp [average, falling_zero_left]
  | succ n ih =>
    cases j with
    | zero => simp [average_const, falling]
    | succ j =>
      rw [average, average_congr p n (fun r => falling_step r j), average_add, average_mul,
          ih (j + 1), ih j, falling_step n j, pow_succ]
      ring

theorem falling_le_pow (n j : Nat) : falling n j ≤ (n : ℚ) ^ j := by
  unfold falling; exact_mod_cast n.descFactorial_le_pow j

/-- Exact Markov tail bound via `average_falling`: `Pr[Bin(n, p) > Q] ≤ (n * p)^(Q + 1) / (Q + 1)!`. -/
theorem average_tail_le {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n Q : Nat) :
    average p n (fun r => if Q < r then (1 : ℚ) else 0) ≤
      ((n : ℚ) * p) ^ (Q + 1) / ((Q + 1).factorial : ℚ) := by
  have hpt : ∀ r : Nat, (if Q < r then (1 : ℚ) else 0) ≤
      (((Q + 1).factorial : ℚ)⁻¹) * falling r (Q + 1) := by
    intro r
    have hfacPos : (0 : ℚ) < ((Q + 1).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos (Q + 1)
    by_cases hr : Q < r
    · rw [if_pos hr, inv_mul_eq_div, le_div_iff₀ hfacPos, one_mul]
      unfold falling
      have hch : 1 ≤ r.choose (Q + 1) := Nat.choose_pos (by omega)
      have hmul : (Q + 1).factorial ≤ r.descFactorial (Q + 1) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.le_mul_of_pos_right _ hch
      exact_mod_cast hmul
    · rw [if_neg hr]
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt hfacPos)) (Nat.cast_nonneg _)
  have h1 := average_mono hp hp' n hpt
  rw [average_mul, average_falling, inv_mul_eq_div] at h1
  refine h1.trans ?_
  have hfacPos : (0 : ℚ) ≤ ((Q + 1).factorial : ℚ) := Nat.cast_nonneg _
  rw [mul_pow]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (falling_le_pow n (Q + 1)) (pow_nonneg hp _)) hfacPos

/-! ### 2. Pure-`Nat` Clamped Fixed-Point (`B = 160`) Markov Evaluator & Exact Certificate -/

def SCALE_160 : Nat := BgsLocal.SCALE_160

def divCeil (a b : Nat) : Nat := (a + b - 1) / b

theorem divCeil_spec (a b : Nat) (hb : 0 < b) :
    (a : ℚ) / (b : ℚ) ≤ (divCeil a b : ℚ) := by
  have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbQ]
  have hnat : a ≤ divCeil a b * b := by
    unfold divCeil
    have hdiv := Nat.div_add_mod (a + b - 1) b
    have hmod := Nat.mod_lt (a + b - 1) hb
    rw [Nat.mul_comm] at hdiv
    omega
  exact_mod_cast hnat

theorem divCeil_scale_spec (a : Nat) :
    (a : ℚ) / (SCALE_160 : ℚ) ≤ (divCeil a SCALE_160 : ℚ) :=
  divCeil_spec a SCALE_160 (by unfold SCALE_160 BgsLocal.SCALE_160; positivity)

/-- Raw Pascal row for `Bin(d, 1/64)`: `n_k = C(d, k) * 63^(d - k)` over `denom = 64^d`. -/
structure BinomRaw7 where
  n0 : Nat
  n1 : Nat
  n2 : Nat
  n3 : Nat
  n4 : Nat
  n5 : Nat
  n6 : Nat
  denom : Nat

def BinomRaw7.getN (r : BinomRaw7) : Nat → Nat
  | 0 => r.n0 | 1 => r.n1 | 2 => r.n2 | 3 => r.n3
  | 4 => r.n4 | 5 => r.n5 | _ + 6 => r.n6

def binomRawInit : BinomRaw7 := ⟨1, 0, 0, 0, 0, 0, 0, 1⟩

def binomRawStep (r : BinomRaw7) : BinomRaw7 :=
  ⟨63 * r.n0, 63 * r.n1 + r.n0, 63 * r.n2 + r.n1, 63 * r.n3 + r.n2,
   63 * r.n4 + r.n3, 63 * r.n5 + r.n4, 63 * r.n6 + r.n5, 64 * r.denom⟩

def binomRawIter : Nat → BinomRaw7
  | 0 => binomRawInit
  | d + 1 => binomRawStep (binomRawIter d)

private theorem binomRawIter_spec : ∀ d : Nat,
    (binomRawIter d).denom = 64 ^ d ∧
    ∀ k ≤ 6, (binomRawIter d).getN k = Nat.choose d k * 63 ^ (d - k) := by
  intro d
  induction d with
  | zero =>
    refine ⟨rfl, fun k hk => ?_⟩
    interval_cases k <;> rfl
  | succ d ih =>
    rcases ih with ⟨hden, hget⟩
    refine ⟨by simp [binomRawIter, binomRawStep, hden, pow_succ, Nat.mul_comm], fun k hk => ?_⟩
    have hstep : ∀ m ≤ 5,
        63 * (Nat.choose d (m + 1) * 63 ^ (d - (m + 1))) + Nat.choose d m * 63 ^ (d - m) =
        Nat.choose (d + 1) (m + 1) * 63 ^ (d + 1 - (m + 1)) := by
      intro m _
      by_cases hmd : m < d
      · have h1 : d - m = (d - (m + 1)) + 1 := by omega
        have h2 : d + 1 - (m + 1) = d - m := by omega
        rw [Nat.choose_succ_succ d m, h2, h1, pow_succ]
        ring
      · by_cases hmeq : m = d
        · subst hmeq
          simp
        · have hlt1 : d < m + 1 := by omega
          have hlt2 : d < m := by omega
          have hlt3 : d + 1 < m + 1 := by omega
          simp [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2,
            Nat.choose_eq_zero_of_lt hlt3]
    have hn0 : (binomRawIter d).n0 = Nat.choose d 0 * 63 ^ (d - 0) := hget 0 (by decide)
    have hn1 : (binomRawIter d).n1 = Nat.choose d 1 * 63 ^ (d - 1) := hget 1 (by decide)
    have hn2 : (binomRawIter d).n2 = Nat.choose d 2 * 63 ^ (d - 2) := hget 2 (by decide)
    have hn3 : (binomRawIter d).n3 = Nat.choose d 3 * 63 ^ (d - 3) := hget 3 (by decide)
    have hn4 : (binomRawIter d).n4 = Nat.choose d 4 * 63 ^ (d - 4) := hget 4 (by decide)
    have hn5 : (binomRawIter d).n5 = Nat.choose d 5 * 63 ^ (d - 5) := hget 5 (by decide)
    have hn6 : (binomRawIter d).n6 = Nat.choose d 6 * 63 ^ (d - 6) := hget 6 (by decide)
    interval_cases k
    · simp only [binomRawIter, binomRawStep, BinomRaw7.getN, hn0, Nat.choose_zero_right, Nat.sub_zero, one_mul, pow_succ]
      ring
    · simp only [binomRawIter, binomRawStep, BinomRaw7.getN, hn1, hn0]; exact hstep 0 (by decide)
    · simp only [binomRawIter, binomRawStep, BinomRaw7.getN, hn2, hn1]; exact hstep 1 (by decide)
    · simp only [binomRawIter, binomRawStep, BinomRaw7.getN, hn3, hn2]; exact hstep 2 (by decide)
    · simp only [binomRawIter, binomRawStep, BinomRaw7.getN, hn4, hn3]; exact hstep 3 (by decide)
    · simp only [binomRawIter, binomRawStep, BinomRaw7.getN, hn5, hn4]; exact hstep 4 (by decide)
    · simp only [binomRawIter, binomRawStep, BinomRaw7.getN, hn6, hn5]; exact hstep 5 (by decide)

/-- Fixed-point `2^160` upper bounds on `Bin(d, 1/64)` point probabilities (`p0..p6`) and tails (`t0..t6`). -/
structure BinomUb7 where
  p0 : Nat
  p1 : Nat
  p2 : Nat
  p3 : Nat
  p4 : Nat
  p5 : Nat
  p6 : Nat
  t0 : Nat
  t1 : Nat
  t2 : Nat
  t3 : Nat
  t4 : Nat
  t5 : Nat
  t6 : Nat

def BinomUb7.getP (u : BinomUb7) : Nat → Nat
  | 0 => u.p0 | 1 => u.p1 | 2 => u.p2 | 3 => u.p3
  | 4 => u.p4 | 5 => u.p5 | _ + 6 => u.p6

def BinomUb7.getT (u : BinomUb7) : Nat → Nat
  | 0 => u.t0 | 1 => u.t1 | 2 => u.t2 | 3 => u.t3
  | 4 => u.t4 | 5 => u.t5 | _ + 6 => u.t6

def binomRowToUb (r : BinomRaw7) : BinomUb7 :=
  let s0 := r.n0
  let s1 := s0 + r.n1
  let s2 := s1 + r.n2
  let s3 := s2 + r.n3
  let s4 := s3 + r.n4
  let s5 := s4 + r.n5
  let s6 := s5 + r.n6
  ⟨divCeil (r.n0 * SCALE_160) r.denom,
   divCeil (r.n1 * SCALE_160) r.denom,
   divCeil (r.n2 * SCALE_160) r.denom,
   divCeil (r.n3 * SCALE_160) r.denom,
   divCeil (r.n4 * SCALE_160) r.denom,
   divCeil (r.n5 * SCALE_160) r.denom,
   divCeil (r.n6 * SCALE_160) r.denom,
   divCeil ((r.denom - s0) * SCALE_160) r.denom,
   divCeil ((r.denom - s1) * SCALE_160) r.denom,
   divCeil ((r.denom - s2) * SCALE_160) r.denom,
   divCeil ((r.denom - s3) * SCALE_160) r.denom,
   divCeil ((r.denom - s4) * SCALE_160) r.denom,
   divCeil ((r.denom - s5) * SCALE_160) r.denom,
   divCeil ((r.denom - s6) * SCALE_160) r.denom⟩

def binomRowUb (d : Nat) : BinomUb7 := binomRowToUb (binomRawIter d)

private theorem binomPmf_1_64_eq (d k : Nat) (hk : k ≤ d) :
    binomPmf (1 / 64) d k = ((Nat.choose d k * 63 ^ (d - k) : Nat) : ℚ) / ((64 ^ d : Nat) : ℚ) := by
  unfold binomPmf
  have h1 : (1 - (1 / 64 : ℚ)) = (63 : ℚ) / 64 := by norm_num
  rw [h1, one_div, inv_pow, div_pow]
  have hpow : (64 : ℚ) ^ k * (64 : ℚ) ^ (d - k) = (64 : ℚ) ^ d := by
    rw [← pow_add, show k + (d - k) = d by omega]
  push_cast
  field_simp
  rw [mul_assoc, hpow]

theorem binomRowUb_p_ge (d k : Nat) (hk : k ≤ 6) :
    binomPmf (1 / 64) d k ≤ ((binomRowUb d).getP k : ℚ) / (SCALE_160 : ℚ) := by
  have hspec := binomRawIter_spec d
  have hgetP : (binomRowUb d).getP k =
      divCeil ((binomRawIter d).getN k * SCALE_160) (binomRawIter d).denom := by
    unfold binomRowUb binomRowToUb
    interval_cases k <;> rfl
  rw [hgetP, hspec.1, hspec.2 k hk]
  by_cases hkd : k ≤ d
  · rw [binomPmf_1_64_eq d k hkd]
    have hS : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160 BgsLocal.SCALE_160; positivity
    have hD : 0 < 64 ^ d := by positivity
    rw [le_div_iff₀ hS]
    have hce := divCeil_spec (Nat.choose d k * 63 ^ (d - k) * SCALE_160) (64 ^ d) hD
    push_cast at hce ⊢
    rw [div_mul_eq_mul_div]
    exact hce
  · have hch0 : Nat.choose d k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp only [binomPmf, hch0, Nat.cast_zero, zero_mul]
    positivity

theorem binomRowUb_t_ge (d k : Nat) (hk : k ≤ 6) :
    average (1 / 64) d (fun x => if k < x then (1 : ℚ) else 0) ≤
      ((binomRowUb d).getT k : ℚ) / (SCALE_160 : ℚ) := by
  have hspec := binomRawIter_spec d
  have hgetT : (binomRowUb d).getT k =
      divCeil (((binomRawIter d).denom - ∑ i ∈ Finset.range (k + 1), (binomRawIter d).getN i) * SCALE_160)
        (binomRawIter d).denom := by
    unfold binomRowUb binomRowToUb
    interval_cases k <;>
      simp only [BinomUb7.getT, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, BinomRaw7.getN]
  have hsumPref :
      (∑ i ∈ Finset.range (k + 1), ((binomRawIter d).getN i : ℚ)) / ((64 ^ d : Nat) : ℚ) =
        average (1 / 64) d (fun x => if x ≤ k then (1 : ℚ) else 0) := by
    rw [average_eq_sum_binom, Finset.sum_div]
    have h1 : (∑ x ∈ Finset.range (d + 1), binomPmf (1 / 64) d x * (if x ≤ k then (1 : ℚ) else 0)) =
        ∑ x ∈ Finset.range (min (d + 1) (k + 1)), binomPmf (1 / 64) d x := by
      have hsub : Finset.range (min (d + 1) (k + 1)) ⊆ Finset.range (d + 1) :=
        Finset.range_mono (Nat.min_le_left _ _)
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl; intro x hx
        have hxk : x ≤ k := by have := Finset.mem_range.mp hx; omega
        simp [hxk]
      · intro x hx hnot
        have hgt : ¬ x ≤ k := by
          simp only [Finset.mem_range] at hx hnot; omega
        simp [hgt]
    rw [h1]
    have hsub2 : Finset.range (min (d + 1) (k + 1)) ⊆ Finset.range (k + 1) :=
      Finset.range_mono (Nat.min_le_right _ _)
    symm
    rw [← Finset.sum_subset hsub2]
    · apply Finset.sum_congr rfl; intro x hx
      have hxd : x ≤ d := by have := Finset.mem_range.mp hx; omega
      have hxk : x ≤ 6 := by have := Finset.mem_range.mp hx; omega
      rw [hspec.2 x hxk, binomPmf_1_64_eq d x hxd]
    · intro x hx hnot
      have hgt : d < x := by simp only [Finset.mem_range] at hx hnot; omega
      have hxk : x ≤ 6 := by have := Finset.mem_range.mp hx; omega
      rw [hspec.2 x hxk, Nat.choose_eq_zero_of_lt hgt]; simp
  have hcomp : average (1 / 64) d (fun x => if k < x then (1 : ℚ) else 0) +
      average (1 / 64) d (fun x => if x ≤ k then (1 : ℚ) else 0) = 1 := by
    rw [← average_add]
    have h1 : ∀ x : Nat, (if k < x then (1 : ℚ) else 0) + (if x ≤ k then (1 : ℚ) else 0) = 1 := by
      intro x; by_cases h : k < x <;> simp [h, show ¬ (x ≤ k) ↔ k < x by omega]
    rw [average_congr _ d h1, average_const]
  have hle1 : average (1 / 64) d (fun x => if x ≤ k then (1 : ℚ) else 0) ≤ 1 := by
    have hnn : 0 ≤ average (1 / 64) d (fun x => if k < x then (1 : ℚ) else 0) :=
      average_nonneg (by norm_num) (by norm_num) d (fun x => by split_ifs <;> norm_num)
    linarith
  have hprefLe : (∑ i ∈ Finset.range (k + 1), (binomRawIter d).getN i) ≤ 64 ^ d := by
    have hD : (0 : ℚ) < ((64 ^ d : Nat) : ℚ) := by positivity
    rw [← hsumPref, div_le_one hD] at hle1
    exact_mod_cast (by simpa [Nat.cast_sum] using hle1 :
      ((∑ i ∈ Finset.range (k + 1), (binomRawIter d).getN i : Nat) : ℚ) ≤ ((64 ^ d : Nat) : ℚ))
  have htailEq : average (1 / 64) d (fun x => if k < x then (1 : ℚ) else 0) =
      ((64 ^ d - ∑ i ∈ Finset.range (k + 1), (binomRawIter d).getN i : Nat) : ℚ) / ((64 ^ d : Nat) : ℚ) := by
    have hD : ((64 ^ d : Nat) : ℚ) ≠ 0 := by positivity
    rw [Nat.cast_sub hprefLe, sub_div, div_self hD, Nat.cast_sum, hsumPref]
    linarith
  rw [htailEq, hgetT, hspec.1]
  have hS : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160 BgsLocal.SCALE_160; positivity
  rw [le_div_iff₀ hS]
  have hce := divCeil_spec ((64 ^ d - ∑ i ∈ Finset.range (k + 1), (binomRawIter d).getN i) * SCALE_160)
    (64 ^ d) (by positivity)
  push_cast at hce ⊢
  rw [div_mul_eq_mul_div]
  exact hce

/-- Clamped 8-entry state vector (`v0 = 0`, `v1..v6` for `j = 1..6`, `v7 = V_hi` for all `j ≥ 7`). -/
structure Vec8 where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat
  v7 : Nat

def Vec8.get (vec : Vec8) : Nat → Nat
  | 0 => vec.v0 | 1 => vec.v1 | 2 => vec.v2 | 3 => vec.v3
  | 4 => vec.v4 | 5 => vec.v5 | 6 => vec.v6 | _ + 7 => vec.v7

def vec8Init : Vec8 :=
  ⟨0, SCALE_160, SCALE_160, SCALE_160, SCALE_160, SCALE_160, SCALE_160, SCALE_160⟩

/-- Fixed-point `2^160` ceiling upper bound on `E_{K ~ Bin(d, 1/64)}[vec(min(v + K, 7))]`. -/
def expShifted (row : BinomUb7) (vec : Vec8) : Nat → Nat
  | 0 => divCeil (row.t6 * vec.v7 + row.p0 * vec.v0 + row.p1 * vec.v1 + row.p2 * vec.v2 +
                  row.p3 * vec.v3 + row.p4 * vec.v4 + row.p5 * vec.v5 + row.p6 * vec.v6) SCALE_160
  | 1 => divCeil (row.t5 * vec.v7 + row.p0 * vec.v1 + row.p1 * vec.v2 + row.p2 * vec.v3 +
                  row.p3 * vec.v4 + row.p4 * vec.v5 + row.p5 * vec.v6) SCALE_160
  | 2 => divCeil (row.t4 * vec.v7 + row.p0 * vec.v2 + row.p1 * vec.v3 + row.p2 * vec.v4 +
                  row.p3 * vec.v5 + row.p4 * vec.v6) SCALE_160
  | 3 => divCeil (row.t3 * vec.v7 + row.p0 * vec.v3 + row.p1 * vec.v4 + row.p2 * vec.v5 +
                  row.p3 * vec.v6) SCALE_160
  | 4 => divCeil (row.t2 * vec.v7 + row.p0 * vec.v4 + row.p1 * vec.v5 + row.p2 * vec.v6) SCALE_160
  | 5 => divCeil (row.t1 * vec.v7 + row.p0 * vec.v5 + row.p1 * vec.v6) SCALE_160
  | _ + 6 => divCeil (row.t0 * vec.v7 + row.p0 * vec.v6) SCALE_160

private theorem expShifted_eq_divCeil (row : BinomUb7) (vec : Vec8) (v : Nat) (hv : v ≤ 6) :
    expShifted row vec v =
      divCeil (row.getT (6 - v) * vec.v7 +
        ∑ k ∈ Finset.range (7 - v), row.getP k * vec.get (v + k)) SCALE_160 := by
  rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [expShifted, BinomUb7.getT, BinomUb7.getP, Vec8.get, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.reduceSub, Nat.zero_add] <;>
    congr 1 <;> ring

/-- Master clamped expectation bound: works for any `d`, any `v ≤ 6`, with ZERO monotonicity on `vec`. -/
theorem average_clamped_le (d v : Nat) (hv : v ≤ 6) (vec : Vec8) (f : Nat → ℚ)
    (hf : ∀ k ≤ d, f k ≤ (vec.get (min (v + k) 7) : ℚ) / (SCALE_160 : ℚ)) :
    average (1 / 64) d f ≤ (expShifted (binomRowUb d) vec v : ℚ) / (SCALE_160 : ℚ) := by
  rw [average_eq_sum_binom]
  have h1 : (∑ k ∈ Finset.range (d + 1), binomPmf (1 / 64) d k * f k) ≤
      ∑ k ∈ Finset.range (d + 1),
        binomPmf (1 / 64) d k * ((vec.get (min (v + k) 7) : ℚ) / (SCALE_160 : ℚ)) := by
    apply Finset.sum_le_sum; intro k hk
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact mul_le_mul_of_nonneg_left (hf k hkd) (binomPmf_nonneg (by norm_num) (by norm_num) d k)
  refine h1.trans ?_
  have hsplit : (∑ k ∈ Finset.range (d + 1),
        binomPmf (1 / 64) d k * ((vec.get (min (v + k) 7) : ℚ) / (SCALE_160 : ℚ))) =
      (∑ k ∈ Finset.range (d + 1),
        if k ≤ 6 - v then binomPmf (1 / 64) d k * ((vec.get (v + k) : ℚ) / (SCALE_160 : ℚ)) else 0) +
      (∑ k ∈ Finset.range (d + 1),
        if 6 - v < k then binomPmf (1 / 64) d k * ((vec.v7 : ℚ) / (SCALE_160 : ℚ)) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    by_cases hk : k ≤ 6 - v
    · have hmin : min (v + k) 7 = v + k := by omega
      simp [hk, show ¬ (6 - v < k) by omega, hmin]
    · have hgt : 6 - v < k := by omega
      have hmin : min (v + k) 7 = 7 := by omega
      simp [hk, hgt, hmin, Vec8.get]
  rw [hsplit]
  have htail : (∑ k ∈ Finset.range (d + 1),
        if 6 - v < k then binomPmf (1 / 64) d k * ((vec.v7 : ℚ) / (SCALE_160 : ℚ)) else 0) ≤
      (((binomRowUb d).getT (6 - v) : ℚ) / (SCALE_160 : ℚ)) * ((vec.v7 : ℚ) / (SCALE_160 : ℚ)) := by
    have heq : (∑ k ∈ Finset.range (d + 1),
          if 6 - v < k then binomPmf (1 / 64) d k * ((vec.v7 : ℚ) / (SCALE_160 : ℚ)) else 0) =
        average (1 / 64) d (fun x => if 6 - v < x then (1 : ℚ) else 0) *
          ((vec.v7 : ℚ) / (SCALE_160 : ℚ)) := by
      rw [average_eq_sum_binom, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _
      by_cases hk : 6 - v < k <;> simp [hk]
    rw [heq]
    exact mul_le_mul_of_nonneg_right (binomRowUb_t_ge d (6 - v) (by omega)) (by unfold SCALE_160 BgsLocal.SCALE_160; positivity)
  have hhead : (∑ k ∈ Finset.range (d + 1),
        if k ≤ 6 - v then binomPmf (1 / 64) d k * ((vec.get (v + k) : ℚ) / (SCALE_160 : ℚ)) else 0) ≤
      ∑ k ∈ Finset.range (7 - v),
        (((binomRowUb d).getP k : ℚ) / (SCALE_160 : ℚ)) * ((vec.get (v + k) : ℚ) / (SCALE_160 : ℚ)) := by
    have hsub1 : Finset.range (min (d + 1) (7 - v)) ⊆ Finset.range (d + 1) :=
      Finset.range_mono (Nat.min_le_left _ _)
    have hsub2 : Finset.range (min (d + 1) (7 - v)) ⊆ Finset.range (7 - v) :=
      Finset.range_mono (Nat.min_le_right _ _)
    have heq1 : (∑ k ∈ Finset.range (d + 1),
          if k ≤ 6 - v then binomPmf (1 / 64) d k * ((vec.get (v + k) : ℚ) / (SCALE_160 : ℚ)) else 0) =
        ∑ k ∈ Finset.range (min (d + 1) (7 - v)),
          binomPmf (1 / 64) d k * ((vec.get (v + k) : ℚ) / (SCALE_160 : ℚ)) := by
      rw [← Finset.sum_subset hsub1]
      · apply Finset.sum_congr rfl; intro k hk
        have hle : k ≤ 6 - v := by have := Finset.mem_range.mp hk; omega
        simp [hle]
      · intro k hk hnot
        have hgt : ¬ k ≤ 6 - v := by simp only [Finset.mem_range] at hk hnot; omega
        simp [hgt]
    rw [heq1]
    calc ∑ k ∈ Finset.range (min (d + 1) (7 - v)),
            binomPmf (1 / 64) d k * ((vec.get (v + k) : ℚ) / (SCALE_160 : ℚ))
        ≤ ∑ k ∈ Finset.range (min (d + 1) (7 - v)),
            (((binomRowUb d).getP k : ℚ) / (SCALE_160 : ℚ)) * ((vec.get (v + k) : ℚ) / (SCALE_160 : ℚ)) := by
          apply Finset.sum_le_sum; intro k hk
          have hk6 : k ≤ 6 := by have := Finset.mem_range.mp hk; omega
          exact mul_le_mul_of_nonneg_right (binomRowUb_p_ge d k hk6)
            (by unfold SCALE_160 BgsLocal.SCALE_160; positivity)
      _ ≤ ∑ k ∈ Finset.range (7 - v),
            (((binomRowUb d).getP k : ℚ) / (SCALE_160 : ℚ)) * ((vec.get (v + k) : ℚ) / (SCALE_160 : ℚ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub2
          intro k _ _; unfold SCALE_160 BgsLocal.SCALE_160; positivity
  refine (add_le_add hhead htail).trans ?_
  rw [expShifted_eq_divCeil _ _ v hv]
  have hS : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160 BgsLocal.SCALE_160; positivity
  have hcomb :
      (∑ k ∈ Finset.range (7 - v),
          (((binomRowUb d).getP k : ℚ) / (SCALE_160 : ℚ)) * ((vec.get (v + k) : ℚ) / (SCALE_160 : ℚ))) +
        (((binomRowUb d).getT (6 - v) : ℚ) / (SCALE_160 : ℚ)) * ((vec.v7 : ℚ) / (SCALE_160 : ℚ)) =
      ((((binomRowUb d).getT (6 - v) * vec.v7 +
          ∑ k ∈ Finset.range (7 - v), (binomRowUb d).getP k * vec.get (v + k) : Nat) : ℚ) / (SCALE_160 : ℚ)) /
        (SCALE_160 : ℚ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, add_div, add_div, Finset.sum_div, Finset.sum_div]
    rw [add_comm]
    congr 1
    · ring
    · apply Finset.sum_congr rfl; intro k _; rw [Nat.cast_mul]; ring
  rw [hcomb]
  exact div_le_div_of_nonneg_right (divCeil_scale_spec _) (le_of_lt hS)

/-- Precomputed `wf_ub[j][v] = divCeil (p_ub[j][v] * fUb160 j v) 2^160` for `1 ≤ v ≤ j ≤ 6`. -/
structure WfTable where
  w11 : Nat
  w21 : Nat
  w22 : Nat
  w31 : Nat
  w32 : Nat
  w33 : Nat
  w41 : Nat
  w42 : Nat
  w43 : Nat
  w44 : Nat
  w51 : Nat
  w52 : Nat
  w53 : Nat
  w54 : Nat
  w55 : Nat
  w61 : Nat
  w62 : Nat
  w63 : Nat
  w64 : Nat
  w65 : Nat
  w66 : Nat

def wfEntry (j v : Nat) : Nat :=
  divCeil ((binomRowUb j).getP v * BgsLocal.fUb160 j v) SCALE_160

def mkWfTable : WfTable :=
  ⟨wfEntry 1 1,
   wfEntry 2 1, wfEntry 2 2,
   wfEntry 3 1, wfEntry 3 2, wfEntry 3 3,
   wfEntry 4 1, wfEntry 4 2, wfEntry 4 3, wfEntry 4 4,
   wfEntry 5 1, wfEntry 5 2, wfEntry 5 3, wfEntry 5 4, wfEntry 5 5,
   wfEntry 6 1, wfEntry 6 2, wfEntry 6 3, wfEntry 6 4, wfEntry 6 5, wfEntry 6 6⟩

theorem wfEntry_ge (j v : Nat) (hv : v ≤ 6) :
    binomPmf (1 / 64) j v * ((BgsLocal.fUb160 j v : ℚ) / (SCALE_160 : ℚ)) ≤
      (wfEntry j v : ℚ) / (SCALE_160 : ℚ) := by
  have hS : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160 BgsLocal.SCALE_160; positivity
  have h1 := mul_le_mul_of_nonneg_right (binomRowUb_p_ge j v hv)
    (by unfold SCALE_160 BgsLocal.SCALE_160; positivity : (0 : ℚ) ≤ (BgsLocal.fUb160 j v : ℚ) / (SCALE_160 : ℚ))
  refine h1.trans ?_
  unfold wfEntry
  have hcomb : (((binomRowUb j).getP v : ℚ) / (SCALE_160 : ℚ)) * ((BgsLocal.fUb160 j v : ℚ) / (SCALE_160 : ℚ)) =
      ((((binomRowUb j).getP v * BgsLocal.fUb160 j v : Nat) : ℚ) / (SCALE_160 : ℚ)) / (SCALE_160 : ℚ) := by
    rw [Nat.cast_mul]; ring
  rw [hcomb]
  exact div_le_div_of_nonneg_right (divCeil_scale_spec _) (le_of_lt hS)

/-- Sliding window of the 7 most recent `BinomUb7` rows `[row q, row (q-1), ..., row (q-6)]`. -/
structure Win7 where
  r0 : BinomUb7
  r1 : BinomUb7
  r2 : BinomUb7
  r3 : BinomUb7
  r4 : BinomUb7
  r5 : BinomUb7
  r6 : BinomUb7

def Win7.get (w : Win7) : Nat → BinomUb7
  | 0 => w.r0 | 1 => w.r1 | 2 => w.r2 | 3 => w.r3
  | 4 => w.r4 | 5 => w.r5 | _ + 6 => w.r6

def win7Init : Win7 :=
  let z := binomRowToUb binomRawInit
  ⟨z, z, z, z, z, z, z⟩

def win7Shift (w : Win7) (rNew : BinomUb7) : Win7 :=
  ⟨rNew, w.r0, w.r1, w.r2, w.r3, w.r4, w.r5⟩

def win7Iter : Nat → BinomRaw7 × Win7
  | 0 => (binomRawInit, win7Init)
  | q + 1 =>
    let (raw, w) := win7Iter q
    let raw' := binomRawStep raw
    (raw', win7Shift w (binomRowToUb raw'))

private theorem win7Iter_spec : ∀ q : Nat,
    (win7Iter q).1 = binomRawIter q ∧
    ∀ j ≤ 6, (win7Iter q).2.get j = binomRowUb (q - j) := by
  intro q
  induction q with
  | zero =>
    refine ⟨rfl, fun j hj => ?_⟩
    interval_cases j <;> rfl
  | succ q ih =>
    rcases ih with ⟨hraw, hget⟩
    refine ⟨by simp [win7Iter, binomRawIter, hraw], fun j hj => ?_⟩
    interval_cases j
    · simp [win7Iter, win7Shift, Win7.get, binomRowUb, binomRawIter, hraw]
    · simp only [win7Iter, win7Shift, Win7.get]
      exact hget 0 (by decide)
    · simp only [win7Iter, win7Shift, Win7.get]
      exact hget 1 (by decide)
    · simp only [win7Iter, win7Shift, Win7.get]
      exact hget 2 (by decide)
    · simp only [win7Iter, win7Shift, Win7.get]
      exact hget 3 (by decide)
    · simp only [win7Iter, win7Shift, Win7.get]
      exact hget 4 (by decide)
    · simp only [win7Iter, win7Shift, Win7.get]
      exact hget 5 (by decide)

/-- One clamped BGS Markov layer update on `Vec8` using sliding window `w` and table `wf`. -/
def clampedStepWin (wf : WfTable) (w : Win7) (vec : Vec8) : Vec8 :=
  let n1 := divCeil (wf.w11 * expShifted w.r1 vec 1) SCALE_160
  let n2 := divCeil (wf.w21 * expShifted w.r2 vec 1 + wf.w22 * expShifted w.r2 vec 2) SCALE_160
  let n3 := divCeil (wf.w31 * expShifted w.r3 vec 1 + wf.w32 * expShifted w.r3 vec 2 +
                     wf.w33 * expShifted w.r3 vec 3) SCALE_160
  let n4 := divCeil (wf.w41 * expShifted w.r4 vec 1 + wf.w42 * expShifted w.r4 vec 2 +
                     wf.w43 * expShifted w.r4 vec 3 + wf.w44 * expShifted w.r4 vec 4) SCALE_160
  let n5 := divCeil (wf.w51 * expShifted w.r5 vec 1 + wf.w52 * expShifted w.r5 vec 2 +
                     wf.w53 * expShifted w.r5 vec 3 + wf.w54 * expShifted w.r5 vec 4 +
                     wf.w55 * expShifted w.r5 vec 5) SCALE_160
  let n6 := divCeil (wf.w61 * expShifted w.r6 vec 1 + wf.w62 * expShifted w.r6 vec 2 +
                     wf.w63 * expShifted w.r6 vec 3 + wf.w64 * expShifted w.r6 vec 4 +
                     wf.w65 * expShifted w.r6 vec 5 + wf.w66 * expShifted w.r6 vec 6) SCALE_160
  let n7 := expShifted w.r0 vec 0
  ⟨0, n1, n2, n3, n4, n5, n6, n7⟩

def clampedVec (q : Nat) : Nat → Vec8
  | 0 => vec8Init
  | s + 1 => clampedStepWin mkWfTable (win7Iter q).2 (clampedVec q s)

/-- Clamped `B = 160` upper bound on `E[coverage | q hits at pos]` after `r = 8` BGS layers + `uIdx` layer. -/
def clampedC160 (q : Nat) : Nat :=
  expShifted (win7Iter q).2.r0 (clampedVec q BGS_R) 0

private theorem vec8_get_0 (u : Vec8) : u.get 0 = u.v0 := rfl
private theorem vec8_get_1 (u : Vec8) : u.get 1 = u.v1 := rfl
private theorem vec8_get_2 (u : Vec8) : u.get 2 = u.v2 := rfl
private theorem vec8_get_3 (u : Vec8) : u.get 3 = u.v3 := rfl
private theorem vec8_get_4 (u : Vec8) : u.get 4 = u.v4 := rfl
private theorem vec8_get_5 (u : Vec8) : u.get 5 = u.v5 := rfl
private theorem vec8_get_6 (u : Vec8) : u.get 6 = u.v6 := rfl
private theorem vec8_get_7 (u : Vec8) : u.get 7 = u.v7 := rfl

private theorem clampedStepWin_v0 (wf : WfTable) (w : Win7) (vec : Vec8) :
    (clampedStepWin wf w vec).v0 = 0 := rfl
private theorem clampedStepWin_v1 (wf : WfTable) (w : Win7) (vec : Vec8) :
    (clampedStepWin wf w vec).v1 = divCeil (wf.w11 * expShifted w.r1 vec 1) SCALE_160 := rfl
private theorem clampedStepWin_v2 (wf : WfTable) (w : Win7) (vec : Vec8) :
    (clampedStepWin wf w vec).v2 =
      divCeil (wf.w21 * expShifted w.r2 vec 1 + wf.w22 * expShifted w.r2 vec 2) SCALE_160 := rfl
private theorem clampedStepWin_v3 (wf : WfTable) (w : Win7) (vec : Vec8) :
    (clampedStepWin wf w vec).v3 =
      divCeil (wf.w31 * expShifted w.r3 vec 1 + wf.w32 * expShifted w.r3 vec 2 +
               wf.w33 * expShifted w.r3 vec 3) SCALE_160 := rfl
private theorem clampedStepWin_v4 (wf : WfTable) (w : Win7) (vec : Vec8) :
    (clampedStepWin wf w vec).v4 =
      divCeil (wf.w41 * expShifted w.r4 vec 1 + wf.w42 * expShifted w.r4 vec 2 +
               wf.w43 * expShifted w.r4 vec 3 + wf.w44 * expShifted w.r4 vec 4) SCALE_160 := rfl
private theorem clampedStepWin_v5 (wf : WfTable) (w : Win7) (vec : Vec8) :
    (clampedStepWin wf w vec).v5 =
      divCeil (wf.w51 * expShifted w.r5 vec 1 + wf.w52 * expShifted w.r5 vec 2 +
               wf.w53 * expShifted w.r5 vec 3 + wf.w54 * expShifted w.r5 vec 4 +
               wf.w55 * expShifted w.r5 vec 5) SCALE_160 := rfl
private theorem clampedStepWin_v6 (wf : WfTable) (w : Win7) (vec : Vec8) :
    (clampedStepWin wf w vec).v6 =
      divCeil (wf.w61 * expShifted w.r6 vec 1 + wf.w62 * expShifted w.r6 vec 2 +
               wf.w63 * expShifted w.r6 vec 3 + wf.w64 * expShifted w.r6 vec 4 +
               wf.w65 * expShifted w.r6 vec 5 + wf.w66 * expShifted w.r6 vec 6) SCALE_160 := rfl
private theorem clampedStepWin_v7 (wf : WfTable) (w : Win7) (vec : Vec8) :
    (clampedStepWin wf w vec).v7 = expShifted w.r0 vec 0 := rfl

private theorem clampedStep_get_eq (q j : Nat) (hj1 : 1 ≤ j) (hj6 : j ≤ 6) (vec : Vec8) :
    (clampedStepWin mkWfTable (win7Iter q).2 vec).get j =
      divCeil (∑ v ∈ Finset.range j, wfEntry j (v + 1) * expShifted (binomRowUb (q - j)) vec (v + 1))
        SCALE_160 := by
  have hw := (win7Iter_spec q).2
  rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · rw [vec8_get_1, clampedStepWin_v1, show mkWfTable.w11 = wfEntry 1 1 from rfl,
        show (win7Iter q).2.r1 = binomRowUb (q - 1) from hw 1 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec8_get_2, clampedStepWin_v2,
        show mkWfTable.w21 = wfEntry 2 1 from rfl, show mkWfTable.w22 = wfEntry 2 2 from rfl,
        show (win7Iter q).2.r2 = binomRowUb (q - 2) from hw 2 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec8_get_3, clampedStepWin_v3,
        show mkWfTable.w31 = wfEntry 3 1 from rfl, show mkWfTable.w32 = wfEntry 3 2 from rfl,
        show mkWfTable.w33 = wfEntry 3 3 from rfl,
        show (win7Iter q).2.r3 = binomRowUb (q - 3) from hw 3 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec8_get_4, clampedStepWin_v4,
        show mkWfTable.w41 = wfEntry 4 1 from rfl, show mkWfTable.w42 = wfEntry 4 2 from rfl,
        show mkWfTable.w43 = wfEntry 4 3 from rfl, show mkWfTable.w44 = wfEntry 4 4 from rfl,
        show (win7Iter q).2.r4 = binomRowUb (q - 4) from hw 4 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec8_get_5, clampedStepWin_v5,
        show mkWfTable.w51 = wfEntry 5 1 from rfl, show mkWfTable.w52 = wfEntry 5 2 from rfl,
        show mkWfTable.w53 = wfEntry 5 3 from rfl, show mkWfTable.w54 = wfEntry 5 4 from rfl,
        show mkWfTable.w55 = wfEntry 5 5 from rfl,
        show (win7Iter q).2.r5 = binomRowUb (q - 5) from hw 5 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec8_get_6, clampedStepWin_v6,
        show mkWfTable.w61 = wfEntry 6 1 from rfl, show mkWfTable.w62 = wfEntry 6 2 from rfl,
        show mkWfTable.w63 = wfEntry 6 3 from rfl, show mkWfTable.w64 = wfEntry 6 4 from rfl,
        show mkWfTable.w65 = wfEntry 6 5 from rfl, show mkWfTable.w66 = wfEntry 6 6 from rfl,
        show (win7Iter q).2.r6 = binomRowUb (q - 6) from hw 6 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]

/-- 40 repeated ceiling squarings bounding `(1 - 2^-37)^(2^k)` in `2^-160` units. -/
def yPow : Nat → Nat
  | 0 => divCeil ((2 ^ H_TOTAL - 1) * SCALE_160) (2 ^ H_TOTAL)
  | k + 1 => let y := yPow k; divCeil (y * y) SCALE_160

theorem yPow_spec (k : Nat) :
    (1 - (1 : ℚ) / 2 ^ H_TOTAL) ^ (2 ^ k) ≤ (yPow k : ℚ) / (SCALE_160 : ℚ) := by
  have hS : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160 BgsLocal.SCALE_160; positivity
  induction k with
  | zero =>
    simp only [pow_zero, pow_one, yPow]
    have hsub : (1 - (1 : ℚ) / 2 ^ H_TOTAL) = ((2 ^ H_TOTAL - 1 : Nat) : ℚ) / ((2 ^ H_TOTAL : Nat) : ℚ) := by
      unfold H_TOTAL; norm_num
    rw [hsub, le_div_iff₀ hS]
    have hce := divCeil_spec ((2 ^ H_TOTAL - 1) * SCALE_160) (2 ^ H_TOTAL) (by unfold H_TOTAL; positivity)
    push_cast at hce ⊢
    rw [div_mul_eq_mul_div]
    exact hce
  | succ k ih =>
    have hnn : (0 : ℚ) ≤ (1 - (1 : ℚ) / 2 ^ H_TOTAL) ^ (2 ^ k) :=
      pow_nonneg (by unfold H_TOTAL; norm_num) _
    have hsq : (1 - (1 : ℚ) / 2 ^ H_TOTAL) ^ (2 ^ (k + 1)) =
        ((1 - (1 : ℚ) / 2 ^ H_TOTAL) ^ (2 ^ k)) * ((1 - (1 : ℚ) / 2 ^ H_TOTAL) ^ (2 ^ k)) := by
      rw [pow_succ, mul_two, pow_add]
    rw [hsq]
    have h1 := mul_le_mul ih ih hnn (by unfold SCALE_160 BgsLocal.SCALE_160; positivity)
    refine h1.trans ?_
    simp only [yPow]
    have hcomb : ((yPow k : ℚ) / (SCALE_160 : ℚ)) * ((yPow k : ℚ) / (SCALE_160 : ℚ)) =
        (((yPow k * yPow k : Nat) : ℚ) / (SCALE_160 : ℚ)) / (SCALE_160 : ℚ) := by
      rw [Nat.cast_mul]; ring
    rw [hcomb]
    exact div_le_div_of_nonneg_right (divCeil_scale_spec _) (le_of_lt hS)

def pmfUb160 (q : Nat) : Nat :=
  divCeil (yPow 40 * 2 ^ (40 * q)) (q.factorial * (2 ^ H_TOTAL - 1) ^ q)

theorem binomPmf_2pow40_le (q : Nat) (hq : q ≤ LIFETIME) :
    binomPmf (1 / 2 ^ H_TOTAL) LIFETIME q ≤ (pmfUb160 q : ℚ) / (SCALE_160 : ℚ) := by
  unfold binomPmf pmfUb160
  have hS : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160 BgsLocal.SCALE_160; positivity
  have hfacPos : (0 : ℚ) < (q.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos q
  have hdxPos : (0 : ℚ) < ((2 ^ H_TOTAL - 1 : Nat) : ℚ) ^ q := by
    have : 0 < 2 ^ H_TOTAL - 1 := by unfold H_TOTAL; decide
    positivity
  have hch : (Nat.choose LIFETIME q : ℚ) ≤ (2 ^ (40 * q) : ℚ) / (q.factorial : ℚ) := by
    rw [le_div_iff₀ hfacPos]
    have hnat : Nat.choose LIFETIME q * q.factorial ≤ 2 ^ (40 * q) := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      calc LIFETIME.descFactorial q ≤ LIFETIME ^ q := Nat.descFactorial_le_pow LIFETIME q
        _ = (2 ^ 40) ^ q := rfl
        _ = 2 ^ (40 * q) := by rw [← pow_mul]
    exact_mod_cast hnat
  have hcancel :
      ((1 : ℚ) / 2 ^ H_TOTAL) ^ q * (1 - (1 : ℚ) / 2 ^ H_TOTAL) ^ (LIFETIME - q) =
        (1 - (1 : ℚ) / 2 ^ H_TOTAL) ^ LIFETIME / (((2 ^ H_TOTAL - 1 : Nat) : ℚ) ^ q) := by
    have hsub : (1 - (1 : ℚ) / 2 ^ H_TOTAL) = ((2 ^ H_TOTAL - 1 : Nat) : ℚ) / (2 ^ H_TOTAL : ℚ) := by
      unfold H_TOTAL; norm_num
    rw [eq_div_iff (ne_of_gt hdxPos), mul_right_comm]
    have hmul : ((1 : ℚ) / 2 ^ H_TOTAL) ^ q * ((2 ^ H_TOTAL - 1 : Nat) : ℚ) ^ q =
        (1 - (1 : ℚ) / 2 ^ H_TOTAL) ^ q := by
      rw [hsub, ← mul_pow]; congr 1; ring
    rw [hmul, ← pow_add, show q + (LIFETIME - q) = LIFETIME by omega]
  have hy40 : (1 - (1 : ℚ) / 2 ^ H_TOTAL) ^ LIFETIME ≤ (yPow 40 : ℚ) / (SCALE_160 : ℚ) :=
    yPow_spec 40
  rw [mul_assoc, hcancel]
  have hterm1 : (Nat.choose LIFETIME q : ℚ) *
      ((1 - (1 : ℚ) / 2 ^ H_TOTAL) ^ LIFETIME / ((2 ^ H_TOTAL - 1 : Nat) : ℚ) ^ q) ≤
      ((2 ^ (40 * q) : ℚ) / (q.factorial : ℚ)) *
        (((yPow 40 : ℚ) / (SCALE_160 : ℚ)) / ((2 ^ H_TOTAL - 1 : Nat) : ℚ) ^ q) := by
    apply mul_le_mul hch (div_le_div_of_nonneg_right hy40 (le_of_lt hdxPos))
    · exact div_nonneg (pow_nonneg (by unfold H_TOTAL; norm_num) _) (le_of_lt hdxPos)
    · positivity
  refine hterm1.trans ?_
  have hcomb : ((2 ^ (40 * q) : ℚ) / (q.factorial : ℚ)) *
      (((yPow 40 : ℚ) / (SCALE_160 : ℚ)) / ((2 ^ H_TOTAL - 1 : Nat) : ℚ) ^ q) =
      (((yPow 40 * 2 ^ (40 * q) : Nat) : ℚ) / ((q.factorial * (2 ^ H_TOTAL - 1) ^ q : Nat) : ℚ)) /
        (SCALE_160 : ℚ) := by
    push_cast; ring
  rw [hcomb]
  exact div_le_div_of_nonneg_right
    (divCeil_spec (yPow 40 * 2 ^ (40 * q)) (q.factorial * (2 ^ H_TOTAL - 1) ^ q)
      (Nat.mul_pos (Nat.factorial_pos q) (Nat.pow_pos (by unfold H_TOTAL; decide))))
    (le_of_lt hS)

def Q_MAX : Nat := 75

/-! Per-load kernel certificate for Wave B `Bgs4_S1_H37_b0_2998` (auto-generated by
  `emit_cert_2998.py`). Replaces the monolithic `evalBgsTot160_val := rfl` (75 loads x 8 clamped
  layers in ONE kernel declaration, >24 GB) by one `decide +kernel` per load (fresh kernel caches),
  leaving the numeric program and all bridge lemmas unchanged.
  evalBgsTot160 = 207355039480753;  E[cov] * 2^129 = 0.9956295986 <= 1. -/

private theorem yPow40_val : yPow 40 = 490279179928579489241173723856361459002823155 := by decide +kernel
private theorem pmfUb160_1 : pmfUb160 1 = 3922233439457173918187813062659518071912199194 := by decide +kernel
private theorem pmfUb160_2 : pmfUb160 2 = 15688933757942847689785775903110094625714159881 := by decide +kernel
private theorem pmfUb160_3 : pmfUb160 3 = 41837156688151999218189680322185705987850384834 := by decide +kernel
private theorem pmfUb160_4 : pmfUb160 4 = 83674313376912809193905679486755806346642475424 := by decide +kernel
private theorem pmfUb160_5 : pmfUb160 5 = 133878901404034591922298284816651285354891379090 := by decide +kernel
private theorem pmfUb160_6 : pmfUb160 6 = 178505201873344918845806093259360395106918018958 := by decide +kernel
private theorem pmfUb160_7 : pmfUb160 7 = 204005944999592817289779721999872570893404028881 := by decide +kernel
private theorem pmfUb160_8 : pmfUb160 8 = 204005945001077155898648994545279347625130737613 := by decide +kernel
private theorem pmfUb160_9 : pmfUb160 9 = 181338617780054661784470281844879494893108149062 := by decide +kernel
private theorem pmfUb160_10 : pmfUb160 10 = 145070894225099259105009734819913174657766031921 := by decide +kernel
private theorem pmfUb160_11 : pmfUb160 11 = 105506104891748937296327944838630056871342724151 := by decide +kernel
private theorem pmfUb160_12 : pmfUb160 12 = 70337403261677730162375657442673024201092368900 := by decide +kernel
private theorem pmfUb160_13 : pmfUb160 13 = 43284555853655078232124969409671931580274029803 := by decide +kernel
private theorem pmfUb160_14 : pmfUb160 14 = 24734031916554294186209834468530986265003194904 := by decide +kernel
private theorem pmfUb160_15 : pmfUb160 15 = 13191483688924937575500721583388574741295301138 := by decide +kernel
private theorem pmfUb160_16 : pmfUb160 16 = 6595741844510459125845114900779512833712354608 := by decide +kernel
private theorem pmfUb160_17 : pmfUb160 17 = 3103878515086329159501279146132051106093635545 := by decide +kernel
private theorem pmfUb160_18 : pmfUb160 18 = 1379501562270627932451904971701454057295656605 := by decide +kernel
private theorem pmfUb160_19 : pmfUb160 19 = 580842763065543211514845856277876790184231474 := by decide +kernel
private theorem pmfUb160_20 : pmfUb160 20 = 232337105227907759535778673822836001501524547 := by decide +kernel
private theorem pmfUb160_21 : pmfUb160 21 = 88509373420799327415478592365127136904250180 := by decide +kernel
private theorem pmfUb160_22 : pmfUb160 22 = 32185226698706661041800344369595706207180848 := by decide +kernel
private theorem pmfUb160_23 : pmfUb160 23 = 11194861460501161525935555707808832393796337 := by decide +kernel
private theorem pmfUb160_24 : pmfUb160 24 = 3731620486860871621139803457625437180624425 := by decide +kernel
private theorem pmfUb160_25 : pmfUb160 25 = 1194118555804167274763078153490651872710226 := by decide +kernel
private theorem pmfUb160_26 : pmfUb160 26 = 367421094096263271003533051277275437957101 := by decide +kernel
private theorem pmfUb160_27 : pmfUb160 27 = 108865509362647884832815944927327203164318 := by decide +kernel
private theorem pmfUb160_28 : pmfUb160 28 = 31104431246697138761311663753900271009187 := by decide +kernel
private theorem pmfUb160_29 : pmfUb160 29 = 8580532757771987113014499676220917381953 := by decide +kernel
private theorem pmfUb160_30 : pmfUb160 30 = 2288142068755844988178030753366869067495 := by decide +kernel
private theorem pmfUb160_31 : pmfUb160 31 = 590488275812256364615651456251357176031 := by decide +kernel
private theorem pmfUb160_32 : pmfUb160 32 = 147622068954138183070541236504107450673 := by decide +kernel
private theorem pmfUb160_33 : pmfUb160 33 = 35787168231566612118103617937608433764 := by decide +kernel
private theorem pmfUb160_34 : pmfUb160 34 = 8420510172194587773480010069357368510 := by decide +kernel
private theorem pmfUb160_35 : pmfUb160 35 = 1924688039372766868247575782660331723 := by decide +kernel
private theorem pmfUb160_36 : pmfUb160 36 = 427708453197060181520595494959610120 := by decide +kernel
private theorem pmfUb160_37 : pmfUb160 37 = 92477503394631820561580087164567894 := by decide +kernel
private theorem pmfUb160_38 : pmfUb160 38 = 19468948083222038517168384819783695 := by decide +kernel
private theorem pmfUb160_39 : pmfUb160 39 = 3993630376074603847839113169949505 := by decide +kernel
private theorem pmfUb160_40 : pmfUb160 40 = 798726075220732266636471764707843 := by decide +kernel
private theorem pmfUb160_41 : pmfUb160 41 = 155848990288106100235153791147733 := by decide +kernel
private theorem pmfUb160_42 : pmfUb160 42 = 29685521959855247787183159257153 := by decide +kernel
private theorem pmfUb160_43 : pmfUb160 43 = 5522887806524881560319916071025 := by decide +kernel
private theorem pmfUb160_44 : pmfUb160 44 = 1004161419375466519619704356696 := by decide +kernel
private theorem pmfUb160_45 : pmfUb160 45 = 178517585668048489874654520627 := by decide +kernel
private theorem pmfUb160_46 : pmfUb160 46 = 31046536638147369784586269688 := by decide +kernel
private theorem pmfUb160_47 : pmfUb160 47 = 5284516874616725628805832568 := by decide +kernel
private theorem pmfUb160_48 : pmfUb160 48 = 880752812442529258266210116 := by decide +kernel
private theorem pmfUb160_49 : pmfUb160 49 = 143796377542683686269087581 := by decide +kernel
private theorem pmfUb160_50 : pmfUb160 50 = 23007420406996790818747021 := by decide +kernel
private theorem pmfUb160_51 : pmfUb160 51 = 3609007122692422248539804 := by decide +kernel
private theorem pmfUb160_52 : pmfUb160 52 = 555231865033643266368307 := by decide +kernel
private theorem pmfUb160_53 : pmfUb160 53 = 83808583401914431680659 := by decide +kernel
private theorem pmfUb160_54 : pmfUb160 54 = 12416086430003588056475 := by decide +kernel
private theorem pmfUb160_55 : pmfUb160 55 = 1805976208013662105466 := by decide +kernel
private theorem pmfUb160_56 : pmfUb160 56 = 257996601146686044544 := by decide +kernel
private theorem pmfUb160_57 : pmfUb160 57 = 36210049284008872545 := by decide +kernel
private theorem pmfUb160_58 : pmfUb160 58 = 4994489556451356597 := by decide +kernel
private theorem pmfUb160_59 : pmfUb160 59 = 677218922913585938 := by decide +kernel
private theorem pmfUb160_60 : pmfUb160 60 = 90295856389135114 := by decide +kernel
private theorem pmfUb160_61 : pmfUb160 61 = 11842079526530112 := by decide +kernel
private theorem pmfUb160_62 : pmfUb160 62 = 1528010261498875 := by decide +kernel
private theorem pmfUb160_63 : pmfUb160 63 = 194033049080634 := by decide +kernel
private theorem pmfUb160_64 : pmfUb160 64 = 24254131135256 := by decide +kernel
private theorem pmfUb160_65 : pmfUb160 65 = 2985123832054 := by decide +kernel
private theorem pmfUb160_66 : pmfUb160 66 = 361833191767 := by decide +kernel
private theorem pmfUb160_67 : pmfUb160 67 = 43203963197 := by decide +kernel
private theorem pmfUb160_68 : pmfUb160 68 = 5082819200 := by decide +kernel
private theorem pmfUb160_69 : pmfUb160 69 = 589312371 := by decide +kernel
private theorem pmfUb160_70 : pmfUb160 70 = 67349986 := by decide +kernel
private theorem pmfUb160_71 : pmfUb160 71 = 7588731 := by decide +kernel
private theorem pmfUb160_72 : pmfUb160 72 = 843193 := by decide +kernel
private theorem pmfUb160_73 : pmfUb160 73 = 92405 := by decide +kernel
private theorem pmfUb160_74 : pmfUb160 74 = 9990 := by decide +kernel
private theorem pmfUb160_75 : pmfUb160 75 = 1066 := by decide +kernel
private theorem clampedC160_1 : clampedC160 1 = 282 := by decide +kernel
private theorem clampedC160_2 : clampedC160 2 = 29384749 := by decide +kernel
private theorem clampedC160_3 : clampedC160 3 = 988113119 := by decide +kernel
private theorem clampedC160_4 : clampedC160 4 = 11982007303 := by decide +kernel
private theorem clampedC160_5 : clampedC160 5 = 85848445852 := by decide +kernel
private theorem clampedC160_6 : clampedC160 6 = 442331296817 := by decide +kernel
private theorem clampedC160_7 : clampedC160 7 = 1813809623948 := by decide +kernel
private theorem clampedC160_8 : clampedC160 8 = 6284715789903 := by decide +kernel
private theorem clampedC160_9 : clampedC160 9 = 19125189164663 := by decide +kernel
private theorem clampedC160_10 : clampedC160 10 = 52486358717056 := by decide +kernel
private theorem clampedC160_11 : clampedC160 11 = 132388180577117 := by decide +kernel
private theorem clampedC160_12 : clampedC160 12 = 311269065292143 := by decide +kernel
private theorem clampedC160_13 : clampedC160 13 = 689581348194989 := by decide +kernel
private theorem clampedC160_14 : clampedC160 14 = 1451639461417061 := by decide +kernel
private theorem clampedC160_15 : clampedC160 15 = 2923327549994219 := by decide +kernel
private theorem clampedC160_16 : clampedC160 16 = 5662567264391805 := by decide +kernel
private theorem clampedC160_17 : clampedC160 17 = 10597913197550607 := by decide +kernel
private theorem clampedC160_18 : clampedC160 18 = 19236641439022050 := by decide +kernel
private theorem clampedC160_19 : clampedC160 19 = 33971688904223969 := by decide +kernel
private theorem clampedC160_20 : clampedC160 20 = 58527387685340548 := by decide +kernel
private theorem clampedC160_21 : clampedC160 21 = 98597901395822928 := by decide +kernel
private theorem clampedC160_22 : clampedC160 22 = 162750631843754021 := by decide +kernel
private theorem clampedC160_23 : clampedC160 23 = 263690966903538342 := by decide +kernel
private theorem clampedC160_24 : clampedC160 24 = 420016352524667543 := by decide +kernel
private theorem clampedC160_25 : clampedC160 25 = 658629128554895205 := by decide +kernel
private theorem clampedC160_26 : clampedC160 26 = 1018031958826490846 := by decide +kernel
private theorem clampedC160_27 : clampedC160 27 = 1552801103420317354 := by decide +kernel
private theorem clampedC160_28 : clampedC160 28 = 2339626651875823584 := by decide +kernel
private theorem clampedC160_29 : clampedC160 29 = 3485432360170942286 := by decide +kernel
private theorem clampedC160_30 : clampedC160 30 = 5138250467535920358 := by decide +kernel
private theorem clampedC160_31 : clampedC160 31 = 7501741498220683782 := by decide +kernel
private theorem clampedC160_32 : clampedC160 32 = 10854532424802746552 := by decide +kernel
private theorem clampedC160_33 : clampedC160 33 = 15575921058841990478 := by decide +kernel
private theorem clampedC160_34 : clampedC160 34 = 22179989866967064293 := by decide +kernel
private theorem clampedC160_35 : clampedC160 35 = 31360828085548372944 := by decide +kernel
private theorem clampedC160_36 : clampedC160 36 = 44052429528018518427 := by decide +kernel
private theorem clampedC160_37 : clampedC160 37 = 61507984653657724322 := by decide +kernel
private theorem clampedC160_38 : clampedC160 38 = 85404812140477218853 := by decide +kernel
private theorem clampedC160_39 : clampedC160 39 = 117983200899753484058 := by decide +kernel
private theorem clampedC160_40 : clampedC160 40 = 162230122567070634246 := by decide +kernel
private theorem clampedC160_41 : clampedC160 41 = 222122345816212516275 := by decide +kernel
private theorem clampedC160_42 : clampedC160 42 = 302948228696825118437 := by decide +kernel
private theorem clampedC160_43 : clampedC160 43 = 411733771541371979671 := by decide +kernel
private theorem clampedC160_44 : clampedC160 44 = 557806897495462377165 := by decide +kernel
private theorem clampedC160_45 : clampedC160 45 = 753545078566866007359 := by decide +kernel
private theorem clampedC160_46 : clampedC160 46 = 1015366258874709205634 := by decide +kernel
private theorem clampedC160_47 : clampedC160 47 = 1365042764374540074740 := by decide +kernel
private theorem clampedC160_48 : clampedC160 48 = 1831444155724794747674 := by decide +kernel
private theorem clampedC160_49 : clampedC160 49 = 2452849943432320388100 := by decide +kernel
private theorem clampedC160_50 : clampedC160 50 = 3280019624943483423949 := by decide +kernel
private theorem clampedC160_51 : clampedC160 51 = 4380269459653912782526 := by decide +kernel
private theorem clampedC160_52 : clampedC160 52 = 5842887877221131409913 := by decide +kernel
private theorem clampedC160_53 : clampedC160 53 = 7786331211974475693959 := by decide +kernel
private theorem clampedC160_54 : clampedC160 54 = 10367787608580590269862 := by decide +kernel
private theorem clampedC160_55 : clampedC160 55 = 13795891465618057048689 := by decide +kernel
private theorem clampedC160_56 : clampedC160 56 = 18347629639793220300346 := by decide +kernel
private theorem clampedC160_57 : clampedC160 57 = 24390825030585064799265 := by decide +kernel
private theorem clampedC160_58 : clampedC160 58 = 32414041256785246715811 := by decide +kernel
private theorem clampedC160_59 : clampedC160 59 = 43066361279433379721809 := by decide +kernel
private theorem clampedC160_60 : clampedC160 60 = 57210302559852338496005 := by decide +kernel
private theorem clampedC160_61 : clampedC160 61 = 75992207323158885691960 := by decide +kernel
private theorem clampedC160_62 : clampedC160 62 = 100935875686984645123973 := by decide +kernel
private theorem clampedC160_63 : clampedC160 63 = 134067106911695979774415 := by decide +kernel
private theorem clampedC160_64 : clampedC160 64 = 178079332069606561985995 := by decide +kernel
private theorem clampedC160_65 : clampedC160 65 = 236553861227677306839919 := by decide +kernel
private theorem clampedC160_66 : clampedC160 66 = 314252695528337460392137 := by decide +kernel
private theorem clampedC160_67 : clampedC160 67 = 417507720016520092922933 := by decide +kernel
private theorem clampedC160_68 : clampedC160 68 = 554737859096224555782597 := by decide +kernel
private theorem clampedC160_69 : clampedC160 69 = 737136052302546338464442 := by decide +kernel
private theorem clampedC160_70 : clampedC160 70 = 979581495547840269270339 := by decide +kernel
private theorem clampedC160_71 : clampedC160 71 = 1301850546774351562654973 := by decide +kernel
private theorem clampedC160_72 : clampedC160 72 = 1730223400764167805854194 := by decide +kernel
private theorem clampedC160_73 : clampedC160 73 = 2299614914832005270287067 := by decide +kernel
private theorem clampedC160_74 : clampedC160 74 = 3056399200978328721177052 := by decide +kernel
private theorem clampedC160_75 : clampedC160 75 = 4062151916563782539035573 := by decide +kernel

def tailUb160 : Nat := divCeil (SCALE_160 * 2 ^ (3 * (Q_MAX + 1))) (Q_MAX + 1).factorial

def evalBgsTotLit : Nat :=
  (∑ i ∈ Finset.range Q_MAX, divCeil (pmfUb160 (i + 1) * clampedC160 (i + 1)) SCALE_160) + tailUb160

private theorem evalBgsTot160_eq_sum :
    evalBgsTotLit =
      (∑ i ∈ Finset.range Q_MAX, divCeil (pmfUb160 (i + 1) * clampedC160 (i + 1)) SCALE_160) +
        tailUb160 := rfl

private theorem tailUb160_val_aux : tailUb160 = 334359 := by decide +kernel

set_option maxRecDepth 200000 in
private theorem evalBgsTotLit_val : evalBgsTotLit = 207355039480753 := by
  rw [evalBgsTot160_eq_sum, tailUb160_val_aux, Q_MAX]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd,
    clampedC160_1, clampedC160_2, clampedC160_3, clampedC160_4, clampedC160_5, clampedC160_6, clampedC160_7, clampedC160_8, clampedC160_9, clampedC160_10, clampedC160_11, clampedC160_12, clampedC160_13, clampedC160_14, clampedC160_15, clampedC160_16, clampedC160_17, clampedC160_18, clampedC160_19, clampedC160_20, clampedC160_21, clampedC160_22, clampedC160_23, clampedC160_24, clampedC160_25, clampedC160_26, clampedC160_27, clampedC160_28, clampedC160_29, clampedC160_30, clampedC160_31, clampedC160_32, clampedC160_33, clampedC160_34, clampedC160_35, clampedC160_36, clampedC160_37, clampedC160_38, clampedC160_39, clampedC160_40, clampedC160_41, clampedC160_42, clampedC160_43, clampedC160_44, clampedC160_45, clampedC160_46, clampedC160_47, clampedC160_48, clampedC160_49, clampedC160_50, clampedC160_51, clampedC160_52, clampedC160_53, clampedC160_54, clampedC160_55, clampedC160_56, clampedC160_57, clampedC160_58, clampedC160_59, clampedC160_60, clampedC160_61, clampedC160_62, clampedC160_63, clampedC160_64, clampedC160_65, clampedC160_66, clampedC160_67, clampedC160_68, clampedC160_69, clampedC160_70, clampedC160_71, clampedC160_72, clampedC160_73, clampedC160_74, clampedC160_75,
    pmfUb160_1, pmfUb160_2, pmfUb160_3, pmfUb160_4, pmfUb160_5, pmfUb160_6, pmfUb160_7, pmfUb160_8, pmfUb160_9, pmfUb160_10, pmfUb160_11, pmfUb160_12, pmfUb160_13, pmfUb160_14, pmfUb160_15, pmfUb160_16, pmfUb160_17, pmfUb160_18, pmfUb160_19, pmfUb160_20, pmfUb160_21, pmfUb160_22, pmfUb160_23, pmfUb160_24, pmfUb160_25, pmfUb160_26, pmfUb160_27, pmfUb160_28, pmfUb160_29, pmfUb160_30, pmfUb160_31, pmfUb160_32, pmfUb160_33, pmfUb160_34, pmfUb160_35, pmfUb160_36, pmfUb160_37, pmfUb160_38, pmfUb160_39, pmfUb160_40, pmfUb160_41, pmfUb160_42, pmfUb160_43, pmfUb160_44, pmfUb160_45, pmfUb160_46, pmfUb160_47, pmfUb160_48, pmfUb160_49, pmfUb160_50, pmfUb160_51, pmfUb160_52, pmfUb160_53, pmfUb160_54, pmfUb160_55, pmfUb160_56, pmfUb160_57, pmfUb160_58, pmfUb160_59, pmfUb160_60, pmfUb160_61, pmfUb160_62, pmfUb160_63, pmfUb160_64, pmfUb160_65, pmfUb160_66, pmfUb160_67, pmfUb160_68, pmfUb160_69, pmfUb160_70, pmfUb160_71, pmfUb160_72, pmfUb160_73, pmfUb160_74, pmfUb160_75]
  decide +kernel

private theorem bgs_nat_cert :
    HMSG_MULT * BGS_N ^ 8 * 2 ^ 91 * evalBgsTotLit * 2 ^ 129 ≤ 2 ^ 256 * SCALE_160 := by
  rw [evalBgsTotLit_val]
  decide +kernel

/-- Clamped rational upper bound function `bgsCoverUb q` on `exactBgsCover q`. -/
def bgsCoverUb (q : Nat) : ℚ :=
  if q = 0 then 0
  else if q ≤ Q_MAX then (clampedC160 q : ℚ) / (SCALE_160 : ℚ)
  else 1

theorem bgsCoverUb_nonneg (q : Nat) : 0 ≤ bgsCoverUb q := by
  unfold bgsCoverUb SCALE_160 BgsLocal.SCALE_160
  split_ifs <;> positivity

/-- Core rational occupancy bound: `p_acc * E_{Q ~ Bin(2^40, 2^-37)}[bgsCoverUb Q] ≤ 2^-129`. -/
theorem bgs_occupancy_rat_le :
    ((HMSG_MULT : ℚ) * (BGS_N : ℚ) ^ 8 * (2 : ℚ) ^ 91 / (2 : ℚ) ^ 256) *
      average (1 / 2 ^ H_TOTAL) LIFETIME bgsCoverUb ≤ 1 / 2 ^ 129 := by
  have hS : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160 BgsLocal.SCALE_160; positivity
  have hsplit : average (1 / 2 ^ H_TOTAL) LIFETIME bgsCoverUb =
      average (1 / 2 ^ H_TOTAL) LIFETIME (fun q => if 1 ≤ q ∧ q ≤ Q_MAX then bgsCoverUb q else 0) +
      average (1 / 2 ^ H_TOTAL) LIFETIME (fun q => if Q_MAX < q then (1 : ℚ) else 0) := by
    rw [← average_add]
    apply average_congr; intro q
    unfold bgsCoverUb
    by_cases h0 : q = 0
    · simp [h0]
    · by_cases hle : q ≤ Q_MAX
      · simp [h0, hle, show 1 ≤ q by omega, show ¬ (Q_MAX < q) by omega]
      · simp [h0, hle, show Q_MAX < q by omega]
  have hhead :
      average (1 / 2 ^ H_TOTAL) LIFETIME (fun q => if 1 ≤ q ∧ q ≤ Q_MAX then bgsCoverUb q else 0) ≤
        ((∑ i ∈ Finset.range Q_MAX, divCeil (pmfUb160 (i + 1) * clampedC160 (i + 1)) SCALE_160 : Nat) : ℚ) /
          (SCALE_160 : ℚ) := by
    rw [average_eq_sum_binom]
    have hsub : (Finset.range Q_MAX).image (· + 1) ⊆ Finset.range (LIFETIME + 1) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have := Finset.mem_range.mp hi
      exact Finset.mem_range.mpr (by unfold Q_MAX LIFETIME at *; omega)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun _ _ _ _ h => by omega), Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_le_sum; intro i hi
      have hiQ : i + 1 ≤ Q_MAX := by have := Finset.mem_range.mp hi; omega
      have hcond : 1 ≤ i + 1 ∧ i + 1 ≤ Q_MAX := ⟨by omega, hiQ⟩
      rw [if_pos hcond, bgsCoverUb, if_neg (Nat.succ_ne_zero i), if_pos hiQ]
      have hpmf := binomPmf_2pow40_le (i + 1) (by unfold Q_MAX LIFETIME at *; omega)
      have h1 := mul_le_mul_of_nonneg_right hpmf (div_nonneg (Nat.cast_nonneg (clampedC160 (i + 1))) (le_of_lt hS))
      refine h1.trans ?_
      have hcomb : ((pmfUb160 (i + 1) : ℚ) / (SCALE_160 : ℚ)) * ((clampedC160 (i + 1) : ℚ) / (SCALE_160 : ℚ)) =
          (((pmfUb160 (i + 1) * clampedC160 (i + 1) : Nat) : ℚ) / (SCALE_160 : ℚ)) / (SCALE_160 : ℚ) := by
        rw [Nat.cast_mul]; ring
      rw [hcomb]
      exact div_le_div_of_nonneg_right (divCeil_scale_spec _) (le_of_lt hS)
    · intro x _ hnot
      have hnc : ¬ (1 ≤ x ∧ x ≤ Q_MAX) := by
        rintro ⟨h1, h2⟩
        apply hnot
        exact Finset.mem_image.mpr ⟨x - 1, Finset.mem_range.mpr (by omega), by omega⟩
      simp [hnc]
  have htail :
      average (1 / 2 ^ H_TOTAL) LIFETIME (fun q => if Q_MAX < q then (1 : ℚ) else 0) ≤
        (tailUb160 : ℚ) / (SCALE_160 : ℚ) := by
    have h1 := average_tail_le (p := (1 : ℚ) / 2 ^ H_TOTAL) (by unfold H_TOTAL; norm_num)
      (by unfold H_TOTAL; norm_num) LIFETIME Q_MAX
    refine h1.trans ?_
    have hlam : ((LIFETIME : ℚ) * (1 / (2 : ℚ) ^ H_TOTAL)) = (2 : ℚ) ^ 3 := by
      unfold LIFETIME H_TOTAL; norm_num
    rw [hlam, ← pow_mul, le_div_iff₀ hS]
    unfold tailUb160
    have hce := divCeil_spec (SCALE_160 * 2 ^ (3 * (Q_MAX + 1))) (Q_MAX + 1).factorial (Nat.factorial_pos _)
    push_cast at hce ⊢
    rw [div_mul_eq_mul_div, mul_comm]
    exact hce
  have havg : average (1 / 2 ^ H_TOTAL) LIFETIME bgsCoverUb ≤ (evalBgsTotLit : ℚ) / (SCALE_160 : ℚ) := by
    rw [hsplit, evalBgsTot160_eq_sum, Nat.cast_add, add_div]
    exact add_le_add hhead htail
  have h256pos : (0 : ℚ) < (2 : ℚ) ^ 256 := pow_pos (by norm_num) 256
  have h129pos : (0 : ℚ) < (2 : ℚ) ^ 129 := pow_pos (by norm_num) 129
  have hfacNonneg : (0 : ℚ) ≤ (HMSG_MULT : ℚ) * (BGS_N : ℚ) ^ 8 * (2 : ℚ) ^ 91 / (2 : ℚ) ^ 256 :=
    div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
      (pow_nonneg (by norm_num) _)) (le_of_lt h256pos)
  calc ((HMSG_MULT : ℚ) * (BGS_N : ℚ) ^ 8 * (2 : ℚ) ^ 91 / (2 : ℚ) ^ 256) *
        average (1 / 2 ^ H_TOTAL) LIFETIME bgsCoverUb
      ≤ ((HMSG_MULT : ℚ) * (BGS_N : ℚ) ^ 8 * (2 : ℚ) ^ 91 / (2 : ℚ) ^ 256) *
          ((evalBgsTotLit : ℚ) / (SCALE_160 : ℚ)) := mul_le_mul_of_nonneg_left havg hfacNonneg
    _ ≤ 1 / 2 ^ 129 := by
        have hcertQ : ((HMSG_MULT * BGS_N ^ 8 * 2 ^ 91 * evalBgsTotLit * 2 ^ 129 : Nat) : ℚ) ≤
            ((2 ^ 256 * SCALE_160 : Nat) : ℚ) := by exact_mod_cast bgs_nat_cert
        push_cast at hcertQ
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h256pos hS) h129pos]
        linarith

/-! ### 3. BGS-CC Coverage Predicates & `ProbComp` Sampling Distributions -/

instance : SampleableType (Fin BGS_N) := inferInstanceAs (SampleableType (Fin 4814))
instance : SampleableType (Fin BGS_T) := inferInstanceAs (SampleableType (Fin 64))
instance : SampleableType (Fin BGS_O) := inferInstanceAs (SampleableType (Fin 64))

/-- Layer `s` of target `gd` is covered by `history` iff every depth requirement `i ∈ Fin 7`
    (sibling edge guards `i < 6` and leaf guard `i = 6`) is covered by some prior colliding
    at `(gd.pos, openOwner gd s)`. -/
def bgsLayerCovered (history : List GoodDigest) (gd : GoodDigest) (s : Fin BGS_R) : Prop :=
  ∀ i : Fin 7, ∃ h ∈ history,
    h.pos = gd.pos ∧ openOwner h s = openOwner gd s ∧
    BgsLocal.priorCoversReq (gd.leaves s, bgsUnrank (gd.ranks s)) (h.leaves s, bgsUnrank (h.ranks s)) i

instance (history : List GoodDigest) (gd : GoodDigest) (s : Fin BGS_R) :
    Decidable (bgsLayerCovered history gd s) := by
  unfold bgsLayerCovered; infer_instance

/-- A `GoodDigest` is covered by `history` iff all `r = 8` BGS layers are covered. -/
def bgsDigestCovered (history : List GoodDigest) (gd : GoodDigest) : Prop :=
  ∀ s : Fin BGS_R, bgsLayerCovered history gd s

instance (history : List GoodDigest) (gd : GoodDigest) :
    Decidable (bgsDigestCovered history gd) := by
  unfold bgsDigestCovered; infer_instance

/-- Fresh 256-bit `H_msg` answer decodes and is covered by `history`. -/
def hMsgCovered (history : List GoodDigest) (ans : BitVec 256) : Prop :=
  match decodeHMsg ans with
  | none => False
  | some gd => bgsDigestCovered history gd

instance (history : List GoodDigest) (ans : BitVec 256) :
    Decidable (hMsgCovered history ans) := by
  unfold hMsgCovered
  cases decodeHMsg ans <;> infer_instance

theorem bgsDigestCovered_mono {h1 h2 : List GoodDigest} (hsub : ∀ x ∈ h1, x ∈ h2)
    {gd : GoodDigest} (hc : bgsDigestCovered h1 gd) : bgsDigestCovered h2 gd := by
  intro s i
  rcases hc s i with ⟨h, hh, hpos, hown, hcov⟩
  exact ⟨h, hsub h hh, hpos, hown, hcov⟩

theorem hMsgCovered_mono {h1 h2 : List GoodDigest} (hsub : ∀ x ∈ h1, x ∈ h2)
    {ans : BitVec 256} (hc : hMsgCovered h1 ans) : hMsgCovered h2 ans := by
  unfold hMsgCovered at hc ⊢
  cases hdec : decodeHMsg ans with
  | none => simp [hdec] at hc
  | some gd => simp only [hdec] at hc ⊢; exact bgsDigestCovered_mono hsub hc

/-- Helper matching `GoodVerificationRun`'s leaf & edge disclosure fields (`#79`/`#86`). -/
theorem bgsLayerCovered_of_leaf_and_edges (history : List GoodDigest) (gd : GoodDigest) (s : Fin BGS_R)
    (hLeaf : ∃ h ∈ history, h.pos = gd.pos ∧ openOwner h s = openOwner gd s ∧
      h.leaves s = gd.leaves s ∧
      5 - (bgsUnrank (h.ranks s) ⟨6, by decide⟩).val ≤ 5 - (bgsUnrank (gd.ranks s) ⟨6, by decide⟩).val)
    (hEdge : ∀ d : Fin 6, ∃ h ∈ history, h.pos = gd.pos ∧ openOwner h s = openOwner gd s ∧
      ((h.leaves s).val / 2 ^ (5 - d.val) = ((gd.leaves s).val / 2 ^ (5 - d.val)) ^^^ 1 ∨
        ((h.leaves s).val / 2 ^ (5 - d.val) = (gd.leaves s).val / 2 ^ (5 - d.val) ∧
          bgsCap d.val - (bgsUnrank (h.ranks s) ⟨d.val, by omega⟩).val ≤
          bgsCap d.val - (bgsUnrank (gd.ranks s) ⟨d.val, by omega⟩).val))) :
    bgsLayerCovered history gd s := by
  intro i
  by_cases hi6 : i.val < 6
  · rcases hEdge ⟨i.val, hi6⟩ with ⟨h, hh, hpos, hown, hor⟩
    refine ⟨h, hh, hpos, hown, ?_⟩
    unfold BgsLocal.priorCoversReq
    simp only [hi6, ↓reduceDIte]
    rcases hor with hxor | ⟨hsp, hle⟩
    · left
      unfold BgsLocal.divergesAt BgsLocal.sharesPrefix
      have h2s : 2 ^ (6 - i.val) = 2 ^ (5 - i.val) * 2 := by
        rw [show 6 - i.val = (5 - i.val) + 1 by omega, pow_succ]
      rw [show 6 - (i.val + 1) = 5 - i.val by omega, h2s, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hxor]
      have hx1 : ∀ a : Nat, (a ^^^ 1) / 2 = a / 2 ∧ (a ^^^ 1) ≠ a := by
        intro a
        have hbit0 : (a ^^^ 1) % 2 = 1 - a % 2 := by
          have := Nat.testBit_xor a 1 0
          simp only [Nat.testBit_zero] at this
          rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
            rcases Nat.mod_two_eq_zero_or_one (a ^^^ 1) with hb | hb <;>
            simp [ha, hb] at this ⊢
        have hdiv : (a ^^^ 1) / 2 = a / 2 := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_div_two, Nat.testBit_div_two, Nat.testBit_xor]
          have : (1 : Nat).testBit (k + 1) = false := by
            rw [Nat.testBit_succ]; simp
          rw [this, Bool.xor_false]
        exact ⟨hdiv, fun h => by rw [h] at hbit0; omega⟩
      exact hx1 _
    · right
      refine ⟨?_, ?_⟩
      · unfold BgsLocal.sharesPrefix
        rwa [show 6 - (i.val + 1) = 5 - i.val by omega]
      · have hc1 := bgsUnrank_cap (h.ranks s) i
        have hc2 := bgsUnrank_cap (gd.ranks s) i
        have heq : (⟨i.val, by omega⟩ : Fin 7) = i := Fin.ext rfl
        dsimp only at hle
        rw [heq] at hle
        omega
  · have hiEq : i = ⟨6, by decide⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
    subst hiEq
    rcases hLeaf with ⟨h, hh, hpos, hown, hlf, hle⟩
    refine ⟨h, hh, hpos, hown, ?_⟩
    unfold BgsLocal.priorCoversReq
    simp only [lt_self_iff_false, ↓reduceDIte]
    have hc1 := bgsUnrank_cap (h.ranks s) ⟨6, by decide⟩
    have hc2 := bgsUnrank_cap (gd.ranks s) ⟨6, by decide⟩
    simp only [bgsCap] at hc1 hc2
    exact ⟨hlf, by omega⟩

/-- Uniform `ProbComp` sampler for vectors `Fin n → α`. -/
noncomputable def sampleVec {α : Type} (p : ProbComp α) : (n : Nat) → ProbComp (Fin n → α)
  | 0 => pure Fin.elim0
  | n + 1 => do
      let x ← p
      let xs ← sampleVec p n
      pure (Fin.cons x xs)

@[simp] theorem probFailure_sampleVec {α : Type} (p : ProbComp α) :
    ∀ n, Pr[⊥ | sampleVec p n] = 0
  | 0 => by simp [sampleVec]
  | n + 1 => by simp [sampleVec]

theorem probOutput_sampleVec {α : Type} [DecidableEq α] (p : ProbComp α) :
    ∀ (n : Nat) (v : Fin n → α),
      Pr[= v | sampleVec p n] = ∏ i : Fin n, Pr[= v i | p]
  | 0, v => by
    have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hv; simp [sampleVec]
  | n + 1, v => by
    unfold sampleVec
    simp only [probOutput_bind_eq_tsum, probOutput_pure]
    have hcons : v = Fin.cons (v 0) (fun j : Fin n => v j.succ) := by
      funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [tsum_eq_single (v 0) (fun x hx => by
      have h0 : (∑' xs : Fin n → α, Pr[= xs | sampleVec p n] *
          (if v = Fin.cons x xs then (1 : ENNReal) else 0)) = 0 :=
        ENNReal.tsum_eq_zero.mpr fun xs => by
          have hne : v ≠ Fin.cons x xs := fun h => hx (by simpa using (congrFun h 0).symm)
          simp [hne]
      rw [h0, mul_zero])]
    rw [tsum_eq_single (fun j : Fin n => v j.succ) (fun xs hxs => by
      have hne : v ≠ Fin.cons (v 0) xs := fun h => hxs (funext fun j => by
        simpa using (congrFun h j.succ).symm)
      simp [hne])]
    rw [← hcons, if_pos rfl, mul_one, probOutput_sampleVec p n, Fin.prod_univ_succ]

/-- Uniform BGS body `(uIdx, leaves, ranks)` (everything in `GoodDigest` except `pos`). -/
abbrev BgsBody := Fin BGS_O × (Fin BGS_R → Fin BGS_T) × (Fin BGS_R → Fin BGS_N)

noncomputable def sampleBgsBody : ProbComp BgsBody := do
  let uIdx ← ($ᵗ Fin BGS_O : ProbComp (Fin BGS_O))
  let leaves ← sampleVec ($ᵗ Fin BGS_T : ProbComp (Fin BGS_T)) BGS_R
  let ranks ← sampleVec ($ᵗ Fin BGS_N : ProbComp (Fin BGS_N)) BGS_R
  pure (uIdx, leaves, ranks)

@[simp] theorem probFailure_sampleBgsBody : Pr[⊥ | sampleBgsBody] = 0 := by
  simp [sampleBgsBody]

private theorem pow_ennreal_ne_zero (a n : Nat) (ha : 0 < a) : ((a : ENNReal) ^ n) ≠ 0 := by
  have : (a : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact pow_ne_zero n this

private theorem pow_ennreal_ne_top (a n : Nat) : ((a : ENNReal) ^ n) ≠ ⊤ := by finiteness

theorem probOutput_sampleBgsBody (b : BgsBody) :
    Pr[= b | sampleBgsBody] = ((2 ^ 54 : ENNReal) * (BGS_N : ENNReal) ^ 8)⁻¹ := by
  rcases b with ⟨u, l, r⟩
  unfold sampleBgsBody
  simp only [probOutput_bind_eq_tsum, probOutput_pure]
  rw [tsum_eq_single u (fun u' hu' => by
    have h0 : (∑' l' : Fin BGS_R → Fin BGS_T, Pr[= l' | sampleVec ($ᵗ Fin BGS_T) BGS_R] *
        ∑' r' : Fin BGS_R → Fin BGS_N, Pr[= r' | sampleVec ($ᵗ Fin BGS_N) BGS_R] *
          (if (u, l, r) = (u', l', r') then (1 : ENNReal) else 0)) = 0 :=
      ENNReal.tsum_eq_zero.mpr fun l' => by
        have h1 : (∑' r' : Fin BGS_R → Fin BGS_N, Pr[= r' | sampleVec ($ᵗ Fin BGS_N) BGS_R] *
            (if (u, l, r) = (u', l', r') then (1 : ENNReal) else 0)) = 0 :=
          ENNReal.tsum_eq_zero.mpr fun r' => by simp [Prod.ext_iff, Ne.symm hu']
        rw [h1, mul_zero]
    rw [h0, mul_zero])]
  rw [tsum_eq_single l (fun l' hl' => by
    have h1 : (∑' r' : Fin BGS_R → Fin BGS_N, Pr[= r' | sampleVec ($ᵗ Fin BGS_N) BGS_R] *
        (if (u, l, r) = (u, l', r') then (1 : ENNReal) else 0)) = 0 :=
      ENNReal.tsum_eq_zero.mpr fun r' => by simp [Prod.ext_iff, Ne.symm hl']
    rw [h1, mul_zero])]
  rw [tsum_eq_single r (fun r' hr' => by simp [Prod.ext_iff, Ne.symm hr'])]
  simp only [↓reduceIte, mul_one, probOutput_sampleVec, probOutput_uniformSample,
    Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  have h54 : (BGS_O : ENNReal)⁻¹ * ((BGS_T : ENNReal)⁻¹) ^ BGS_R = ((2 ^ 54 : ENNReal))⁻¹ := by
    rw [← ENNReal.inv_pow, ← ENNReal.mul_inv (Or.inl (by unfold BGS_O; norm_num)) (Or.inl (by finiteness))]
    congr 1; unfold BGS_O BGS_T BGS_R; norm_num
  rw [← mul_assoc, h54, ← ENNReal.inv_pow,
      ← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
  rfl

noncomputable def sampleGoodDigest : ProbComp GoodDigest := do
  let pos ← ($ᵗ BitVec 37 : ProbComp (BitVec 37))
  let body ← sampleBgsBody
  pure ⟨pos, body.1, body.2.1, body.2.2⟩

@[simp] theorem probFailure_sampleGoodDigest : Pr[⊥ | sampleGoodDigest] = 0 := by
  simp [sampleGoodDigest]

theorem probOutput_sampleGoodDigest (gd : GoodDigest) :
    Pr[= gd | sampleGoodDigest] = ((2 ^ 91 : ENNReal) * (BGS_N : ENNReal) ^ 8)⁻¹ := by
  rcases gd with ⟨pos, u, l, r⟩
  unfold sampleGoodDigest
  simp only [probOutput_bind_eq_tsum, probOutput_uniformSample, card_bitVec_any 37, probOutput_pure]
  rw [tsum_eq_single pos (fun p' hp' => by
    have h0 : (∑' b' : BgsBody, Pr[= b' | sampleBgsBody] *
        (if (⟨pos, u, l, r⟩ : GoodDigest) = ⟨p', b'.1, b'.2.1, b'.2.2⟩ then (1 : ENNReal) else 0)) = 0 :=
      ENNReal.tsum_eq_zero.mpr fun b' => by
        have hne : (⟨pos, u, l, r⟩ : GoodDigest) ≠ ⟨p', b'.1, b'.2.1, b'.2.2⟩ := fun h => hp' (by cases h; rfl)
        simp [hne]
    rw [h0, mul_zero])]
  rw [tsum_eq_single (u, l, r) (fun b' hb' => by
    have hne : (⟨pos, u, l, r⟩ : GoodDigest) ≠ ⟨pos, b'.1, b'.2.1, b'.2.2⟩ := fun h => hb' (by cases h; rfl)
    simp [hne])]
  simp only [↓reduceIte, mul_one, probOutput_sampleBgsBody, Nat.cast_pow, Nat.cast_ofNat]
  rw [ENNReal.mul_inv (Or.inl (by positivity : (2 ^ 54 : ENNReal) ≠ 0)) (Or.inl (by finiteness)),
      ENNReal.mul_inv (Or.inl (by positivity : (2 ^ 91 : ENNReal) ≠ 0)) (Or.inl (by finiteness)),
      ← mul_assoc]
  congr 1
  rw [← ENNReal.mul_inv (Or.inl (by positivity : (2 ^ 37 : ENNReal) ≠ 0)) (Or.inl (by finiteness))]
  congr 1; ring

noncomputable def sampleTape : Nat → ProbComp (List GoodDigest)
  | 0 => pure []
  | n + 1 => do
      let x ← sampleGoodDigest
      let xs ← sampleTape n
      pure (x :: xs)

@[simp] theorem probFailure_sampleTape : ∀ n, Pr[⊥ | sampleTape n] = 0
  | 0 => by simp [sampleTape]
  | n + 1 => by simp [sampleTape]

noncomputable def coverageDensity (history : List GoodDigest) : ENNReal :=
  Pr[hMsgCovered history | ($ᵗ BitVec 256 : ProbComp (BitVec 256))]

/-! ### 4. Exact Local Owner-Tree Inclusion-Exclusion Bridge to `BgsLocal.ieLocalSum` -/

private theorem sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (F : Finset α) :
    (∑ S ∈ F.powerset, (-1 : Int) ^ S.card) = if F = ∅ then 1 else 0 := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (fun x hx y hy h => by
        have hx' : a ∉ x := fun hmem => ha (Finset.mem_powerset.mp hx hmem)
        have hy' : a ∉ y := fun hmem => ha (Finset.mem_powerset.mp hy hmem)
        have := congrArg (fun t => t.erase a) h
        simpa [Finset.erase_insert hx', Finset.erase_insert hy'] using this)]
      have hcard : ∀ x ∈ s.powerset, (-1 : Int) ^ (insert a x).card = -((-1 : Int) ^ x.card) := by
        intro x hx
        have hx' : a ∉ x := fun hmem => ha (Finset.mem_powerset.mp hx hmem)
        rw [Finset.card_insert_of_notMem hx', pow_succ]; ring
      rw [Finset.sum_congr rfl hcard, Finset.sum_neg_distrib, add_neg_cancel]
      simp
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨y, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hx1 (Finset.mem_insert_self a y))

/-- Exact inclusion-exclusion identity on `Fin 7`. -/
private theorem ie_all_fin7 (P : Fin 7 → Prop) [DecidablePred P] :
    (if ∀ i : Fin 7, P i then (1 : Int) else 0) =
      ∑ S : Finset (Fin 7), (-1 : Int) ^ S.card * (if ∀ i ∈ S, ¬ P i then 1 else 0) := by
  let F : Finset (Fin 7) := Finset.univ.filter fun i => ¬ P i
  have hsub : ∀ S : Finset (Fin 7), (∀ i ∈ S, ¬ P i) ↔ S ∈ F.powerset := by
    intro S; simp only [Finset.mem_powerset, Finset.subset_iff, F, Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 : (∑ S : Finset (Fin 7), (-1 : Int) ^ S.card * (if ∀ i ∈ S, ¬ P i then 1 else 0)) =
      ∑ S ∈ F.powerset, (-1 : Int) ^ S.card := by
    rw [← Finset.sum_subset (Finset.subset_univ F.powerset)]
    · apply Finset.sum_congr rfl; intro S hS; rw [if_pos ((hsub S).mpr hS), mul_one]
    · intro S _ hnot; rw [if_neg (fun h => hnot ((hsub S).mp h)), mul_zero]
  rw [h1, sum_powerset_neg_one_pow]
  have hiff : F = ∅ ↔ ∀ i : Fin 7, P i := by
    simp [F, Finset.filter_eq_empty_iff]
  by_cases h : ∀ i : Fin 7, P i
  · rw [if_pos h, if_pos (hiff.mpr h)]
  · rw [if_neg h, if_neg (fun he => h (hiff.mp he))]

private theorem mem_validBgs_iff_bgsValid (u : BgsDigits) :
    u ∈ BgsLocal.validBgs ↔ bgsValid u := by
  rw [BgsLocal.mem_validBgs]
  unfold bgsValid
  refine and_congr ?_ Iff.rfl
  apply forall_congr'; intro j
  have hcap : BgsLocal.bgsCap j = bgsCap j.val := by fin_cases j <;> rfl
  rw [hcap]

/-- Equivalence between `Fin BGS_N` and `{u : BgsDigits // u ∈ BgsLocal.validBgs}`. -/
private noncomputable def bgsUnrankValidEquiv : Fin BGS_N ≃ {u : BgsDigits // u ∈ BgsLocal.validBgs} :=
  bgsUnrankEquiv.trans (Equiv.subtypeEquivRight fun u => (mem_validBgs_iff_bgsValid u).symm)

private theorem bgsUnrankValidEquiv_apply (r : Fin BGS_N) :
    (bgsUnrankValidEquiv r).1 = bgsUnrank r := rfl

/-- Exact local owner-tree count for a fixed target leaf `target`, active set `A`, and hitting subset `V ⊆ A`:
    summing over `(tgtRk, ranksA, offLeaves)` equals `BgsLocal.ieLocalSum A.card V.card`. -/
private theorem localCover_sum_eq_ieLocalSum {q : Nat} (target : Fin 64)
    (A V : Finset (Fin q)) (hVA : V ⊆ A) :
    ((∑ tgtRk : Fin BGS_N,
      ∑ ranksA : {a // a ∈ A} → Fin BGS_N,
      ∑ offLeaves : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target},
        if ∀ i : Fin 7,
          (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (target, bgsUnrank tgtRk)
              (target, bgsUnrank (ranksA ⟨a.1, hVA a.2⟩)) i) ∨
          (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (target, bgsUnrank tgtRk)
              ((offLeaves a).1, bgsUnrank (ranksA ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩)) i)
        then (1 : Nat) else 0 : Nat) : Int) =
      BgsLocal.ieLocalSum A.card V.card := by
  -- Reindex `ranksA` into `ranksV : V → Fin BGS_N` and `ranksO : (A \ V) → Fin BGS_N`
  let eA : {a // a ∈ A} ≃ {a // a ∈ V} ⊕ {a // a ∈ A \ V} := {
    toFun := fun a =>
      if h : a.1 ∈ V then Sum.inl ⟨a.1, h⟩
      else Sum.inr ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, h⟩⟩
    invFun := fun s =>
      match s with
      | Sum.inl a => ⟨a.1, hVA a.2⟩
      | Sum.inr a => ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩
    left_inv := fun a => by dsimp only; split_ifs <;> rfl
    right_inv := fun s => by
      cases s with
      | inl a => simp [a.2]
      | inr a => have h := (Finset.mem_sdiff.mp a.2).2; simp [h]
  }
  let eRanks : ({a // a ∈ A} → Fin BGS_N) ≃ ({a // a ∈ V} → Fin BGS_N) × ({a // a ∈ A \ V} → Fin BGS_N) :=
    (Equiv.arrowCongr eA (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  -- Reindex `Fin BGS_N` to `{u // u ∈ BgsLocal.validBgs}` via `bgsUnrankValidEquiv`
  push_cast
  have h1 :
      (∑ tgtRk : Fin BGS_N,
        ∑ ranksA : {a // a ∈ A} → Fin BGS_N,
        ∑ offLeaves : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target},
          if ∀ i : Fin 7,
            (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (target, bgsUnrank tgtRk)
                (target, bgsUnrank (ranksA ⟨a.1, hVA a.2⟩)) i) ∨
            (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (target, bgsUnrank tgtRk)
                ((offLeaves a).1, bgsUnrank (ranksA ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩)) i)
          then (1 : Int) else 0) =
      ∑ e : {u // u ∈ BgsLocal.validBgs},
      ∑ xV : {a // a ∈ V} → {u // u ∈ BgsLocal.validBgs},
      ∑ pO : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target} × {u // u ∈ BgsLocal.validBgs},
        if ∀ i : Fin 7,
          (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (target, e.1) (target, (xV a).1) i) ∨
          (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (target, e.1) ((pO a).1.1, (pO a).2.1) i)
        then (1 : Int) else 0 := by
    refine Fintype.sum_equiv bgsUnrankValidEquiv _ _ fun tgtRk => ?_
    have hsplitRk :
        (∑ ranksA : {a // a ∈ A} → Fin BGS_N,
          ∑ offLeaves : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target},
            if ∀ i : Fin 7,
              (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (target, bgsUnrank tgtRk)
                  (target, bgsUnrank (ranksA ⟨a.1, hVA a.2⟩)) i) ∨
              (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (target, bgsUnrank tgtRk)
                  ((offLeaves a).1, bgsUnrank (ranksA ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩)) i)
            then (1 : Int) else 0) =
        ∑ rV : {a // a ∈ V} → Fin BGS_N,
        ∑ rO : {a // a ∈ A \ V} → Fin BGS_N,
        ∑ offLeaves : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target},
          if ∀ i : Fin 7,
            (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (target, bgsUnrank tgtRk)
                (target, bgsUnrank (rV a)) i) ∨
            (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (target, bgsUnrank tgtRk)
                ((offLeaves a).1, bgsUnrank (rO a)) i)
          then (1 : Int) else 0 := by
      refine (Fintype.sum_equiv eRanks _ _ fun ranksA => ?_).trans (Fintype.sum_prod_type' _)
      have hV : ∀ a : {a // a ∈ V}, (eRanks ranksA).1 a = ranksA ⟨a.1, hVA a.2⟩ := fun a => by
        simp [eRanks, eA]
      have hO : ∀ a : {a // a ∈ A \ V}, (eRanks ranksA).2 a = ranksA ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩ := fun a => by
        simp [eRanks, eA]
      simp only [hV, hO]
    rw [hsplitRk]
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) bgsUnrankValidEquiv) _ _ fun rV => ?_
    rw [Finset.sum_comm]
    rw [← Fintype.sum_prod_type']
    let ePair : ({a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target}) × ({a // a ∈ A \ V} → Fin BGS_N) ≃
        ({a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target} × {u // u ∈ BgsLocal.validBgs}) :=
      (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (Equiv.refl _) bgsUnrankValidEquiv)).trans
        (Equiv.arrowProdEquivProdArrow _ _ _).symm
    refine Fintype.sum_equiv ePair _ _ fun p => ?_
    simp only [ePair, Equiv.coe_trans, Function.comp_apply, Equiv.prodCongr_apply,
      Equiv.arrowCongr_apply, Equiv.arrowProdEquivProdArrow_symm_apply,
      bgsUnrankValidEquiv_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_fst, Prod.map_snd]
  rw [h1]
  unfold BgsLocal.ieLocalSum
  rw [← Finset.sum_attach BgsLocal.validBgs]
  rw [show (∑ e : {u // u ∈ BgsLocal.validBgs}, _) = ∑ e ∈ BgsLocal.validBgs.attach, _ from rfl]
  apply Finset.sum_congr rfl; intro e _
  have hie : ∀ (xV : {a // a ∈ V} → {u // u ∈ BgsLocal.validBgs})
      (pO : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target} × {u // u ∈ BgsLocal.validBgs}),
      (if ∀ i : Fin 7,
        (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (target, e.1) (target, (xV a).1) i) ∨
        (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (target, e.1) ((pO a).1.1, (pO a).2.1) i)
      then (1 : Int) else 0) =
      ∑ S : Finset (Fin 7), (-1 : Int) ^ S.card *
        if ∀ i ∈ S, ¬ ((∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (target, e.1) (target, (xV a).1) i) ∨
                       (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (target, e.1) ((pO a).1.1, (pO a).2.1) i))
        then (1 : Int) else 0 := fun xV pO => ie_all_fin7 _
  simp_rw [hie]
  -- Swap `∑ S` outside `∑ xV, ∑ pO`
  conv_lhs => arg 2; ext xV; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro S _
  simp_rw [← Finset.mul_sum]
  rw [mul_assoc]
  refine congrArg (HMul.hMul _) ?_
  -- Factor `∀ i ∈ S, ¬ (... ∨ ...)` into product of `xV` failing `S` and `pO` failing `S`
  have hfac : ∀ (xV : {a // a ∈ V} → {u // u ∈ BgsLocal.validBgs})
      (pO : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target} × {u // u ∈ BgsLocal.validBgs}),
      (if ∀ i ∈ S, ¬ ((∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (target, e.1) (target, (xV a).1) i) ∨
                      (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (target, e.1) ((pO a).1.1, (pO a).2.1) i))
        then (1 : Int) else 0) =
      (if ∀ a : {a // a ∈ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, e.1) (target, (xV a).1) i then (1 : Int) else 0) *
      (if ∀ a : {a // a ∈ A \ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, e.1) ((pO a).1.1, (pO a).2.1) i then (1 : Int) else 0) := by
    intro xV pO
    have hiff : (∀ i ∈ S, ¬ ((∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (target, e.1) (target, (xV a).1) i) ∨
                             (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (target, e.1) ((pO a).1.1, (pO a).2.1) i))) ↔
        (∀ a : {a // a ∈ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, e.1) (target, (xV a).1) i) ∧
        (∀ a : {a // a ∈ A \ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, e.1) ((pO a).1.1, (pO a).2.1) i) := by
      constructor
      · intro h; exact ⟨fun a i hi hc => h i hi (Or.inl ⟨a, hc⟩), fun a i hi hc => h i hi (Or.inr ⟨a, hc⟩)⟩
      · rintro ⟨h1, h2⟩ i hi (⟨a, hc⟩ | ⟨a, hc⟩)
        · exact h1 a i hi hc
        · exact h2 a i hi hc
    by_cases h1 : ∀ a : {a // a ∈ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, e.1) (target, (xV a).1) i <;>
    by_cases h2 : ∀ a : {a // a ∈ A \ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, e.1) ((pO a).1.1, (pO a).2.1) i
    · rw [if_pos (hiff.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2, mul_one]
    · rw [if_neg (fun h => h2 (hiff.mp h).2), if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg (fun h => h1 (hiff.mp h).1), if_neg h1, zero_mul]
    · rw [if_neg (fun h => h1 (hiff.mp h).1), if_neg h1, zero_mul]
  simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
  refine congrArg₂ (· * ·) ?_ ?_
  · -- Count `xV` failing `S`: `(A_count e S) ^ V.card`
    have hcntV :
        (∑ xV : {a // a ∈ V} → {u // u ∈ BgsLocal.validBgs},
          if ∀ a : {a // a ∈ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, e.1) (target, (xV a).1) i
          then (1 : Int) else 0) =
        (((Finset.univ.filter fun xV : {a // a ∈ V} → {u // u ∈ BgsLocal.validBgs} =>
            ∀ a : {a // a ∈ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, e.1) (target, (xV a).1) i).card : Nat) : Int) := by
      simp [Finset.sum_boole]
    rw [hcntV, ← Nat.cast_pow, Nat.cast_inj]
    rw [← Fintype.card_subtype]
    let goodV := {u : {u // u ∈ BgsLocal.validBgs} // ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, e.1) (target, u.1) i}
    let eGoodV : {xV : {a // a ∈ V} → {u // u ∈ BgsLocal.validBgs} //
        ∀ a : {a // a ∈ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, e.1) (target, (xV a).1) i} ≃
        ({a // a ∈ V} → goodV) := {
      toFun := fun f a => ⟨f.1 a, f.2 a⟩
      invFun := fun g => ⟨fun a => (g a).1, fun a => (g a).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    rw [Fintype.card_congr eGoodV, Fintype.card_fun, Fintype.card_coe]
    refine congrArg (· ^ V.card) ?_
    rw [← BgsLocal.A_count_eq_card_sameFailing target e.1 S]
    rw [Fintype.card_subtype]
    apply Finset.card_bij (fun (u : {u // u ∈ BgsLocal.validBgs}) _ => u.1)
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact ⟨u.2, hu⟩
    · intro u1 _ u2 _ h; exact Subtype.ext h
    · intro u hu; simp only [Finset.mem_filter] at hu
      exact ⟨⟨u, hu.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩, rfl⟩
  · -- Count `pO` failing `S`: `(D_count e S) ^ (A.card - V.card)`
    have hcntO :
        (∑ pO : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target} × {u // u ∈ BgsLocal.validBgs},
          if ∀ a : {a // a ∈ A \ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, e.1) ((pO a).1.1, (pO a).2.1) i
          then (1 : Int) else 0) =
        (((Finset.univ.filter fun pO : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target} × {u // u ∈ BgsLocal.validBgs} =>
            ∀ a : {a // a ∈ A \ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, e.1) ((pO a).1.1, (pO a).2.1) i).card : Nat) : Int) := by
      simp [Finset.sum_boole]
    rw [hcntO, ← Nat.cast_pow, Nat.cast_inj]
    rw [← Fintype.card_subtype]
    let goodO := {p : {ℓ // ℓ ∈ BgsLocal.otherLeaves target} × {u // u ∈ BgsLocal.validBgs} //
        ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, e.1) (p.1.1, p.2.1) i}
    let eGoodO : {pO : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target} × {u // u ∈ BgsLocal.validBgs} //
        ∀ a : {a // a ∈ A \ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, e.1) ((pO a).1.1, (pO a).2.1) i} ≃
        ({a // a ∈ A \ V} → goodO) := {
      toFun := fun f a => ⟨f.1 a, f.2 a⟩
      invFun := fun g => ⟨fun a => (g a).1, fun a => (g a).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    rw [Fintype.card_congr eGoodO, Fintype.card_fun, Fintype.card_coe, Finset.card_sdiff_of_subset hVA]
    refine congrArg (· ^ (A.card - V.card)) ?_
    rw [← BgsLocal.D_count_eq_card_otherFailing target e.1 S]
    rw [Fintype.card_subtype]
    apply Finset.card_bij (fun (p : {ℓ // ℓ ∈ BgsLocal.otherLeaves target} × {u // u ∈ BgsLocal.validBgs}) _ => (p.1.1, p.2.1))
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hp ⊢
      exact ⟨⟨p.1.2, p.2.2⟩, hp⟩
    · intro p1 _ p2 _ h; exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨(⟨p.1, hp.1.1⟩, ⟨p.2, hp.1.2⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, rfl⟩

/-! ### 5. Exact `r`-Layer DAG Markov Reduction & Clamped Upper Bound -/

/-- Cast a nonnegative rational into `ENNReal`. -/
noncomputable def ratToENNReal (q : ℚ) : ENNReal := ENNReal.ofReal (q : ℝ)

private theorem ratToENNReal_add {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ratToENNReal (a + b) = ratToENNReal a + ratToENNReal b := by
  unfold ratToENNReal; rw [Rat.cast_add, ENNReal.ofReal_add (by exact_mod_cast ha) (by exact_mod_cast hb)]

private theorem ratToENNReal_mul {a b : ℚ} (ha : 0 ≤ a) :
    ratToENNReal (a * b) = ratToENNReal a * ratToENNReal b := by
  unfold ratToENNReal; rw [Rat.cast_mul, ENNReal.ofReal_mul (by exact_mod_cast ha)]

private theorem ratToENNReal_mono {a b : ℚ} (h : a ≤ b) : ratToENNReal a ≤ ratToENNReal b :=
  ENNReal.ofReal_le_ofReal (by exact_mod_cast h)

private theorem ratToENNReal_nat (n : Nat) : ratToENNReal (n : ℚ) = (n : ENNReal) := by
  unfold ratToENNReal; simp

private theorem ratToENNReal_div_nat (a b : Nat) (hb : 0 < b) :
    ratToENNReal ((a : ℚ) / (b : ℚ)) = (a : ENNReal) / (b : ENNReal) := by
  unfold ratToENNReal
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
      ENNReal.ofReal_div_of_pos (by exact_mod_cast hb : (0 : ℝ) < b),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

private theorem ratToENNReal_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ratToENNReal (∑ i ∈ s, f i) = ∑ i ∈ s, ratToENNReal (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [ratToENNReal]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
        ratToENNReal_add (hf a (Finset.mem_insert_self a s))
          (Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private theorem expectedValue_congr_fun {α : Type} {p : ProbComp α} {f g : α → ENNReal}
    (h : ∀ x, f x = g x) : expectedValue p f = expectedValue p g :=
  congrArg (expectedValue p) (funext h)

private theorem expectedValue_comm' {α β : Type} (mx : ProbComp α) (my : ProbComp β)
    (f : α → β → ENNReal) :
    expectedValue mx (fun x => expectedValue my (f x)) =
      expectedValue my (fun y => expectedValue mx (fun x => f x y)) := by
  simp only [expectedValue_def, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun y => tsum_congr fun x => by ring

private theorem expectedValue_const_mul {α : Type} (p : ProbComp α) (c : ENNReal) (f : α → ENNReal) :
    expectedValue p (fun x => c * f x) = c * expectedValue p f := by
  simp_rw [mul_comm c, expectedValue_mul_const]

private theorem probEvent_eq_expectedValue_indicator {α : Type} (p : ProbComp α) (P : α → Prop) :
    Pr[P | p] = expectedValue p (Set.indicator {x | P x} (fun _ => 1)) := by
  rw [probEvent_eq_tsum_indicator, expectedValue_def]
  apply tsum_congr; intro x
  by_cases h : P x <;> simp [Set.indicator, h]

/-- `Fin 64 × Fin BGS_N` uniform sampler for one layer's `(leaf, rank)` pair. -/
abbrev LeafRank := Fin 64 × Fin BGS_N

noncomputable def sampleLeafRank : ProbComp LeafRank := do
  let lf ← ($ᵗ Fin 64 : ProbComp (Fin 64))
  let rk ← ($ᵗ Fin BGS_N : ProbComp (Fin BGS_N))
  pure (lf, rk)

@[simp] theorem probFailure_sampleLeafRank : Pr[⊥ | sampleLeafRank] = 0 := by
  simp [sampleLeafRank]

theorem probOutput_sampleLeafRank (lr : LeafRank) :
    Pr[= lr | sampleLeafRank] = ((64 : ENNReal) * (BGS_N : ENNReal))⁻¹ := by
  rcases lr with ⟨lf, rk⟩
  unfold sampleLeafRank
  simp only [probOutput_bind_eq_tsum, probOutput_uniformSample, Fintype.card_fin, probOutput_pure]
  rw [tsum_eq_single lf (fun lf' hlf' => by
    have h0 : (∑' rk' : Fin BGS_N, (BGS_N : ENNReal)⁻¹ *
        (if (lf, rk) = (lf', rk') then (1 : ENNReal) else 0)) = 0 :=
      ENNReal.tsum_eq_zero.mpr fun rk' => by simp [Prod.ext_iff, Ne.symm hlf']
    rw [h0, mul_zero])]
  rw [tsum_eq_single rk (fun rk' hrk' => by simp [Prod.ext_iff, Ne.symm hrk'])]
  simp only [↓reduceIte, mul_one]
  rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by finiteness))]
  rfl

/-- Exact probability that `r` remaining BGS layers are all covered, given active prior set `A ⊆ Fin q`. -/
noncomputable def exactLayerCover (q : Nat) : (r : Nat) → Finset (Fin q) → ENNReal
  | 0, _ => 1
  | r + 1, A =>
      expectedValue sampleLeafRank (fun tgt =>
        expectedValue (sampleVec sampleLeafRank q) (fun priors =>
          if ∀ i : Fin 7, ∃ a ∈ A,
              BgsLocal.priorCoversReq (tgt.1, bgsUnrank tgt.2) ((priors a).1, bgsUnrank (priors a).2) i
          then exactLayerCover q r (Finset.univ.filter fun a => (priors a).1 = tgt.1)
          else 0))

/-- Exact Binomial subset counting identity for `Finset`-indexed uniform `Fin 64` functions. -/
private theorem sum_leaves_by_hitSet {ι : Type*} [Fintype ι] [DecidableEq ι] (target : Fin 64)
    (g : Finset ι → ℚ) :
    ((64 : ℚ) ^ (Fintype.card ι))⁻¹ *
      (∑ f : ι → Fin 64, g (Finset.univ.filter fun a => f a = target)) =
    ((64 : ℚ) ^ (Fintype.card ι))⁻¹ *
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = k),
          (63 : ℚ) ^ (Fintype.card ι - k) * g S := by
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : ι → Fin 64 => Finset.univ.filter fun a => f a = target)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset ι => S.card)
      (t := Finset.range (Fintype.card ι + 1)) (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S)))]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro S hS
  have hSk : S.card = k := (Finset.mem_filter.mp hS).2
  have hconst : ∀ f ∈ Finset.univ.filter (fun f : ι → Fin 64 => Finset.univ.filter (fun a => f a = target) = S),
      g (Finset.univ.filter fun a => f a = target) = g S := by
    intro f hf; rw [(Finset.mem_filter.mp hf).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  -- Count `{f : ι → Fin 64 | {a | f a = target} = S}` = `63 ^ (|ι| - |S|)`
  have hcard : (Finset.univ.filter fun f : ι → Fin 64 => Finset.univ.filter (fun a => f a = target) = S).card =
      63 ^ (Fintype.card ι - k) := by
    rw [← Fintype.card_subtype]
    let e : {f : ι → Fin 64 // Finset.univ.filter (fun a => f a = target) = S} ≃
        ({a : ι // a ∉ S} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target}) := {
      toFun := fun f a => ⟨f.1 a.1, Finset.mem_erase.mpr ⟨fun heq => a.2 (by
        have hmem : a.1 ∈ Finset.univ.filter (fun x => f.1 x = target) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        rwa [f.2] at hmem), Finset.mem_univ _⟩⟩
      invFun := fun h => ⟨fun a => if ha : a ∈ S then target else (h ⟨a, ha⟩).1, by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases ha : a ∈ S
        · simp [ha]
        · simp only [ha, ↓reduceDIte]
          exact ⟨fun heq => absurd heq (Finset.mem_erase.mp (h ⟨a, ha⟩).2).1, False.elim⟩⟩
      left_inv := fun f => by
        apply Subtype.ext; funext a; dsimp only
        by_cases ha : a ∈ S
        · simp only [ha, ↓reduceDIte]
          rw [← f.2] at ha; exact (Finset.mem_filter.mp ha).2.symm
        · simp [ha]
      right_inv := fun h => by
        funext a; apply Subtype.ext; simp [a.2]
    }
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, BgsLocal.card_otherLeaves]
    congr 1
    have hcomp : Fintype.card {a : ι // a ∉ S} = (Finset.univ \ S).card := by
      rw [← Fintype.card_coe]; apply Fintype.card_congr
      exact Equiv.subtypeEquivRight fun a => by simp
    rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hSk]
  exact_mod_cast hcard

/-- Exact Binomial average over `ι → Fin 64` for a function depending only on `#{a | f a = target}`. -/
private theorem sum_leaves_card_eq_average {ι : Type*} [Fintype ι] [DecidableEq ι] (target : Fin 64)
    (h : Nat → ℚ) :
    ((64 : ℚ) ^ (Fintype.card ι))⁻¹ *
      (∑ f : ι → Fin 64, h (Finset.univ.filter fun a => f a = target).card) =
    average (1 / 64) (Fintype.card ι) h := by
  rw [sum_leaves_by_hitSet target (fun S : Finset ι => h S.card), Finset.mul_sum, average_eq_sum_binom]
  apply Finset.sum_congr rfl; intro k hk
  have hkd : k ≤ Fintype.card ι := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hconst : ∀ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = k),
      (63 : ℚ) ^ (Fintype.card ι - k) * h S.card = (63 : ℚ) ^ (Fintype.card ι - k) * h k := by
    intro S hS; rw [(Finset.mem_filter.mp hS).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hpowCard : ((Finset.univ : Finset (Finset ι)).filter (fun S => S.card = k)).card =
      Nat.choose (Fintype.card ι) k := by
    rw [show (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = k) =
        Finset.powersetCard k (Finset.univ : Finset ι) from by
      ext S; simp [Finset.mem_powersetCard]]
    rw [Finset.card_powersetCard, Finset.card_univ]
  rw [hpowCard, binomPmf_1_64_eq (Fintype.card ι) k hkd]
  push_cast; ring

/-- Key clamped Markov invariant: for every `r : Nat` and every active set `A ⊆ Fin q`,
    `(if A.card = 0 then 0 else exactLayerCover q r A) ≤ ratToENNReal ((clampedVec q r).get (min A.card 7) / SCALE_160)`. -/
private theorem exactLayerCover_le_clampedVec (q : Nat) :
    ∀ (r : Nat) (A : Finset (Fin q)),
      (if A.card = 0 then (0 : ENNReal) else exactLayerCover q r A) ≤
        ratToENNReal (((clampedVec q r).get (min A.card 7) : ℚ) / (SCALE_160 : ℚ)) := by
  intro r
  induction r with
  | zero =>
    intro A
    by_cases h0 : A.card = 0
    · simp [h0, clampedVec, vec8Init, Vec8.get, ratToENNReal]
    · simp only [h0, ↓reduceIte, exactLayerCover]
      have hmin : 1 ≤ min A.card 7 := by omega
      have hget : (clampedVec q 0).get (min A.card 7) = SCALE_160 := by
        have hlt : min A.card 7 ≤ 7 := Nat.min_le_right _ _
        have : min A.card 7 = 1 ∨ min A.card 7 = 2 ∨ min A.card 7 = 3 ∨ min A.card 7 = 4 ∨
            min A.card 7 = 5 ∨ min A.card 7 = 6 ∨ min A.card 7 = 7 := by omega
        have hv0 : clampedVec q 0 = vec8Init := rfl
        rw [hv0]
        rcases this with h | h | h | h | h | h | h <;> rw [h] <;> rfl
      rw [hget, div_self (by unfold SCALE_160 BgsLocal.SCALE_160; positivity), ratToENNReal, Rat.cast_one,
        ENNReal.ofReal_one]
  | succ r ih =>
    intro A
    by_cases hA0 : A.card = 0
    · simp only [hA0, ↓reduceIte]; exact zero_le
    rw [if_neg hA0]
    unfold exactLayerCover
    -- Step 1: apply IH inside the `if` (whenever local coverage holds, `i = 6` forces `A'.Nonempty`!)
    have hstep1 :
        expectedValue sampleLeafRank (fun tgt =>
          expectedValue (sampleVec sampleLeafRank q) (fun priors =>
            if ∀ i : Fin 7, ∃ a ∈ A,
                BgsLocal.priorCoversReq (tgt.1, bgsUnrank tgt.2) ((priors a).1, bgsUnrank (priors a).2) i
            then exactLayerCover q r (Finset.univ.filter fun a => (priors a).1 = tgt.1)
            else 0)) ≤
        expectedValue sampleLeafRank (fun tgt =>
          expectedValue (sampleVec sampleLeafRank q) (fun priors =>
            if ∀ i : Fin 7, ∃ a ∈ A,
                BgsLocal.priorCoversReq (tgt.1, bgsUnrank tgt.2) ((priors a).1, bgsUnrank (priors a).2) i
            then ratToENNReal (((clampedVec q r).get
              (min (Finset.univ.filter fun a => (priors a).1 = tgt.1).card 7) : ℚ) / (SCALE_160 : ℚ))
            else 0)) := by
      apply expectedValue_mono; intro tgt
      apply expectedValue_mono; intro priors
      split_ifs with hcov
      · rcases hcov ⟨6, by decide⟩ with ⟨a, _, hc6⟩
        unfold BgsLocal.priorCoversReq at hc6
        simp only [lt_self_iff_false, ↓reduceDIte] at hc6
        have haMem : a ∈ Finset.univ.filter (fun a => (priors a).1 = tgt.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc6.1⟩
        have hne : (Finset.univ.filter fun a => (priors a).1 = tgt.1).card ≠ 0 :=
          Finset.card_ne_zero.mpr ⟨a, haMem⟩
        simpa [hne] using ih (Finset.univ.filter fun a => (priors a).1 = tgt.1)
      · exact le_rfl
    refine hstep1.trans ?_
    -- Step 2: convert the finite uniform `expectedValue` into an exact `ℚ` average!
    let j := A.card
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hA0
    have hjq : j ≤ q := by simpa [j, Fintype.card_fin] using Finset.card_le_univ A
    let vec := clampedVec q r
    let vecQ : Nat → ℚ := fun k => (vec.get (min k 7) : ℚ) / (SCALE_160 : ℚ)
    have hvecQ_nn : ∀ k, 0 ≤ vecQ k := fun k => by unfold vecQ SCALE_160 BgsLocal.SCALE_160; positivity
    -- Expand `expectedValue` as exact `ratToENNReal` of the `ℚ` average over `(tgt, priors)`
    let lhsQ : ℚ :=
      (((64 : ℚ) ^ (q + 1) * (BGS_N : ℚ) ^ (q + 1))⁻¹) *
        ∑ tgt : LeafRank, ∑ priors : Fin q → LeafRank,
          if ∀ i : Fin 7, ∃ a ∈ A,
              BgsLocal.priorCoversReq (tgt.1, bgsUnrank tgt.2) ((priors a).1, bgsUnrank (priors a).2) i
          then vecQ (Finset.univ.filter fun a => (priors a).1 = tgt.1).card
          else 0
    have hlhsEq :
        expectedValue sampleLeafRank (fun tgt =>
          expectedValue (sampleVec sampleLeafRank q) (fun priors =>
            if ∀ i : Fin 7, ∃ a ∈ A,
                BgsLocal.priorCoversReq (tgt.1, bgsUnrank tgt.2) ((priors a).1, bgsUnrank (priors a).2) i
            then ratToENNReal (vecQ (Finset.univ.filter fun a => (priors a).1 = tgt.1).card)
            else 0)) =
        ratToENNReal lhsQ := by
      simp only [expectedValue_def, tsum_fintype, probOutput_sampleLeafRank, probOutput_sampleVec,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp_rw [← Finset.mul_sum]
      rw [← mul_assoc]
      rw [show ((((64 : ENNReal) * (BGS_N : ENNReal))⁻¹) * (((64 : ENNReal) * (BGS_N : ENNReal))⁻¹) ^ q) =
          ratToENNReal (((64 : ℚ) ^ (q + 1) * (BGS_N : ℚ) ^ (q + 1))⁻¹) from by
        rw [← ENNReal.inv_pow, ← ENNReal.mul_inv (Or.inl (by unfold BGS_N; positivity)) (Or.inl (by finiteness)),
            ← pow_succ', mul_pow]
        rw [show (((64 : ℚ) ^ (q + 1) * (BGS_N : ℚ) ^ (q + 1))⁻¹) =
            ((1 : Nat) : ℚ) / (((64 ^ (q + 1) * BGS_N ^ (q + 1) : Nat) : ℚ)) by push_cast; ring,
            ratToENNReal_div_nat _ _ (by unfold BGS_N; positivity)]
        simp only [Nat.cast_one, one_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]]
      dsimp only [lhsQ]
      rw [ratToENNReal_mul (inv_nonneg.mpr (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (Nat.cast_nonneg _) _)))]
      refine congrArg (HMul.hMul _) ?_
      rw [ratToENNReal_sum _ _ (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hvecQ_nn _; exact le_rfl])]
      apply Finset.sum_congr rfl; intro tgt _
      rw [ratToENNReal_sum _ _ (fun _ _ => by split_ifs <;> [exact hvecQ_nn _; exact le_rfl])]
      apply Finset.sum_congr rfl; intro priors _
      split_ifs <;> simp only [ratToENNReal, Rat.cast_zero, ENNReal.ofReal_zero]
    rw [hlhsEq]
    apply ratToENNReal_mono
    -- Step 3: Prove `lhsQ ≤ ((clampedVec q (r + 1)).get (min j 7) : ℚ) / SCALE_160` in pure `ℚ`!
    -- Factor `(tgt, priors)` into `tgtLeaf : Fin 64`, `leavesA : A → Fin 64`, `leavesC : Aᶜ → Fin 64`,
    -- `tgtRk : Fin BGS_N`, `ranksA : A → Fin BGS_N`, `ranksC : Aᶜ → Fin BGS_N`!
    let eSplit : Fin q ≃ {a // a ∈ A} ⊕ {a // a ∉ A} := {
      toFun := fun a => if h : a ∈ A then Sum.inl ⟨a, h⟩ else Sum.inr ⟨a, h⟩
      invFun := fun s => match s with | Sum.inl a => a.1 | Sum.inr a => a.1
      left_inv := fun a => by dsimp only; split_ifs <;> rfl
      right_inv := fun s => by cases s with | inl a => simp [a.2] | inr a => simp [a.2]
    }
    let eAll : (Fin q → LeafRank) ≃
        (({a // a ∈ A} → Fin 64) × ({a // a ∉ A} → Fin 64)) ×
        (({a // a ∈ A} → Fin BGS_N) × ({a // a ∉ A} → Fin BGS_N)) :=
      (Equiv.arrowProdEquivProdArrow (Fin q) (fun _ => Fin 64) (fun _ => Fin BGS_N)).trans
        (Equiv.prodCongr
          ((Equiv.arrowCongr eSplit (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _))
          ((Equiv.arrowCongr eSplit (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)))
    have hcardC : Fintype.card {a : Fin q // a ∉ A} = q - j := by
      have : Fintype.card {a : Fin q // a ∉ A} = (Finset.univ \ A).card := by
        rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun a => by simp)
      rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hcardA : Fintype.card {a : Fin q // a ∈ A} = j := Fintype.card_coe A
    -- Evaluate for each fixed `tgtLeaf : Fin 64`, then average over `tgtLeaf` (all 64 terms bounded by same RHS!)
    have hlhsAvg : lhsQ = ((64 : ℚ))⁻¹ * ∑ tgtLeaf : Fin 64,
        ((64 : ℚ) ^ j)⁻¹ * ∑ lA : {a // a ∈ A} → Fin 64,
          (let V := Finset.univ.filter fun a : {a // a ∈ A} => lA a = tgtLeaf
           (((BGS_N : ℚ) ^ (j + 1))⁻¹ *
             ∑ tgtRk : Fin BGS_N, ∑ rA : {a // a ∈ A} → Fin BGS_N,
               if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                   BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk) (lA a, bgsUnrank (rA a)) i
               then (1 : ℚ) else 0) *
           (((64 : ℚ) ^ (q - j))⁻¹ *
             ∑ lC : {a // a ∉ A} → Fin 64,
               vecQ (V.card + (Finset.univ.filter fun a : {a // a ∉ A} => lC a = tgtLeaf).card))) := by
      unfold lhsQ
      rw [Fintype.sum_prod_type]
      have hperLeaf : ∀ tgtLeaf : Fin 64,
          (∑ tgtRk : Fin BGS_N, ∑ priors : Fin q → LeafRank,
            if ∀ i : Fin 7, ∃ a ∈ A,
                BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk) ((priors a).1, bgsUnrank (priors a).2) i
            then vecQ (Finset.univ.filter fun a => (priors a).1 = tgtLeaf).card
            else 0) =
          (BGS_N : ℚ) ^ (q - j) *
            ∑ lA : {a // a ∈ A} → Fin 64,
              ((∑ tgtRk : Fin BGS_N, ∑ rA : {a // a ∈ A} → Fin BGS_N,
                  if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                      BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk) (lA a, bgsUnrank (rA a)) i
                  then (1 : ℚ) else 0) *
                (∑ lC : {a // a ∉ A} → Fin 64,
                  vecQ ((Finset.univ.filter fun a : {a // a ∈ A} => lA a = tgtLeaf).card +
                        (Finset.univ.filter fun a : {a // a ∉ A} => lC a = tgtLeaf).card))) := by
        intro tgtLeaf
        have hrew : ∀ tgtRk : Fin BGS_N,
            (∑ priors : Fin q → LeafRank,
              if ∀ i : Fin 7, ∃ a ∈ A,
                  BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk) ((priors a).1, bgsUnrank (priors a).2) i
              then vecQ (Finset.univ.filter fun a => (priors a).1 = tgtLeaf).card
              else 0) =
            ∑ lA : {a // a ∈ A} → Fin 64,
            ∑ lC : {a // a ∉ A} → Fin 64,
            ∑ rA : {a // a ∈ A} → Fin BGS_N,
            ∑ _rC : {a // a ∉ A} → Fin BGS_N,
              if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                  BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk) (lA a, bgsUnrank (rA a)) i
              then vecQ ((Finset.univ.filter fun a : {a // a ∈ A} => lA a = tgtLeaf).card +
                         (Finset.univ.filter fun a : {a // a ∉ A} => lC a = tgtLeaf).card)
              else 0 := by
          intro tgtRk
          rw [← Fintype.sum_equiv eAll.symm _ _ (fun _ => rfl)]
          simp only [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro lA _
          -- swap inner `∑ lC` and `∑ rA`? No, product order is `((lA, lC), (rA, rC))` so already `lA, lC, rA, rC`!
          apply Finset.sum_congr rfl; intro lC _
          apply Finset.sum_congr rfl; intro rA _
          apply Finset.sum_congr rfl; intro rC _
          have hcondIff :
              (∀ i : Fin 7, ∃ a ∈ A,
                  BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk)
                    ((eAll.symm ((lA, lC), (rA, rC)) a).1, bgsUnrank (eAll.symm ((lA, lC), (rA, rC)) a).2) i) ↔
              (∀ i : Fin 7, ∃ a : {a // a ∈ A},
                  BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk) (lA a, bgsUnrank (rA a)) i) := by
            apply forall_congr'; intro i
            constructor
            · rintro ⟨a, ha, hc⟩
              exact ⟨⟨a, ha⟩, by simpa [eAll, eSplit, ha] using hc⟩
            · rintro ⟨a, hc⟩
              exact ⟨a.1, a.2, by simpa [eAll, eSplit, a.2] using hc⟩
          have hcardEq :
              (Finset.univ.filter fun a : Fin q => (eAll.symm ((lA, lC), (rA, rC)) a).1 = tgtLeaf).card =
              (Finset.univ.filter fun a : {a // a ∈ A} => lA a = tgtLeaf).card +
              (Finset.univ.filter fun a : {a // a ∉ A} => lC a = tgtLeaf).card := by
            rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_sum]
            apply Fintype.card_congr
            exact {
              toFun := fun x =>
                if h : x.1 ∈ A then Sum.inl ⟨⟨x.1, h⟩, by simpa [eAll, eSplit, h] using x.2⟩
                else Sum.inr ⟨⟨x.1, h⟩, by simpa [eAll, eSplit, h] using x.2⟩
              invFun := fun s =>
                match s with
                | Sum.inl y => ⟨y.1.1, by simpa [eAll, eSplit, y.1.2] using y.2⟩
                | Sum.inr y => ⟨y.1.1, by simpa [eAll, eSplit, y.1.2] using y.2⟩
              left_inv := fun x => by dsimp only; split_ifs <;> rfl
              right_inv := fun s => by cases s with | inl y => simp [y.1.2] | inr y => simp [y.1.2]
            }
          simp only [hcondIff, hcardEq]
        simp_rw [hrew]
        -- Pull `∑ _rC` out as `BGS_N ^ (q - j)`
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcardC, nsmul_eq_mul,
          Nat.cast_pow]
        simp_rw [← Finset.mul_sum]
        refine congrArg (HMul.hMul _) ?_
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro lA _
        rw [Finset.sum_comm]
        -- Swap `∑ lC` and `∑ tgtRk`, factor `vecQ`
        have hfac : ∀ (tgtRk : Fin BGS_N) (lC : {a // a ∉ A} → Fin 64) (rA : {a // a ∈ A} → Fin BGS_N),
            (if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk) (lA a, bgsUnrank (rA a)) i
             then vecQ ((Finset.univ.filter fun a : {a // a ∈ A} => lA a = tgtLeaf).card +
                        (Finset.univ.filter fun a : {a // a ∉ A} => lC a = tgtLeaf).card)
             else 0) =
            (if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk) (lA a, bgsUnrank (rA a)) i
             then (1 : ℚ) else 0) *
            vecQ ((Finset.univ.filter fun a : {a // a ∈ A} => lA a = tgtLeaf).card +
                  (Finset.univ.filter fun a : {a // a ∉ A} => lC a = tgtLeaf).card) := by
          intro _ _ _; split_ifs <;> simp
        simp_rw [hfac, ← Finset.sum_mul, ← Finset.mul_sum]
      simp_rw [hperLeaf, ← Finset.mul_sum]
      -- Simplify the scalar factors: `(64^(q+1) * N^(q+1))⁻¹ * N^(q-j) = 64⁻¹ * 64^(-j) * N^(-(j+1)) * 64^(-(q-j))`
      have hpow64 : (64 : ℚ) ^ (q + 1) = 64 * (64 : ℚ) ^ j * (64 : ℚ) ^ (q - j) := by
        rw [← pow_succ', ← pow_add, show j + 1 + (q - j) = q + 1 by omega]
      have hpowN : (BGS_N : ℚ) ^ (q + 1) = (BGS_N : ℚ) ^ (j + 1) * (BGS_N : ℚ) ^ (q - j) := by
        rw [← pow_add, show j + 1 + (q - j) = q + 1 by omega]
      have hNne : (BGS_N : ℚ) ^ (q - j) ≠ 0 := by unfold BGS_N; positivity
      have hN0 : (BGS_N : ℚ) ≠ 0 := by unfold BGS_N; norm_num
      rw [hpow64, hpowN]
      have hgen : ∀ (Sf Tf : Fin 64 → ({a // a ∈ A} → Fin 64) → ℚ),
          ((64 : ℚ) * 64 ^ j * 64 ^ (q - j) * ((BGS_N : ℚ) ^ (j + 1) * (BGS_N : ℚ) ^ (q - j)))⁻¹ *
            ((BGS_N : ℚ) ^ (q - j) * ∑ i, ∑ lA, Sf i lA * Tf i lA) =
          (64 : ℚ)⁻¹ * (((64 : ℚ) ^ j)⁻¹ * ∑ i, ∑ lA,
            ((BGS_N : ℚ) ^ (j + 1))⁻¹ * Sf i lA * (((64 : ℚ) ^ (q - j))⁻¹ * Tf i lA)) := by
        intro Sf Tf
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        field_simp
      exact hgen _ _
    rw [hlhsAvg]
    -- Bound each `tgtLeaf : Fin 64` term uniformly by `((clampedVec q (r + 1)).get (min j 7) : ℚ) / SCALE_160`!
    have hperTarget : ∀ tgtLeaf : Fin 64,
        ((64 : ℚ) ^ j)⁻¹ * ∑ lA : {a // a ∈ A} → Fin 64,
          (((BGS_N : ℚ) ^ (j + 1))⁻¹ *
            ∑ tgtRk : Fin BGS_N, ∑ rA : {a // a ∈ A} → Fin BGS_N,
              if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                  BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk) (lA a, bgsUnrank (rA a)) i
              then (1 : ℚ) else 0) *
          (((64 : ℚ) ^ (q - j))⁻¹ *
            ∑ lC : {a // a ∉ A} → Fin 64,
              vecQ ((Finset.univ.filter fun a : {a // a ∈ A} => lA a = tgtLeaf).card +
                    (Finset.univ.filter fun a : {a // a ∉ A} => lC a = tgtLeaf).card)) ≤
        (((clampedVec q (r + 1)).get (min j 7) : ℚ) / (SCALE_160 : ℚ)) := by
      intro tgtLeaf
      -- Evaluate the `lC` factor as `average (1 / 64) (q - j) (fun e => vecQ (v + e))`
      have hlC_eq : ∀ v : Nat,
          ((64 : ℚ) ^ (q - j))⁻¹ *
            (∑ lC : {a // a ∉ A} → Fin 64,
              vecQ (v + (Finset.univ.filter fun a : {a // a ∉ A} => lC a = tgtLeaf).card)) =
          average (1 / 64) (q - j) (fun e => vecQ (v + e)) := by
        intro v
        have h := sum_leaves_card_eq_average (ι := {a // a ∉ A}) tgtLeaf (fun e => vecQ (v + e))
        rwa [hcardC] at h
      simp_rw [hlC_eq]
      -- Group `lA` by `V = {a : {a // a ∈ A} | lA a = tgtLeaf}` via fiberwise sum over `Finset {a // a ∈ A}`
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun lA : {a // a ∈ A} → Fin 64 => Finset.univ.filter fun a => lA a = tgtLeaf)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      -- Also group `V` by `v = V.card ∈ 0..j`
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun V : Finset {a // a ∈ A} => V.card)
        (t := Finset.range (j + 1))
        (fun V _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa [hcardA] using Finset.card_le_univ V)))]
      -- Case split: `j ≤ 6` vs `7 ≤ j`!
      by_cases hj6 : j ≤ 6
      · -- Case `1 ≤ j ≤ 6`: use `localCover_sum_eq_ieLocalSum` and `BgsLocal.ieLocalSum_div_le_fUb160`!
        have hminJ : min j 7 = j := by omega
        rw [hminJ, clampedVec, clampedStep_get_eq q j hj1 hj6 vec]
        -- Drop `v = 0` (local prob = 0 because `i = 6` requires `lA a = tgtLeaf`!)
        rw [Finset.sum_range_succ']
        have hv0 : (∑ V ∈ Finset.univ.filter (fun V : Finset {a // a ∈ A} => V.card = 0),
            ∑ lA ∈ Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 64 =>
                Finset.univ.filter (fun a => lA a = tgtLeaf) = V),
              (((BGS_N : ℚ) ^ (j + 1))⁻¹ *
                ∑ tgtRk : Fin BGS_N, ∑ rA : {a // a ∈ A} → Fin BGS_N,
                  if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                      BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk) (lA a, bgsUnrank (rA a)) i
                  then (1 : ℚ) else 0) *
              average (1 / 64) (q - j) (fun e => vecQ ((Finset.univ.filter fun a => lA a = tgtLeaf).card + e))) = 0 := by
          apply Finset.sum_eq_zero; intro V hV
          have hV0 : V = ∅ := Finset.card_eq_zero.mp (Finset.mem_filter.mp hV).2
          apply Finset.sum_eq_zero; intro lA hlA
          have hlV : (Finset.univ.filter fun a => lA a = tgtLeaf) = ∅ := (Finset.mem_filter.mp hlA).2.trans hV0
          have hsum0 : (∑ tgtRk : Fin BGS_N, ∑ rA : {a // a ∈ A} → Fin BGS_N,
              if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                  BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk) (lA a, bgsUnrank (rA a)) i
              then (1 : ℚ) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro tgtRk _; apply Finset.sum_eq_zero; intro rA _
            apply if_neg; intro hcov
            rcases hcov ⟨6, by decide⟩ with ⟨a, hc6⟩
            unfold BgsLocal.priorCoversReq at hc6
            simp only [lt_self_iff_false, ↓reduceDIte] at hc6
            have : a ∈ (∅ : Finset {a // a ∈ A}) := hlV ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc6.1⟩
            exact Finset.notMem_empty a this
          rw [hsum0, mul_zero, zero_mul]
        rw [hv0, add_zero, Finset.mul_sum]
        have hS : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160 BgsLocal.SCALE_160; positivity
        have hstepV : ∀ v ∈ Finset.range j,
            ((64 : ℚ) ^ j)⁻¹ *
              (∑ V ∈ Finset.univ.filter (fun V : Finset {a // a ∈ A} => V.card = v + 1),
                ∑ lA ∈ Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 64 =>
                    Finset.univ.filter (fun a => lA a = tgtLeaf) = V),
                  (((BGS_N : ℚ) ^ (j + 1))⁻¹ *
                    ∑ tgtRk : Fin BGS_N, ∑ rA : {a // a ∈ A} → Fin BGS_N,
                      if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                          BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk) (lA a, bgsUnrank (rA a)) i
                      then (1 : ℚ) else 0) *
                  average (1 / 64) (q - j) (fun e => vecQ ((Finset.univ.filter fun a => lA a = tgtLeaf).card + e))) ≤
            ((wfEntry j (v + 1) : ℚ) / (SCALE_160 : ℚ)) *
              ((expShifted (binomRowUb (q - j)) vec (v + 1) : ℚ) / (SCALE_160 : ℚ)) := by
          intro v hv
          have hvj : v + 1 ≤ j := Finset.mem_range.mp hv
          have havgUb : average (1 / 64) (q - j) (fun e => vecQ ((v + 1) + e)) ≤
              (expShifted (binomRowUb (q - j)) vec (v + 1) : ℚ) / (SCALE_160 : ℚ) :=
            average_clamped_le (q - j) (v + 1) (by omega) vec (fun e => vecQ ((v + 1) + e)) (fun _ _ => le_rfl)
          have havgNn : 0 ≤ average (1 / 64) (q - j) (fun e => vecQ ((v + 1) + e)) :=
            average_nonneg (by norm_num) (by norm_num) _ (fun e => hvecQ_nn _)
          -- For each fixed `V` of size `v + 1`, the inner sum over `lA` with hit set `V` equals `localCover`!
          have hperV : ∀ V ∈ Finset.univ.filter (fun V : Finset {a // a ∈ A} => V.card = v + 1),
              (∑ lA ∈ Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 64 =>
                  Finset.univ.filter (fun a => lA a = tgtLeaf) = V),
                (((BGS_N : ℚ) ^ (j + 1))⁻¹ *
                  ∑ tgtRk : Fin BGS_N, ∑ rA : {a // a ∈ A} → Fin BGS_N,
                    if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                        BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk) (lA a, bgsUnrank (rA a)) i
                    then (1 : ℚ) else 0) *
                average (1 / 64) (q - j) (fun e => vecQ ((Finset.univ.filter fun a => lA a = tgtLeaf).card + e))) ≤
              (63 : ℚ) ^ (j - (v + 1)) * ((BgsLocal.fUb160 j (v + 1) : ℚ) / (SCALE_160 : ℚ)) *
                average (1 / 64) (q - j) (fun e => vecQ ((v + 1) + e)) := by
            intro V hV
            have hVcard : V.card = v + 1 := (Finset.mem_filter.mp hV).2
            have hpull :
                (∑ lA ∈ Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 64 =>
                    Finset.univ.filter (fun a => lA a = tgtLeaf) = V),
                  (((BGS_N : ℚ) ^ (j + 1))⁻¹ *
                    ∑ tgtRk : Fin BGS_N, ∑ rA : {a // a ∈ A} → Fin BGS_N,
                      if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                          BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk) (lA a, bgsUnrank (rA a)) i
                      then (1 : ℚ) else 0) *
                  average (1 / 64) (q - j) (fun e => vecQ ((Finset.univ.filter fun a => lA a = tgtLeaf).card + e))) =
                (((BGS_N : ℚ) ^ (j + 1))⁻¹ *
                  ∑ lA ∈ Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 64 =>
                      Finset.univ.filter (fun a => lA a = tgtLeaf) = V),
                    ∑ tgtRk : Fin BGS_N, ∑ rA : {a // a ∈ A} → Fin BGS_N,
                      if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                          BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk) (lA a, bgsUnrank (rA a)) i
                      then (1 : ℚ) else 0) *
                average (1 / 64) (q - j) (fun e => vecQ ((v + 1) + e)) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro lA hlA
              rw [(Finset.mem_filter.mp hlA).2, hVcard]
            rw [hpull]
            apply mul_le_mul_of_nonneg_right _ havgNn
            -- Biject `{lA | hitSet lA = V}` with `({a // a ∈ A \ V'} → otherLeaves tgtLeaf)` where `V' = V.map val`
            let V' : Finset (Fin q) := V.image Subtype.val
            have hV'A : V' ⊆ A := by
              intro x hx; rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; exact a.2
            have hV'card : V'.card = v + 1 := by
              rw [Finset.card_image_of_injective _ Subtype.val_injective, hVcard]
            let eLA : {lA : {a // a ∈ A} → Fin 64 // Finset.univ.filter (fun a => lA a = tgtLeaf) = V} ≃
                ({a // a ∈ A \ V'} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgtLeaf}) := {
              toFun := fun lA a => ⟨lA.1 ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩,
                Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_sdiff.mp a.2).2 (Finset.mem_image.mpr
                  ⟨⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩, by rw [← lA.2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩, rfl⟩),
                  Finset.mem_univ _⟩⟩
              invFun := fun off => ⟨fun a =>
                if h : a ∈ V then tgtLeaf
                else (off ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, fun hm => by
                  rcases Finset.mem_image.mp hm with ⟨b, hb, hba⟩
                  exact h (Subtype.ext hba ▸ hb)⟩⟩).1, by
                ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases ha : a ∈ V
                · simp [ha]
                · simp only [ha, ↓reduceDIte]
                  exact ⟨fun heq => absurd heq (Finset.mem_erase.mp (off _).2).1, False.elim⟩⟩
              left_inv := fun lA => by
                apply Subtype.ext; funext a; dsimp only
                by_cases ha : a ∈ V
                · simp only [ha, ↓reduceDIte]; rw [← lA.2] at ha; exact (Finset.mem_filter.mp ha).2.symm
                · simp [ha]
              right_inv := fun off => by
                funext a; apply Subtype.ext; dsimp only
                have hn : (⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩ : {x // x ∈ A}) ∉ V := fun hm =>
                  (Finset.mem_sdiff.mp a.2).2 (Finset.mem_image.mpr ⟨_, hm, rfl⟩)
                simp [hn]
            }
            have hsV : ∀ off (a : {a // a ∈ A}), a ∈ V → (eLA.symm off).1 a = tgtLeaf := by
              intro off a ha
              show (if h : a ∈ V then tgtLeaf else _) = tgtLeaf
              rw [dif_pos ha]
            have hsO : ∀ off (a : {a // a ∈ A}) (hm : a.1 ∈ A \ V'), a ∉ V →
                (eLA.symm off).1 a = (off ⟨a.1, hm⟩).1 := by
              intro off a hm ha
              show (if h : a ∈ V then tgtLeaf else _) = _
              rw [dif_neg ha]
            by_cases hv3 : v + 1 ≤ 3
            · -- Exact IE via `localCover_sum_eq_ieLocalSum` + `BgsLocal.ieLocalSum_div_le_fUb160`!
              have hie := localCover_sum_eq_ieLocalSum tgtLeaf A V' hV'A
              have hsumEq :
                  (∑ lA ∈ Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 64 =>
                      Finset.univ.filter (fun a => lA a = tgtLeaf) = V),
                    ∑ tgtRk : Fin BGS_N, ∑ rA : {a // a ∈ A} → Fin BGS_N,
                      if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                          BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk) (lA a, bgsUnrank (rA a)) i
                      then (1 : ℚ) else 0) =
                  (BgsLocal.ieLocalSum j (v + 1) : ℚ) := by
                have hQ : (BgsLocal.ieLocalSum j (v + 1) : ℚ) =
                    ((∑ tgtRk : Fin BGS_N,
                      ∑ rA : {a // a ∈ A} → Fin BGS_N,
                      ∑ off : {a // a ∈ A \ V'} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgtLeaf},
                        if ∀ i : Fin 7,
                          (∃ a : {a // a ∈ V'}, BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk)
                              (tgtLeaf, bgsUnrank (rA ⟨a.1, hV'A a.2⟩)) i) ∨
                          (∃ a : {a // a ∈ A \ V'}, BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk)
                              ((off a).1, bgsUnrank (rA ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩)) i)
                        then (1 : Nat) else 0 : Nat) : ℚ) := by
                  rw [show j = A.card from rfl, ← hV'card, ← hie]; exact Int.cast_natCast _
                rw [hQ]
                push_cast
                rw [← Finset.sum_attach (Finset.univ.filter fun lA : {a // a ∈ A} → Fin 64 =>
                      Finset.univ.filter (fun a => lA a = tgtLeaf) = V)]
                have hsubSum : (∑ lA ∈ (Finset.univ.filter fun lA : {a // a ∈ A} → Fin 64 =>
                      Finset.univ.filter (fun a => lA a = tgtLeaf) = V).attach,
                    ∑ tgtRk : Fin BGS_N, ∑ rA : {a // a ∈ A} → Fin BGS_N,
                      if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                          BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk) (lA.1 a, bgsUnrank (rA a)) i
                      then (1 : ℚ) else 0) =
                    ∑ lA : {lA : {a // a ∈ A} → Fin 64 // Finset.univ.filter (fun a => lA a = tgtLeaf) = V},
                      ∑ tgtRk : Fin BGS_N, ∑ rA : {a // a ∈ A} → Fin BGS_N,
                        if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                            BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk) (lA.1 a, bgsUnrank (rA a)) i
                        then (1 : ℚ) else 0 := by
                  refine Finset.sum_bij (fun x _ => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩)
                    (fun _ _ => Finset.mem_univ _)
                    (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
                    (fun y _ => ⟨⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩, Finset.mem_attach _ _, rfl⟩)
                    (fun _ _ => rfl)
                rw [hsubSum, ← Fintype.sum_equiv eLA.symm _ _ (fun _ => rfl)]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro tgtRk _
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro rA _
                apply Finset.sum_congr rfl; intro off _
                have hiff :
                    (∀ i : Fin 7, ∃ a : {a // a ∈ A},
                        BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk) ((eLA.symm off).1 a, bgsUnrank (rA a)) i) ↔
                    (∀ i : Fin 7,
                      (∃ a : {a // a ∈ V'}, BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk)
                          (tgtLeaf, bgsUnrank (rA ⟨a.1, hV'A a.2⟩)) i) ∨
                      (∃ a : {a // a ∈ A \ V'}, BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk)
                          ((off a).1, bgsUnrank (rA ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩)) i)) := by
                  apply forall_congr'; intro i
                  constructor
                  · rintro ⟨a, hc⟩
                    by_cases ha : a ∈ V
                    · left
                      refine ⟨⟨a.1, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩, ?_⟩
                      rw [hsV off a ha] at hc; exact hc
                    · right
                      have haS : a.1 ∈ A \ V' := Finset.mem_sdiff.mpr ⟨a.2, fun hm => by
                        rcases Finset.mem_image.mp hm with ⟨b, hb, hba⟩
                        exact ha (Subtype.ext hba ▸ hb)⟩
                      refine ⟨⟨a.1, haS⟩, ?_⟩
                      rw [hsO off a haS ha] at hc; exact hc
                  · rintro (⟨a, hc⟩ | ⟨a, hc⟩)
                    · rcases Finset.mem_image.mp a.2 with ⟨b, hbV, hba⟩
                      refine ⟨b, ?_⟩
                      have hbe : b = ⟨a.1, hV'A a.2⟩ := Subtype.ext hba
                      rw [hsV off b hbV, hbe]; exact hc
                    · have hn : (⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩ : {x // x ∈ A}) ∉ V := fun hm =>
                        (Finset.mem_sdiff.mp a.2).2 (Finset.mem_image.mpr ⟨_, hm, rfl⟩)
                      refine ⟨⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩, ?_⟩
                      rw [hsO off _ a.2 hn]; exact hc
                split_ifs with hc1 hc2 hc2
                · rfl
                · exact absurd (hiff.mp hc1) hc2
                · exact absurd (hiff.mpr hc2) hc1
                · rfl
              rw [hsumEq]
              have hdiv := BgsLocal.ieLocalSum_div_le_fUb160 j (v + 1) hj1 hj6 (by omega) hv3 hvj
              have hpos : (0 : ℚ) < (BGS_N : ℚ) ^ (j + 1) * (63 : ℚ) ^ (j - (v + 1)) := by
                unfold BGS_N; positivity
              have hN_eq : (BgsLocal.BGS_N : ℚ) = (BGS_N : ℚ) := rfl
              have hS_eq : (BgsLocal.SCALE_160 : ℚ) = (SCALE_160 : ℚ) := rfl
              rw [hN_eq, hS_eq] at hdiv
              rw [div_le_iff₀ hpos] at hdiv
              have hNpos : (0 : ℚ) < (BGS_N : ℚ) ^ (j + 1) := by unfold BGS_N; positivity
              rw [inv_mul_eq_div, div_le_iff₀ hNpos]
              linarith
            · -- `v + 1 > 3`: `fUb160 j (v + 1) = SCALE_160`, so RHS is `63^(j - (v + 1))` — trivial indicator `≤ 1`!
              have hf1 : BgsLocal.fUb160 j (v + 1) = SCALE_160 := by
                have : v + 1 = 4 ∨ v + 1 = 5 ∨ v + 1 = 6 := by omega
                rcases this with h | h | h <;> rw [h] <;> interval_cases j <;> rfl
              rw [hf1, div_self (ne_of_gt hS), mul_one]
              have hind : ∀ lA : {a // a ∈ A} → Fin 64,
                  (∑ tgtRk : Fin BGS_N, ∑ rA : {a // a ∈ A} → Fin BGS_N,
                    if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                        BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk) (lA a, bgsUnrank (rA a)) i
                    then (1 : ℚ) else 0) ≤ (BGS_N : ℚ) ^ (j + 1) := by
                intro lA
                calc (∑ tgtRk : Fin BGS_N, ∑ rA : {a // a ∈ A} → Fin BGS_N,
                        if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                            BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk) (lA a, bgsUnrank (rA a)) i
                        then (1 : ℚ) else 0)
                    ≤ ∑ _tgtRk : Fin BGS_N, ∑ _rA : {a // a ∈ A} → Fin BGS_N, (1 : ℚ) :=
                      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
                  _ = (BGS_N : ℚ) ^ (j + 1) := by
                      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcardA,
                        nsmul_eq_mul, mul_one, Nat.cast_pow]; ring
              calc ((BGS_N : ℚ) ^ (j + 1))⁻¹ *
                    (∑ lA ∈ Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 64 =>
                        Finset.univ.filter (fun a => lA a = tgtLeaf) = V),
                      ∑ tgtRk : Fin BGS_N, ∑ rA : {a // a ∈ A} → Fin BGS_N,
                        if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                            BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk) (lA a, bgsUnrank (rA a)) i
                        then (1 : ℚ) else 0)
                  ≤ ((BGS_N : ℚ) ^ (j + 1))⁻¹ *
                    ∑ _lA ∈ Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 64 =>
                        Finset.univ.filter (fun a => lA a = tgtLeaf) = V), (BGS_N : ℚ) ^ (j + 1) :=
                    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun lA _ => hind lA) (by unfold BGS_N; positivity)
                _ = ((Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 64 =>
                        Finset.univ.filter (fun a => lA a = tgtLeaf) = V)).card : ℚ) := by
                    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm (((BGS_N : ℚ) ^ (j + 1))⁻¹),
                        mul_assoc, inv_mul_cancel₀ (by unfold BGS_N; positivity), mul_one]
                _ = (63 : ℚ) ^ (j - (v + 1)) := by
                    have hc : (Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 64 =>
                        Finset.univ.filter (fun a => lA a = tgtLeaf) = V)).card = 63 ^ (j - (v + 1)) := by
                      rw [← Fintype.card_subtype, Fintype.card_congr eLA, Fintype.card_fun,
                          Fintype.card_coe, Fintype.card_coe, BgsLocal.card_otherLeaves,
                          Finset.card_sdiff_of_subset hV'A, hV'card]
                    exact_mod_cast hc
          have hsumV := Finset.sum_le_sum hperV
          rw [Finset.sum_const, nsmul_eq_mul] at hsumV
          have hpowCard : (Finset.univ.filter (fun V : Finset {a // a ∈ A} => V.card = v + 1)).card =
              Nat.choose j (v + 1) := by
            rw [show (Finset.univ.filter fun V : Finset {a // a ∈ A} => V.card = v + 1) =
                Finset.powersetCard (v + 1) (Finset.univ : Finset {a // a ∈ A}) from by
              ext V; simp [Finset.mem_powersetCard]]
            rw [Finset.card_powersetCard, Finset.card_univ, hcardA]
          rw [hpowCard] at hsumV
          have h1 := mul_le_mul_of_nonneg_left hsumV (by positivity : (0 : ℚ) ≤ ((64 : ℚ) ^ j)⁻¹)
          refine h1.trans ?_
          have hbinom : ((64 : ℚ) ^ j)⁻¹ *
              ((Nat.choose j (v + 1) : ℚ) * ((63 : ℚ) ^ (j - (v + 1)) *
                ((BgsLocal.fUb160 j (v + 1) : ℚ) / (SCALE_160 : ℚ)) *
                average (1 / 64) (q - j) (fun e => vecQ ((v + 1) + e)))) =
              (binomPmf (1 / 64) j (v + 1) * ((BgsLocal.fUb160 j (v + 1) : ℚ) / (SCALE_160 : ℚ))) *
                average (1 / 64) (q - j) (fun e => vecQ ((v + 1) + e)) := by
            rw [binomPmf_1_64_eq j (v + 1) hvj]; push_cast; ring
          rw [hbinom]
          exact mul_le_mul (wfEntry_ge j (v + 1) (by omega)) havgUb havgNn
            (by unfold SCALE_160 BgsLocal.SCALE_160; positivity)
        refine (Finset.sum_le_sum hstepV).trans ?_
        have hcomb :
            (∑ v ∈ Finset.range j,
              ((wfEntry j (v + 1) : ℚ) / (SCALE_160 : ℚ)) *
                ((expShifted (binomRowUb (q - j)) vec (v + 1) : ℚ) / (SCALE_160 : ℚ))) =
            (((∑ v ∈ Finset.range j, wfEntry j (v + 1) * expShifted (binomRowUb (q - j)) vec (v + 1) : Nat) : ℚ) /
              (SCALE_160 : ℚ)) / (SCALE_160 : ℚ) := by
          rw [Nat.cast_sum, Finset.sum_div, Finset.sum_div]
          apply Finset.sum_congr rfl; intro v _; rw [Nat.cast_mul]; ring
        rw [hcomb]
        exact div_le_div_of_nonneg_right (divCeil_scale_spec _) (le_of_lt hS)
      · -- Case `7 ≤ j ≤ q`: bound local probability by `1` and use `average_add_n` + `average_clamped_le q 0`!
        have hmin7 : min j 7 = 7 := by omega
        rw [hmin7]
        have hr0 : (clampedVec q (r + 1)).get 7 = expShifted (binomRowUb q) vec 0 := by
          rw [clampedVec, vec8_get_7, clampedStepWin_v7,
              show (win7Iter q).2.r0 = binomRowUb q from (win7Iter_spec q).2 0 (by decide)]
        rw [hr0]
        -- Undo the fiberwise grouping on `lA` and bound the inner indicator probability by `1`
        have hundo :
            ((64 : ℚ) ^ j)⁻¹ *
              (∑ v ∈ Finset.range (j + 1),
                ∑ V ∈ Finset.univ.filter (fun V : Finset {a // a ∈ A} => V.card = v),
                  ∑ lA ∈ Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 64 =>
                      Finset.univ.filter (fun a => lA a = tgtLeaf) = V),
                    (((BGS_N : ℚ) ^ (j + 1))⁻¹ *
                      ∑ tgtRk : Fin BGS_N, ∑ rA : {a // a ∈ A} → Fin BGS_N,
                        if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                            BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk) (lA a, bgsUnrank (rA a)) i
                        then (1 : ℚ) else 0) *
                    average (1 / 64) (q - j) (fun e => vecQ ((Finset.univ.filter fun a => lA a = tgtLeaf).card + e))) =
            ((64 : ℚ) ^ j)⁻¹ *
              ∑ lA : {a // a ∈ A} → Fin 64,
                (((BGS_N : ℚ) ^ (j + 1))⁻¹ *
                  ∑ tgtRk : Fin BGS_N, ∑ rA : {a // a ∈ A} → Fin BGS_N,
                    if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                        BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk) (lA a, bgsUnrank (rA a)) i
                    then (1 : ℚ) else 0) *
                average (1 / 64) (q - j) (fun e => vecQ ((Finset.univ.filter fun a => lA a = tgtLeaf).card + e)) := by
          congr 1
          rw [Finset.sum_fiberwise_of_maps_to
            (g := fun V : Finset {a // a ∈ A} => V.card)
            (t := Finset.range (j + 1))
            (fun V _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa [hcardA] using Finset.card_le_univ V)))]
          exact Finset.sum_fiberwise_of_maps_to
            (g := fun lA : {a // a ∈ A} → Fin 64 => Finset.univ.filter fun a => lA a = tgtLeaf)
            (t := Finset.univ) (fun _ _ => Finset.mem_univ _) _
        rw [hundo]
        have hle1 : ∀ lA : {a // a ∈ A} → Fin 64,
            (((BGS_N : ℚ) ^ (j + 1))⁻¹ *
              ∑ tgtRk : Fin BGS_N, ∑ rA : {a // a ∈ A} → Fin BGS_N,
                if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                    BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk) (lA a, bgsUnrank (rA a)) i
                then (1 : ℚ) else 0) ≤ 1 := by
          intro lA
          have hNpos : (0 : ℚ) < (BGS_N : ℚ) ^ (j + 1) := by unfold BGS_N; positivity
          rw [inv_mul_eq_div, div_le_one hNpos]
          calc (∑ tgtRk : Fin BGS_N, ∑ rA : {a // a ∈ A} → Fin BGS_N,
                  if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                      BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk) (lA a, bgsUnrank (rA a)) i
                  then (1 : ℚ) else 0)
              ≤ ∑ _tgtRk : Fin BGS_N, ∑ _rA : {a // a ∈ A} → Fin BGS_N, (1 : ℚ) :=
                Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
            _ = (BGS_N : ℚ) ^ (j + 1) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcardA,
                        nsmul_eq_mul, mul_one, Nat.cast_pow]; ring
        have hstep7 :
            ((64 : ℚ) ^ j)⁻¹ *
              (∑ lA : {a // a ∈ A} → Fin 64,
                (((BGS_N : ℚ) ^ (j + 1))⁻¹ *
                  ∑ tgtRk : Fin BGS_N, ∑ rA : {a // a ∈ A} → Fin BGS_N,
                    if ∀ i : Fin 7, ∃ a : {a // a ∈ A},
                        BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank tgtRk) (lA a, bgsUnrank (rA a)) i
                    then (1 : ℚ) else 0) *
                average (1 / 64) (q - j) (fun e => vecQ ((Finset.univ.filter fun a => lA a = tgtLeaf).card + e))) ≤
            ((64 : ℚ) ^ j)⁻¹ *
              ∑ lA : {a // a ∈ A} → Fin 64,
                average (1 / 64) (q - j) (fun e => vecQ ((Finset.univ.filter fun a => lA a = tgtLeaf).card + e)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum; intro lA _
          simpa using mul_le_mul_of_nonneg_right (hle1 lA)
            (average_nonneg (by norm_num) (by norm_num) _ (fun e => hvecQ_nn _))
        refine hstep7.trans ?_
        have hlA_avg := sum_leaves_card_eq_average (ι := {a // a ∈ A}) tgtLeaf
          (fun v => average (1 / 64) (q - j) (fun e => vecQ (v + e)))
        rw [hcardA] at hlA_avg
        rw [hlA_avg, average_add_n, show j + (q - j) = q by omega]
        exact average_clamped_le q 0 (by decide) vec vecQ (fun k _ => by simp [vecQ])
    have hsumT := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hperTarget t)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsumT
    calc ((64 : ℚ))⁻¹ * _ ≤ ((64 : ℚ))⁻¹ * ((64 : ℚ) * (((clampedVec q (r + 1)).get (min j 7) : ℚ) / (SCALE_160 : ℚ))) :=
          mul_le_mul_of_nonneg_left hsumT (by norm_num)
      _ = ((clampedVec q (r + 1)).get (min j 7) : ℚ) / (SCALE_160 : ℚ) := by ring

/-- Exact coverage probability for `q` colliding priors at the same `pos : BitVec 37`. -/
noncomputable def exactBgsCover (q : Nat) : ENNReal :=
  expectedValue (sampleVec sampleBgsBody q) (fun priors =>
    expectedValue sampleBgsBody (fun tgt =>
      if ∀ s : Fin BGS_R, ∀ i : Fin 7, ∃ a : Fin q,
          (if hs : s.val = 0 then (priors a).1 = tgt.1
           else (priors a).2.1 ⟨s.val - 1, by omega⟩ = tgt.2.1 ⟨s.val - 1, by omega⟩) ∧
          BgsLocal.priorCoversReq (tgt.2.1 s, bgsUnrank (tgt.2.2 s))
            ((priors a).2.1 s, bgsUnrank ((priors a).2.2 s)) i
      then (1 : ENNReal) else 0))

private theorem exactBgsCover_le_one (q : Nat) : exactBgsCover q ≤ 1 := by
  unfold exactBgsCover
  calc expectedValue (sampleVec sampleBgsBody q) (fun priors =>
          expectedValue sampleBgsBody (fun tgt => _))
      ≤ expectedValue (sampleVec sampleBgsBody q) (fun _ =>
          expectedValue sampleBgsBody (fun _ => (1 : ENNReal))) := by
        apply expectedValue_mono; intro _; apply expectedValue_mono; intro _
        split_ifs <;> simp
    _ = 1 := by simp [expectedValue_const]

private theorem exactBgsCover_zero : exactBgsCover 0 = 0 := by
  unfold exactBgsCover
  have h0 : ∀ (priors : Fin 0 → BgsBody) (tgt : BgsBody),
      (if ∀ s : Fin BGS_R, ∀ i : Fin 7, ∃ a : Fin 0,
          (if hs : s.val = 0 then (priors a).1 = tgt.1
           else (priors a).2.1 ⟨s.val - 1, by omega⟩ = tgt.2.1 ⟨s.val - 1, by omega⟩) ∧
          BgsLocal.priorCoversReq (tgt.2.1 s, bgsUnrank (tgt.2.2 s))
            ((priors a).2.1 s, bgsUnrank ((priors a).2.2 s)) i
       then (1 : ENNReal) else 0) = 0 := by
    intro priors tgt; apply if_neg; intro h
    rcases h ⟨0, by decide⟩ 0 with ⟨a, _⟩; exact Fin.elim0 a
  simp_rw [h0]
  simp [expectedValue_const]

private theorem exactBgsCover_mono (q : Nat) : exactBgsCover q ≤ exactBgsCover (q + 1) := by
  unfold exactBgsCover
  simp only [sampleVec, expectedValue_bind, expectedValue_pure]
  have hinner : ∀ (x : BgsBody) (xs : Fin q → BgsBody),
      expectedValue sampleBgsBody (fun tgt =>
        if ∀ s : Fin BGS_R, ∀ i : Fin 7, ∃ a : Fin q,
            (if hs : s.val = 0 then (xs a).1 = tgt.1
             else (xs a).2.1 ⟨s.val - 1, by omega⟩ = tgt.2.1 ⟨s.val - 1, by omega⟩) ∧
            BgsLocal.priorCoversReq (tgt.2.1 s, bgsUnrank (tgt.2.2 s))
              ((xs a).2.1 s, bgsUnrank ((xs a).2.2 s)) i
        then (1 : ENNReal) else 0) ≤
      expectedValue sampleBgsBody (fun tgt =>
        if ∀ s : Fin BGS_R, ∀ i : Fin 7, ∃ a : Fin (q + 1),
            (if hs : s.val = 0 then ((Fin.cons x xs : Fin (q + 1) → BgsBody) a).1 = tgt.1
             else ((Fin.cons x xs : Fin (q + 1) → BgsBody) a).2.1 ⟨s.val - 1, by omega⟩ = tgt.2.1 ⟨s.val - 1, by omega⟩) ∧
            BgsLocal.priorCoversReq (tgt.2.1 s, bgsUnrank (tgt.2.2 s))
              (((Fin.cons x xs : Fin (q + 1) → BgsBody) a).2.1 s, bgsUnrank (((Fin.cons x xs : Fin (q + 1) → BgsBody) a).2.2 s)) i
        then (1 : ENNReal) else 0) := by
    intro x xs
    apply expectedValue_mono; intro tgt
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2; intro s i
      rcases h1 s i with ⟨a, ha⟩
      exact ⟨a.succ, by simpa using ha⟩
    · exact zero_le
    · exact le_rfl
  refine le_trans (le_of_eq (expectedValue_const (mx := sampleBgsBody) (by simp) _).symm) ?_
  exact expectedValue_mono _ fun x => expectedValue_mono _ fun xs => hinner x xs

/-- Exact equality between `r`-layer matrix-form coverage and recursive `exactLayerCover`. -/
private theorem exactLayerCover_eq_matrix (q : Nat) :
    ∀ (r : Nat) (A : Finset (Fin q)),
      exactLayerCover q r A =
        expectedValue (sampleVec sampleLeafRank r) (fun tgtL =>
          expectedValue (sampleVec (sampleVec sampleLeafRank q) r) (fun priL =>
            if ∀ s : Fin r, ∀ i : Fin 7, ∃ a : Fin q,
                (if _hs : s.val = 0 then a ∈ A
                 else (priL ⟨s.val - 1, by omega⟩ a).1 = (tgtL ⟨s.val - 1, by omega⟩).1) ∧
                BgsLocal.priorCoversReq ((tgtL s).1, bgsUnrank (tgtL s).2)
                  ((priL s a).1, bgsUnrank (priL s a).2) i
            then (1 : ENNReal) else 0)) := by
  intro r
  induction r with
  | zero =>
    intro A
    simp [exactLayerCover, sampleVec, expectedValue_pure]
  | succ r ih =>
    intro A
    unfold exactLayerCover
    simp only [sampleVec, expectedValue_bind, expectedValue_pure]
    apply expectedValue_congr_fun; intro tgt0
    rw [expectedValue_comm' (sampleVec sampleLeafRank r) (sampleVec sampleLeafRank q)]
    apply expectedValue_congr_fun; intro pri0
    have hsplit : ∀ (tgtRest : Fin r → LeafRank) (priRest : Fin r → Fin q → LeafRank),
        (if ∀ s : Fin (r + 1), ∀ i : Fin 7, ∃ a : Fin q,
            (if hs : s.val = 0 then a ∈ A
             else ((Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) ⟨s.val - 1, by omega⟩ a).1 = ((Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank) ⟨s.val - 1, by omega⟩).1) ∧
            BgsLocal.priorCoversReq (((Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank) s).1, bgsUnrank ((Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank) s).2)
              (((Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s a).1, bgsUnrank ((Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s a).2) i
         then (1 : ENNReal) else 0) =
        if ∀ i : Fin 7, ∃ a ∈ A,
            BgsLocal.priorCoversReq (tgt0.1, bgsUnrank tgt0.2) ((pri0 a).1, bgsUnrank (pri0 a).2) i
        then (if ∀ s : Fin r, ∀ i : Fin 7, ∃ a : Fin q,
            (if hs : s.val = 0 then a ∈ Finset.univ.filter (fun a => (pri0 a).1 = tgt0.1)
             else (priRest ⟨s.val - 1, by omega⟩ a).1 = (tgtRest ⟨s.val - 1, by omega⟩).1) ∧
            BgsLocal.priorCoversReq ((tgtRest s).1, bgsUnrank (tgtRest s).2)
              ((priRest s a).1, bgsUnrank (priRest s a).2) i
            then (1 : ENNReal) else 0)
        else 0 := by
      intro tgtRest priRest
      have hiff :
          (∀ s : Fin (r + 1), ∀ i : Fin 7, ∃ a : Fin q,
              (if hs : s.val = 0 then a ∈ A
               else ((Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) ⟨s.val - 1, by omega⟩ a).1 = ((Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank) ⟨s.val - 1, by omega⟩).1) ∧
              BgsLocal.priorCoversReq (((Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank) s).1, bgsUnrank ((Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank) s).2)
                (((Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s a).1, bgsUnrank ((Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s a).2) i) ↔
          ((∀ i : Fin 7, ∃ a ∈ A,
              BgsLocal.priorCoversReq (tgt0.1, bgsUnrank tgt0.2) ((pri0 a).1, bgsUnrank (pri0 a).2) i) ∧
           (∀ s : Fin r, ∀ i : Fin 7, ∃ a : Fin q,
              (if hs : s.val = 0 then a ∈ Finset.univ.filter (fun a => (pri0 a).1 = tgt0.1)
               else (priRest ⟨s.val - 1, by omega⟩ a).1 = (tgtRest ⟨s.val - 1, by omega⟩).1) ∧
              BgsLocal.priorCoversReq ((tgtRest s).1, bgsUnrank (tgtRest s).2)
                ((priRest s a).1, bgsUnrank (priRest s a).2) i)) := by
        constructor
        · intro h
          refine ⟨fun i => by rcases h 0 i with ⟨a, ha, hc⟩; exact ⟨a, by simpa using ha, by simpa using hc⟩,
                  fun s i => ?_⟩
          rcases h s.succ i with ⟨a, ha, hc⟩
          refine ⟨a, ?_, by simpa using hc⟩
          rw [dif_neg (show (s.succ : Fin (r + 1)).val ≠ 0 from Nat.succ_ne_zero _)] at ha
          by_cases hs0 : s.val = 0
          · rw [dif_pos hs0, Finset.mem_filter]
            have h0 : (⟨s.succ.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.succ.isLt⟩ : Fin (r + 1)) = 0 :=
              Fin.ext (by simp [hs0])
            rw [h0, Fin.cons_zero, Fin.cons_zero] at ha
            exact ⟨Finset.mem_univ _, ha⟩
          · rw [dif_neg hs0]
            have hsucc : (⟨s.succ.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.succ.isLt⟩ : Fin (r + 1)) =
                Fin.succ ⟨s.val - 1, by omega⟩ := Fin.ext (by simp; omega)
            rw [hsucc, Fin.cons_succ, Fin.cons_succ] at ha
            exact ha
        · rintro ⟨h0, hrest⟩ s i
          refine Fin.cases ?_ (fun s' => ?_) s
          · rcases h0 i with ⟨a, ha, hc⟩; exact ⟨a, by simpa using ha, by simpa using hc⟩
          · rcases hrest s' i with ⟨a, ha, hc⟩
            refine ⟨a, ?_, by simpa using hc⟩
            rw [dif_neg (show (s'.succ : Fin (r + 1)).val ≠ 0 from Nat.succ_ne_zero _)]
            by_cases hs0 : s'.val = 0
            · rw [dif_pos hs0, Finset.mem_filter] at ha
              have hz : (⟨s'.succ.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s'.succ.isLt⟩ : Fin (r + 1)) = 0 :=
                Fin.ext (by simp [hs0])
              rw [hz, Fin.cons_zero, Fin.cons_zero]
              exact ha.2
            · rw [dif_neg hs0] at ha
              have hsucc : (⟨s'.succ.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s'.succ.isLt⟩ : Fin (r + 1)) =
                  Fin.succ ⟨s'.val - 1, by omega⟩ := Fin.ext (by simp; omega)
              rw [hsucc, Fin.cons_succ, Fin.cons_succ]
              exact ha
      by_cases h1 : ∀ i : Fin 7, ∃ a ∈ A,
          BgsLocal.priorCoversReq (tgt0.1, bgsUnrank tgt0.2) ((pri0 a).1, bgsUnrank (pri0 a).2) i
      · rw [if_pos h1]
        split_ifs with hL h2 h2
        · rfl
        · exact absurd (hiff.mp hL).2 h2
        · exact absurd (hiff.mpr ⟨h1, h2⟩) hL
        · rfl
      · simp only [h1, ↓reduceIte, hiff, false_and]
    by_cases hcov0 : ∀ i : Fin 7, ∃ a ∈ A,
        BgsLocal.priorCoversReq (tgt0.1, bgsUnrank tgt0.2) ((pri0 a).1, bgsUnrank (pri0 a).2) i
    · rw [if_pos hcov0, ih]
      apply expectedValue_congr_fun; intro tgtRest
      apply expectedValue_congr_fun; intro priRest
      rw [hsplit, if_pos hcov0]
    · rw [if_neg hcov0]
      have hz : ∀ tgtRest : Fin r → LeafRank,
          expectedValue (sampleVec (sampleVec sampleLeafRank q) r) (fun priRest =>
            if ∀ s : Fin (r + 1), ∀ i : Fin 7, ∃ a : Fin q,
                (if hs : s.val = 0 then a ∈ A
                 else ((Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) ⟨s.val - 1, by omega⟩ a).1 = ((Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank) ⟨s.val - 1, by omega⟩).1) ∧
                BgsLocal.priorCoversReq (((Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank) s).1, bgsUnrank ((Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank) s).2)
                  (((Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s a).1, bgsUnrank ((Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s a).2) i
            then (1 : ENNReal) else 0) = 0 := by
        intro tgtRest
        simp_rw [hsplit tgtRest, if_neg hcov0]
        exact expectedValue_const (by simp) 0
      simp_rw [hz]
      exact (expectedValue_const (by simp) 0).symm

/-- Bridge `exactBgsCover q` to `exactLayerCover q BGS_R` averaged over the `uIdx` layer! -/
private theorem exactBgsCover_eq_uIdx_avg (q : Nat) :
    exactBgsCover q =
      expectedValue ($ᵗ Fin BGS_O : ProbComp (Fin BGS_O)) (fun uTgt =>
        expectedValue (sampleVec ($ᵗ Fin BGS_O : ProbComp (Fin BGS_O)) q) (fun uPri =>
          exactLayerCover q BGS_R (Finset.univ.filter fun a => uPri a = uTgt))) := by
  simp_rw [exactLayerCover_eq_matrix]
  -- Both sides are exact uniform expectations over isomorphic finite product spaces!
  let eBody : BgsBody ≃ Fin BGS_O × (Fin BGS_R → LeafRank) := {
    toFun := fun b => (b.1, fun s => (b.2.1 s, b.2.2 s))
    invFun := fun p => (p.1, fun s => (p.2 s).1, fun s => (p.2 s).2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  let eAll : (Fin q → BgsBody) × BgsBody ≃
      ((Fin BGS_O × (Fin q → Fin BGS_O)) × (Fin BGS_R → LeafRank)) × (Fin BGS_R → Fin q → LeafRank) := {
    toFun := fun p =>
      (((p.2.1, fun a => (p.1 a).1), fun s => (p.2.2.1 s, p.2.2.2 s)),
       fun s a => ((p.1 a).2.1 s, (p.1 a).2.2 s))
    invFun := fun x =>
      (fun a => (x.1.1.2 a, fun s => (x.2 s a).1, fun s => (x.2 s a).2),
       (x.1.1.1, fun s => (x.1.2 s).1, fun s => (x.1.2 s).2))
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  unfold exactBgsCover
  simp only [expectedValue_def, tsum_fintype, probOutput_sampleVec, probOutput_sampleBgsBody,
    probOutput_sampleLeafRank, probOutput_uniformSample, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ]
  simp_rw [← Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  -- Match the uniform constant factors on LHS and RHS
  have hconst :
      (((2 ^ 54 : ENNReal) * (BGS_N : ENNReal) ^ 8)⁻¹) ^ q *
        ((2 ^ 54 : ENNReal) * (BGS_N : ENNReal) ^ 8)⁻¹ =
      (BGS_O : ENNReal)⁻¹ *
        (((BGS_O : ENNReal)⁻¹) ^ q *
          ((((64 : ENNReal) * (BGS_N : ENNReal))⁻¹) ^ BGS_R *
            ((((64 : ENNReal) * (BGS_N : ENNReal))⁻¹) ^ q) ^ BGS_R)) := by
    have hO : (BGS_O : ENNReal) = 2 ^ 6 := by unfold BGS_O; norm_num
    have h64 : (64 : ENNReal) = 2 ^ 6 := by norm_num
    have hR : BGS_R = 8 := rfl
    rw [hO, h64, hR, ← pow_succ]
    simp only [← ENNReal.inv_pow]
    rw [← ENNReal.mul_inv, ← ENNReal.mul_inv, ← ENNReal.mul_inv]
    · refine congrArg Inv.inv ?_
      rw [show (2 : ENNReal) ^ 54 = (2 ^ 6) ^ 9 by norm_num]
      generalize (2 : ENNReal) ^ 6 = t
      ring
    all_goals first | (right; finiteness) | (left; finiteness)
  rw [← mul_assoc, hconst]
  simp only [mul_assoc]
  refine congrArg (HMul.hMul _) (congrArg (HMul.hMul _) (congrArg (HMul.hMul _) (congrArg (HMul.hMul _) ?_)))
  -- Biject the double sums via `eAll`
  refine Fintype.sum_equiv eAll _ _ fun p => ?_
  dsimp only [eAll, Equiv.coe_fn_mk]
  have hiff :
      (∀ s : Fin BGS_R, ∀ i : Fin 7, ∃ a : Fin q,
          (if hs : s.val = 0 then (p.1 a).1 = p.2.1
           else (p.1 a).2.1 ⟨s.val - 1, by omega⟩ = p.2.2.1 ⟨s.val - 1, by omega⟩) ∧
          BgsLocal.priorCoversReq (p.2.2.1 s, bgsUnrank (p.2.2.2 s))
            ((p.1 a).2.1 s, bgsUnrank ((p.1 a).2.2 s)) i) ↔
      (∀ s : Fin BGS_R, ∀ i : Fin 7, ∃ a : Fin q,
          (if hs : s.val = 0 then a ∈ Finset.univ.filter (fun a => (p.1 a).1 = p.2.1)
           else (p.1 a).2.1 ⟨s.val - 1, by omega⟩ = p.2.2.1 ⟨s.val - 1, by omega⟩) ∧
          BgsLocal.priorCoversReq (p.2.2.1 s, bgsUnrank (p.2.2.2 s))
            ((p.1 a).2.1 s, bgsUnrank ((p.1 a).2.2 s)) i) := by
    apply forall_congr'; intro s; apply forall_congr'; intro i; apply exists_congr; intro a
    by_cases hs : s.val = 0 <;> simp [hs]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

/-- Every `q : Nat` satisfies `exactBgsCover q ≤ ratToENNReal (bgsCoverUb q)`. -/
theorem exactBgsCover_le_ub (q : Nat) :
    exactBgsCover q ≤ ratToENNReal (bgsCoverUb q) := by
  by_cases h0 : q = 0
  · subst h0; rw [exactBgsCover_zero]; simp [bgsCoverUb, ratToENNReal]
  · by_cases hq : q ≤ Q_MAX
    · simp only [bgsCoverUb, h0, hq, ↓reduceIte]
      rw [exactBgsCover_eq_uIdx_avg]
      -- For `A = ∅`, `exactLayerCover q BGS_R ∅ = 0` (since `BGS_R = 8 = 7 + 1`)
      have hzeroA : ∀ A : Finset (Fin q),
          exactLayerCover q BGS_R A ≤
            ratToENNReal (((clampedVec q BGS_R).get (min A.card 7) : ℚ) / (SCALE_160 : ℚ)) := by
        intro A
        by_cases hA0 : A.card = 0
        · have hAe : A = ∅ := Finset.card_eq_zero.mp hA0
          subst hAe
          have hz : exactLayerCover q BGS_R ∅ = 0 := by
            unfold BGS_R exactLayerCover
            have h0' : ∀ (tgt : LeafRank) (priors : Fin q → LeafRank),
                (if ∀ i : Fin 7, ∃ a ∈ (∅ : Finset (Fin q)),
                    BgsLocal.priorCoversReq (tgt.1, bgsUnrank tgt.2) ((priors a).1, bgsUnrank (priors a).2) i
                 then exactLayerCover q 7 (Finset.univ.filter fun a => (priors a).1 = tgt.1)
                 else 0) = 0 := fun _ _ => by simp
            simp_rw [h0']
            simp [expectedValue_const]
          rw [hz]; exact zero_le
        · simpa [hA0] using exactLayerCover_le_clampedVec q BGS_R A
      have h1 :
          expectedValue ($ᵗ Fin BGS_O : ProbComp (Fin BGS_O)) (fun uTgt =>
            expectedValue (sampleVec ($ᵗ Fin BGS_O : ProbComp (Fin BGS_O)) q) (fun uPri =>
              exactLayerCover q BGS_R (Finset.univ.filter fun a => uPri a = uTgt))) ≤
          expectedValue ($ᵗ Fin BGS_O : ProbComp (Fin BGS_O)) (fun uTgt =>
            expectedValue (sampleVec ($ᵗ Fin BGS_O : ProbComp (Fin BGS_O)) q) (fun uPri =>
              ratToENNReal (((clampedVec q BGS_R).get
                (min (Finset.univ.filter fun a => uPri a = uTgt).card 7) : ℚ) / (SCALE_160 : ℚ)))) := by
        apply expectedValue_mono; intro _; apply expectedValue_mono; intro _; exact hzeroA _
      refine h1.trans ?_
      -- Evaluate inner expectation over `uPri` for each `uTgt` via `sum_leaves_card_eq_average` + `average_clamped_le q 0`!
      have hinner : ∀ uTgt : Fin BGS_O,
          expectedValue (sampleVec ($ᵗ Fin BGS_O : ProbComp (Fin BGS_O)) q) (fun uPri =>
            ratToENNReal (((clampedVec q BGS_R).get
              (min (Finset.univ.filter fun a => uPri a = uTgt).card 7) : ℚ) / (SCALE_160 : ℚ))) ≤
          ratToENNReal ((clampedC160 q : ℚ) / (SCALE_160 : ℚ)) := by
        intro uTgt
        rw [expectedValue_def, tsum_fintype]
        simp_rw [probOutput_sampleVec, probOutput_uniformSample, Fintype.card_fin,
          Finset.prod_const, Finset.card_univ]
        rw [← Finset.mul_sum]
        have h64 : (((BGS_O : ENNReal)⁻¹) ^ q) = ratToENNReal (((64 : ℚ) ^ q)⁻¹) := by
          rw [← ENNReal.inv_pow, show (((64 : ℚ) ^ q)⁻¹) = ((1 : Nat) : ℚ) / ((64 ^ q : Nat) : ℚ) by push_cast; ring,
              ratToENNReal_div_nat _ _ (by positivity), div_eq_mul_inv, Nat.cast_one, one_mul]
          unfold BGS_O; push_cast; rfl
        rw [Fintype.card_fin, h64, ← ratToENNReal_sum _ _ (fun _ _ => by unfold SCALE_160 BgsLocal.SCALE_160; positivity),
            ← ratToENNReal_mul (by positivity)]
        apply ratToENNReal_mono
        have havg := sum_leaves_card_eq_average (ι := Fin q) uTgt
          (fun k => ((clampedVec q BGS_R).get (min k 7) : ℚ) / (SCALE_160 : ℚ))
        rw [Fintype.card_fin] at havg
        refine le_trans (le_of_eq havg) ?_
        unfold clampedC160
        rw [show (win7Iter q).2.r0 = binomRowUb q from (win7Iter_spec q).2 0 (by decide)]
        exact average_clamped_le q 0 (by decide) (clampedVec q BGS_R) _ (fun k _ => by simp)
      exact (expectedValue_mono _ hinner).trans (le_of_eq (expectedValue_const (by simp) _))
    · simp only [bgsCoverUb, h0, hq, ↓reduceIte, ratToENNReal, Rat.cast_one, ENNReal.ofReal_one]
      exact exactBgsCover_le_one q

/-! ### 6. Outer `Bin(n, 2^-37)` Thinning, `coverageDensity_eq_div_gate`, and Main Theorem -/

/-- Exact `ENNReal` binomial expectation recurrence for thinning `sampleTape n` by `pos = gd.pos`. -/
noncomputable def ennAverage (p q : ENNReal) : Nat → (Nat → ENNReal) → ENNReal
  | 0, f => f 0
  | n + 1, f => q * ennAverage p q n f + p * ennAverage p q n (fun r => f (r + 1))

private theorem ennAverage_mono_fun (p q : ENNReal) (n : Nat) {f g : Nat → ENNReal}
    (h : ∀ r, f r ≤ g r) : ennAverage p q n f ≤ ennAverage p q n g := by
  induction n generalizing f g with
  | zero => exact h 0
  | succ n ih => exact add_le_add (mul_le_mul' le_rfl (ih h)) (mul_le_mul' le_rfl (ih fun r => h (r + 1)))

private theorem ennAverage_step_le {p q : ENNReal} (hpq : q + p = 1) (n : Nat) {f : Nat → ENNReal}
    (hf : ∀ r, f r ≤ f (r + 1)) : ennAverage p q n f ≤ ennAverage p q (n + 1) f := by
  rw [ennAverage]
  calc ennAverage p q n f = (q + p) * ennAverage p q n f := by rw [hpq, one_mul]
    _ = q * ennAverage p q n f + p * ennAverage p q n f := add_mul _ _ _
    _ ≤ q * ennAverage p q n f + p * ennAverage p q n (fun r => f (r + 1)) :=
        add_le_add le_rfl (mul_le_mul' le_rfl (ennAverage_mono_fun p q n hf))

private theorem ennAverage_mono_n {p q : ENNReal} (hpq : q + p = 1) {n1 n2 : Nat} (hn : n1 ≤ n2)
    {f : Nat → ENNReal} (hf : ∀ r, f r ≤ f (r + 1)) :
    ennAverage p q n1 f ≤ ennAverage p q n2 f := by
  induction hn with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (ennAverage_step_le hpq _ hf)

private theorem ennAverage_eq_ratToENNReal (p : ℚ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (n : Nat) (f : Nat → ℚ) (hf : ∀ r, 0 ≤ f r) :
    ennAverage (ratToENNReal p) (ratToENNReal (1 - p)) n (fun r => ratToENNReal (f r)) =
      ratToENNReal (average p n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [ennAverage, average, ih f hf, ih (fun r => f (r + 1)) (fun r => hf (r + 1))]
    rw [← ratToENNReal_mul (sub_nonneg.mpr hp'), ← ratToENNReal_mul hp,
        ← ratToENNReal_add
          (mul_nonneg (sub_nonneg.mpr hp') (average_nonneg hp hp' n hf))
          (mul_nonneg hp (average_nonneg hp hp' n fun r => hf (r + 1)))]

private theorem expectedValue_bitVec37_ite (pos : BitVec 37) (A B : ENNReal) :
    expectedValue ($ᵗ BitVec 37 : ProbComp (BitVec 37)) (fun p => if p = pos then A else B) =
      (2 ^ 37 : ENNReal)⁻¹ * A + ((2 ^ 37 - 1 : Nat) : ENNReal) * (2 ^ 37 : ENNReal)⁻¹ * B := by
  rw [expectedValue_def]
  have hite : ∀ p : BitVec 37, Pr[= p | ($ᵗ BitVec 37 : ProbComp (BitVec 37))] * (if p = pos then A else B) =
      (if p = pos then (2 ^ 37 : ENNReal)⁻¹ * A else 0) + (if p ≠ pos then (2 ^ 37 : ENNReal)⁻¹ * B else 0) := by
    intro p
    rw [probOutput_uniformSample, card_bitVec_any 37, Nat.cast_pow, Nat.cast_ofNat]
    by_cases hp : p = pos <;> simp [hp]
  simp_rw [hite, ENNReal.tsum_add]
  congr 1
  · rw [tsum_eq_single pos (fun p hp => if_neg hp), if_pos rfl]
  · have hsub : (∑' p : BitVec 37, if p ≠ pos then (2 ^ 37 : ENNReal)⁻¹ * B else 0) =
        ∑' _ : ({p : BitVec 37 | p ≠ pos} : Set (BitVec 37)), ((2 ^ 37 : ENNReal)⁻¹ * B) := by
      rw [tsum_subtype ({p : BitVec 37 | p ≠ pos}) (fun _ => (2 ^ 37 : ENNReal)⁻¹ * B)]
      apply tsum_congr; intro p; by_cases hp : p ≠ pos <;> simp [hp]
    rw [hsub, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    apply congrArg (· * (2 ^ 37 : ENNReal)⁻¹ * B)
    apply congrArg (Nat.cast (R := ENNReal))
    have hne : Fintype.card ({p : BitVec 37 | p ≠ pos} : Set (BitVec 37)) =
        Fintype.card (BitVec 37) - Fintype.card {p : BitVec 37 // p = pos} :=
      Fintype.card_subtype_compl (fun p => p = pos)
    rw [hne, card_bitVec_any 37, Fintype.card_unique]

/-- Sample a list of `k` i.i.d. `BgsBody`s. -/
noncomputable def sampleBgsBodyList : Nat → ProbComp (List BgsBody)
  | 0 => pure []
  | k + 1 => do
      let x ← sampleBgsBody
      let xs ← sampleBgsBodyList k
      pure (x :: xs)

@[simp] theorem probFailure_sampleBgsBodyList : ∀ k, Pr[⊥ | sampleBgsBodyList k] = 0
  | 0 => by simp [sampleBgsBodyList]
  | k + 1 => by simp [sampleBgsBodyList]

/-- Convert a `List BgsBody` at position `pos` into `List GoodDigest`. -/
def mkDigestsAt (pos : BitVec 37) (bs : List BgsBody) : List GoodDigest :=
  bs.map fun b => ⟨pos, b.1, b.2.1, b.2.2⟩

private theorem exactBgsCover_eq_list (pos : BitVec 37) (k : Nat) :
    expectedValue (sampleBgsBodyList k) (fun pref =>
      Pr[fun tgt : BgsBody => bgsDigestCovered (mkDigestsAt pos pref) ⟨pos, tgt.1, tgt.2.1, tgt.2.2⟩
        | sampleBgsBody]) =
    exactBgsCover k := by
  have hlink : ∀ (k : Nat) (F : List BgsBody → ENNReal),
      expectedValue (sampleBgsBodyList k) F =
        expectedValue (sampleVec sampleBgsBody k) (fun v => F (List.ofFn v)) := by
    intro m; induction m with
    | zero => intro F; simp [sampleBgsBodyList, sampleVec, expectedValue_pure]
    | succ m ih =>
      intro F
      simp only [sampleBgsBodyList, sampleVec, expectedValue_bind, expectedValue_pure]
      apply expectedValue_congr_fun; intro x
      rw [ih (fun xs => F (x :: xs))]
      apply expectedValue_congr_fun; intro v
      rw [List.ofFn_succ, Fin.cons_zero]
      congr 2
  rw [hlink]
  unfold exactBgsCover
  apply expectedValue_congr_fun; intro v
  rw [probEvent_eq_tsum_indicator, expectedValue_def]
  apply tsum_congr; intro tgt
  have hiff : bgsDigestCovered (mkDigestsAt pos (List.ofFn v)) ⟨pos, tgt.1, tgt.2.1, tgt.2.2⟩ ↔
      ∀ s : Fin BGS_R, ∀ i : Fin 7, ∃ a : Fin k,
        (if hs : s.val = 0 then (v a).1 = tgt.1
         else (v a).2.1 ⟨s.val - 1, by omega⟩ = tgt.2.1 ⟨s.val - 1, by omega⟩) ∧
        BgsLocal.priorCoversReq (tgt.2.1 s, bgsUnrank (tgt.2.2 s))
          ((v a).2.1 s, bgsUnrank ((v a).2.2 s)) i := by
    unfold bgsDigestCovered bgsLayerCovered mkDigestsAt
    apply forall_congr'; intro s; apply forall_congr'; intro i
    constructor
    · rintro ⟨h, hh, _, hown, hc⟩
      rcases List.mem_map.mp hh with ⟨b, hb, rfl⟩
      rcases List.mem_ofFn.mp hb with ⟨a, rfl⟩
      refine ⟨a, ?_, hc⟩
      unfold openOwner at hown
      by_cases hs : s.val = 0 <;> simp only [hs, ↓reduceDIte] at hown ⊢ <;> exact hown
    · rintro ⟨a, hown, hc⟩
      refine ⟨⟨pos, (v a).1, (v a).2.1, (v a).2.2⟩,
        List.mem_map.mpr ⟨v a, List.mem_ofFn.mpr ⟨a, rfl⟩, rfl⟩, rfl, ?_, hc⟩
      unfold openOwner
      by_cases hs : s.val = 0 <;> simp only [hs, ↓reduceDIte] at hown ⊢ <;> exact hown
  by_cases hc : bgsDigestCovered (mkDigestsAt pos (List.ofFn v)) ⟨pos, tgt.1, tgt.2.1, tgt.2.2⟩
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, if_pos hc, if_pos (hiff.mp hc), mul_one]
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, if_neg hc, if_neg (fun h => hc (hiff.mpr h)), mul_zero]

private theorem expected_tape_with_prefix (pos : BitVec 37) :
    ∀ (n k : Nat),
      expectedValue (sampleBgsBodyList k) (fun pref =>
        expectedValue (sampleTape n) (fun history =>
          Pr[fun tgt : BgsBody =>
            bgsDigestCovered (mkDigestsAt pos pref ++ history) ⟨pos, tgt.1, tgt.2.1, tgt.2.2⟩
            | sampleBgsBody])) =
      ennAverage (ratToENNReal (1 / 2 ^ H_TOTAL)) (ratToENNReal (1 - 1 / 2 ^ H_TOTAL)) n
        (fun r => exactBgsCover (k + r)) := by
  intro n
  have hp1 : ratToENNReal (1 / 2 ^ H_TOTAL) = (2 ^ 37 : ENNReal)⁻¹ := by
    rw [show (1 / 2 ^ H_TOTAL : ℚ) = ((1 : Nat) : ℚ) / ((2 ^ 37 : Nat) : ℚ) by unfold H_TOTAL; push_cast; norm_num,
        ratToENNReal_div_nat _ _ (by positivity), div_eq_mul_inv, Nat.cast_one, one_mul,
        Nat.cast_pow, Nat.cast_ofNat]
  have hp0 : ratToENNReal (1 - 1 / 2 ^ H_TOTAL) = ((2 ^ 37 - 1 : Nat) : ENNReal) * (2 ^ 37 : ENNReal)⁻¹ := by
    have hq : (1 - 1 / 2 ^ H_TOTAL : ℚ) = ((2 ^ 37 - 1 : Nat) : ℚ) / ((2 ^ 37 : Nat) : ℚ) := by
      unfold H_TOTAL; rw [Nat.cast_sub (by norm_num : 1 ≤ 2 ^ 37)]; push_cast; ring
    rw [hq, ratToENNReal_div_nat _ _ (by positivity), div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]
  induction n with
  | zero =>
    intro k
    simp only [sampleTape, expectedValue_pure, List.append_nil, ennAverage, Nat.add_zero]
    exact exactBgsCover_eq_list pos k
  | succ n ih =>
    intro k
    have hperm : ∀ (pref : List BgsBody) (b : BgsBody) (rest : List GoodDigest) (tgt : BgsBody),
        bgsDigestCovered (mkDigestsAt pos pref ++ ⟨pos, b.1, b.2.1, b.2.2⟩ :: rest) ⟨pos, tgt.1, tgt.2.1, tgt.2.2⟩ ↔
        bgsDigestCovered (mkDigestsAt pos (b :: pref) ++ rest) ⟨pos, tgt.1, tgt.2.1, tgt.2.2⟩ := by
      intro pref b rest tgt
      constructor
      · apply bgsDigestCovered_mono; intro x hx
        simp only [mkDigestsAt, List.map_cons, List.mem_append, List.mem_cons] at hx ⊢
        rcases hx with hx | (rfl | hx)
        · exact Or.inl (Or.inr hx)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hx
      · apply bgsDigestCovered_mono; intro x hx
        simp only [mkDigestsAt, List.map_cons, List.mem_append, List.mem_cons] at hx ⊢
        rcases hx with (rfl | hx) | hx
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hx
        · exact Or.inr (Or.inr hx)
    have hdrop : ∀ (pref : List BgsBody) (p' : BitVec 37), p' ≠ pos →
        ∀ (b : BgsBody) (rest : List GoodDigest) (tgt : BgsBody),
        bgsDigestCovered (mkDigestsAt pos pref ++ ⟨p', b.1, b.2.1, b.2.2⟩ :: rest) ⟨pos, tgt.1, tgt.2.1, tgt.2.2⟩ ↔
        bgsDigestCovered (mkDigestsAt pos pref ++ rest) ⟨pos, tgt.1, tgt.2.1, tgt.2.2⟩ := by
      intro pref p' hne b rest tgt
      constructor
      · intro hc s i
        rcases hc s i with ⟨h, hh, hpos, hown, hcov⟩
        simp only [List.mem_append, List.mem_cons] at hh
        rcases hh with hh | rfl | hh
        · exact ⟨h, List.mem_append_left _ hh, hpos, hown, hcov⟩
        · exact absurd hpos hne
        · exact ⟨h, List.mem_append_right _ hh, hpos, hown, hcov⟩
      · apply bgsDigestCovered_mono; intro x hx
        simp only [List.mem_append, List.mem_cons] at hx ⊢
        rcases hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr (Or.inr hx)
    have hinner : ∀ pref : List BgsBody,
        expectedValue (sampleTape (n + 1)) (fun history =>
          Pr[fun tgt : BgsBody =>
            bgsDigestCovered (mkDigestsAt pos pref ++ history) ⟨pos, tgt.1, tgt.2.1, tgt.2.2⟩
            | sampleBgsBody]) =
        ((2 ^ 37 - 1 : Nat) : ENNReal) * (2 ^ 37 : ENNReal)⁻¹ *
          expectedValue (sampleTape n) (fun history =>
            Pr[fun tgt : BgsBody =>
              bgsDigestCovered (mkDigestsAt pos pref ++ history) ⟨pos, tgt.1, tgt.2.1, tgt.2.2⟩
              | sampleBgsBody]) +
        (2 ^ 37 : ENNReal)⁻¹ *
          expectedValue sampleBgsBody (fun b =>
            expectedValue (sampleTape n) (fun history =>
              Pr[fun tgt : BgsBody =>
                bgsDigestCovered (mkDigestsAt pos (b :: pref) ++ history) ⟨pos, tgt.1, tgt.2.1, tgt.2.2⟩
                | sampleBgsBody])) := by
      intro pref
      simp only [sampleTape, sampleGoodDigest, expectedValue_bind, expectedValue_pure]
      have hite : ∀ p' : BitVec 37,
          expectedValue sampleBgsBody (fun b =>
            expectedValue (sampleTape n) (fun history =>
              Pr[fun tgt : BgsBody =>
                bgsDigestCovered (mkDigestsAt pos pref ++ ⟨p', b.1, b.2.1, b.2.2⟩ :: history) ⟨pos, tgt.1, tgt.2.1, tgt.2.2⟩
                | sampleBgsBody])) =
          if p' = pos then
            expectedValue sampleBgsBody (fun b =>
              expectedValue (sampleTape n) (fun history =>
                Pr[fun tgt : BgsBody =>
                  bgsDigestCovered (mkDigestsAt pos (b :: pref) ++ history) ⟨pos, tgt.1, tgt.2.1, tgt.2.2⟩
                  | sampleBgsBody]))
          else
            expectedValue (sampleTape n) (fun history =>
              Pr[fun tgt : BgsBody =>
                bgsDigestCovered (mkDigestsAt pos pref ++ history) ⟨pos, tgt.1, tgt.2.1, tgt.2.2⟩
                | sampleBgsBody]) := by
        intro p'
        by_cases heq : p' = pos
        · subst heq; rw [if_pos rfl]
          apply expectedValue_congr_fun; intro b
          apply expectedValue_congr_fun; intro history
          exact probEvent_ext fun tgt _ => hperm pref b history tgt
        · rw [if_neg heq]
          have hconst : ∀ b : BgsBody,
              expectedValue (sampleTape n) (fun history =>
                Pr[fun tgt : BgsBody =>
                  bgsDigestCovered (mkDigestsAt pos pref ++ ⟨p', b.1, b.2.1, b.2.2⟩ :: history) ⟨pos, tgt.1, tgt.2.1, tgt.2.2⟩
                  | sampleBgsBody]) =
              expectedValue (sampleTape n) (fun history =>
                Pr[fun tgt : BgsBody =>
                  bgsDigestCovered (mkDigestsAt pos pref ++ history) ⟨pos, tgt.1, tgt.2.1, tgt.2.2⟩
                  | sampleBgsBody]) := fun b =>
            expectedValue_congr_fun fun history => probEvent_ext fun tgt _ => hdrop pref p' heq b history tgt
          simp_rw [hconst]
          exact expectedValue_const (by simp) _
      simp_rw [hite]
      rw [expectedValue_bitVec37_ite, add_comm]
    simp_rw [hinner, expectedValue_add, expectedValue_const_mul]
    rw [ih k, ← hp0, ← hp1]
    have hnext :
        expectedValue (sampleBgsBodyList k) (fun pref =>
          expectedValue sampleBgsBody (fun b =>
            expectedValue (sampleTape n) (fun history =>
              Pr[fun tgt : BgsBody =>
                bgsDigestCovered (mkDigestsAt pos (b :: pref) ++ history) ⟨pos, tgt.1, tgt.2.1, tgt.2.2⟩
                | sampleBgsBody]))) =
        ennAverage (ratToENNReal (1 / 2 ^ H_TOTAL)) (ratToENNReal (1 - 1 / 2 ^ H_TOTAL)) n
          (fun r => exactBgsCover (k + (r + 1))) := by
      have hcomm :
          expectedValue (sampleBgsBodyList k) (fun pref =>
            expectedValue sampleBgsBody (fun b =>
              expectedValue (sampleTape n) (fun history =>
                Pr[fun tgt : BgsBody =>
                  bgsDigestCovered (mkDigestsAt pos (b :: pref) ++ history) ⟨pos, tgt.1, tgt.2.1, tgt.2.2⟩
                  | sampleBgsBody]))) =
          expectedValue (sampleBgsBodyList (k + 1)) (fun pref =>
            expectedValue (sampleTape n) (fun history =>
              Pr[fun tgt : BgsBody =>
                bgsDigestCovered (mkDigestsAt pos pref ++ history) ⟨pos, tgt.1, tgt.2.1, tgt.2.2⟩
                | sampleBgsBody])) := by
        rw [sampleBgsBodyList, expectedValue_bind]
        simp_rw [expectedValue_bind, expectedValue_pure]
        exact expectedValue_comm' _ _ _
      rw [hcomm, ih (k + 1)]
      congr 1; funext r; congr 1; omega
    rw [hnext]; rfl

/-- Exact link between `coverageDensity` (over `$ᵗ BitVec 256`) and `sampleGoodDigest` via `Codebook.sum_decodeHMsg_eq`. -/
theorem coverageDensity_eq_div_gate (history : List GoodDigest) :
    coverageDensity history =
      ((HMSG_MULT : ENNReal) * (BGS_N : ENNReal) ^ 8 * (2 ^ 91 : ENNReal) / (2 ^ 256 : ENNReal)) *
        Pr[bgsDigestCovered history | sampleGoodDigest] := by
  unfold coverageDensity
  rw [probEvent_eq_tsum_indicator, probEvent_eq_tsum_indicator, tsum_fintype, tsum_fintype]
  have hu256 : ∀ a : BitVec 256,
      Set.indicator {a | hMsgCovered history a} (fun a => Pr[= a | ($ᵗ BitVec 256 : ProbComp (BitVec 256))]) a =
        match decodeHMsg a with
        | some gd => if bgsDigestCovered history gd then ((2 ^ 256 : ENNReal))⁻¹ else 0
        | none => 0 := by
    intro a
    rw [Set.indicator_apply]
    simp only [Set.mem_ofPred_eq, probOutput_uniformSample, card_bitVec_any 256, Nat.cast_pow, Nat.cast_ofNat]
    rcases hd : decodeHMsg a with _ | gd
    · have hn : ¬ hMsgCovered history a := by unfold hMsgCovered; rw [hd]; exact id
      rw [if_neg hn]
    · by_cases hc : bgsDigestCovered history gd
      · have hy : hMsgCovered history a := by unfold hMsgCovered; rw [hd]; exact hc
        rw [if_pos hy]; simp [hc]
      · have hn : ¬ hMsgCovered history a := by unfold hMsgCovered; rw [hd]; exact hc
        rw [if_neg hn]; simp [hc]
  simp_rw [hu256]
  refine (sum_decodeHMsg_eq (fun gd => if bgsDigestCovered history gd then ((2 ^ 256 : ENNReal))⁻¹ else 0)).trans ?_
  rw [nsmul_eq_mul, Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro gd _
  rw [Set.indicator_apply]
  simp only [Set.mem_ofPred_eq]
  by_cases hc : bgsDigestCovered history gd
  · rw [if_pos hc, if_pos hc, probOutput_sampleGoodDigest]
    have hcancel : ((2 ^ 91 : ENNReal) * (BGS_N : ENNReal) ^ 8) * ((2 ^ 91 : ENNReal) * (BGS_N : ENNReal) ^ 8)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by unfold BGS_N; positivity)
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)))
    rw [div_eq_mul_inv]
    calc (HMSG_MULT : ENNReal) * ((2 ^ 256 : ENNReal))⁻¹
        = (HMSG_MULT : ENNReal) * ((2 ^ 256 : ENNReal))⁻¹ *
            (((2 ^ 91 : ENNReal) * (BGS_N : ENNReal) ^ 8) * ((2 ^ 91 : ENNReal) * (BGS_N : ENNReal) ^ 8)⁻¹) := by
          rw [hcancel, mul_one]
      _ = (HMSG_MULT : ENNReal) * (BGS_N : ENNReal) ^ 8 * (2 ^ 91 : ENNReal) * ((2 ^ 256 : ENNReal))⁻¹ *
            ((2 ^ 91 : ENNReal) * (BGS_N : ENNReal) ^ 8)⁻¹ := by ring
  · rw [if_neg hc, if_neg hc, mul_zero, mul_zero]

/-- **Main Wave B Occupancy Theorem**: Over `n ≤ 2^40` independent signed `GoodDigest`s,
    the expected per-query coverage probability of a fresh uniform 256-bit `H_msg` answer
    is at most `1 / 2^129`. -/
theorem expected_coverageDensity_le (n : Nat) (hn : n ≤ LIFETIME) :
    expectedValue (sampleTape n) coverageDensity ≤ (1 : ENNReal) / 2 ^ 129 := by
  rw [show coverageDensity = fun h =>
        ((HMSG_MULT : ENNReal) * (BGS_N : ENNReal) ^ 8 * (2 ^ 91 : ENNReal) / (2 ^ 256 : ENNReal)) *
          Pr[bgsDigestCovered h | sampleGoodDigest] from funext coverageDensity_eq_div_gate,
      expectedValue_const_mul]
  have hpq : ratToENNReal (1 - 1 / 2 ^ H_TOTAL) + ratToENNReal (1 / 2 ^ H_TOTAL) = 1 := by
    rw [← ratToENNReal_add (by unfold H_TOTAL; norm_num) (by unfold H_TOTAL; norm_num)]
    norm_num [ratToENNReal]
  have hgd :
      expectedValue (sampleTape n) (fun history => Pr[bgsDigestCovered history | sampleGoodDigest]) ≤
      ratToENNReal (average (1 / 2 ^ H_TOTAL) LIFETIME bgsCoverUb) := by
    have hrewrite :
        expectedValue (sampleTape n) (fun history => Pr[bgsDigestCovered history | sampleGoodDigest]) =
        expectedValue ($ᵗ BitVec 37 : ProbComp (BitVec 37)) (fun pos =>
          expectedValue (sampleTape n) (fun history =>
            Pr[fun tgt : BgsBody => bgsDigestCovered history ⟨pos, tgt.1, tgt.2.1, tgt.2.2⟩
              | sampleBgsBody])) := by
      have h1 : ∀ history, Pr[bgsDigestCovered history | sampleGoodDigest] =
          expectedValue ($ᵗ BitVec 37 : ProbComp (BitVec 37)) (fun pos =>
            Pr[fun tgt : BgsBody => bgsDigestCovered history ⟨pos, tgt.1, tgt.2.1, tgt.2.2⟩
              | sampleBgsBody]) := by
        intro history
        unfold sampleGoodDigest
        rw [probEvent_bind_eq_expectedValue]
        apply expectedValue_congr_fun; intro pos
        simp only [probEvent_bind_eq_expectedValue, probEvent_pure]
        rw [probEvent_eq_expectedValue_indicator]
        apply expectedValue_congr_fun; intro tgt
        by_cases h : bgsDigestCovered history ⟨pos, tgt.1, tgt.2.1, tgt.2.2⟩ <;> simp [Set.indicator, h]
      simp_rw [h1]
      exact expectedValue_comm' _ _ _
    rw [hrewrite]
    have hperPos : ∀ pos : BitVec 37,
        expectedValue (sampleTape n) (fun history =>
          Pr[fun tgt : BgsBody => bgsDigestCovered history ⟨pos, tgt.1, tgt.2.1, tgt.2.2⟩
            | sampleBgsBody]) ≤
        ratToENNReal (average (1 / 2 ^ H_TOTAL) LIFETIME bgsCoverUb) := by
      intro pos
      have h0 := expected_tape_with_prefix pos n 0
      simp only [sampleBgsBodyList, expectedValue_pure, mkDigestsAt, List.map_nil, List.nil_append,
        Nat.zero_add] at h0
      rw [h0]
      calc ennAverage (ratToENNReal (1 / 2 ^ H_TOTAL)) (ratToENNReal (1 - 1 / 2 ^ H_TOTAL)) n exactBgsCover
          ≤ ennAverage (ratToENNReal (1 / 2 ^ H_TOTAL)) (ratToENNReal (1 - 1 / 2 ^ H_TOTAL)) LIFETIME exactBgsCover :=
            ennAverage_mono_n hpq hn exactBgsCover_mono
        _ ≤ ennAverage (ratToENNReal (1 / 2 ^ H_TOTAL)) (ratToENNReal (1 - 1 / 2 ^ H_TOTAL)) LIFETIME
              (fun r => ratToENNReal (bgsCoverUb r)) :=
            ennAverage_mono_fun _ _ LIFETIME exactBgsCover_le_ub
        _ = ratToENNReal (average (1 / 2 ^ H_TOTAL) LIFETIME bgsCoverUb) :=
            ennAverage_eq_ratToENNReal (1 / 2 ^ H_TOTAL) (by unfold H_TOTAL; norm_num)
              (by unfold H_TOTAL; norm_num) LIFETIME bgsCoverUb bgsCoverUb_nonneg
    exact (expectedValue_mono _ hperPos).trans (le_of_eq (expectedValue_const (by simp) _))
  calc ((HMSG_MULT : ENNReal) * (BGS_N : ENNReal) ^ 8 * (2 ^ 91 : ENNReal) / (2 ^ 256 : ENNReal)) *
        expectedValue (sampleTape n) (fun history => Pr[bgsDigestCovered history | sampleGoodDigest])
      ≤ ((HMSG_MULT : ENNReal) * (BGS_N : ENNReal) ^ 8 * (2 ^ 91 : ENNReal) / (2 ^ 256 : ENNReal)) *
          ratToENNReal (average (1 / 2 ^ H_TOTAL) LIFETIME bgsCoverUb) := mul_le_mul' le_rfl hgd
    _ = ratToENNReal (((HMSG_MULT : ℚ) * (BGS_N : ℚ) ^ 8 * (2 : ℚ) ^ 91 / (2 : ℚ) ^ 256) *
          average (1 / 2 ^ H_TOTAL) LIFETIME bgsCoverUb) := by
        rw [ratToENNReal_mul (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
              (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg (by norm_num) _)) (pow_nonneg (by norm_num) _))]
        congr 1
        rw [show ((HMSG_MULT : ℚ) * (BGS_N : ℚ) ^ 8 * (2 : ℚ) ^ 91 / (2 : ℚ) ^ 256) =
              ((HMSG_MULT * BGS_N ^ 8 * 2 ^ 91 : Nat) : ℚ) / ((2 ^ 256 : Nat) : ℚ) by push_cast; rfl,
            ratToENNReal_div_nat _ _ (Nat.pow_pos (by decide))]
        norm_num
    _ ≤ ratToENNReal (1 / 2 ^ 129) := ratToENNReal_mono bgs_occupancy_rat_le
    _ = (1 : ENNReal) / 2 ^ 129 := by
        rw [show (1 / 2 ^ 129 : ℚ) = ((1 : Nat) : ℚ) / ((2 ^ 129 : Nat) : ℚ) by push_cast; norm_num,
            ratToENNReal_div_nat _ _ (Nat.pow_pos (by decide)), Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]

end ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy

#print axioms ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy.bgs_occupancy_rat_le
#print axioms ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy.expected_coverageDensity_le
