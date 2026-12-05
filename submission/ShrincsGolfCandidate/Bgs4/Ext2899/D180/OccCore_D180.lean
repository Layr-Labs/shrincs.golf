import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal_D180
import ShrincsGolfCandidate.Bgs4.Ext2899.PathRejection
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic

/-!
# V5 occupancy evaluator

The top owner is uniform over sixteen trees. Within an owner, the local
certificate uses a leaf match probability of `1/32`. The clamped transition
uses `1/128` for outside owners and `1/32` when the count exceeds ten.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open scoped BigOperators

set_option maxHeartbeats 800000
attribute [local irreducible] bgsUnrank

/-- Number of BGS-CC layers. -/
def BGS_R : Nat := 9
/-- Signing lifetime `2^40`. -/
def LIFETIME : Nat := 2 ^ 40
/-- Surviving instance count `⌊inst (1 - 4/2^30)⌋` (load parameter of the base load). -/
def INST : Nat := 111669149280
/-- Full instance count `inst = Π n_l` (enters `p_acc`). -/
def INST_FULL : Nat := 111669149696

theorem INST_pos : 0 < INST := by unfold INST; decide

/-! ### 0. PCW-kept ranks as `Fin BGS_NK` -/

/-- Enumeration of the kept ranks. -/
noncomputable def keptEquiv : Fin BGS_NK ≃ {x : Fin BGS_N // x ∈ BgsLocal.keptRanks} :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, BgsLocal.card_keptRanks])).symm

/-- The `k`-th PCW-kept rank. -/
noncomputable def kr (k : Fin BGS_NK) : Fin BGS_N := (keptEquiv k).1

theorem keptEquiv_apply (k : Fin BGS_NK) : (keptEquiv k).1 = kr k := rfl

theorem kr_kept (k : Fin BGS_NK) : pcwKeep (kr k).val = true :=
  (Finset.mem_filter.mp (keptEquiv k).2).2

theorem kr_injective : Function.Injective kr := fun a b h =>
  keptEquiv.injective (Subtype.ext h)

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

/-- Raw Pascal row for `Bin(d, 1/D)`: `n_k = C(d, k) * (D - 1)^(d - k)` over `denom = D^d` (`k ≤ 10`). -/
structure BinomRaw11 where
  n0 : Nat
  n1 : Nat
  n2 : Nat
  n3 : Nat
  n4 : Nat
  n5 : Nat
  n6 : Nat
  n7 : Nat
  n8 : Nat
  n9 : Nat
  n10 : Nat
  denom : Nat

def BinomRaw11.getN (r : BinomRaw11) : Nat → Nat
  | 0 => r.n0 | 1 => r.n1 | 2 => r.n2 | 3 => r.n3 | 4 => r.n4 | 5 => r.n5 | 6 => r.n6 | 7 => r.n7 | 8 => r.n8 | 9 => r.n9 | _ + 10 => r.n10

def binomRawInit : BinomRaw11 := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩

def binomRawStep (D : Nat) (r : BinomRaw11) : BinomRaw11 :=
  ⟨(D - 1) * r.n0, (D - 1) * r.n1 + r.n0, (D - 1) * r.n2 + r.n1, (D - 1) * r.n3 + r.n2, (D - 1) * r.n4 + r.n3, (D - 1) * r.n5 + r.n4, (D - 1) * r.n6 + r.n5, (D - 1) * r.n7 + r.n6, (D - 1) * r.n8 + r.n7, (D - 1) * r.n9 + r.n8, (D - 1) * r.n10 + r.n9, D * r.denom⟩

def binomRawIter (D : Nat) : Nat → BinomRaw11
  | 0 => binomRawInit
  | d + 1 => binomRawStep D (binomRawIter D d)

theorem binomRawIter_spec (D : Nat) : ∀ d : Nat,
    (binomRawIter D d).denom = D ^ d ∧
    ∀ k ≤ 10, (binomRawIter D d).getN k = Nat.choose d k * (D - 1) ^ (d - k) := by
  intro d
  induction d with
  | zero =>
    refine ⟨rfl, fun k hk => ?_⟩
    interval_cases k <;> rfl
  | succ d ih =>
    rcases ih with ⟨hden, hget⟩
    refine ⟨by simp [binomRawIter, binomRawStep, hden, pow_succ, Nat.mul_comm], fun k hk => ?_⟩
    have hstep : ∀ m ≤ 9,
        (D - 1) * (Nat.choose d (m + 1) * (D - 1) ^ (d - (m + 1))) + Nat.choose d m * (D - 1) ^ (d - m) =
        Nat.choose (d + 1) (m + 1) * (D - 1) ^ (d + 1 - (m + 1)) := by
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
    have hn0 : (binomRawIter D d).n0 = Nat.choose d 0 * (D - 1) ^ (d - 0) := hget 0 (by decide)
    have hn1 : (binomRawIter D d).n1 = Nat.choose d 1 * (D - 1) ^ (d - 1) := hget 1 (by decide)
    have hn2 : (binomRawIter D d).n2 = Nat.choose d 2 * (D - 1) ^ (d - 2) := hget 2 (by decide)
    have hn3 : (binomRawIter D d).n3 = Nat.choose d 3 * (D - 1) ^ (d - 3) := hget 3 (by decide)
    have hn4 : (binomRawIter D d).n4 = Nat.choose d 4 * (D - 1) ^ (d - 4) := hget 4 (by decide)
    have hn5 : (binomRawIter D d).n5 = Nat.choose d 5 * (D - 1) ^ (d - 5) := hget 5 (by decide)
    have hn6 : (binomRawIter D d).n6 = Nat.choose d 6 * (D - 1) ^ (d - 6) := hget 6 (by decide)
    have hn7 : (binomRawIter D d).n7 = Nat.choose d 7 * (D - 1) ^ (d - 7) := hget 7 (by decide)
    have hn8 : (binomRawIter D d).n8 = Nat.choose d 8 * (D - 1) ^ (d - 8) := hget 8 (by decide)
    have hn9 : (binomRawIter D d).n9 = Nat.choose d 9 * (D - 1) ^ (d - 9) := hget 9 (by decide)
    have hn10 : (binomRawIter D d).n10 = Nat.choose d 10 * (D - 1) ^ (d - 10) := hget 10 (by decide)
    interval_cases k
    · simp only [binomRawIter, binomRawStep, BinomRaw11.getN, hn0, Nat.choose_zero_right, Nat.sub_zero, one_mul, pow_succ]
      ring
    · simp only [binomRawIter, binomRawStep, BinomRaw11.getN, hn1, hn0]; exact hstep 0 (by decide)
    · simp only [binomRawIter, binomRawStep, BinomRaw11.getN, hn2, hn1]; exact hstep 1 (by decide)
    · simp only [binomRawIter, binomRawStep, BinomRaw11.getN, hn3, hn2]; exact hstep 2 (by decide)
    · simp only [binomRawIter, binomRawStep, BinomRaw11.getN, hn4, hn3]; exact hstep 3 (by decide)
    · simp only [binomRawIter, binomRawStep, BinomRaw11.getN, hn5, hn4]; exact hstep 4 (by decide)
    · simp only [binomRawIter, binomRawStep, BinomRaw11.getN, hn6, hn5]; exact hstep 5 (by decide)
    · simp only [binomRawIter, binomRawStep, BinomRaw11.getN, hn7, hn6]; exact hstep 6 (by decide)
    · simp only [binomRawIter, binomRawStep, BinomRaw11.getN, hn8, hn7]; exact hstep 7 (by decide)
    · simp only [binomRawIter, binomRawStep, BinomRaw11.getN, hn9, hn8]; exact hstep 8 (by decide)
    · simp only [binomRawIter, binomRawStep, BinomRaw11.getN, hn10, hn9]; exact hstep 9 (by decide)

/-- Fixed-point `2^160` upper bounds on point probabilities (`p0..p10`) and tails (`t0..t10`). -/
structure BinomUb11 where
  p0 : Nat
  p1 : Nat
  p2 : Nat
  p3 : Nat
  p4 : Nat
  p5 : Nat
  p6 : Nat
  p7 : Nat
  p8 : Nat
  p9 : Nat
  p10 : Nat
  t0 : Nat
  t1 : Nat
  t2 : Nat
  t3 : Nat
  t4 : Nat
  t5 : Nat
  t6 : Nat
  t7 : Nat
  t8 : Nat
  t9 : Nat
  t10 : Nat

def BinomUb11.getP (u : BinomUb11) : Nat → Nat
  | 0 => u.p0 | 1 => u.p1 | 2 => u.p2 | 3 => u.p3 | 4 => u.p4 | 5 => u.p5 | 6 => u.p6 | 7 => u.p7 | 8 => u.p8 | 9 => u.p9 | _ + 10 => u.p10

def BinomUb11.getT (u : BinomUb11) : Nat → Nat
  | 0 => u.t0 | 1 => u.t1 | 2 => u.t2 | 3 => u.t3 | 4 => u.t4 | 5 => u.t5 | 6 => u.t6 | 7 => u.t7 | 8 => u.t8 | 9 => u.t9 | _ + 10 => u.t10

def binomRowToUb (r : BinomRaw11) : BinomUb11 :=
  let s0 := r.n0
  let s1 := s0 + r.n1
  let s2 := s1 + r.n2
  let s3 := s2 + r.n3
  let s4 := s3 + r.n4
  let s5 := s4 + r.n5
  let s6 := s5 + r.n6
  let s7 := s6 + r.n7
  let s8 := s7 + r.n8
  let s9 := s8 + r.n9
  let s10 := s9 + r.n10
  ⟨divCeil (r.n0 * SCALE_160) r.denom,
   divCeil (r.n1 * SCALE_160) r.denom,
   divCeil (r.n2 * SCALE_160) r.denom,
   divCeil (r.n3 * SCALE_160) r.denom,
   divCeil (r.n4 * SCALE_160) r.denom,
   divCeil (r.n5 * SCALE_160) r.denom,
   divCeil (r.n6 * SCALE_160) r.denom,
   divCeil (r.n7 * SCALE_160) r.denom,
   divCeil (r.n8 * SCALE_160) r.denom,
   divCeil (r.n9 * SCALE_160) r.denom,
   divCeil (r.n10 * SCALE_160) r.denom,
   divCeil ((r.denom - s0) * SCALE_160) r.denom,
   divCeil ((r.denom - s1) * SCALE_160) r.denom,
   divCeil ((r.denom - s2) * SCALE_160) r.denom,
   divCeil ((r.denom - s3) * SCALE_160) r.denom,
   divCeil ((r.denom - s4) * SCALE_160) r.denom,
   divCeil ((r.denom - s5) * SCALE_160) r.denom,
   divCeil ((r.denom - s6) * SCALE_160) r.denom,
   divCeil ((r.denom - s7) * SCALE_160) r.denom,
   divCeil ((r.denom - s8) * SCALE_160) r.denom,
   divCeil ((r.denom - s9) * SCALE_160) r.denom,
   divCeil ((r.denom - s10) * SCALE_160) r.denom⟩

def binomRowUb (D d : Nat) : BinomUb11 := binomRowToUb (binomRawIter D d)

private theorem binomPmf_inv_eq (D d k : Nat) (hk : k ≤ d) (hD : 1 ≤ D) :
    binomPmf (1 / D) d k = ((Nat.choose d k * (D - 1) ^ (d - k) : Nat) : ℚ) / ((D ^ d : Nat) : ℚ) := by
  unfold binomPmf
  have hDq : (0 : ℚ) < D := by exact_mod_cast (show 0 < D by omega)
  have h1 : (1 - (1 / D : ℚ)) = ((D - 1 : Nat) : ℚ) / D := by
    rw [Nat.cast_sub hD, Nat.cast_one, sub_div, div_self (ne_of_gt hDq)]
  rw [h1, one_div, inv_pow, div_pow]
  have hpow : (D : ℚ) ^ k * (D : ℚ) ^ (d - k) = (D : ℚ) ^ d := by
    rw [← pow_add, show k + (d - k) = d by omega]
  push_cast
  field_simp [ne_of_gt hDq]
  rw [← hpow]
  ring

theorem binomRowUb_p_ge (D d k : Nat) (hk : k ≤ 10) (hD : 1 ≤ D) :
    binomPmf (1 / D) d k ≤ ((binomRowUb D d).getP k : ℚ) / (SCALE_160 : ℚ) := by
  have hspec := binomRawIter_spec D d
  have hgetP : (binomRowUb D d).getP k =
      divCeil ((binomRawIter D d).getN k * SCALE_160) (binomRawIter D d).denom := by
    unfold binomRowUb binomRowToUb
    interval_cases k <;> rfl
  rw [hgetP, hspec.1, hspec.2 k hk]
  by_cases hkd : k ≤ d
  · rw [binomPmf_inv_eq D d k hkd hD]
    have hS : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160 BgsLocal.SCALE_160; positivity
    have hpowPos : 0 < D ^ d := Nat.pow_pos (by omega)
    rw [le_div_iff₀ hS]
    have hce := divCeil_spec (Nat.choose d k * (D - 1) ^ (d - k) * SCALE_160) (D ^ d) hpowPos
    push_cast at hce ⊢
    rw [div_mul_eq_mul_div]
    exact hce
  · have hch0 : Nat.choose d k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp only [binomPmf, hch0, Nat.cast_zero, zero_mul]
    positivity

theorem binomRowUb_t_ge (D d k : Nat) (hk : k ≤ 10) (hD : 1 ≤ D) :
    average (1 / D) d (fun x => if k < x then (1 : ℚ) else 0) ≤
      ((binomRowUb D d).getT k : ℚ) / (SCALE_160 : ℚ) := by
  have hspec := binomRawIter_spec D d
  have hgetT : (binomRowUb D d).getT k =
      divCeil (((binomRawIter D d).denom - ∑ i ∈ Finset.range (k + 1), (binomRawIter D d).getN i) * SCALE_160)
        (binomRawIter D d).denom := by
    unfold binomRowUb binomRowToUb
    interval_cases k <;>
      simp only [BinomUb11.getT, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, BinomRaw11.getN]
  have hsumPref :
      (∑ i ∈ Finset.range (k + 1), ((binomRawIter D d).getN i : ℚ)) / ((D ^ d : Nat) : ℚ) =
        average (1 / D) d (fun x => if x ≤ k then (1 : ℚ) else 0) := by
    rw [average_eq_sum_binom, Finset.sum_div]
    have h1 : (∑ x ∈ Finset.range (d + 1), binomPmf (1 / D) d x * (if x ≤ k then (1 : ℚ) else 0)) =
        ∑ x ∈ Finset.range (min (d + 1) (k + 1)), binomPmf (1 / D) d x := by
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
      have hxk : x ≤ 10 := by have := Finset.mem_range.mp hx; omega
      rw [hspec.2 x hxk, binomPmf_inv_eq D d x hxd hD]
    · intro x hx hnot
      have hgt : d < x := by simp only [Finset.mem_range] at hx hnot; omega
      have hxk : x ≤ 10 := by have := Finset.mem_range.mp hx; omega
      rw [hspec.2 x hxk, Nat.choose_eq_zero_of_lt hgt]; simp
  have hcomp : average (1 / D) d (fun x => if k < x then (1 : ℚ) else 0) +
      average (1 / D) d (fun x => if x ≤ k then (1 : ℚ) else 0) = 1 := by
    rw [← average_add]
    have h1 : ∀ x : Nat, (if k < x then (1 : ℚ) else 0) + (if x ≤ k then (1 : ℚ) else 0) = 1 := by
      intro x; by_cases h : k < x <;> simp [h, show ¬ (x ≤ k) ↔ k < x by omega]
    rw [average_congr _ d h1, average_const]
  have hDpos : 0 < D := by omega
  have hDq : (1 : ℚ) ≤ D := by exact_mod_cast hD
  have hle1 : average (1 / D) d (fun x => if x ≤ k then (1 : ℚ) else 0) ≤ 1 := by
    have hnn : 0 ≤ average (1 / D) d (fun x => if k < x then (1 : ℚ) else 0) :=
      average_nonneg (by positivity) ((div_le_one (lt_of_lt_of_le zero_lt_one hDq)).2 hDq) d (fun x => by split_ifs <;> norm_num)
    linarith
  have hprefLe : (∑ i ∈ Finset.range (k + 1), (binomRawIter D d).getN i) ≤ D ^ d := by
    have hD : (0 : ℚ) < ((D ^ d : Nat) : ℚ) := by positivity
    rw [← hsumPref, div_le_one hD] at hle1
    exact_mod_cast (by simpa [Nat.cast_sum] using hle1 :
      ((∑ i ∈ Finset.range (k + 1), (binomRawIter D d).getN i : Nat) : ℚ) ≤ ((D ^ d : Nat) : ℚ))
  have htailEq : average (1 / D) d (fun x => if k < x then (1 : ℚ) else 0) =
      ((D ^ d - ∑ i ∈ Finset.range (k + 1), (binomRawIter D d).getN i : Nat) : ℚ) / ((D ^ d : Nat) : ℚ) := by
    have hD : ((D ^ d : Nat) : ℚ) ≠ 0 := by positivity
    rw [Nat.cast_sub hprefLe, sub_div, div_self hD, Nat.cast_sum, hsumPref]
    linarith
  rw [htailEq, hgetT, hspec.1]
  have hS : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160 BgsLocal.SCALE_160; positivity
  rw [le_div_iff₀ hS]
  have hce := divCeil_spec ((D ^ d - ∑ i ∈ Finset.range (k + 1), (binomRawIter D d).getN i) * SCALE_160)
    (D ^ d) (by positivity)
  push_cast at hce ⊢
  rw [div_mul_eq_mul_div]
  exact hce

/-- Owner count at layer zero. -/
abbrev binomRowUb16 := binomRowUb 16

/-- Leaf match row, also used for saturated occupancy states. -/
abbrev binomRowUb32 := binomRowUb 32

/-- Dominating row for priors outside the target owner. -/
abbrev binomRowUb128 := binomRowUb 128

/-- Fixed-point continuation values at counts zero through ten and the
    saturated count. -/
structure Vec12 where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat
  v7 : Nat
  v8 : Nat
  v9 : Nat
  v10 : Nat
  v11 : Nat

def Vec12.get (vec : Vec12) : Nat → Nat
  | 0 => vec.v0 | 1 => vec.v1 | 2 => vec.v2 | 3 => vec.v3 | 4 => vec.v4 | 5 => vec.v5 | 6 => vec.v6 | 7 => vec.v7 | 8 => vec.v8 | 9 => vec.v9 | 10 => vec.v10 | _ + 11 => vec.v11

def vec12Init : Vec12 :=
  ⟨0, SCALE_160, SCALE_160, SCALE_160, SCALE_160, SCALE_160, SCALE_160, SCALE_160, SCALE_160, SCALE_160, SCALE_160, SCALE_160⟩

/-- Fixed-point `2^160` ceiling upper bound on `E_{K ~ row}[vec(min(v + K, 11))]`. -/
def expShifted (row : BinomUb11) (vec : Vec12) : Nat → Nat
  | 0 => divCeil (row.t10 * vec.v11 + row.p0 * vec.v0 + row.p1 * vec.v1 + row.p2 * vec.v2 + row.p3 * vec.v3 + row.p4 * vec.v4 + row.p5 * vec.v5 + row.p6 * vec.v6 + row.p7 * vec.v7 + row.p8 * vec.v8 + row.p9 * vec.v9 + row.p10 * vec.v10) SCALE_160
  | 1 => divCeil (row.t9 * vec.v11 + row.p0 * vec.v1 + row.p1 * vec.v2 + row.p2 * vec.v3 + row.p3 * vec.v4 + row.p4 * vec.v5 + row.p5 * vec.v6 + row.p6 * vec.v7 + row.p7 * vec.v8 + row.p8 * vec.v9 + row.p9 * vec.v10) SCALE_160
  | 2 => divCeil (row.t8 * vec.v11 + row.p0 * vec.v2 + row.p1 * vec.v3 + row.p2 * vec.v4 + row.p3 * vec.v5 + row.p4 * vec.v6 + row.p5 * vec.v7 + row.p6 * vec.v8 + row.p7 * vec.v9 + row.p8 * vec.v10) SCALE_160
  | 3 => divCeil (row.t7 * vec.v11 + row.p0 * vec.v3 + row.p1 * vec.v4 + row.p2 * vec.v5 + row.p3 * vec.v6 + row.p4 * vec.v7 + row.p5 * vec.v8 + row.p6 * vec.v9 + row.p7 * vec.v10) SCALE_160
  | 4 => divCeil (row.t6 * vec.v11 + row.p0 * vec.v4 + row.p1 * vec.v5 + row.p2 * vec.v6 + row.p3 * vec.v7 + row.p4 * vec.v8 + row.p5 * vec.v9 + row.p6 * vec.v10) SCALE_160
  | 5 => divCeil (row.t5 * vec.v11 + row.p0 * vec.v5 + row.p1 * vec.v6 + row.p2 * vec.v7 + row.p3 * vec.v8 + row.p4 * vec.v9 + row.p5 * vec.v10) SCALE_160
  | 6 => divCeil (row.t4 * vec.v11 + row.p0 * vec.v6 + row.p1 * vec.v7 + row.p2 * vec.v8 + row.p3 * vec.v9 + row.p4 * vec.v10) SCALE_160
  | 7 => divCeil (row.t3 * vec.v11 + row.p0 * vec.v7 + row.p1 * vec.v8 + row.p2 * vec.v9 + row.p3 * vec.v10) SCALE_160
  | 8 => divCeil (row.t2 * vec.v11 + row.p0 * vec.v8 + row.p1 * vec.v9 + row.p2 * vec.v10) SCALE_160
  | 9 => divCeil (row.t1 * vec.v11 + row.p0 * vec.v9 + row.p1 * vec.v10) SCALE_160
  | _ + 10 => divCeil (row.t0 * vec.v11 + row.p0 * vec.v10) SCALE_160

private theorem expShifted_eq_divCeil (row : BinomUb11) (vec : Vec12) (v : Nat) (hv : v ≤ 10) :
    expShifted row vec v =
      divCeil (row.getT (10 - v) * vec.v11 +
        ∑ k ∈ Finset.range (11 - v), row.getP k * vec.get (v + k)) SCALE_160 := by
  rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [expShifted, BinomUb11.getT, BinomUb11.getP, Vec12.get, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.reduceSub, Nat.zero_add] <;>
    congr 1 <;> ring

/-- Master clamped expectation bound: works for any `d`, any `v ≤ 10`, with ZERO monotonicity on `vec`. -/
theorem average_clamped_le (D d v : Nat) (hD : 1 ≤ D) (hv : v ≤ 10) (vec : Vec12) (f : Nat → ℚ)
    (hf : ∀ k ≤ d, f k ≤ (vec.get (min (v + k) 11) : ℚ) / (SCALE_160 : ℚ)) :
    average (1 / D) d f ≤ (expShifted (binomRowUb D d) vec v : ℚ) / (SCALE_160 : ℚ) := by
  have hDq : (1 : ℚ) ≤ D := by exact_mod_cast hD
  have hp : (1 : ℚ) / D ≤ 1 := by
    rw [div_le_one (lt_of_lt_of_le zero_lt_one hDq)]
    exact hDq
  rw [average_eq_sum_binom]
  have h1 : (∑ k ∈ Finset.range (d + 1), binomPmf (1 / D) d k * f k) ≤
      ∑ k ∈ Finset.range (d + 1),
        binomPmf (1 / D) d k * ((vec.get (min (v + k) 11) : ℚ) / (SCALE_160 : ℚ)) := by
    apply Finset.sum_le_sum; intro k hk
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact mul_le_mul_of_nonneg_left (hf k hkd) (binomPmf_nonneg (by positivity) hp d k)
  refine h1.trans ?_
  have hsplit : (∑ k ∈ Finset.range (d + 1),
        binomPmf (1 / D) d k * ((vec.get (min (v + k) 11) : ℚ) / (SCALE_160 : ℚ))) =
      (∑ k ∈ Finset.range (d + 1),
        if k ≤ 10 - v then binomPmf (1 / D) d k * ((vec.get (v + k) : ℚ) / (SCALE_160 : ℚ)) else 0) +
      (∑ k ∈ Finset.range (d + 1),
        if 10 - v < k then binomPmf (1 / D) d k * ((vec.v11 : ℚ) / (SCALE_160 : ℚ)) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    by_cases hk : k ≤ 10 - v
    · have hmin : min (v + k) 11 = v + k := by omega
      simp [hk, show ¬ (10 - v < k) by omega, hmin]
    · have hgt : 10 - v < k := by omega
      have hmin : min (v + k) 11 = 11 := by omega
      simp [hk, hgt, hmin, Vec12.get]
  rw [hsplit]
  have htail : (∑ k ∈ Finset.range (d + 1),
        if 10 - v < k then binomPmf (1 / D) d k * ((vec.v11 : ℚ) / (SCALE_160 : ℚ)) else 0) ≤
      (((binomRowUb D d).getT (10 - v) : ℚ) / (SCALE_160 : ℚ)) * ((vec.v11 : ℚ) / (SCALE_160 : ℚ)) := by
    have heq : (∑ k ∈ Finset.range (d + 1),
          if 10 - v < k then binomPmf (1 / D) d k * ((vec.v11 : ℚ) / (SCALE_160 : ℚ)) else 0) =
        average (1 / D) d (fun x => if 10 - v < x then (1 : ℚ) else 0) *
          ((vec.v11 : ℚ) / (SCALE_160 : ℚ)) := by
      rw [average_eq_sum_binom, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _
      by_cases hk : 10 - v < k <;> simp [hk]
    rw [heq]
    exact mul_le_mul_of_nonneg_right (binomRowUb_t_ge D d (10 - v) (by omega) hD) (by unfold SCALE_160 BgsLocal.SCALE_160; positivity)
  have hhead : (∑ k ∈ Finset.range (d + 1),
        if k ≤ 10 - v then binomPmf (1 / D) d k * ((vec.get (v + k) : ℚ) / (SCALE_160 : ℚ)) else 0) ≤
      ∑ k ∈ Finset.range (11 - v),
        (((binomRowUb D d).getP k : ℚ) / (SCALE_160 : ℚ)) * ((vec.get (v + k) : ℚ) / (SCALE_160 : ℚ)) := by
    have hsub1 : Finset.range (min (d + 1) (11 - v)) ⊆ Finset.range (d + 1) :=
      Finset.range_mono (Nat.min_le_left _ _)
    have hsub2 : Finset.range (min (d + 1) (11 - v)) ⊆ Finset.range (11 - v) :=
      Finset.range_mono (Nat.min_le_right _ _)
    have heq1 : (∑ k ∈ Finset.range (d + 1),
          if k ≤ 10 - v then binomPmf (1 / D) d k * ((vec.get (v + k) : ℚ) / (SCALE_160 : ℚ)) else 0) =
        ∑ k ∈ Finset.range (min (d + 1) (11 - v)),
          binomPmf (1 / D) d k * ((vec.get (v + k) : ℚ) / (SCALE_160 : ℚ)) := by
      rw [← Finset.sum_subset hsub1]
      · apply Finset.sum_congr rfl; intro k hk
        have hle : k ≤ 10 - v := by have := Finset.mem_range.mp hk; omega
        simp [hle]
      · intro k hk hnot
        have hgt : ¬ k ≤ 10 - v := by simp only [Finset.mem_range] at hk hnot; omega
        simp [hgt]
    rw [heq1]
    calc ∑ k ∈ Finset.range (min (d + 1) (11 - v)),
            binomPmf (1 / D) d k * ((vec.get (v + k) : ℚ) / (SCALE_160 : ℚ))
        ≤ ∑ k ∈ Finset.range (min (d + 1) (11 - v)),
            (((binomRowUb D d).getP k : ℚ) / (SCALE_160 : ℚ)) * ((vec.get (v + k) : ℚ) / (SCALE_160 : ℚ)) := by
          apply Finset.sum_le_sum; intro k hk
          have hk6 : k ≤ 10 := by have := Finset.mem_range.mp hk; omega
          exact mul_le_mul_of_nonneg_right (binomRowUb_p_ge D d k hk6 hD)
            (by unfold SCALE_160 BgsLocal.SCALE_160; positivity)
      _ ≤ ∑ k ∈ Finset.range (11 - v),
            (((binomRowUb D d).getP k : ℚ) / (SCALE_160 : ℚ)) * ((vec.get (v + k) : ℚ) / (SCALE_160 : ℚ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub2
          intro k _ _; unfold SCALE_160 BgsLocal.SCALE_160; positivity
  refine (add_le_add hhead htail).trans ?_
  rw [expShifted_eq_divCeil _ _ v hv]
  have hS : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160 BgsLocal.SCALE_160; positivity
  have hcomb :
      (∑ k ∈ Finset.range (11 - v),
          (((binomRowUb D d).getP k : ℚ) / (SCALE_160 : ℚ)) * ((vec.get (v + k) : ℚ) / (SCALE_160 : ℚ))) +
        (((binomRowUb D d).getT (10 - v) : ℚ) / (SCALE_160 : ℚ)) * ((vec.v11 : ℚ) / (SCALE_160 : ℚ)) =
      ((((binomRowUb D d).getT (10 - v) * vec.v11 +
          ∑ k ∈ Finset.range (11 - v), (binomRowUb D d).getP k * vec.get (v + k) : Nat) : ℚ) / (SCALE_160 : ℚ)) /
        (SCALE_160 : ℚ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, add_div, add_div, Finset.sum_div, Finset.sum_div]
    rw [add_comm]
    congr 1
    · ring
    · apply Finset.sum_congr rfl; intro k _; rw [Nat.cast_mul]; ring
  rw [hcomb]
  exact div_le_div_of_nonneg_right (divCeil_scale_spec _) (le_of_lt hS)

/-- Weight table for the number of matching leaves and the local certificate. -/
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
  w71 : Nat
  w72 : Nat
  w73 : Nat
  w74 : Nat
  w75 : Nat
  w76 : Nat
  w77 : Nat
  w81 : Nat
  w82 : Nat
  w83 : Nat
  w84 : Nat
  w85 : Nat
  w86 : Nat
  w87 : Nat
  w88 : Nat
  w91 : Nat
  w92 : Nat
  w93 : Nat
  w94 : Nat
  w95 : Nat
  w96 : Nat
  w97 : Nat
  w98 : Nat
  w99 : Nat
  w101 : Nat
  w102 : Nat
  w103 : Nat
  w104 : Nat
  w105 : Nat
  w106 : Nat
  w107 : Nat
  w108 : Nat
  w109 : Nat
  w1010 : Nat

def wfEntry (j v : Nat) : Nat :=
  divCeil ((binomRowUb32 j).getP v * BgsLocal.fUb160 j v) SCALE_160

def mkWfTable : WfTable :=
  ⟨wfEntry 1 1,
   wfEntry 2 1, wfEntry 2 2,
   wfEntry 3 1, wfEntry 3 2, wfEntry 3 3,
   wfEntry 4 1, wfEntry 4 2, wfEntry 4 3, wfEntry 4 4,
   wfEntry 5 1, wfEntry 5 2, wfEntry 5 3, wfEntry 5 4, wfEntry 5 5,
   wfEntry 6 1, wfEntry 6 2, wfEntry 6 3, wfEntry 6 4, wfEntry 6 5, wfEntry 6 6,
   wfEntry 7 1, wfEntry 7 2, wfEntry 7 3, wfEntry 7 4, wfEntry 7 5, wfEntry 7 6, wfEntry 7 7,
   wfEntry 8 1, wfEntry 8 2, wfEntry 8 3, wfEntry 8 4, wfEntry 8 5, wfEntry 8 6, wfEntry 8 7, wfEntry 8 8,
   wfEntry 9 1, wfEntry 9 2, wfEntry 9 3, wfEntry 9 4, wfEntry 9 5, wfEntry 9 6, wfEntry 9 7, wfEntry 9 8, wfEntry 9 9,
   wfEntry 10 1, wfEntry 10 2, wfEntry 10 3, wfEntry 10 4, wfEntry 10 5, wfEntry 10 6, wfEntry 10 7, wfEntry 10 8, wfEntry 10 9, wfEntry 10 10⟩

theorem wfEntry_ge (j v : Nat) (hv : v ≤ 10) :
    binomPmf (1 / 32) j v * ((BgsLocal.fUb160 j v : ℚ) / (SCALE_160 : ℚ)) ≤
      (wfEntry j v : ℚ) / (SCALE_160 : ℚ) := by
  have hS : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160 BgsLocal.SCALE_160; positivity
  have h1 := mul_le_mul_of_nonneg_right (binomRowUb_p_ge 32 j v hv (by decide))
    (by unfold SCALE_160 BgsLocal.SCALE_160; positivity : (0 : ℚ) ≤ (BgsLocal.fUb160 j v : ℚ) / (SCALE_160 : ℚ))
  refine h1.trans ?_
  unfold wfEntry
  have hcomb : (((binomRowUb32 j).getP v : ℚ) / (SCALE_160 : ℚ)) * ((BgsLocal.fUb160 j v : ℚ) / (SCALE_160 : ℚ)) =
      ((((binomRowUb32 j).getP v * BgsLocal.fUb160 j v : Nat) : ℚ) / (SCALE_160 : ℚ)) / (SCALE_160 : ℚ) := by
    rw [Nat.cast_mul]; ring
  rw [hcomb]
  exact div_le_div_of_nonneg_right (divCeil_scale_spec _) (le_of_lt hS)


/-- Sliding window of the 11 most recent rows `[row q, row (q-1), ..., row (q-10)]`. -/
structure Win11 where
  r0 : BinomUb11
  r1 : BinomUb11
  r2 : BinomUb11
  r3 : BinomUb11
  r4 : BinomUb11
  r5 : BinomUb11
  r6 : BinomUb11
  r7 : BinomUb11
  r8 : BinomUb11
  r9 : BinomUb11
  r10 : BinomUb11

def Win11.get (w : Win11) : Nat → BinomUb11
  | 0 => w.r0 | 1 => w.r1 | 2 => w.r2 | 3 => w.r3 | 4 => w.r4 | 5 => w.r5 | 6 => w.r6 | 7 => w.r7 | 8 => w.r8 | 9 => w.r9 | _ + 10 => w.r10

def win11Init : Win11 :=
  let z := binomRowToUb binomRawInit
  ⟨z, z, z, z, z, z, z, z, z, z, z⟩

def win11Shift (w : Win11) (rNew : BinomUb11) : Win11 :=
  ⟨rNew, w.r0, w.r1, w.r2, w.r3, w.r4, w.r5, w.r6, w.r7, w.r8, w.r9⟩

def win11Iter : Nat → BinomRaw11 × Win11
  | 0 => (binomRawInit, win11Init)
  | q + 1 =>
    let (raw, w) := win11Iter q
    let raw' := binomRawStep 128 raw
    (raw', win11Shift w (binomRowToUb raw'))

theorem win11Iter_spec : ∀ q : Nat,
    (win11Iter q).1 = binomRawIter 128 q ∧
    ∀ j ≤ 10, (win11Iter q).2.get j = binomRowUb128 (q - j) := by
  intro q
  induction q with
  | zero =>
    refine ⟨rfl, fun j hj => ?_⟩
    interval_cases j <;> rfl
  | succ q ih =>
    rcases ih with ⟨hraw, hget⟩
    refine ⟨by simp [win11Iter, binomRawIter, hraw], fun j hj => ?_⟩
    interval_cases j
    · simp [win11Iter, win11Shift, Win11.get, binomRowUb128, binomRowUb, binomRawIter, hraw]
    · simp only [win11Iter, win11Shift, Win11.get]
      exact hget 0 (by decide)
    · simp only [win11Iter, win11Shift, Win11.get]
      exact hget 1 (by decide)
    · simp only [win11Iter, win11Shift, Win11.get]
      exact hget 2 (by decide)
    · simp only [win11Iter, win11Shift, Win11.get]
      exact hget 3 (by decide)
    · simp only [win11Iter, win11Shift, Win11.get]
      exact hget 4 (by decide)
    · simp only [win11Iter, win11Shift, Win11.get]
      exact hget 5 (by decide)
    · simp only [win11Iter, win11Shift, Win11.get]
      exact hget 6 (by decide)
    · simp only [win11Iter, win11Shift, Win11.get]
      exact hget 7 (by decide)
    · simp only [win11Iter, win11Shift, Win11.get]
      exact hget 8 (by decide)
    · simp only [win11Iter, win11Shift, Win11.get]
      exact hget 9 (by decide)

/-- One clamped BGS Markov layer update on `Vec12` using sliding window `w` and table `wf`. -/
def clampedStepWin (wf : WfTable) (w : Win11) (sat : BinomUb11) (vec : Vec12) : Vec12 :=
  let n1 := divCeil (wf.w11 * expShifted w.r1 vec 1) SCALE_160
  let n2 := divCeil (wf.w21 * expShifted w.r2 vec 1 + wf.w22 * expShifted w.r2 vec 2) SCALE_160
  let n3 := divCeil (wf.w31 * expShifted w.r3 vec 1 + wf.w32 * expShifted w.r3 vec 2 + wf.w33 * expShifted w.r3 vec 3) SCALE_160
  let n4 := divCeil (wf.w41 * expShifted w.r4 vec 1 + wf.w42 * expShifted w.r4 vec 2 + wf.w43 * expShifted w.r4 vec 3 + wf.w44 * expShifted w.r4 vec 4) SCALE_160
  let n5 := divCeil (wf.w51 * expShifted w.r5 vec 1 + wf.w52 * expShifted w.r5 vec 2 + wf.w53 * expShifted w.r5 vec 3 + wf.w54 * expShifted w.r5 vec 4 + wf.w55 * expShifted w.r5 vec 5) SCALE_160
  let n6 := divCeil (wf.w61 * expShifted w.r6 vec 1 + wf.w62 * expShifted w.r6 vec 2 + wf.w63 * expShifted w.r6 vec 3 + wf.w64 * expShifted w.r6 vec 4 + wf.w65 * expShifted w.r6 vec 5 + wf.w66 * expShifted w.r6 vec 6) SCALE_160
  let n7 := divCeil (wf.w71 * expShifted w.r7 vec 1 + wf.w72 * expShifted w.r7 vec 2 + wf.w73 * expShifted w.r7 vec 3 + wf.w74 * expShifted w.r7 vec 4 + wf.w75 * expShifted w.r7 vec 5 + wf.w76 * expShifted w.r7 vec 6 + wf.w77 * expShifted w.r7 vec 7) SCALE_160
  let n8 := divCeil (wf.w81 * expShifted w.r8 vec 1 + wf.w82 * expShifted w.r8 vec 2 + wf.w83 * expShifted w.r8 vec 3 + wf.w84 * expShifted w.r8 vec 4 + wf.w85 * expShifted w.r8 vec 5 + wf.w86 * expShifted w.r8 vec 6 + wf.w87 * expShifted w.r8 vec 7 + wf.w88 * expShifted w.r8 vec 8) SCALE_160
  let n9 := divCeil (wf.w91 * expShifted w.r9 vec 1 + wf.w92 * expShifted w.r9 vec 2 + wf.w93 * expShifted w.r9 vec 3 + wf.w94 * expShifted w.r9 vec 4 + wf.w95 * expShifted w.r9 vec 5 + wf.w96 * expShifted w.r9 vec 6 + wf.w97 * expShifted w.r9 vec 7 + wf.w98 * expShifted w.r9 vec 8 + wf.w99 * expShifted w.r9 vec 9) SCALE_160
  let n10 := divCeil (wf.w101 * expShifted w.r10 vec 1 + wf.w102 * expShifted w.r10 vec 2 + wf.w103 * expShifted w.r10 vec 3 + wf.w104 * expShifted w.r10 vec 4 + wf.w105 * expShifted w.r10 vec 5 + wf.w106 * expShifted w.r10 vec 6 + wf.w107 * expShifted w.r10 vec 7 + wf.w108 * expShifted w.r10 vec 8 + wf.w109 * expShifted w.r10 vec 9 + wf.w1010 * expShifted w.r10 vec 10) SCALE_160
  let n11 := expShifted sat vec 0
  ⟨0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩

def clampedVec (q : Nat) : Nat → Vec12
  | 0 => vec12Init
  | s + 1 => clampedStepWin mkWfTable (win11Iter q).2 (binomRowUb32 q) (clampedVec q s)

/-- Test monotonicity at adjacent feasible occupancies. -/
def checkVec (q : Nat) (vec : Vec12) : Bool :=
  (List.range (min q 11)).all fun n => decide (vec.get n ≤ vec.get (n + 1))

/-- Check each continuation vector encountered in the backward recurrence. -/
def checkClampedVec (q : Nat) : Nat → Bool
  | 0 => checkVec q (clampedVec q 0)
  | r + 1 => checkVec q (clampedVec q (r + 1)) && checkClampedVec q r

theorem checkClampedVec_spec (q : Nat) :
    ∀ r, checkClampedVec q r = true → ∀ k ≤ r, ∀ n < min q 11,
      (clampedVec q k).get n ≤ (clampedVec q k).get (n + 1) := by
  intro r
  induction r with
  | zero =>
    intro h k hk n hn
    have hk' : k = 0 := by omega
    subst k
    exact of_decide_eq_true (List.all_eq_true.mp h n (List.mem_range.mpr hn))
  | succ r ih =>
    intro h k hk n hn
    simp only [checkClampedVec, Bool.and_eq_true] at h
    obtain ⟨hcurrent, hprev⟩ := h
    by_cases hlt : k ≤ r
    · exact ih hprev k hlt n hn
    · have hk' : k = r + 1 := by omega
      subst k
      exact of_decide_eq_true (List.all_eq_true.mp hcurrent n (List.mem_range.mpr hn))

/-- Fixed-point upper bound for a history of size `q` at the target position. -/
def clampedC160 (q : Nat) : Nat :=
  expShifted (binomRowUb16 q) (clampedVec q BGS_R) 0

private theorem vec12_get_0 (u : Vec12) : u.get 0 = u.v0 := rfl
private theorem vec12_get_1 (u : Vec12) : u.get 1 = u.v1 := rfl
private theorem vec12_get_2 (u : Vec12) : u.get 2 = u.v2 := rfl
private theorem vec12_get_3 (u : Vec12) : u.get 3 = u.v3 := rfl
private theorem vec12_get_4 (u : Vec12) : u.get 4 = u.v4 := rfl
private theorem vec12_get_5 (u : Vec12) : u.get 5 = u.v5 := rfl
private theorem vec12_get_6 (u : Vec12) : u.get 6 = u.v6 := rfl
private theorem vec12_get_7 (u : Vec12) : u.get 7 = u.v7 := rfl
private theorem vec12_get_8 (u : Vec12) : u.get 8 = u.v8 := rfl
private theorem vec12_get_9 (u : Vec12) : u.get 9 = u.v9 := rfl
private theorem vec12_get_10 (u : Vec12) : u.get 10 = u.v10 := rfl
private theorem vec12_get_11 (u : Vec12) : u.get 11 = u.v11 := rfl

private theorem clampedStepWin_v0 (wf : WfTable) (w : Win11) (sat : BinomUb11) (vec : Vec12) :
    (clampedStepWin wf w sat vec).v0 = 0 := rfl
private theorem clampedStepWin_v1 (wf : WfTable) (w : Win11) (sat : BinomUb11) (vec : Vec12) :
    (clampedStepWin wf w sat vec).v1 =
      divCeil (wf.w11 * expShifted w.r1 vec 1) SCALE_160 := rfl
private theorem clampedStepWin_v2 (wf : WfTable) (w : Win11) (sat : BinomUb11) (vec : Vec12) :
    (clampedStepWin wf w sat vec).v2 =
      divCeil (wf.w21 * expShifted w.r2 vec 1 + wf.w22 * expShifted w.r2 vec 2) SCALE_160 := rfl
private theorem clampedStepWin_v3 (wf : WfTable) (w : Win11) (sat : BinomUb11) (vec : Vec12) :
    (clampedStepWin wf w sat vec).v3 =
      divCeil (wf.w31 * expShifted w.r3 vec 1 + wf.w32 * expShifted w.r3 vec 2 + wf.w33 * expShifted w.r3 vec 3) SCALE_160 := rfl
private theorem clampedStepWin_v4 (wf : WfTable) (w : Win11) (sat : BinomUb11) (vec : Vec12) :
    (clampedStepWin wf w sat vec).v4 =
      divCeil (wf.w41 * expShifted w.r4 vec 1 + wf.w42 * expShifted w.r4 vec 2 + wf.w43 * expShifted w.r4 vec 3 + wf.w44 * expShifted w.r4 vec 4) SCALE_160 := rfl
private theorem clampedStepWin_v5 (wf : WfTable) (w : Win11) (sat : BinomUb11) (vec : Vec12) :
    (clampedStepWin wf w sat vec).v5 =
      divCeil (wf.w51 * expShifted w.r5 vec 1 + wf.w52 * expShifted w.r5 vec 2 + wf.w53 * expShifted w.r5 vec 3 + wf.w54 * expShifted w.r5 vec 4 + wf.w55 * expShifted w.r5 vec 5) SCALE_160 := rfl
private theorem clampedStepWin_v6 (wf : WfTable) (w : Win11) (sat : BinomUb11) (vec : Vec12) :
    (clampedStepWin wf w sat vec).v6 =
      divCeil (wf.w61 * expShifted w.r6 vec 1 + wf.w62 * expShifted w.r6 vec 2 + wf.w63 * expShifted w.r6 vec 3 + wf.w64 * expShifted w.r6 vec 4 + wf.w65 * expShifted w.r6 vec 5 + wf.w66 * expShifted w.r6 vec 6) SCALE_160 := rfl
private theorem clampedStepWin_v7 (wf : WfTable) (w : Win11) (sat : BinomUb11) (vec : Vec12) :
    (clampedStepWin wf w sat vec).v7 =
      divCeil (wf.w71 * expShifted w.r7 vec 1 + wf.w72 * expShifted w.r7 vec 2 + wf.w73 * expShifted w.r7 vec 3 + wf.w74 * expShifted w.r7 vec 4 + wf.w75 * expShifted w.r7 vec 5 + wf.w76 * expShifted w.r7 vec 6 + wf.w77 * expShifted w.r7 vec 7) SCALE_160 := rfl
private theorem clampedStepWin_v8 (wf : WfTable) (w : Win11) (sat : BinomUb11) (vec : Vec12) :
    (clampedStepWin wf w sat vec).v8 =
      divCeil (wf.w81 * expShifted w.r8 vec 1 + wf.w82 * expShifted w.r8 vec 2 + wf.w83 * expShifted w.r8 vec 3 + wf.w84 * expShifted w.r8 vec 4 + wf.w85 * expShifted w.r8 vec 5 + wf.w86 * expShifted w.r8 vec 6 + wf.w87 * expShifted w.r8 vec 7 + wf.w88 * expShifted w.r8 vec 8) SCALE_160 := rfl
private theorem clampedStepWin_v9 (wf : WfTable) (w : Win11) (sat : BinomUb11) (vec : Vec12) :
    (clampedStepWin wf w sat vec).v9 =
      divCeil (wf.w91 * expShifted w.r9 vec 1 + wf.w92 * expShifted w.r9 vec 2 + wf.w93 * expShifted w.r9 vec 3 + wf.w94 * expShifted w.r9 vec 4 + wf.w95 * expShifted w.r9 vec 5 + wf.w96 * expShifted w.r9 vec 6 + wf.w97 * expShifted w.r9 vec 7 + wf.w98 * expShifted w.r9 vec 8 + wf.w99 * expShifted w.r9 vec 9) SCALE_160 := rfl
private theorem clampedStepWin_v10 (wf : WfTable) (w : Win11) (sat : BinomUb11) (vec : Vec12) :
    (clampedStepWin wf w sat vec).v10 =
      divCeil (wf.w101 * expShifted w.r10 vec 1 + wf.w102 * expShifted w.r10 vec 2 + wf.w103 * expShifted w.r10 vec 3 + wf.w104 * expShifted w.r10 vec 4 + wf.w105 * expShifted w.r10 vec 5 + wf.w106 * expShifted w.r10 vec 6 + wf.w107 * expShifted w.r10 vec 7 + wf.w108 * expShifted w.r10 vec 8 + wf.w109 * expShifted w.r10 vec 9 + wf.w1010 * expShifted w.r10 vec 10) SCALE_160 := rfl
private theorem clampedStepWin_v11 (wf : WfTable) (w : Win11) (sat : BinomUb11) (vec : Vec12) :
    (clampedStepWin wf w sat vec).v11 = expShifted sat vec 0 := rfl

theorem clampedVec_saturated (q r : ℕ) :
    (clampedVec q (r + 1)).get 11 = expShifted (binomRowUb32 q) (clampedVec q r) 0 := by
  rw [clampedVec, vec12_get_11, clampedStepWin_v11]

theorem clampedStep_get_eq (q j : Nat) (hj1 : 1 ≤ j) (hj6 : j ≤ 10) (vec : Vec12) :
    (clampedStepWin mkWfTable (win11Iter q).2 (binomRowUb32 q) vec).get j =
      divCeil (∑ v ∈ Finset.range j, wfEntry j (v + 1) * expShifted (binomRowUb128 (q - j)) vec (v + 1))
        SCALE_160 := by
  have hw := (win11Iter_spec q).2
  rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [vec12_get_1, clampedStepWin_v1,
        show mkWfTable.w11 = wfEntry 1 1 from rfl,
        show (win11Iter q).2.r1 = binomRowUb128 (q - 1) from hw 1 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec12_get_2, clampedStepWin_v2,
        show mkWfTable.w21 = wfEntry 2 1 from rfl, show mkWfTable.w22 = wfEntry 2 2 from rfl,
        show (win11Iter q).2.r2 = binomRowUb128 (q - 2) from hw 2 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec12_get_3, clampedStepWin_v3,
        show mkWfTable.w31 = wfEntry 3 1 from rfl, show mkWfTable.w32 = wfEntry 3 2 from rfl, show mkWfTable.w33 = wfEntry 3 3 from rfl,
        show (win11Iter q).2.r3 = binomRowUb128 (q - 3) from hw 3 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec12_get_4, clampedStepWin_v4,
        show mkWfTable.w41 = wfEntry 4 1 from rfl, show mkWfTable.w42 = wfEntry 4 2 from rfl, show mkWfTable.w43 = wfEntry 4 3 from rfl, show mkWfTable.w44 = wfEntry 4 4 from rfl,
        show (win11Iter q).2.r4 = binomRowUb128 (q - 4) from hw 4 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec12_get_5, clampedStepWin_v5,
        show mkWfTable.w51 = wfEntry 5 1 from rfl, show mkWfTable.w52 = wfEntry 5 2 from rfl, show mkWfTable.w53 = wfEntry 5 3 from rfl, show mkWfTable.w54 = wfEntry 5 4 from rfl, show mkWfTable.w55 = wfEntry 5 5 from rfl,
        show (win11Iter q).2.r5 = binomRowUb128 (q - 5) from hw 5 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec12_get_6, clampedStepWin_v6,
        show mkWfTable.w61 = wfEntry 6 1 from rfl, show mkWfTable.w62 = wfEntry 6 2 from rfl, show mkWfTable.w63 = wfEntry 6 3 from rfl, show mkWfTable.w64 = wfEntry 6 4 from rfl, show mkWfTable.w65 = wfEntry 6 5 from rfl, show mkWfTable.w66 = wfEntry 6 6 from rfl,
        show (win11Iter q).2.r6 = binomRowUb128 (q - 6) from hw 6 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec12_get_7, clampedStepWin_v7,
        show mkWfTable.w71 = wfEntry 7 1 from rfl, show mkWfTable.w72 = wfEntry 7 2 from rfl, show mkWfTable.w73 = wfEntry 7 3 from rfl, show mkWfTable.w74 = wfEntry 7 4 from rfl, show mkWfTable.w75 = wfEntry 7 5 from rfl, show mkWfTable.w76 = wfEntry 7 6 from rfl, show mkWfTable.w77 = wfEntry 7 7 from rfl,
        show (win11Iter q).2.r7 = binomRowUb128 (q - 7) from hw 7 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec12_get_8, clampedStepWin_v8,
        show mkWfTable.w81 = wfEntry 8 1 from rfl, show mkWfTable.w82 = wfEntry 8 2 from rfl, show mkWfTable.w83 = wfEntry 8 3 from rfl, show mkWfTable.w84 = wfEntry 8 4 from rfl, show mkWfTable.w85 = wfEntry 8 5 from rfl, show mkWfTable.w86 = wfEntry 8 6 from rfl, show mkWfTable.w87 = wfEntry 8 7 from rfl, show mkWfTable.w88 = wfEntry 8 8 from rfl,
        show (win11Iter q).2.r8 = binomRowUb128 (q - 8) from hw 8 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec12_get_9, clampedStepWin_v9,
        show mkWfTable.w91 = wfEntry 9 1 from rfl, show mkWfTable.w92 = wfEntry 9 2 from rfl, show mkWfTable.w93 = wfEntry 9 3 from rfl, show mkWfTable.w94 = wfEntry 9 4 from rfl, show mkWfTable.w95 = wfEntry 9 5 from rfl, show mkWfTable.w96 = wfEntry 9 6 from rfl, show mkWfTable.w97 = wfEntry 9 7 from rfl, show mkWfTable.w98 = wfEntry 9 8 from rfl, show mkWfTable.w99 = wfEntry 9 9 from rfl,
        show (win11Iter q).2.r9 = binomRowUb128 (q - 9) from hw 9 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec12_get_10, clampedStepWin_v10,
        show mkWfTable.w101 = wfEntry 10 1 from rfl, show mkWfTable.w102 = wfEntry 10 2 from rfl, show mkWfTable.w103 = wfEntry 10 3 from rfl, show mkWfTable.w104 = wfEntry 10 4 from rfl, show mkWfTable.w105 = wfEntry 10 5 from rfl, show mkWfTable.w106 = wfEntry 10 6 from rfl, show mkWfTable.w107 = wfEntry 10 7 from rfl, show mkWfTable.w108 = wfEntry 10 8 from rfl, show mkWfTable.w109 = wfEntry 10 9 from rfl, show mkWfTable.w1010 = wfEntry 10 10 from rfl,
        show (win11Iter q).2.r10 = binomRowUb128 (q - 10) from hw 10 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]


/-! ### 2b. Base load `Bin(2^40, 1/INST)` -/

/-- One-sided `(1 - 1/INST)^(2^k)` (`k` rounded-up squarings). -/
def yPow : Nat → Nat
  | 0 => divCeil ((INST - 1) * SCALE_160) INST
  | k + 1 => let y := yPow k; divCeil (y * y) SCALE_160

theorem one_sub_inv_inst : (1 - (1 : ℚ) / INST) = ((INST - 1 : Nat) : ℚ) / ((INST : Nat) : ℚ) := by
  unfold INST; norm_num

theorem one_sub_inv_inst_nonneg : (0 : ℚ) ≤ 1 - (1 : ℚ) / INST := by unfold INST; norm_num

theorem yPow_spec (k : Nat) :
    (1 - (1 : ℚ) / INST) ^ (2 ^ k) ≤ (yPow k : ℚ) / (SCALE_160 : ℚ) := by
  have hS : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160 BgsLocal.SCALE_160; positivity
  induction k with
  | zero =>
    simp only [pow_zero, pow_one, yPow]
    rw [one_sub_inv_inst, le_div_iff₀ hS]
    have hce := divCeil_spec ((INST - 1) * SCALE_160) INST INST_pos
    rw [div_mul_eq_mul_div, ← Nat.cast_mul]
    exact hce
  | succ k ih =>
    have hnn : (0 : ℚ) ≤ (1 - (1 : ℚ) / INST) ^ (2 ^ k) := pow_nonneg one_sub_inv_inst_nonneg _
    have hsq : (1 - (1 : ℚ) / INST) ^ (2 ^ (k + 1)) =
        ((1 - (1 : ℚ) / INST) ^ (2 ^ k)) * ((1 - (1 : ℚ) / INST) ^ (2 ^ k)) := by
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

/-- `2^160` one-sided `Pr[Bin(2^40, 1/INST) = q]`. -/
def pmfUb160 (q : Nat) : Nat :=
  divCeil (yPow 40 * 2 ^ (40 * q)) (q.factorial * (INST - 1) ^ q)

theorem binomPmf_inst_le (q : Nat) (hq : q ≤ LIFETIME) :
    binomPmf (1 / (INST : ℚ)) LIFETIME q ≤ (pmfUb160 q : ℚ) / (SCALE_160 : ℚ) := by
  unfold binomPmf pmfUb160
  have hS : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160 BgsLocal.SCALE_160; positivity
  have hfacPos : (0 : ℚ) < (q.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos q
  have hI1 : 0 < INST - 1 := by unfold INST; decide
  have hdxPos : (0 : ℚ) < ((INST - 1 : Nat) : ℚ) ^ q := by positivity
  have hch : (Nat.choose LIFETIME q : ℚ) ≤ (2 ^ (40 * q) : ℚ) / (q.factorial : ℚ) := by
    rw [le_div_iff₀ hfacPos]
    have hnat : Nat.choose LIFETIME q * q.factorial ≤ 2 ^ (40 * q) := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      calc LIFETIME.descFactorial q ≤ LIFETIME ^ q := Nat.descFactorial_le_pow LIFETIME q
        _ = (2 ^ 40) ^ q := rfl
        _ = 2 ^ (40 * q) := by rw [← pow_mul]
    exact_mod_cast hnat
  have hcancel :
      ((1 : ℚ) / INST) ^ q * (1 - (1 : ℚ) / INST) ^ (LIFETIME - q) =
        (1 - (1 : ℚ) / INST) ^ LIFETIME / (((INST - 1 : Nat) : ℚ) ^ q) := by
    rw [eq_div_iff (ne_of_gt hdxPos), mul_right_comm]
    have hmul : ((1 : ℚ) / INST) ^ q * ((INST - 1 : Nat) : ℚ) ^ q = (1 - (1 : ℚ) / INST) ^ q := by
      rw [one_sub_inv_inst, ← mul_pow]; congr 1; ring
    rw [hmul, ← pow_add, show q + (LIFETIME - q) = LIFETIME by omega]
  have hy40 : (1 - (1 : ℚ) / INST) ^ LIFETIME ≤ (yPow 40 : ℚ) / (SCALE_160 : ℚ) := yPow_spec 40
  rw [mul_assoc, hcancel]
  have hterm1 : (Nat.choose LIFETIME q : ℚ) *
      ((1 - (1 : ℚ) / INST) ^ LIFETIME / ((INST - 1 : Nat) : ℚ) ^ q) ≤
      ((2 ^ (40 * q) : ℚ) / (q.factorial : ℚ)) *
        (((yPow 40 : ℚ) / (SCALE_160 : ℚ)) / ((INST - 1 : Nat) : ℚ) ^ q) := by
    apply mul_le_mul hch (div_le_div_of_nonneg_right hy40 (le_of_lt hdxPos))
    · exact div_nonneg (pow_nonneg one_sub_inv_inst_nonneg _) (le_of_lt hdxPos)
    · positivity
  refine hterm1.trans ?_
  have hcomb : ((2 ^ (40 * q) : ℚ) / (q.factorial : ℚ)) *
      (((yPow 40 : ℚ) / (SCALE_160 : ℚ)) / ((INST - 1 : Nat) : ℚ) ^ q) =
      (((yPow 40 * 2 ^ (40 * q) : Nat) : ℚ) / ((q.factorial * (INST - 1) ^ q : Nat) : ℚ)) /
        (SCALE_160 : ℚ) := by
    push_cast; ring
  rw [hcomb]
  exact div_le_div_of_nonneg_right
    (divCeil_spec (yPow 40 * 2 ^ (40 * q)) (q.factorial * (INST - 1) ^ q)
      (Nat.mul_pos (Nat.factorial_pos q) (Nat.pow_pos hI1)))
    (le_of_lt hS)

def Q_MAX : Nat := 100

/-- `2^160` one-sided `Pr[Bin(2^40, 1/INST) > Q_MAX] ≤ (2^40/INST)^(Q+1)/(Q+1)!`. -/
def tailUb160 : Nat :=
  divCeil (SCALE_160 * (2 ^ 40) ^ (Q_MAX + 1)) ((Q_MAX + 1).factorial * INST ^ (Q_MAX + 1))

def evalBgsTotLit : Nat :=
  (∑ i ∈ Finset.range Q_MAX, divCeil (pmfUb160 (i + 1) * clampedC160 (i + 1)) SCALE_160) + tailUb160

theorem evalBgsTot160_eq_sum :
    evalBgsTotLit =
      (∑ i ∈ Finset.range Q_MAX, divCeil (pmfUb160 (i + 1) * clampedC160 (i + 1)) SCALE_160) +
        tailUb160 := rfl

/-- Clamped rational upper bound function `bgsCoverUb q` (as in the template). -/
def bgsCoverUb (q : Nat) : ℚ :=
  if q = 0 then 0
  else if q ≤ Q_MAX then (clampedC160 q : ℚ) / (SCALE_160 : ℚ)
  else 1

theorem bgsCoverUb_nonneg (q : Nat) : 0 ≤ bgsCoverUb q := by
  unfold bgsCoverUb SCALE_160 BgsLocal.SCALE_160
  split_ifs <;> positivity

/-- `average` is `PathRejection.binAvg` (same recursion). -/
theorem average_eq_binAvg (p : ℚ) (n : Nat) (f : Nat → ℚ) :
    average p n f = PathRejection.binAvg p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [average, PathRejection.binAvg, ih]

/-- `E_{Q ~ Bin(2^40, 1/INST)}[bgsCoverUb Q] ≤ (Σ_q pmfUb160 q · clampedC160 q + tailUb160) / 2^160`. -/
theorem average_bgsCoverUb_le_sum :
    average (1 / (INST : ℚ)) LIFETIME bgsCoverUb ≤ (evalBgsTotLit : ℚ) / (SCALE_160 : ℚ) := by
  have hS : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160 BgsLocal.SCALE_160; positivity
  have hI : (0 : ℚ) < (INST : ℚ) := by exact_mod_cast INST_pos
  have hp0 : (0 : ℚ) ≤ 1 / (INST : ℚ) := by positivity
  have hp1 : 1 / (INST : ℚ) ≤ 1 := by
    rw [div_le_one hI]; exact_mod_cast INST_pos
  have hsplit : average (1 / (INST : ℚ)) LIFETIME bgsCoverUb =
      average (1 / (INST : ℚ)) LIFETIME (fun q => if 1 ≤ q ∧ q ≤ Q_MAX then bgsCoverUb q else 0) +
      average (1 / (INST : ℚ)) LIFETIME (fun q => if Q_MAX < q then (1 : ℚ) else 0) := by
    rw [← average_add]
    apply average_congr; intro q
    unfold bgsCoverUb
    by_cases h0 : q = 0
    · simp [h0]
    · by_cases hle : q ≤ Q_MAX
      · simp [h0, hle, show 1 ≤ q by omega, show ¬ (Q_MAX < q) by omega]
      · simp [h0, hle, show Q_MAX < q by omega]
  have hhead :
      average (1 / (INST : ℚ)) LIFETIME (fun q => if 1 ≤ q ∧ q ≤ Q_MAX then bgsCoverUb q else 0) ≤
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
      have hpmf := binomPmf_inst_le (i + 1) (by unfold Q_MAX LIFETIME at *; omega)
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
      average (1 / (INST : ℚ)) LIFETIME (fun q => if Q_MAX < q then (1 : ℚ) else 0) ≤
        (tailUb160 : ℚ) / (SCALE_160 : ℚ) := by
    have h1 := average_tail_le hp0 hp1 LIFETIME Q_MAX
    refine h1.trans ?_
    have hF : (0 : ℚ) < ((Q_MAX + 1).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos _
    have hlam : ((LIFETIME : ℚ) * (1 / (INST : ℚ))) ^ (Q_MAX + 1) / ((Q_MAX + 1).factorial : ℚ) =
        (((SCALE_160 * (2 ^ 40) ^ (Q_MAX + 1) : Nat) : ℚ) /
          (((Q_MAX + 1).factorial * INST ^ (Q_MAX + 1) : Nat) : ℚ)) / (SCALE_160 : ℚ) := by
      have hL : (LIFETIME : ℚ) = (2 : ℚ) ^ 40 := by unfold LIFETIME; norm_num
      rw [hL, mul_pow, one_div, inv_pow]
      push_cast
      field_simp
      norm_num
    rw [hlam]
    unfold tailUb160
    exact div_le_div_of_nonneg_right
      (divCeil_spec _ _ (Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos INST_pos))) (le_of_lt hS)
  rw [hsplit, evalBgsTot160_eq_sum, Nat.cast_add, add_div]
  exact add_le_add hhead htail

/-- Rational form of the evaluators' occupancy clause `p_acc · covscale · E[C] ≤ allow`. -/
theorem occ_frac (P E S NUM DEN : ℚ) (hS : 0 < S) (hD : 0 < DEN)
    (h : P * E * 1073741824 * DEN ≤ NUM * S * 2 ^ 207 * 1073741820) :
    P / 2 ^ 207 * (1073741824 / 1073741820) * (E / S) ≤ NUM / DEN := by
  have hW : (0 : ℚ) < 2 ^ 207 * 1073741820 * S := by positivity
  rw [le_div_iff₀ hD]
  have heq : P / 2 ^ 207 * (1073741824 / 1073741820) * (E / S) * DEN =
      (P * E * 1073741824 * DEN) / (2 ^ 207 * 1073741820 * S) := by
    field_simp
  rw [heq, div_le_iff₀ hW]
  linarith

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ
