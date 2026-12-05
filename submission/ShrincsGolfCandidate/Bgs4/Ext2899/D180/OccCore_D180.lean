import ShrincsGolfCandidate.Bgs4.Ext2899.ConvOccVec12
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal_D180
import ShrincsGolfCandidate.Bgs4.Ext2899.PathRejection
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic

/-!
# EXT-4 `D180` occupancy core: `9L5` butterfly (`u = 4`, `m_cut = 10`, `Vec12`), base load `Bin(2^40, 1/INST)`

Analytic core for `bgs9l5-2883` (`9L5` Butterfly, `S = 2883 B`) atop `ConvOccVec12` and `BgsLocal_D180`:
* `T = 32` active within owner (`ConvOcc.binomRowUb`, `average_clamped_le32`),
  `O_mid = 128` outsider leaves in layers `1..8` (`ConvOcc.binomRowUb128`, `average_clamped_le128`),
  `O_0 = 16` top `uIdx` row (`ConvOcc.binomRowUb16`, `average_clamped_le16`);
* outer load `Bin(2^40, 1/INST)`, `INST = 112206020190 = ⌊112206020608 (1 - 4/2^30)⌋`
  (`PathRejection.lean`; `yPow`, `pmfUb160`, `tailUb160`);
* `BGS_R = 9`, `BGS_L = 5`, `c = [5,6,7,6,5,8]`, `E = 14`, `BGS_N = 6804`, `BGS_NK = 2300` (unranked).

No `sorry`, no `admit`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open scoped BigOperators

set_option maxHeartbeats 800000
attribute [local irreducible] bgsUnrank

/-- BGS-CC layers (`r = 9`, `9L5` butterfly). -/
def BGS_R : Nat := 9
/-- Signing lifetime `2^40`. -/
def LIFETIME : Nat := 2 ^ 40
/-- Surviving instance count `⌊inst (1 - 4/2^30)⌋` (load parameter of the base load). -/
def INST : Nat := 112206020190
/-- Full instance count `inst = Π n_l = 512·512·1024·418` (enters `p_acc`). -/
def INST_FULL : Nat := 112206020608

theorem INST_pos : 0 < INST := by unfold INST; decide

/-! ### 0. PCW-kept ranks as `Fin BGS_NK` (`BGS_NK = 2300`) -/

/-- Enumeration of the `BGS_NK = 2300` PCW-kept ranks. -/
noncomputable def keptEquiv : Fin BGS_NK ≃ {x : Fin BGS_N // x ∈ BgsLocal.keptRanks} :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, BgsLocal.card_keptRanks])).symm

/-- The `k`-th PCW-kept rank. -/
noncomputable def kr (k : Fin BGS_NK) : Fin BGS_N := (keptEquiv k).1

theorem keptEquiv_apply (k : Fin BGS_NK) : (keptEquiv k).1 = kr k := rfl

theorem kr_kept (k : Fin BGS_NK) : pcwKeep (kr k).val = true :=
  (Finset.mem_filter.mp (keptEquiv k).2).2

theorem kr_injective : Function.Injective kr := fun _ _ h =>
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
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _))
    (pow_nonneg (sub_nonneg.mpr hp') _)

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
    have hfirst : (1 - p) * (binomPmf p n 0 * f 0) = binomPmf p (n + 1) 0 * f 0 := by
      simp only [binomPmf, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul,
        Nat.sub_zero, pow_succ]
      ring
    have hlast : p * (binomPmf p n n * f (n + 1)) = binomPmf p (n + 1) (n + 1) * f (n + 1) := by
      simp only [binomPmf, Nat.choose_self, Nat.sub_self, Nat.cast_one, one_mul, pow_zero,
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

/-! ### 2. Pure-`Nat` Clamped Fixed-Point (`B = 160`) Evaluator Bounds on `ConvOccVec12` -/

def SCALE_160 : Nat := BgsLocal.SCALE_160

theorem scale160_eq_convOcc : SCALE_160 = ConvOcc.SCALE := rfl

theorem divCeil_spec (a b : Nat) (hb : 0 < b) :
    (a : ℚ) / (b : ℚ) ≤ (ConvOcc.divCeil a b : ℚ) := by
  have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbQ]
  have hnat : a ≤ ConvOcc.divCeil a b * b := by
    unfold ConvOcc.divCeil
    have hdiv := Nat.div_add_mod (a + b - 1) b
    have hmod := Nat.mod_lt (a + b - 1) hb
    rw [Nat.mul_comm] at hdiv
    omega
  exact_mod_cast hnat

theorem divCeil_scale_spec (a : Nat) :
    (a : ℚ) / (SCALE_160 : ℚ) ≤ (ConvOcc.divCeil a ConvOcc.SCALE : ℚ) := by
  rw [scale160_eq_convOcc]
  exact divCeil_spec a ConvOcc.SCALE (by unfold ConvOcc.SCALE; positivity)

def binomGetN (r : ConvOcc.BinomRaw11) : Nat → Nat
  | 0 => r.n0 | 1 => r.n1 | 2 => r.n2 | 3 => r.n3 | 4 => r.n4 | 5 => r.n5
  | 6 => r.n6 | 7 => r.n7 | 8 => r.n8 | 9 => r.n9 | _ + 10 => r.n10

def binomGetT (u : ConvOcc.BinomUb11) : Nat → Nat
  | 0 => u.t0 | 1 => u.t1 | 2 => u.t2 | 3 => u.t3 | 4 => u.t4 | 5 => u.t5
  | 6 => u.t6 | 7 => u.t7 | 8 => u.t8 | 9 => u.t9 | _ + 10 => u.t10

def vec12Get (vec : ConvOcc.Vec12) : Nat → Nat
  | 0 => vec.v0 | 1 => vec.v1 | 2 => vec.v2 | 3 => vec.v3 | 4 => vec.v4 | 5 => vec.v5
  | 6 => vec.v6 | 7 => vec.v7 | 8 => vec.v8 | 9 => vec.v9 | 10 => vec.v10 | _ + 11 => vec.v11

def win11Get (w : ConvOcc.Win11) : Nat → ConvOcc.BinomUb11
  | 0 => w.r0 | 1 => w.r1 | 2 => w.r2 | 3 => w.r3 | 4 => w.r4 | 5 => w.r5
  | 6 => w.r6 | 7 => w.r7 | 8 => w.r8 | 9 => w.r9 | _ + 10 => w.r10

/-- Parametric one-step `Bin(·, 1/D)` raw numerator/denominator update. -/
def binomRawStepN (D : Nat) (r : ConvOcc.BinomRaw11) : ConvOcc.BinomRaw11 :=
  ⟨(D - 1) * r.n0, (D - 1) * r.n1 + r.n0, (D - 1) * r.n2 + r.n1, (D - 1) * r.n3 + r.n2,
   (D - 1) * r.n4 + r.n3, (D - 1) * r.n5 + r.n4, (D - 1) * r.n6 + r.n5, (D - 1) * r.n7 + r.n6,
   (D - 1) * r.n8 + r.n7, (D - 1) * r.n9 + r.n8, (D - 1) * r.n10 + r.n9, D * r.denom⟩

def binomRawIterN (D : Nat) : Nat → ConvOcc.BinomRaw11
  | 0 => ConvOcc.binomRawInit
  | d + 1 => binomRawStepN D (binomRawIterN D d)

private theorem binomRawIter32_eq (d : Nat) : ConvOcc.binomRawIter32 d = binomRawIterN 32 d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [ConvOcc.binomRawIter32, binomRawIterN, ih]; rfl

private theorem binomRawIter128_eq (d : Nat) : ConvOcc.binomRawIter128 d = binomRawIterN 128 d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [ConvOcc.binomRawIter128, binomRawIterN, ih]; rfl

private theorem binomRawIter16_eq (d : Nat) : ConvOcc.binomRawIter16 d = binomRawIterN 16 d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [ConvOcc.binomRawIter16, binomRawIterN, ih]; rfl

private theorem binomRawIterN_spec (D : Nat) : ∀ d : Nat,
    (binomRawIterN D d).denom = D ^ d ∧
    ∀ k ≤ 10, binomGetN (binomRawIterN D d) k = Nat.choose d k * (D - 1) ^ (d - k) := by
  intro d
  induction d with
  | zero =>
    refine ⟨rfl, fun k hk => ?_⟩
    interval_cases k <;> rfl
  | succ d ih =>
    rcases ih with ⟨hden, hget⟩
    refine ⟨by simp [binomRawIterN, binomRawStepN, hden, pow_succ, Nat.mul_comm], fun k hk => ?_⟩
    have hstep : ∀ m ≤ 9,
        (D - 1) * (Nat.choose d (m + 1) * (D - 1) ^ (d - (m + 1))) +
          Nat.choose d m * (D - 1) ^ (d - m) =
        Nat.choose (d + 1) (m + 1) * (D - 1) ^ (d + 1 - (m + 1)) := by
      intro m _
      by_cases hmd : m < d
      · have h1 : d - m = (d - (m + 1)) + 1 := by omega
        have h2 : d + 1 - (m + 1) = d - m := by omega
        rw [Nat.choose_succ_succ d m, h2, h1, pow_succ]
        ring
      · by_cases hmeq : m = d
        · subst hmeq; simp
        · have hlt1 : d < m + 1 := by omega
          have hlt2 : d < m := by omega
          have hlt3 : d + 1 < m + 1 := by omega
          simp [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2,
            Nat.choose_eq_zero_of_lt hlt3]
    have hn0 : (binomRawIterN D d).n0 = Nat.choose d 0 * (D - 1) ^ (d - 0) := hget 0 (by decide)
    have hn1 : (binomRawIterN D d).n1 = Nat.choose d 1 * (D - 1) ^ (d - 1) := hget 1 (by decide)
    have hn2 : (binomRawIterN D d).n2 = Nat.choose d 2 * (D - 1) ^ (d - 2) := hget 2 (by decide)
    have hn3 : (binomRawIterN D d).n3 = Nat.choose d 3 * (D - 1) ^ (d - 3) := hget 3 (by decide)
    have hn4 : (binomRawIterN D d).n4 = Nat.choose d 4 * (D - 1) ^ (d - 4) := hget 4 (by decide)
    have hn5 : (binomRawIterN D d).n5 = Nat.choose d 5 * (D - 1) ^ (d - 5) := hget 5 (by decide)
    have hn6 : (binomRawIterN D d).n6 = Nat.choose d 6 * (D - 1) ^ (d - 6) := hget 6 (by decide)
    have hn7 : (binomRawIterN D d).n7 = Nat.choose d 7 * (D - 1) ^ (d - 7) := hget 7 (by decide)
    have hn8 : (binomRawIterN D d).n8 = Nat.choose d 8 * (D - 1) ^ (d - 8) := hget 8 (by decide)
    have hn9 : (binomRawIterN D d).n9 = Nat.choose d 9 * (D - 1) ^ (d - 9) := hget 9 (by decide)
    have hn10 : (binomRawIterN D d).n10 = Nat.choose d 10 * (D - 1) ^ (d - 10) := hget 10 (by decide)
    interval_cases k
    · simp only [binomRawIterN, binomRawStepN, binomGetN, hn0, Nat.choose_zero_right, Nat.sub_zero,
        one_mul, pow_succ]
      ring
    · simp only [binomRawIterN, binomRawStepN, binomGetN, hn1, hn0]; exact hstep 0 (by decide)
    · simp only [binomRawIterN, binomRawStepN, binomGetN, hn2, hn1]; exact hstep 1 (by decide)
    · simp only [binomRawIterN, binomRawStepN, binomGetN, hn3, hn2]; exact hstep 2 (by decide)
    · simp only [binomRawIterN, binomRawStepN, binomGetN, hn4, hn3]; exact hstep 3 (by decide)
    · simp only [binomRawIterN, binomRawStepN, binomGetN, hn5, hn4]; exact hstep 4 (by decide)
    · simp only [binomRawIterN, binomRawStepN, binomGetN, hn6, hn5]; exact hstep 5 (by decide)
    · simp only [binomRawIterN, binomRawStepN, binomGetN, hn7, hn6]; exact hstep 6 (by decide)
    · simp only [binomRawIterN, binomRawStepN, binomGetN, hn8, hn7]; exact hstep 7 (by decide)
    · simp only [binomRawIterN, binomRawStepN, binomGetN, hn9, hn8]; exact hstep 8 (by decide)
    · simp only [binomRawIterN, binomRawStepN, binomGetN, hn10, hn9]; exact hstep 9 (by decide)

private theorem binomPmf_one_div_eq (D : Nat) (hD : 1 ≤ D) (d k : Nat) (hk : k ≤ d) :
    binomPmf (1 / (D : ℚ)) d k =
      ((Nat.choose d k * (D - 1) ^ (d - k) : Nat) : ℚ) / ((D ^ d : Nat) : ℚ) := by
  unfold binomPmf
  have hDq : (D : ℚ) ≠ 0 := by positivity
  have h1 : (1 - (1 / (D : ℚ))) = ((D - 1 : Nat) : ℚ) / (D : ℚ) := by
    rw [one_sub_div hDq, ← Nat.cast_one, ← Nat.cast_sub hD]
  rw [h1, one_div, inv_pow, div_pow]
  have hpow : (D : ℚ) ^ k * (D : ℚ) ^ (d - k) = (D : ℚ) ^ d := by
    rw [← pow_add, show k + (d - k) = d by omega]
  push_cast
  field_simp
  rw [← hpow]
  ring

private theorem binomRowToUb_p_ge (D : Nat) (hD : 1 ≤ D) (d k : Nat) (hk : k ≤ 10) :
    binomPmf (1 / (D : ℚ)) d k ≤
      ((ConvOcc.binomRowToUb (binomRawIterN D d)).getP k : ℚ) / (SCALE_160 : ℚ) := by
  have hspec := binomRawIterN_spec D d
  have hgetP : (ConvOcc.binomRowToUb (binomRawIterN D d)).getP k =
      ConvOcc.divCeil (binomGetN (binomRawIterN D d) k * SCALE_160) (binomRawIterN D d).denom := by
    unfold ConvOcc.binomRowToUb
    rw [scale160_eq_convOcc]
    interval_cases k <;> rfl
  rw [hgetP, hspec.1, hspec.2 k hk]
  by_cases hkd : k ≤ d
  · rw [binomPmf_one_div_eq D hD d k hkd]
    have hS : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160 BgsLocal.SCALE_160; positivity
    have hDen : 0 < D ^ d := Nat.pow_pos hD
    rw [le_div_iff₀ hS]
    have hce := divCeil_spec (Nat.choose d k * (D - 1) ^ (d - k) * SCALE_160) (D ^ d) hDen
    push_cast at hce ⊢
    rw [div_mul_eq_mul_div]
    exact hce
  · have hch0 : Nat.choose d k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp only [binomPmf, hch0, Nat.cast_zero, zero_mul]
    positivity

private theorem binomRowToUb_t_ge (D : Nat) (hD : 1 ≤ D) (d k : Nat) (hk : k ≤ 10) :
    average (1 / (D : ℚ)) d (fun x => if k < x then (1 : ℚ) else 0) ≤
      (binomGetT (ConvOcc.binomRowToUb (binomRawIterN D d)) k : ℚ) / (SCALE_160 : ℚ) := by
  have hspec := binomRawIterN_spec D d
  have hgetT : binomGetT (ConvOcc.binomRowToUb (binomRawIterN D d)) k =
      ConvOcc.divCeil
        (((binomRawIterN D d).denom - ∑ i ∈ Finset.range (k + 1), binomGetN (binomRawIterN D d) i) *
          SCALE_160)
        (binomRawIterN D d).denom := by
    unfold ConvOcc.binomRowToUb
    rw [scale160_eq_convOcc]
    interval_cases k <;>
      simp only [binomGetT, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, binomGetN]
  have hsumPref :
      (∑ i ∈ Finset.range (k + 1), (binomGetN (binomRawIterN D d) i : ℚ)) / ((D ^ d : Nat) : ℚ) =
        average (1 / (D : ℚ)) d (fun x => if x ≤ k then (1 : ℚ) else 0) := by
    rw [average_eq_sum_binom, Finset.sum_div]
    have h1 : (∑ x ∈ Finset.range (d + 1), binomPmf (1 / (D : ℚ)) d x * (if x ≤ k then (1 : ℚ) else 0)) =
        ∑ x ∈ Finset.range (min (d + 1) (k + 1)), binomPmf (1 / (D : ℚ)) d x := by
      have hsub : Finset.range (min (d + 1) (k + 1)) ⊆ Finset.range (d + 1) :=
        Finset.range_mono (Nat.min_le_left _ _)
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl; intro x hx
        have hxk : x ≤ k := by have := Finset.mem_range.mp hx; omega
        simp [hxk]
      · intro x hx hnot
        have hgt : ¬ x ≤ k := by simp only [Finset.mem_range] at hx hnot; omega
        simp [hgt]
    rw [h1]
    have hsub2 : Finset.range (min (d + 1) (k + 1)) ⊆ Finset.range (k + 1) :=
      Finset.range_mono (Nat.min_le_right _ _)
    symm
    rw [← Finset.sum_subset hsub2]
    · apply Finset.sum_congr rfl; intro x hx
      have hxd : x ≤ d := by have := Finset.mem_range.mp hx; omega
      have hxk : x ≤ 10 := by have := Finset.mem_range.mp hx; omega
      rw [hspec.2 x hxk, binomPmf_one_div_eq D hD d x hxd]
    · intro x hx hnot
      have hgt : d < x := by simp only [Finset.mem_range] at hx hnot; omega
      have hxk : x ≤ 10 := by have := Finset.mem_range.mp hx; omega
      rw [hspec.2 x hxk, Nat.choose_eq_zero_of_lt hgt]; simp
  have hp0 : (0 : ℚ) ≤ 1 / (D : ℚ) := by positivity
  have hp1 : (1 / (D : ℚ)) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hD)]; exact_mod_cast hD
  have hcomp : average (1 / (D : ℚ)) d (fun x => if k < x then (1 : ℚ) else 0) +
      average (1 / (D : ℚ)) d (fun x => if x ≤ k then (1 : ℚ) else 0) = 1 := by
    rw [← average_add]
    have h1 : ∀ x : Nat, (if k < x then (1 : ℚ) else 0) + (if x ≤ k then (1 : ℚ) else 0) = 1 := by
      intro x; by_cases h : k < x <;> simp [h, show ¬ (x ≤ k) ↔ k < x by omega]
    rw [average_congr _ d h1, average_const]
  have hle1 : average (1 / (D : ℚ)) d (fun x => if x ≤ k then (1 : ℚ) else 0) ≤ 1 := by
    have hnn : 0 ≤ average (1 / (D : ℚ)) d (fun x => if k < x then (1 : ℚ) else 0) :=
      average_nonneg hp0 hp1 d (fun x => by split_ifs <;> norm_num)
    linarith
  have hprefLe : (∑ i ∈ Finset.range (k + 1), binomGetN (binomRawIterN D d) i) ≤ D ^ d := by
    have hDq : (0 : ℚ) < ((D ^ d : Nat) : ℚ) := by exact_mod_cast Nat.pow_pos hD
    rw [← hsumPref, div_le_one hDq] at hle1
    exact_mod_cast (by simpa [Nat.cast_sum] using hle1 :
      ((∑ i ∈ Finset.range (k + 1), binomGetN (binomRawIterN D d) i : Nat) : ℚ) ≤ ((D ^ d : Nat) : ℚ))
  have htailEq : average (1 / (D : ℚ)) d (fun x => if k < x then (1 : ℚ) else 0) =
      ((D ^ d - ∑ i ∈ Finset.range (k + 1), binomGetN (binomRawIterN D d) i : Nat) : ℚ) /
        ((D ^ d : Nat) : ℚ) := by
    have hDq : ((D ^ d : Nat) : ℚ) ≠ 0 := by exact_mod_cast (Nat.pow_pos hD).ne'
    rw [Nat.cast_sub hprefLe, sub_div, div_self hDq, Nat.cast_sum, hsumPref]
    linarith
  rw [htailEq, hgetT, hspec.1]
  have hS : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160 BgsLocal.SCALE_160; positivity
  rw [le_div_iff₀ hS]
  have hce := divCeil_spec
    ((D ^ d - ∑ i ∈ Finset.range (k + 1), binomGetN (binomRawIterN D d) i) * SCALE_160)
    (D ^ d) (Nat.pow_pos hD)
  push_cast at hce ⊢
  rw [div_mul_eq_mul_div]
  exact hce

private theorem expShifted_eq_divCeil (row : ConvOcc.BinomUb11) (vec : ConvOcc.Vec12) (v : Nat)
    (hv : v ≤ 10) :
    ConvOcc.expShifted row vec v =
      ConvOcc.divCeil
        (binomGetT row (10 - v) * vec.v11 +
          ∑ k ∈ Finset.range (11 - v), row.getP k * vec12Get vec (v + k))
        SCALE_160 := by
  rw [scale160_eq_convOcc]
  rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨
      v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [ConvOcc.expShifted, binomGetT, ConvOcc.BinomUb11.getP, vec12Get,
      Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.zero_add] <;>
    congr 1 <;> ring

private theorem average_clamped_leN (D : Nat) (hD : 1 ≤ D) (d v : Nat) (hv : v ≤ 10)
    (vec : ConvOcc.Vec12) (f : Nat → ℚ)
    (hf : ∀ k ≤ d, f k ≤ (vec12Get vec (min (v + k) 11) : ℚ) / (SCALE_160 : ℚ)) :
    average (1 / (D : ℚ)) d f ≤
      (ConvOcc.expShifted (ConvOcc.binomRowToUb (binomRawIterN D d)) vec v : ℚ) / (SCALE_160 : ℚ) := by
  have hp0 : (0 : ℚ) ≤ 1 / (D : ℚ) := by positivity
  have hp1 : (1 / (D : ℚ)) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hD)]; exact_mod_cast hD
  rw [average_eq_sum_binom]
  have h1 : (∑ k ∈ Finset.range (d + 1), binomPmf (1 / (D : ℚ)) d k * f k) ≤
      ∑ k ∈ Finset.range (d + 1),
        binomPmf (1 / (D : ℚ)) d k * ((vec12Get vec (min (v + k) 11) : ℚ) / (SCALE_160 : ℚ)) := by
    apply Finset.sum_le_sum; intro k hk
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact mul_le_mul_of_nonneg_left (hf k hkd) (binomPmf_nonneg hp0 hp1 d k)
  refine h1.trans ?_
  have hsplit : (∑ k ∈ Finset.range (d + 1),
        binomPmf (1 / (D : ℚ)) d k * ((vec12Get vec (min (v + k) 11) : ℚ) / (SCALE_160 : ℚ))) =
      (∑ k ∈ Finset.range (d + 1),
        if k ≤ 10 - v then binomPmf (1 / (D : ℚ)) d k * ((vec12Get vec (v + k) : ℚ) / (SCALE_160 : ℚ)) else 0) +
      (∑ k ∈ Finset.range (d + 1),
        if 10 - v < k then binomPmf (1 / (D : ℚ)) d k * ((vec.v11 : ℚ) / (SCALE_160 : ℚ)) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    by_cases hk : k ≤ 10 - v
    · have hmin : min (v + k) 11 = v + k := by omega
      simp [hk, show ¬ (10 - v < k) by omega, hmin]
    · have hgt : 10 - v < k := by omega
      have hmin : min (v + k) 11 = 11 := by omega
      simp [hk, hgt, hmin, vec12Get]
  rw [hsplit]
  set row := ConvOcc.binomRowToUb (binomRawIterN D d)
  have htail : (∑ k ∈ Finset.range (d + 1),
        if 10 - v < k then binomPmf (1 / (D : ℚ)) d k * ((vec.v11 : ℚ) / (SCALE_160 : ℚ)) else 0) ≤
      ((binomGetT row (10 - v) : ℚ) / (SCALE_160 : ℚ)) * ((vec.v11 : ℚ) / (SCALE_160 : ℚ)) := by
    have heq : (∑ k ∈ Finset.range (d + 1),
          if 10 - v < k then binomPmf (1 / (D : ℚ)) d k * ((vec.v11 : ℚ) / (SCALE_160 : ℚ)) else 0) =
        average (1 / (D : ℚ)) d (fun x => if 10 - v < x then (1 : ℚ) else 0) *
          ((vec.v11 : ℚ) / (SCALE_160 : ℚ)) := by
      rw [average_eq_sum_binom, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _
      by_cases hk : 10 - v < k <;> simp [hk]
    rw [heq]
    exact mul_le_mul_of_nonneg_right (binomRowToUb_t_ge D hD d (10 - v) (by omega))
      (by unfold SCALE_160 BgsLocal.SCALE_160; positivity)
  have hhead : (∑ k ∈ Finset.range (d + 1),
        if k ≤ 10 - v then binomPmf (1 / (D : ℚ)) d k * ((vec12Get vec (v + k) : ℚ) / (SCALE_160 : ℚ)) else 0) ≤
      ∑ k ∈ Finset.range (11 - v),
        ((row.getP k : ℚ) / (SCALE_160 : ℚ)) * ((vec12Get vec (v + k) : ℚ) / (SCALE_160 : ℚ)) := by
    have hsub1 : Finset.range (min (d + 1) (11 - v)) ⊆ Finset.range (d + 1) :=
      Finset.range_mono (Nat.min_le_left _ _)
    have hsub2 : Finset.range (min (d + 1) (11 - v)) ⊆ Finset.range (11 - v) :=
      Finset.range_mono (Nat.min_le_right _ _)
    have heq1 : (∑ k ∈ Finset.range (d + 1),
          if k ≤ 10 - v then binomPmf (1 / (D : ℚ)) d k * ((vec12Get vec (v + k) : ℚ) / (SCALE_160 : ℚ)) else 0) =
        ∑ k ∈ Finset.range (min (d + 1) (11 - v)),
          binomPmf (1 / (D : ℚ)) d k * ((vec12Get vec (v + k) : ℚ) / (SCALE_160 : ℚ)) := by
      rw [← Finset.sum_subset hsub1]
      · apply Finset.sum_congr rfl; intro k hk
        have hle : k ≤ 10 - v := by have := Finset.mem_range.mp hk; omega
        simp [hle]
      · intro k hk hnot
        have hgt : ¬ k ≤ 10 - v := by simp only [Finset.mem_range] at hk hnot; omega
        simp [hgt]
    rw [heq1]
    calc ∑ k ∈ Finset.range (min (d + 1) (11 - v)),
            binomPmf (1 / (D : ℚ)) d k * ((vec12Get vec (v + k) : ℚ) / (SCALE_160 : ℚ))
        ≤ ∑ k ∈ Finset.range (min (d + 1) (11 - v)),
            ((row.getP k : ℚ) / (SCALE_160 : ℚ)) * ((vec12Get vec (v + k) : ℚ) / (SCALE_160 : ℚ)) := by
          apply Finset.sum_le_sum; intro k hk
          have hk10 : k ≤ 10 := by have := Finset.mem_range.mp hk; omega
          exact mul_le_mul_of_nonneg_right (binomRowToUb_p_ge D hD d k hk10)
            (by unfold SCALE_160 BgsLocal.SCALE_160; positivity)
      _ ≤ ∑ k ∈ Finset.range (11 - v),
            ((row.getP k : ℚ) / (SCALE_160 : ℚ)) * ((vec12Get vec (v + k) : ℚ) / (SCALE_160 : ℚ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub2
          intro k _ _; unfold SCALE_160 BgsLocal.SCALE_160; positivity
  refine (add_le_add hhead htail).trans ?_
  rw [expShifted_eq_divCeil _ _ v hv]
  have hS : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160 BgsLocal.SCALE_160; positivity
  have hcomb :
      (∑ k ∈ Finset.range (11 - v),
          ((row.getP k : ℚ) / (SCALE_160 : ℚ)) * ((vec12Get vec (v + k) : ℚ) / (SCALE_160 : ℚ))) +
        ((binomGetT row (10 - v) : ℚ) / (SCALE_160 : ℚ)) * ((vec.v11 : ℚ) / (SCALE_160 : ℚ)) =
      ((((binomGetT row (10 - v) * vec.v11 +
          ∑ k ∈ Finset.range (11 - v), row.getP k * vec12Get vec (v + k) : Nat) : ℚ) / (SCALE_160 : ℚ)) /
        (SCALE_160 : ℚ)) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, add_div, add_div, Finset.sum_div, Finset.sum_div]
    rw [add_comm]
    congr 1
    · ring
    · apply Finset.sum_congr rfl; intro k _; rw [Nat.cast_mul]; ring
  rw [hcomb, scale160_eq_convOcc]
  exact div_le_div_of_nonneg_right (divCeil_scale_spec _ |>.trans (le_of_eq rfl)) (le_of_lt hS)

/-- `Bin(d, 1/32)` (`T = 32` active within owner) PMF upper bound via `ConvOcc.binomRowUb`. -/
theorem binomRowUb_p_ge (d k : Nat) (hk : k ≤ 10) :
    binomPmf (1 / 32) d k ≤ ((ConvOcc.binomRowUb d).getP k : ℚ) / (SCALE_160 : ℚ) := by
  unfold ConvOcc.binomRowUb
  rw [binomRawIter32_eq]
  simpa using binomRowToUb_p_ge 32 (by decide) d k hk

/-- `Bin(d, 1/32)` tail upper bound via `ConvOcc.binomRowUb`. -/
theorem binomRowUb_t_ge (d k : Nat) (hk : k ≤ 10) :
    average (1 / 32) d (fun x => if k < x then (1 : ℚ) else 0) ≤
      (binomGetT (ConvOcc.binomRowUb d) k : ℚ) / (SCALE_160 : ℚ) := by
  unfold ConvOcc.binomRowUb
  rw [binomRawIter32_eq]
  simpa using binomRowToUb_t_ge 32 (by decide) d k hk

/-- `Bin(d, 1/128)` (`O_mid = 128` outsider leaves) PMF upper bound via `ConvOcc.binomRowUb128`. -/
theorem binomRowUb128_p_ge (d k : Nat) (hk : k ≤ 10) :
    binomPmf (1 / 128) d k ≤ ((ConvOcc.binomRowUb128 d).getP k : ℚ) / (SCALE_160 : ℚ) := by
  unfold ConvOcc.binomRowUb128
  rw [binomRawIter128_eq]
  simpa using binomRowToUb_p_ge 128 (by decide) d k hk

/-- `Bin(d, 1/128)` tail upper bound via `ConvOcc.binomRowUb128`. -/
theorem binomRowUb128_t_ge (d k : Nat) (hk : k ≤ 10) :
    average (1 / 128) d (fun x => if k < x then (1 : ℚ) else 0) ≤
      (binomGetT (ConvOcc.binomRowUb128 d) k : ℚ) / (SCALE_160 : ℚ) := by
  unfold ConvOcc.binomRowUb128
  rw [binomRawIter128_eq]
  simpa using binomRowToUb_t_ge 128 (by decide) d k hk

/-- `Bin(d, 1/16)` (`O_0 = 16` top `uIdx` owner trees) PMF upper bound via `ConvOcc.binomRowUb16`. -/
theorem binomRowUb16_p_ge (d k : Nat) (hk : k ≤ 10) :
    binomPmf (1 / 16) d k ≤ ((ConvOcc.binomRowUb16 d).getP k : ℚ) / (SCALE_160 : ℚ) := by
  unfold ConvOcc.binomRowUb16
  rw [binomRawIter16_eq]
  simpa using binomRowToUb_p_ge 16 (by decide) d k hk

/-- `Bin(d, 1/16)` tail upper bound via `ConvOcc.binomRowUb16`. -/
theorem binomRowUb16_t_ge (d k : Nat) (hk : k ≤ 10) :
    average (1 / 16) d (fun x => if k < x then (1 : ℚ) else 0) ≤
      (binomGetT (ConvOcc.binomRowUb16 d) k : ℚ) / (SCALE_160 : ℚ) := by
  unfold ConvOcc.binomRowUb16
  rw [binomRawIter16_eq]
  simpa using binomRowToUb_t_ge 16 (by decide) d k hk

/-- Master clamped expectation bound for `Bin(d, 1/32)` (`T = 32`). -/
theorem average_clamped_le32 (d v : Nat) (hv : v ≤ 10) (vec : ConvOcc.Vec12) (f : Nat → ℚ)
    (hf : ∀ k ≤ d, f k ≤ (vec12Get vec (min (v + k) 11) : ℚ) / (SCALE_160 : ℚ)) :
    average (1 / 32) d f ≤ (ConvOcc.expShifted (ConvOcc.binomRowUb d) vec v : ℚ) / (SCALE_160 : ℚ) := by
  unfold ConvOcc.binomRowUb
  rw [binomRawIter32_eq]
  simpa using average_clamped_leN 32 (by decide) d v hv vec f hf

/-- Master clamped expectation bound for `Bin(d, 1/128)` (`O_mid = 128`). -/
theorem average_clamped_le128 (d v : Nat) (hv : v ≤ 10) (vec : ConvOcc.Vec12) (f : Nat → ℚ)
    (hf : ∀ k ≤ d, f k ≤ (vec12Get vec (min (v + k) 11) : ℚ) / (SCALE_160 : ℚ)) :
    average (1 / 128) d f ≤
      (ConvOcc.expShifted (ConvOcc.binomRowUb128 d) vec v : ℚ) / (SCALE_160 : ℚ) := by
  unfold ConvOcc.binomRowUb128
  rw [binomRawIter128_eq]
  simpa using average_clamped_leN 128 (by decide) d v hv vec f hf

/-- Master clamped expectation bound for `Bin(d, 1/16)` (`O_0 = 16`). -/
theorem average_clamped_le16 (d v : Nat) (hv : v ≤ 10) (vec : ConvOcc.Vec12) (f : Nat → ℚ)
    (hf : ∀ k ≤ d, f k ≤ (vec12Get vec (min (v + k) 11) : ℚ) / (SCALE_160 : ℚ)) :
    average (1 / 16) d f ≤
      (ConvOcc.expShifted (ConvOcc.binomRowUb16 d) vec v : ℚ) / (SCALE_160 : ℚ) := by
  unfold ConvOcc.binomRowUb16
  rw [binomRawIter16_eq]
  simpa using average_clamped_leN 16 (by decide) d v hv vec f hf

/-- Agreement of `ConvOcc.fuD180` (`v ≤ 3` table, `SCALE` above) and `BgsLocal.fUb160` on `1 ≤ v ≤ j ≤ 10`. -/
theorem fuD180_eq_fUb160 (j v : Nat) (hj1 : 1 ≤ j) (hj10 : j ≤ 10) (hv1 : 1 ≤ v) (hvj : v ≤ j) :
    ConvOcc.fuD180 j v = BgsLocal.fUb160 j v := by
  interval_cases j <;> interval_cases v <;> decide

theorem wfEntry_ge (j v : Nat) (hj1 : 1 ≤ j) (hj10 : j ≤ 10) (hv1 : 1 ≤ v) (hvj : v ≤ j) :
    binomPmf (1 / 32) j v * ((BgsLocal.fUb160 j v : ℚ) / (SCALE_160 : ℚ)) ≤
      (ConvOcc.wfEntry ConvOcc.fuD180 j v : ℚ) / (SCALE_160 : ℚ) := by
  have hS : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160 BgsLocal.SCALE_160; positivity
  have h1 := mul_le_mul_of_nonneg_right (binomRowUb_p_ge j v (by omega))
    (by unfold SCALE_160 BgsLocal.SCALE_160; positivity :
      (0 : ℚ) ≤ (BgsLocal.fUb160 j v : ℚ) / (SCALE_160 : ℚ))
  refine h1.trans ?_
  unfold ConvOcc.wfEntry
  rw [fuD180_eq_fUb160 j v hj1 hj10 hv1 hvj, ← scale160_eq_convOcc]
  have hcomb : (((ConvOcc.binomRowUb j).getP v : ℚ) / (SCALE_160 : ℚ)) *
        ((BgsLocal.fUb160 j v : ℚ) / (SCALE_160 : ℚ)) =
      ((((ConvOcc.binomRowUb j).getP v * BgsLocal.fUb160 j v : Nat) : ℚ) / (SCALE_160 : ℚ)) /
        (SCALE_160 : ℚ) := by
    rw [Nat.cast_mul]; ring
  rw [hcomb]
  exact div_le_div_of_nonneg_right (by rw [scale160_eq_convOcc]; exact divCeil_scale_spec _)
    (le_of_lt hS)

theorem win11Iter128_spec : ∀ q : Nat,
    (ConvOcc.win11Iter128 q).1 = ConvOcc.binomRawIter128 q ∧
    ∀ j ≤ 10, win11Get (ConvOcc.win11Iter128 q).2 j = ConvOcc.binomRowUb128 (q - j) := by
  intro q
  induction q with
  | zero =>
    refine ⟨rfl, fun j hj => ?_⟩
    interval_cases j <;> rfl
  | succ q ih =>
    rcases ih with ⟨hraw, hget⟩
    refine ⟨by simp [ConvOcc.win11Iter128, ConvOcc.binomRawIter128, hraw], fun j hj => ?_⟩
    interval_cases j
    · simp [ConvOcc.win11Iter128, ConvOcc.win11Shift, win11Get, ConvOcc.binomRowUb128,
        ConvOcc.binomRawIter128, hraw]
    · simp only [ConvOcc.win11Iter128, ConvOcc.win11Shift, win11Get]; exact hget 0 (by decide)
    · simp only [ConvOcc.win11Iter128, ConvOcc.win11Shift, win11Get]; exact hget 1 (by decide)
    · simp only [ConvOcc.win11Iter128, ConvOcc.win11Shift, win11Get]; exact hget 2 (by decide)
    · simp only [ConvOcc.win11Iter128, ConvOcc.win11Shift, win11Get]; exact hget 3 (by decide)
    · simp only [ConvOcc.win11Iter128, ConvOcc.win11Shift, win11Get]; exact hget 4 (by decide)
    · simp only [ConvOcc.win11Iter128, ConvOcc.win11Shift, win11Get]; exact hget 5 (by decide)
    · simp only [ConvOcc.win11Iter128, ConvOcc.win11Shift, win11Get]; exact hget 6 (by decide)
    · simp only [ConvOcc.win11Iter128, ConvOcc.win11Shift, win11Get]; exact hget 7 (by decide)
    · simp only [ConvOcc.win11Iter128, ConvOcc.win11Shift, win11Get]; exact hget 8 (by decide)
    · simp only [ConvOcc.win11Iter128, ConvOcc.win11Shift, win11Get]; exact hget 9 (by decide)

private theorem vec12Get_1 (u : ConvOcc.Vec12) : vec12Get u 1 = u.v1 := rfl
private theorem vec12Get_2 (u : ConvOcc.Vec12) : vec12Get u 2 = u.v2 := rfl
private theorem vec12Get_3 (u : ConvOcc.Vec12) : vec12Get u 3 = u.v3 := rfl
private theorem vec12Get_4 (u : ConvOcc.Vec12) : vec12Get u 4 = u.v4 := rfl
private theorem vec12Get_5 (u : ConvOcc.Vec12) : vec12Get u 5 = u.v5 := rfl
private theorem vec12Get_6 (u : ConvOcc.Vec12) : vec12Get u 6 = u.v6 := rfl
private theorem vec12Get_7 (u : ConvOcc.Vec12) : vec12Get u 7 = u.v7 := rfl
private theorem vec12Get_8 (u : ConvOcc.Vec12) : vec12Get u 8 = u.v8 := rfl
private theorem vec12Get_9 (u : ConvOcc.Vec12) : vec12Get u 9 = u.v9 := rfl
private theorem vec12Get_10 (u : ConvOcc.Vec12) : vec12Get u 10 = u.v10 := rfl

private theorem clampedStepWin_v1 (wf : ConvOcc.WfTable) (w : ConvOcc.Win11) (vec : ConvOcc.Vec12) :
    (ConvOcc.clampedStepWin wf w vec).v1 =
      ConvOcc.divCeil (wf.w1_1 * ConvOcc.expShifted w.r1 vec 1) SCALE_160 := rfl
private theorem clampedStepWin_v2 (wf : ConvOcc.WfTable) (w : ConvOcc.Win11) (vec : ConvOcc.Vec12) :
    (ConvOcc.clampedStepWin wf w vec).v2 =
      ConvOcc.divCeil (wf.w2_1 * ConvOcc.expShifted w.r2 vec 1 + wf.w2_2 * ConvOcc.expShifted w.r2 vec 2) SCALE_160 := rfl
private theorem clampedStepWin_v3 (wf : ConvOcc.WfTable) (w : ConvOcc.Win11) (vec : ConvOcc.Vec12) :
    (ConvOcc.clampedStepWin wf w vec).v3 =
      ConvOcc.divCeil (wf.w3_1 * ConvOcc.expShifted w.r3 vec 1 + wf.w3_2 * ConvOcc.expShifted w.r3 vec 2 + wf.w3_3 * ConvOcc.expShifted w.r3 vec 3) SCALE_160 := rfl
private theorem clampedStepWin_v4 (wf : ConvOcc.WfTable) (w : ConvOcc.Win11) (vec : ConvOcc.Vec12) :
    (ConvOcc.clampedStepWin wf w vec).v4 =
      ConvOcc.divCeil (wf.w4_1 * ConvOcc.expShifted w.r4 vec 1 + wf.w4_2 * ConvOcc.expShifted w.r4 vec 2 + wf.w4_3 * ConvOcc.expShifted w.r4 vec 3 + wf.w4_4 * ConvOcc.expShifted w.r4 vec 4) SCALE_160 := rfl
private theorem clampedStepWin_v5 (wf : ConvOcc.WfTable) (w : ConvOcc.Win11) (vec : ConvOcc.Vec12) :
    (ConvOcc.clampedStepWin wf w vec).v5 =
      ConvOcc.divCeil (wf.w5_1 * ConvOcc.expShifted w.r5 vec 1 + wf.w5_2 * ConvOcc.expShifted w.r5 vec 2 + wf.w5_3 * ConvOcc.expShifted w.r5 vec 3 + wf.w5_4 * ConvOcc.expShifted w.r5 vec 4 + wf.w5_5 * ConvOcc.expShifted w.r5 vec 5) SCALE_160 := rfl
private theorem clampedStepWin_v6 (wf : ConvOcc.WfTable) (w : ConvOcc.Win11) (vec : ConvOcc.Vec12) :
    (ConvOcc.clampedStepWin wf w vec).v6 =
      ConvOcc.divCeil (wf.w6_1 * ConvOcc.expShifted w.r6 vec 1 + wf.w6_2 * ConvOcc.expShifted w.r6 vec 2 + wf.w6_3 * ConvOcc.expShifted w.r6 vec 3 + wf.w6_4 * ConvOcc.expShifted w.r6 vec 4 + wf.w6_5 * ConvOcc.expShifted w.r6 vec 5 + wf.w6_6 * ConvOcc.expShifted w.r6 vec 6) SCALE_160 := rfl
private theorem clampedStepWin_v7 (wf : ConvOcc.WfTable) (w : ConvOcc.Win11) (vec : ConvOcc.Vec12) :
    (ConvOcc.clampedStepWin wf w vec).v7 =
      ConvOcc.divCeil (wf.w7_1 * ConvOcc.expShifted w.r7 vec 1 + wf.w7_2 * ConvOcc.expShifted w.r7 vec 2 + wf.w7_3 * ConvOcc.expShifted w.r7 vec 3 + wf.w7_4 * ConvOcc.expShifted w.r7 vec 4 + wf.w7_5 * ConvOcc.expShifted w.r7 vec 5 + wf.w7_6 * ConvOcc.expShifted w.r7 vec 6 + wf.w7_7 * ConvOcc.expShifted w.r7 vec 7) SCALE_160 := rfl
private theorem clampedStepWin_v8 (wf : ConvOcc.WfTable) (w : ConvOcc.Win11) (vec : ConvOcc.Vec12) :
    (ConvOcc.clampedStepWin wf w vec).v8 =
      ConvOcc.divCeil (wf.w8_1 * ConvOcc.expShifted w.r8 vec 1 + wf.w8_2 * ConvOcc.expShifted w.r8 vec 2 + wf.w8_3 * ConvOcc.expShifted w.r8 vec 3 + wf.w8_4 * ConvOcc.expShifted w.r8 vec 4 + wf.w8_5 * ConvOcc.expShifted w.r8 vec 5 + wf.w8_6 * ConvOcc.expShifted w.r8 vec 6 + wf.w8_7 * ConvOcc.expShifted w.r8 vec 7 + wf.w8_8 * ConvOcc.expShifted w.r8 vec 8) SCALE_160 := rfl
private theorem clampedStepWin_v9 (wf : ConvOcc.WfTable) (w : ConvOcc.Win11) (vec : ConvOcc.Vec12) :
    (ConvOcc.clampedStepWin wf w vec).v9 =
      ConvOcc.divCeil (wf.w9_1 * ConvOcc.expShifted w.r9 vec 1 + wf.w9_2 * ConvOcc.expShifted w.r9 vec 2 + wf.w9_3 * ConvOcc.expShifted w.r9 vec 3 + wf.w9_4 * ConvOcc.expShifted w.r9 vec 4 + wf.w9_5 * ConvOcc.expShifted w.r9 vec 5 + wf.w9_6 * ConvOcc.expShifted w.r9 vec 6 + wf.w9_7 * ConvOcc.expShifted w.r9 vec 7 + wf.w9_8 * ConvOcc.expShifted w.r9 vec 8 + wf.w9_9 * ConvOcc.expShifted w.r9 vec 9) SCALE_160 := rfl
private theorem clampedStepWin_v10 (wf : ConvOcc.WfTable) (w : ConvOcc.Win11) (vec : ConvOcc.Vec12) :
    (ConvOcc.clampedStepWin wf w vec).v10 =
      ConvOcc.divCeil (wf.w10_1 * ConvOcc.expShifted w.r10 vec 1 + wf.w10_2 * ConvOcc.expShifted w.r10 vec 2 + wf.w10_3 * ConvOcc.expShifted w.r10 vec 3 + wf.w10_4 * ConvOcc.expShifted w.r10 vec 4 + wf.w10_5 * ConvOcc.expShifted w.r10 vec 5 + wf.w10_6 * ConvOcc.expShifted w.r10 vec 6 + wf.w10_7 * ConvOcc.expShifted w.r10 vec 7 + wf.w10_8 * ConvOcc.expShifted w.r10 vec 8 + wf.w10_9 * ConvOcc.expShifted w.r10 vec 9 + wf.w10_10 * ConvOcc.expShifted w.r10 vec 10) SCALE_160 := rfl

theorem clampedStep_get_eq (q j : Nat) (hj1 : 1 ≤ j) (hj10 : j ≤ 10) (vec : ConvOcc.Vec12) :
    vec12Get (ConvOcc.clampedStepWin (ConvOcc.mkWfTable ConvOcc.fuD180) (ConvOcc.win11Iter128 q).2 vec) j =
      ConvOcc.divCeil
        (∑ v ∈ Finset.range j,
          ConvOcc.wfEntry ConvOcc.fuD180 j (v + 1) *
            ConvOcc.expShifted (ConvOcc.binomRowUb128 (q - j)) vec (v + 1))
        SCALE_160 := by
  have hw := (win11Iter128_spec q).2
  let wf := ConvOcc.mkWfTable ConvOcc.fuD180
  change vec12Get (ConvOcc.clampedStepWin wf (ConvOcc.win11Iter128 q).2 vec) j = _
  rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [vec12Get_1, clampedStepWin_v1,
        show wf.w1_1 = ConvOcc.wfEntry ConvOcc.fuD180 1 1 from rfl,
        show (ConvOcc.win11Iter128 q).2.r1 = ConvOcc.binomRowUb128 (q - 1) from hw 1 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec12Get_2, clampedStepWin_v2,
        show wf.w2_1 = ConvOcc.wfEntry ConvOcc.fuD180 2 1 from rfl,
        show wf.w2_2 = ConvOcc.wfEntry ConvOcc.fuD180 2 2 from rfl,
        show (ConvOcc.win11Iter128 q).2.r2 = ConvOcc.binomRowUb128 (q - 2) from hw 2 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec12Get_3, clampedStepWin_v3,
        show wf.w3_1 = ConvOcc.wfEntry ConvOcc.fuD180 3 1 from rfl,
        show wf.w3_2 = ConvOcc.wfEntry ConvOcc.fuD180 3 2 from rfl,
        show wf.w3_3 = ConvOcc.wfEntry ConvOcc.fuD180 3 3 from rfl,
        show (ConvOcc.win11Iter128 q).2.r3 = ConvOcc.binomRowUb128 (q - 3) from hw 3 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec12Get_4, clampedStepWin_v4,
        show wf.w4_1 = ConvOcc.wfEntry ConvOcc.fuD180 4 1 from rfl,
        show wf.w4_2 = ConvOcc.wfEntry ConvOcc.fuD180 4 2 from rfl,
        show wf.w4_3 = ConvOcc.wfEntry ConvOcc.fuD180 4 3 from rfl,
        show wf.w4_4 = ConvOcc.wfEntry ConvOcc.fuD180 4 4 from rfl,
        show (ConvOcc.win11Iter128 q).2.r4 = ConvOcc.binomRowUb128 (q - 4) from hw 4 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec12Get_5, clampedStepWin_v5,
        show wf.w5_1 = ConvOcc.wfEntry ConvOcc.fuD180 5 1 from rfl,
        show wf.w5_2 = ConvOcc.wfEntry ConvOcc.fuD180 5 2 from rfl,
        show wf.w5_3 = ConvOcc.wfEntry ConvOcc.fuD180 5 3 from rfl,
        show wf.w5_4 = ConvOcc.wfEntry ConvOcc.fuD180 5 4 from rfl,
        show wf.w5_5 = ConvOcc.wfEntry ConvOcc.fuD180 5 5 from rfl,
        show (ConvOcc.win11Iter128 q).2.r5 = ConvOcc.binomRowUb128 (q - 5) from hw 5 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec12Get_6, clampedStepWin_v6,
        show wf.w6_1 = ConvOcc.wfEntry ConvOcc.fuD180 6 1 from rfl,
        show wf.w6_2 = ConvOcc.wfEntry ConvOcc.fuD180 6 2 from rfl,
        show wf.w6_3 = ConvOcc.wfEntry ConvOcc.fuD180 6 3 from rfl,
        show wf.w6_4 = ConvOcc.wfEntry ConvOcc.fuD180 6 4 from rfl,
        show wf.w6_5 = ConvOcc.wfEntry ConvOcc.fuD180 6 5 from rfl,
        show wf.w6_6 = ConvOcc.wfEntry ConvOcc.fuD180 6 6 from rfl,
        show (ConvOcc.win11Iter128 q).2.r6 = ConvOcc.binomRowUb128 (q - 6) from hw 6 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec12Get_7, clampedStepWin_v7,
        show wf.w7_1 = ConvOcc.wfEntry ConvOcc.fuD180 7 1 from rfl,
        show wf.w7_2 = ConvOcc.wfEntry ConvOcc.fuD180 7 2 from rfl,
        show wf.w7_3 = ConvOcc.wfEntry ConvOcc.fuD180 7 3 from rfl,
        show wf.w7_4 = ConvOcc.wfEntry ConvOcc.fuD180 7 4 from rfl,
        show wf.w7_5 = ConvOcc.wfEntry ConvOcc.fuD180 7 5 from rfl,
        show wf.w7_6 = ConvOcc.wfEntry ConvOcc.fuD180 7 6 from rfl,
        show wf.w7_7 = ConvOcc.wfEntry ConvOcc.fuD180 7 7 from rfl,
        show (ConvOcc.win11Iter128 q).2.r7 = ConvOcc.binomRowUb128 (q - 7) from hw 7 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec12Get_8, clampedStepWin_v8,
        show wf.w8_1 = ConvOcc.wfEntry ConvOcc.fuD180 8 1 from rfl,
        show wf.w8_2 = ConvOcc.wfEntry ConvOcc.fuD180 8 2 from rfl,
        show wf.w8_3 = ConvOcc.wfEntry ConvOcc.fuD180 8 3 from rfl,
        show wf.w8_4 = ConvOcc.wfEntry ConvOcc.fuD180 8 4 from rfl,
        show wf.w8_5 = ConvOcc.wfEntry ConvOcc.fuD180 8 5 from rfl,
        show wf.w8_6 = ConvOcc.wfEntry ConvOcc.fuD180 8 6 from rfl,
        show wf.w8_7 = ConvOcc.wfEntry ConvOcc.fuD180 8 7 from rfl,
        show wf.w8_8 = ConvOcc.wfEntry ConvOcc.fuD180 8 8 from rfl,
        show (ConvOcc.win11Iter128 q).2.r8 = ConvOcc.binomRowUb128 (q - 8) from hw 8 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec12Get_9, clampedStepWin_v9,
        show wf.w9_1 = ConvOcc.wfEntry ConvOcc.fuD180 9 1 from rfl,
        show wf.w9_2 = ConvOcc.wfEntry ConvOcc.fuD180 9 2 from rfl,
        show wf.w9_3 = ConvOcc.wfEntry ConvOcc.fuD180 9 3 from rfl,
        show wf.w9_4 = ConvOcc.wfEntry ConvOcc.fuD180 9 4 from rfl,
        show wf.w9_5 = ConvOcc.wfEntry ConvOcc.fuD180 9 5 from rfl,
        show wf.w9_6 = ConvOcc.wfEntry ConvOcc.fuD180 9 6 from rfl,
        show wf.w9_7 = ConvOcc.wfEntry ConvOcc.fuD180 9 7 from rfl,
        show wf.w9_8 = ConvOcc.wfEntry ConvOcc.fuD180 9 8 from rfl,
        show wf.w9_9 = ConvOcc.wfEntry ConvOcc.fuD180 9 9 from rfl,
        show (ConvOcc.win11Iter128 q).2.r9 = ConvOcc.binomRowUb128 (q - 9) from hw 9 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  · rw [vec12Get_10, clampedStepWin_v10,
        show wf.w10_1 = ConvOcc.wfEntry ConvOcc.fuD180 10 1 from rfl,
        show wf.w10_2 = ConvOcc.wfEntry ConvOcc.fuD180 10 2 from rfl,
        show wf.w10_3 = ConvOcc.wfEntry ConvOcc.fuD180 10 3 from rfl,
        show wf.w10_4 = ConvOcc.wfEntry ConvOcc.fuD180 10 4 from rfl,
        show wf.w10_5 = ConvOcc.wfEntry ConvOcc.fuD180 10 5 from rfl,
        show wf.w10_6 = ConvOcc.wfEntry ConvOcc.fuD180 10 6 from rfl,
        show wf.w10_7 = ConvOcc.wfEntry ConvOcc.fuD180 10 7 from rfl,
        show wf.w10_8 = ConvOcc.wfEntry ConvOcc.fuD180 10 8 from rfl,
        show wf.w10_9 = ConvOcc.wfEntry ConvOcc.fuD180 10 9 from rfl,
        show wf.w10_10 = ConvOcc.wfEntry ConvOcc.fuD180 10 10 from rfl,
        show (ConvOcc.win11Iter128 q).2.r10 = ConvOcc.binomRowUb128 (q - 10) from hw 10 (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]

/-! ### 2b. Base load `Bin(2^40, 1/INST)` (`INST = 112206020190`) -/

/-- One-sided `(1 - 1/INST)^(2^k)` (`k` rounded-up squarings). -/
def yPow : Nat → Nat
  | 0 => ConvOcc.divCeil ((INST - 1) * SCALE_160) INST
  | k + 1 => let y := yPow k; ConvOcc.divCeil (y * y) SCALE_160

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
    exact div_le_div_of_nonneg_right
      (by rw [scale160_eq_convOcc]; exact divCeil_scale_spec _) (le_of_lt hS)

/-- `2^160` one-sided `Pr[Bin(2^40, 1/INST) = q]`. -/
def pmfUb160 (q : Nat) : Nat :=
  ConvOcc.divCeil (yPow 40 * 2 ^ (40 * q)) (q.factorial * (INST - 1) ^ q)

theorem binomPmf_inst_le (q : Nat) (hq : q ≤ LIFETIME) :
    binomPmf (1 / (INST : ℚ)) LIFETIME q ≤ (pmfUb160 q : ℚ) / (SCALE_160 : ℚ) := by
  unfold binomPmf pmfUb160
  have hS : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160 BgsLocal.SCALE_160; positivity
  have hI1 : 0 < INST - 1 := by unfold INST; decide
  have hdxPos : (0 : ℚ) < ((INST - 1 : Nat) : ℚ) ^ q := by positivity
  have hfacPos : (0 : ℚ) < (q.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos q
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
  ConvOcc.divCeil (SCALE_160 * (2 ^ 40) ^ (Q_MAX + 1)) ((Q_MAX + 1).factorial * INST ^ (Q_MAX + 1))

def evalBgsTotLit : Nat :=
  (∑ i ∈ Finset.range Q_MAX,
      ConvOcc.divCeil (pmfUb160 (i + 1) * ConvOcc.clampedC160 ConvOcc.fuD180 (i + 1)) SCALE_160) +
    tailUb160

theorem evalBgsTot160_eq_sum :
    evalBgsTotLit =
      (∑ i ∈ Finset.range Q_MAX,
          ConvOcc.divCeil (pmfUb160 (i + 1) * ConvOcc.clampedC160 ConvOcc.fuD180 (i + 1)) SCALE_160) +
        tailUb160 := rfl

/-- Clamped rational upper bound function `bgsCoverUb q` on `ConvOcc.clampedC160 ConvOcc.fuD180`. -/
def bgsCoverUb (q : Nat) : ℚ :=
  if q = 0 then 0
  else if q ≤ Q_MAX then (ConvOcc.clampedC160 ConvOcc.fuD180 q : ℚ) / (SCALE_160 : ℚ)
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

/-- `E_{Q ~ Bin(2^40, 1/INST)}[bgsCoverUb Q] ≤ evalBgsTotLit / 2^160`. -/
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
        ((∑ i ∈ Finset.range Q_MAX,
            ConvOcc.divCeil (pmfUb160 (i + 1) * ConvOcc.clampedC160 ConvOcc.fuD180 (i + 1)) SCALE_160 :
            Nat) : ℚ) / (SCALE_160 : ℚ) := by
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
      have h1 := mul_le_mul_of_nonneg_right hpmf
        (div_nonneg (Nat.cast_nonneg (ConvOcc.clampedC160 ConvOcc.fuD180 (i + 1))) (le_of_lt hS))
      refine h1.trans ?_
      have hcomb : ((pmfUb160 (i + 1) : ℚ) / (SCALE_160 : ℚ)) *
            ((ConvOcc.clampedC160 ConvOcc.fuD180 (i + 1) : ℚ) / (SCALE_160 : ℚ)) =
          (((pmfUb160 (i + 1) * ConvOcc.clampedC160 ConvOcc.fuD180 (i + 1) : Nat) : ℚ) /
            (SCALE_160 : ℚ)) / (SCALE_160 : ℚ) := by
        rw [Nat.cast_mul]; ring
      rw [hcomb]
      exact div_le_div_of_nonneg_right
        (by rw [scale160_eq_convOcc]; exact divCeil_scale_spec _) (le_of_lt hS)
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

/-- Rational form of the `9L5-2883` occupancy clause `p_acc · covscale · E[C] ≤ allow`
    (`p_acc = P / 2^205`, `covscale = 2^30 / (2^30 - 4)`). -/
theorem occ_frac (P E S NUM DEN : ℚ) (hS : 0 < S) (hD : 0 < DEN)
    (h : P * E * 1073741824 * DEN ≤ NUM * S * 2 ^ 205 * 1073741820) :
    P / 2 ^ 205 * (1073741824 / 1073741820) * (E / S) ≤ NUM / DEN := by
  have hW : (0 : ℚ) < 2 ^ 205 * 1073741820 * S := by positivity
  rw [le_div_iff₀ hD]
  have heq : P / 2 ^ 205 * (1073741824 / 1073741820) * (E / S) * DEN =
      (P * E * 1073741824 * DEN) / (2 ^ 205 * 1073741820 * S) := by
    field_simp
  rw [heq, div_le_iff₀ hW]
  linarith

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ
