import ShrincsGolfCandidate.Wct5.WctTriples
import ShrincsGolfCandidate.Wct5.Codebook
import Mathlib.RingTheory.Polynomial.Pochhammer
import VCVio.EvalDist.Expectation

/-!
# Exact het_3437 Mixed-Height Occupancy Bound (`E_h[coverageDensity(h)] ≤ 1 / 2^129`)

Proves the exact rational binomial occupancy bound for `het_3437` (`S = 3,436` B):
- `LIFETIME = 2^40`, `H = 43` (`p = 2^-43`, `λ = n * p ≤ 1/8`).
- `k = 5` independent WCT trees with mixed heights `h_c = [10, 9, 9, 9, 9]` (`C_0 = 1024`,
  `C_1..4 = 512`), `L_c = 4`, `w_c = 43`, `V_c = 51`, `M = WCT_M = 24,144`, `15`-bit zero gate
  + 5× `WCT_M / 2^15` acceptance gate (`WCT_M^5 / 2^90`).
- Using `WctTriples.card_wctUnrankDomTriples_le` (`WCT_TRIPLES = 959,195,445,352`), each single
  WCT tree of height `h` (`C = 2^h`) after `r` hits at a hypertree leaf has expected coverage
  probability bounded exactly (with zero rounding loss) by
    `(6*C^2*M^2 * falling r 1 + 3*C*T2 * falling r 2 + M^3 * falling r 3) / (6*C^3*M^3)`.
- Expanding the mixed-height product `wctTreeBound 10 r * (wctTreeBound 9 r)^4` in the
  falling-factorial basis with exact nonnegative integer coefficients and evaluating via
  `average_falling` at `λ ≤ 1/8` yields:
    `expectedValue (sampleTape n) coverageDensity ≤ 1 / 2^129`
  (in fact `≈ 0.9990431 / 2^129`, with zero floating-point or rounding approximations).
-/

namespace ShrincsGolfCandidate.Wct5.Security.WctOccupancy

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Codebook
open ShrincsGolfCandidate.Wct5.WctTriples
open scoped BigOperators ENNReal

set_option maxHeartbeats 800000
attribute [local irreducible] wctUnrank

/-! ### 1. Exact Binomial Expectation & Falling Factorials (Rational) -/

/-- Expectation after `n` independent Bernoulli increments of probability `p`. -/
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

/-! ### 2. Exact Mixed-Height Falling-Factorial Integer Polynomial Arithmetic -/

theorem falling_mul_1 (r j : Nat) :
    falling r j * falling r 1 = falling r (j + 1) + (j : ℚ) * falling r j := by
  unfold falling
  by_cases h : j ≤ r
  · rw [Nat.descFactorial_one, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h]; ring
  · have hzero : r.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    have hzero1 : r.descFactorial (j + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hzero, hzero1]; norm_num

theorem falling_mul_2 (r j : Nat) :
    falling r j * falling r 2 =
      falling r (j + 2) + (2 * j : Nat) * falling r (j + 1) + (j * (j - 1) : Nat) * falling r j := by
  have h2 : falling r 2 = falling r 1 * falling r 1 - falling r 1 := by
    have := falling_mul_1 r 1; push_cast at this; linarith
  rw [h2, mul_sub, ← mul_assoc, falling_mul_1 r j, add_mul, falling_mul_1 r (j + 1),
      mul_assoc, falling_mul_1 r j]
  cases j with
  | zero => simp
  | succ j => push_cast; ring

theorem falling_mul_3 (r j : Nat) :
    falling r j * falling r 3 =
      falling r (j + 3) + (3 * j : Nat) * falling r (j + 2) +
      (3 * j * (j - 1) : Nat) * falling r (j + 1) + (j * (j - 1) * (j - 2) : Nat) * falling r j := by
  have h3 : falling r 3 = falling r 2 * falling r 1 - 2 * falling r 2 := by
    have := falling_mul_1 r 2; push_cast at this; linarith
  rw [h3, mul_sub, ← mul_assoc, mul_left_comm (falling r j) 2 (falling r 2),
      falling_mul_2 r j, add_mul, add_mul,
      falling_mul_1 r (j + 2), mul_assoc, falling_mul_1 r (j + 1), mul_assoc, falling_mul_1 r j]
  match j with
  | 0 => simp only [Nat.mul_zero, Nat.zero_sub, Nat.cast_zero, zero_mul, add_zero, zero_add]; ring
  | 1 => simp only [Nat.reduceAdd, Nat.mul_one, Nat.sub_self, Nat.mul_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, add_zero]; ring
  | k + 2 =>
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
    push_cast; ring

def evalFallingIdx (r : Nat) : Nat → List Nat → ℚ
  | _, [] => 0
  | j, c :: cs => (c : ℚ) * falling r j + evalFallingIdx r (j + 1) cs

def evalPowIdx (x : ℚ) : Nat → List Nat → ℚ
  | _, [] => 0
  | j, c :: cs => (c : ℚ) * x ^ j + evalPowIdx x (j + 1) cs

/-- Add `val` at index `idx` in a coefficient list (extending with zeros as needed). -/
def addAt : List Nat → Nat → Nat → List Nat
  | [], 0, v => [v]
  | [], n + 1, v => 0 :: addAt [] n v
  | c :: cs, 0, v => (c + v) :: cs
  | c :: cs, n + 1, v => c :: addAt cs n v

private theorem evalFallingIdx_addAt (r : Nat) :
    ∀ (cs : List Nat) (base idx v : Nat),
      evalFallingIdx r base (addAt cs idx v) =
        evalFallingIdx r base cs + (v : ℚ) * falling r (base + idx) := by
  intro cs
  induction cs with
  | nil =>
    intro base idx v
    induction idx generalizing base with
    | zero => simp [addAt, evalFallingIdx]
    | succ idx ih =>
      simp only [addAt, evalFallingIdx, Nat.cast_zero, zero_mul, zero_add]
      rw [ih (base + 1), show base + 1 + idx = base + (idx + 1) by omega]
      simp [evalFallingIdx]
  | cons c cs ih =>
    intro base idx v
    cases idx with
    | zero => simp [addAt, evalFallingIdx]; ring
    | succ idx =>
      simp only [addAt, evalFallingIdx]
      rw [ih (base + 1) idx v, show base + 1 + idx = base + (idx + 1) by omega]
      ring

/-- Multiply a falling-factorial polynomial by `a1 * falling r 1 + a2 * falling r 2 + a3 * falling r 3`. -/
def stepWctPolyAux (a1 a2 a3 j : Nat) : List Nat → List Nat → List Nat
  | [], acc => acc
  | c :: cs, acc =>
    let acc1 := addAt (addAt acc (j + 1) (a1 * c)) j (a1 * c * j)
    let acc2 := addAt (addAt (addAt acc1 (j + 2) (a2 * c)) (j + 1) (a2 * c * (2 * j))) j (a2 * c * (j * (j - 1)))
    let acc3 := addAt (addAt (addAt (addAt acc2 (j + 3) (a3 * c)) (j + 2) (a3 * c * (3 * j))) (j + 1) (a3 * c * (3 * j * (j - 1)))) j (a3 * c * (j * (j - 1) * (j - 2)))
    stepWctPolyAux a1 a2 a3 (j + 1) cs acc3

def stepWctPoly (a1 a2 a3 : Nat) (cs : List Nat) : List Nat := stepWctPolyAux a1 a2 a3 0 cs []

/-- Exact integer numerator coefficients for one WCT tree of height `h` (`C = 2^h`), over `wctDen h`. -/
def wctA1 (h : Nat) : Nat := 6 * (2 ^ h) ^ 2 * WCT_M ^ 2
def wctA2 (h : Nat) : Nat := 3 * 2 ^ h * WCT_TRIPLES
def wctA3 : Nat := WCT_M ^ 3
def wctDen (h : Nat) : Nat := 6 * (2 ^ h) ^ 3 * WCT_M ^ 3

/-- Exact mixed-height `[10, 9, 9, 9, 9]` 5-tree product polynomial in the falling-factorial basis. -/
def wctPoly5 : List Nat :=
  stepWctPoly (wctA1 10) (wctA2 10) wctA3
    (Nat.iterate (stepWctPoly (wctA1 9) (wctA2 9) wctA3) 4 [1])

private theorem stepWctPolyAux_spec (a1 a2 a3 r : Nat) :
    ∀ (cs : List Nat) (j : Nat) (acc : List Nat),
      evalFallingIdx r 0 (stepWctPolyAux a1 a2 a3 j cs acc) =
        evalFallingIdx r 0 acc +
          ((a1 : ℚ) * falling r 1 + (a2 : ℚ) * falling r 2 + (a3 : ℚ) * falling r 3) * evalFallingIdx r j cs := by
  intro cs
  induction cs with
  | nil => intro j acc; simp [stepWctPolyAux, evalFallingIdx]
  | cons c cs ih =>
    intro j acc
    unfold stepWctPolyAux
    rw [ih (j + 1)]
    simp only [evalFallingIdx_addAt, Nat.zero_add, evalFallingIdx]
    have h1 := falling_mul_1 r j
    have h2 := falling_mul_2 r j
    have h3 := falling_mul_3 r j
    push_cast at h1 h2 h3 ⊢
    linear_combination -((a1 : ℚ) * (c : ℚ)) * h1 - ((a2 : ℚ) * (c : ℚ)) * h2 - ((a3 : ℚ) * (c : ℚ)) * h3

private theorem stepWctPoly_spec (a1 a2 a3 r : Nat) (cs : List Nat) :
    evalFallingIdx r 0 (stepWctPoly a1 a2 a3 cs) =
      ((a1 : ℚ) * falling r 1 + (a2 : ℚ) * falling r 2 + (a3 : ℚ) * falling r 3) * evalFallingIdx r 0 cs := by
  unfold stepWctPoly
  rw [stepWctPolyAux_spec]
  simp [evalFallingIdx]

theorem wctPoly5_spec (r : Nat) :
    ((wctA1 10 : ℚ) * falling r 1 + (wctA2 10 : ℚ) * falling r 2 + (wctA3 : ℚ) * falling r 3) *
    ((wctA1 9 : ℚ) * falling r 1 + (wctA2 9 : ℚ) * falling r 2 + (wctA3 : ℚ) * falling r 3) ^ 4 =
      evalFallingIdx r 0 wctPoly5 := by
  unfold wctPoly5
  simp only [Nat.iterate, stepWctPoly_spec, evalFallingIdx, Nat.cast_one, falling_zero_right,
    mul_one, add_zero]
  ring

theorem average_evalFallingIdx_le {p : ℚ} (hp : 0 ≤ p) (n : Nat) :
    ∀ (cs : List Nat) (j : Nat),
      average p n (fun r => evalFallingIdx r j cs) ≤ evalPowIdx ((n : ℚ) * p) j cs := by
  intro cs
  induction cs with
  | nil => intro j; simp [evalFallingIdx, evalPowIdx, average_const]
  | cons c cs ih =>
    intro j
    simp only [evalFallingIdx, evalPowIdx]
    rw [average_add, average_mul, average_falling]
    refine add_le_add ?_ (ih (j + 1))
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (falling_le_pow n j) (pow_nonneg hp j))
      (Nat.cast_nonneg c)

theorem evalPowIdx_mono {x y : ℚ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ∀ (cs : List Nat) (j : Nat), evalPowIdx x j cs ≤ evalPowIdx y j cs := by
  intro cs
  induction cs with
  | nil => intro j; simp [evalPowIdx]
  | cons c cs ih =>
    intro j
    simp only [evalPowIdx]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy j) (Nat.cast_nonneg c))
      (ih (j + 1))

/-- Integer numerator `8^15 * evalPowIdx (1/8) 0 cs` for fast kernel verification. -/
def scaledEighthSum : Nat → List Nat → Nat
  | _, [] => 0
  | j, c :: cs => c * 8 ^ (15 - j) + scaledEighthSum (j + 1) cs

private theorem evalPowIdx_eighth_eq :
    ∀ (cs : List Nat) (j : Nat), j + cs.length ≤ 16 →
      evalPowIdx (1 / 8) j cs = (scaledEighthSum j cs : ℚ) / 8 ^ 15 := by
  intro cs
  induction cs with
  | nil => intro j _; simp [evalPowIdx, scaledEighthSum]
  | cons c cs ih =>
    intro j hj
    simp only [List.length_cons] at hj
    simp only [evalPowIdx, scaledEighthSum, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [ih (j + 1) (by omega), add_div]
    congr 1
    have hpow : (8 : ℚ) ^ (15 - j) * (8 : ℚ) ^ j = 8 ^ 15 := by
      rw [← pow_add, show 15 - j + j = 15 by omega]
    rw [one_div, inv_pow, div_eq_mul_inv, ← hpow, mul_inv]
    have h8 : (8 : ℚ) ^ (15 - j) ≠ 0 := by positivity
    field_simp

private theorem wctPoly5_len : wctPoly5.length = 16 := rfl

private theorem scaledEighthSum_wctPoly5_le :
    scaledEighthSum 0 wctPoly5 ≤ 6 ^ 5 * 2 ^ 144 * WCT_M ^ 10 := by decide

/-- Exact rational per-tree upper bound function for tree height `h` after `r` hits at a hypertree leaf. -/
def wctTreeBound (h r : Nat) : ℚ :=
  ((wctA1 h : ℚ) * falling r 1 + (wctA2 h : ℚ) * falling r 2 + (wctA3 : ℚ) * falling r 3) / (wctDen h : ℚ)

theorem wctTreeBound_nonneg (h r : Nat) : 0 ≤ wctTreeBound h r := by
  unfold wctTreeBound falling wctA1 wctA2 wctA3 wctDen WCT_M WCT_TRIPLES; positivity

/-- Mixed-height `[10, 9, 9, 9, 9]` 5-tree product bound for `r` hits at a hypertree leaf. -/
def wctTreeProd5 (r : Nat) : ℚ :=
  wctTreeBound 10 r * (wctTreeBound 9 r) ^ 4

theorem wctTreeProd5_nonneg (r : Nat) : 0 ≤ wctTreeProd5 r :=
  mul_nonneg (wctTreeBound_nonneg 10 r) (pow_nonneg (wctTreeBound_nonneg 9 r) 4)

/-- Core rational occupancy bound: `(WCT_M^5 / 2^90) * E_{R ~ Bin(n, 2^-43)}[wctTreeProd5 R] ≤ 2^-129`. -/
theorem wct_occupancy_rat_le (n : Nat) (hn : n ≤ LIFETIME) :
    ((WCT_M : ℚ) ^ 5 / 2 ^ 90) * average (1 / 2 ^ 43) n wctTreeProd5 ≤ 1 / 2 ^ 129 := by
  have h5 : ∀ r, wctTreeProd5 r = evalFallingIdx r 0 wctPoly5 / ((wctDen 10 : ℚ) * (wctDen 9 : ℚ) ^ 4) := by
    intro r
    unfold wctTreeProd5 wctTreeBound
    rw [div_pow, div_mul_div_comm, wctPoly5_spec]
  rw [average_congr _ n h5]
  have hdiv : average (1 / 2 ^ 43) n (fun r => evalFallingIdx r 0 wctPoly5 / ((wctDen 10 : ℚ) * (wctDen 9 : ℚ) ^ 4)) =
      ((wctDen 10 : ℚ) * (wctDen 9 : ℚ) ^ 4)⁻¹ * average (1 / 2 ^ 43) n (fun r => evalFallingIdx r 0 wctPoly5) := by
    rw [← average_mul]
    exact average_congr _ n (fun r => by ring)
  rw [hdiv]
  have h1 : average (1 / 2 ^ 43) n (fun r => evalFallingIdx r 0 wctPoly5) ≤
      evalPowIdx ((n : ℚ) * (1 / 2 ^ 43)) 0 wctPoly5 :=
    average_evalFallingIdx_le (by norm_num) n wctPoly5 0
  have hnp : (n : ℚ) * (1 / 2 ^ 43) ≤ 1 / 8 := by
    have hn' : (n : ℚ) ≤ 2 ^ 40 := by exact_mod_cast hn
    linarith
  have h2 : evalPowIdx ((n : ℚ) * (1 / 2 ^ 43)) 0 wctPoly5 ≤ evalPowIdx (1 / 8) 0 wctPoly5 :=
    evalPowIdx_mono (by positivity) hnp wctPoly5 0
  have h3 : evalPowIdx (1 / 8) 0 wctPoly5 = (scaledEighthSum 0 wctPoly5 : ℚ) / 8 ^ 15 :=
    evalPowIdx_eighth_eq wctPoly5 0 (by rw [wctPoly5_len])
  have h4 : (scaledEighthSum 0 wctPoly5 : ℚ) ≤ ((6 ^ 5 * 2 ^ 144 * WCT_M ^ 10 : Nat) : ℚ) := by
    exact_mod_cast scaledEighthSum_wctPoly5_le
  have hbound : average (1 / 2 ^ 43) n (fun r => evalFallingIdx r 0 wctPoly5) ≤
      ((6 ^ 5 * 2 ^ 144 * (WCT_M : ℚ) ^ 10) / 8 ^ 15) := by
    calc average (1 / 2 ^ 43) n (fun r => evalFallingIdx r 0 wctPoly5)
        ≤ evalPowIdx (1 / 8) 0 wctPoly5 := h1.trans h2
      _ = (scaledEighthSum 0 wctPoly5 : ℚ) / 8 ^ 15 := h3
      _ ≤ ((6 ^ 5 * 2 ^ 144 * WCT_M ^ 10 : Nat) : ℚ) / 8 ^ 15 := div_le_div_of_nonneg_right h4 (by positivity)
      _ = (6 ^ 5 * 2 ^ 144 * (WCT_M : ℚ) ^ 10) / 8 ^ 15 := by push_cast; norm_num
  have hmul := mul_le_mul_of_nonneg_left hbound
    (by unfold wctDen WCT_M; positivity :
      (0 : ℚ) ≤ ((WCT_M : ℚ) ^ 5 / 2 ^ 90) * ((wctDen 10 : ℚ) * (wctDen 9 : ℚ) ^ 4)⁻¹)
  calc ((WCT_M : ℚ) ^ 5 / 2 ^ 90) * (((wctDen 10 : ℚ) * (wctDen 9 : ℚ) ^ 4)⁻¹ * average (1 / 2 ^ 43) n (fun r => evalFallingIdx r 0 wctPoly5))
      = ((WCT_M : ℚ) ^ 5 / 2 ^ 90) * ((wctDen 10 : ℚ) * (wctDen 9 : ℚ) ^ 4)⁻¹ * average (1 / 2 ^ 43) n (fun r => evalFallingIdx r 0 wctPoly5) := by ring
    _ ≤ ((WCT_M : ℚ) ^ 5 / 2 ^ 90) * ((wctDen 10 : ℚ) * (wctDen 9 : ℚ) ^ 4)⁻¹ * ((6 ^ 5 * 2 ^ 144 * (WCT_M : ℚ) ^ 10) / 8 ^ 15) := hmul
    _ = 1 / 2 ^ 129 := by unfold wctDen WCT_M; norm_num

def scaledSixteenthSum : Nat → List Nat → Nat
  | _, [] => 0
  | j, c :: cs => c * 16 ^ (15 - j) + scaledSixteenthSum (j + 1) cs

private theorem evalPowIdx_sixteenth_eq :
    ∀ (cs : List Nat) (j : Nat), j + cs.length ≤ 16 →
      evalPowIdx (1 / 16) j cs = (scaledSixteenthSum j cs : ℚ) / 16 ^ 15 := by
  intro cs
  induction cs with
  | nil => intro j _; simp [evalPowIdx, scaledSixteenthSum]
  | cons c cs ih =>
    intro j hj
    simp only [List.length_cons] at hj
    simp only [evalPowIdx, scaledSixteenthSum, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [ih (j + 1) (by omega), add_div]
    congr 1
    have hpow : (16 : ℚ) ^ (15 - j) * (16 : ℚ) ^ j = 16 ^ 15 := by
      rw [← pow_add, show 15 - j + j = 15 by omega]
    rw [one_div, inv_pow, div_eq_mul_inv, ← hpow, mul_inv]
    have h16 : (16 : ℚ) ^ (15 - j) ≠ 0 := by positivity
    field_simp

theorem occupancy_scaled (n rateLimit coeff : Nat)
    (hn : (n : ℚ) * (1 / 2^43) ≤ 1 / rateLimit)
    (numeric : ((WCT_M : ℚ)^5/2^90) * ((wctDen 10 : ℚ) * (wctDen 9 : ℚ)^4)⁻¹ *
      evalPowIdx (1 / rateLimit) 0 wctPoly5 ≤ (coeff:ℚ)/2^142) :
    ((WCT_M : ℚ)^5/2^90) * average (1/2^43) n wctTreeProd5 ≤ (coeff:ℚ)/2^142 := by
  have h5 : ∀ r, wctTreeProd5 r = evalFallingIdx r 0 wctPoly5 / ((wctDen 10 : ℚ) * (wctDen 9 : ℚ) ^ 4) := by
    intro r
    unfold wctTreeProd5 wctTreeBound
    rw [div_pow, div_mul_div_comm, wctPoly5_spec]
  rw [average_congr _ n h5]
  have hdiv : average (1 / 2 ^ 43) n (fun r => evalFallingIdx r 0 wctPoly5 / ((wctDen 10 : ℚ) * (wctDen 9 : ℚ) ^ 4)) =
      ((wctDen 10 : ℚ) * (wctDen 9 : ℚ) ^ 4)⁻¹ * average (1 / 2 ^ 43) n (fun r => evalFallingIdx r 0 wctPoly5) := by
    rw [← average_mul]
    exact average_congr _ n (fun r => by ring)
  rw [hdiv]
  have h1 : average (1 / 2 ^ 43) n (fun r => evalFallingIdx r 0 wctPoly5) ≤
      evalPowIdx ((n : ℚ) * (1 / 2 ^ 43)) 0 wctPoly5 :=
    average_evalFallingIdx_le (by norm_num) n wctPoly5 0
  have h2 := evalPowIdx_mono (by positivity : (0:ℚ) ≤ (n : ℚ) * (1 / 2^43)) hn wctPoly5 0
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (h1.trans h2) (by unfold wctDen WCT_M; positivity)).trans numeric

theorem occupancy_small (n : Nat) (hn : n ≤ 2^39) :
    ((WCT_M : ℚ)^5/2^90) * average (1/2^43) n wctTreeProd5 ≤ (4096:ℚ)/2^142 := by
  apply occupancy_scaled n 16 4096
  · have hc : (n:ℚ) ≤ 2^39 := by exact_mod_cast hn
    linarith
  · norm_cast
    rw [evalPowIdx_sixteenth_eq wctPoly5 0 (by rw [wctPoly5_len] <;> decide)]
    have val : scaledSixteenthSum 0 wctPoly5 = 47082562647130336024256622295997047122029061056425222389371189546532052940160058737717625749504 := by decide
    rw [val]
    norm_num [wctDen,WCT_M]

theorem occupancy_large (n : Nat) (hn : n ≤ LIFETIME) :
    ((WCT_M : ℚ)^5/2^90) * average (1/2^43) n wctTreeProd5 ≤ (8190:ℚ)/2^142 := by
  apply occupancy_scaled n 8 8190
  · have hc : (n:ℚ) ≤ 2^40 := by exact_mod_cast hn
    linarith
  · norm_cast
    rw [evalPowIdx_eighth_eq wctPoly5 0 (by rw [wctPoly5_len] <;> decide)]
    have val : scaledEighthSum 0 wctPoly5 = 11661437187469490414312615995574365921284391386720874364250646442136701049040999426050490368 := by decide
    rw [val]
    norm_num [wctDen,WCT_M]

/-! ### 3. Mixed-Height Coverage Events and Sampling Distributions -/

instance : SampleableType (Fin WCT_M) := inferInstanceAs (SampleableType (Fin 24144))

abbrev Coord (h : Nat) := Fin (2 ^ h) × Fin WCT_M

/-- Target `(child, rank)` in one WCT tree of height `h` is covered by `seq` iff every chain
    `i ∈ Fin 4` is dominated by some revealed leaf in `seq` at the same `child`. -/
def wctCoordCovered {h : Nat} (seq : List (Coord h)) (target : Coord h) : Prop :=
  ∀ i : Fin 4, ∃ x ∈ seq, x.1 = target.1 ∧ (wctUnrank target.2 i).val ≤ (wctUnrank x.2 i).val

instance {h : Nat} (seq : List (Coord h)) (target : Coord h) : Decidable (wctCoordCovered seq target) := by
  unfold wctCoordCovered; infer_instance

/-- A `GoodDigest` `(pos, coords)` is covered by `history` iff all 5 WCT coordinates are covered
    by the history entries that landed on hypertree position `pos`. -/
def wctDigestCovered (history : List GoodDigest) (gd : GoodDigest) : Prop :=
  ∀ j : Fin 5, wctCoordCovered ((history.filter (fun h => h.1 = gd.1)).map (fun h => h.2 j)) (gd.2 j)

instance (history : List GoodDigest) (gd : GoodDigest) : Decidable (wctDigestCovered history gd) := by
  unfold wctDigestCovered; infer_instance

/-- Fresh 256-bit `H_msg` answer decodes (passes 15-bit zero gate and 5× `< WCT_M`) AND is covered by `history`. -/
def hMsgCovered (history : List GoodDigest) (ans : BitVec 256) : Prop :=
  match decodeHMsg ans with
  | none => False
  | some gd => wctDigestCovered history gd

instance (history : List GoodDigest) (ans : BitVec 256) : Decidable (hMsgCovered history ans) := by
  unfold hMsgCovered
  cases decodeHMsg ans <;> infer_instance

/-- Uniform sample over `Fin (2 ^ h)` for any height `h`. -/
noncomputable def sampleFinPow2 (h : Nat) : ProbComp (Fin (2 ^ h)) :=
  (Fin.cast (by have := Nat.two_pow_pos h; omega : (2 ^ h - 1) + 1 = 2 ^ h)) <$>
    ($ᵗ Fin ((2 ^ h - 1) + 1) : ProbComp (Fin ((2 ^ h - 1) + 1)))

@[simp] theorem probFailure_sampleFinPow2 (h : Nat) : Pr[⊥ | sampleFinPow2 h] = 0 := by
  simp [sampleFinPow2]

theorem probOutput_sampleFinPow2 (h : Nat) (c : Fin (2 ^ h)) :
    Pr[= c | sampleFinPow2 h] = ((2 ^ h : ENNReal))⁻¹ := by
  unfold sampleFinPow2
  have heq : (2 ^ h - 1) + 1 = 2 ^ h := by have := Nat.two_pow_pos h; omega
  have hinj : Function.Injective (Fin.cast heq) := (finCongr heq).injective
  have hpre : Fin.cast heq (Fin.cast heq.symm c) = c := by simp
  conv_lhs => rw [← hpre]
  rw [probOutput_map_injective _ hinj, probOutput_uniformSample, Fintype.card_fin, heq,
      Nat.cast_pow, Nat.cast_ofNat]

noncomputable def sampleCoord (h : Nat) : ProbComp (Coord h) := do
  let c ← sampleFinPow2 h
  let r ← ($ᵗ Fin WCT_M : ProbComp (Fin WCT_M))
  pure (c, r)

@[simp] theorem probFailure_sampleCoord (h : Nat) : Pr[⊥ | sampleCoord h] = 0 := by
  simp [sampleCoord]

/-- Assemble the dependent 5-tree `WctCoords` tuple from height-10 tree 0 and height-9 trees 1..4. -/
def mkWctCoords (c0 : Coord 10) (c1 c2 c3 c4 : Coord 9) : WctCoords
  | ⟨0, _⟩ => c0
  | ⟨1, _⟩ => c1
  | ⟨2, _⟩ => c2
  | ⟨3, _⟩ => c3
  | ⟨4, _⟩ => c4

@[simp] theorem mkWctCoords_0 (c0 : Coord 10) (c1 c2 c3 c4 : Coord 9) : mkWctCoords c0 c1 c2 c3 c4 0 = c0 := rfl
@[simp] theorem mkWctCoords_1 (c0 : Coord 10) (c1 c2 c3 c4 : Coord 9) : mkWctCoords c0 c1 c2 c3 c4 1 = c1 := rfl
@[simp] theorem mkWctCoords_2 (c0 : Coord 10) (c1 c2 c3 c4 : Coord 9) : mkWctCoords c0 c1 c2 c3 c4 2 = c2 := rfl
@[simp] theorem mkWctCoords_3 (c0 : Coord 10) (c1 c2 c3 c4 : Coord 9) : mkWctCoords c0 c1 c2 c3 c4 3 = c3 := rfl
@[simp] theorem mkWctCoords_4 (c0 : Coord 10) (c1 c2 c3 c4 : Coord 9) : mkWctCoords c0 c1 c2 c3 c4 4 = c4 := rfl

theorem mkWctCoords_eq_iff (cs : WctCoords) (c0 : Coord 10) (c1 c2 c3 c4 : Coord 9) :
    (cs = mkWctCoords c0 c1 c2 c3 c4) ↔
      c0 = cs 0 ∧ c1 = cs 1 ∧ c2 = cs 2 ∧ c3 = cs 3 ∧ c4 = cs 4 := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    funext j; fin_cases j <;> rfl

noncomputable def sampleCoords5 : ProbComp WctCoords := do
  let c0 ← sampleCoord 10
  let c1 ← sampleCoord 9
  let c2 ← sampleCoord 9
  let c3 ← sampleCoord 9
  let c4 ← sampleCoord 9
  pure (mkWctCoords c0 c1 c2 c3 c4)

@[simp] theorem probFailure_sampleCoords5 : Pr[⊥ | sampleCoords5] = 0 := by
  simp [sampleCoords5]

noncomputable def sampleGoodDigest : ProbComp GoodDigest := do
  let pos ← ($ᵗ BitVec 43 : ProbComp (BitVec 43))
  let cs ← sampleCoords5
  pure (pos, cs)

@[simp] theorem probFailure_sampleGoodDigest : Pr[⊥ | sampleGoodDigest] = 0 := by
  simp [sampleGoodDigest]

/-- Sample `r` i.i.d. single-tree coordinates of height `h`. -/
noncomputable def sampleCoordList (h : Nat) : Nat → ProbComp (List (Coord h))
  | 0 => pure []
  | r + 1 => do
      let x ← sampleCoord h
      let xs ← sampleCoordList h r
      pure (x :: xs)

/-- Sample `r` i.i.d. 5-tree coordinate tuples. -/
noncomputable def sampleCoords5List : Nat → ProbComp (List WctCoords)
  | 0 => pure []
  | r + 1 => do
      let x ← sampleCoords5
      let xs ← sampleCoords5List r
      pure (x :: xs)

/-- Sample a signing tape of `n` i.i.d. `GoodDigest`s. -/
noncomputable def sampleTape : Nat → ProbComp (List GoodDigest)
  | 0 => pure []
  | n + 1 => do
      let x ← sampleGoodDigest
      let xs ← sampleTape n
      pure (x :: xs)

@[simp] theorem probFailure_sampleTape : ∀ n, Pr[⊥ | sampleTape n] = 0
  | 0 => by simp [sampleTape]
  | n + 1 => by simp [sampleTape]

/-- Exact coverage density of a single fresh uniform 256-bit `H_msg` query against `history`. -/
noncomputable def coverageDensity (history : List GoodDigest) : ENNReal :=
  Pr[hMsgCovered history | ($ᵗ BitVec 256 : ProbComp (BitVec 256))]

/-! ### 4. Deterministic 1-Tree Union Bound (1-Hit, 2-Hit, ≥3-Hit) -/

private theorem wct_single_dom_eq {r1 r2 : Fin WCT_M}
    (h : ∀ i : Fin 4, (wctUnrank r2 i).val ≤ (wctUnrank r1 i).val) : r1 = r2 := by
  apply wctUnrank_inj
  have hsum : ∑ i : Fin 4, (wctUnrank r2 i).val = ∑ i : Fin 4, (wctUnrank r1 i).val := by
    rw [show (∑ i : Fin 4, (wctUnrank r2 i).val) = wctSum (wctUnrank r2) from rfl,
        show (∑ i : Fin 4, (wctUnrank r1 i).val) = wctSum (wctUnrank r1) from rfl,
        wctUnrank_sum r2, wctUnrank_sum r1]
  have heq : ∀ i : Fin 4, (wctUnrank r2 i).val = (wctUnrank r1 i).val := by
    intro i
    by_contra hne
    have hlt : (wctUnrank r2 i).val < (wctUnrank r1 i).val := Nat.lt_of_le_of_ne (h i) hne
    have hsumLt : ∑ j : Fin 4, (wctUnrank r2 j).val < ∑ j : Fin 4, (wctUnrank r1 j).val :=
      Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ i, hlt⟩
    omega
  funext i; exact Fin.ext (heq i).symm

/-- Deterministic 3-case breakdown of `wctCoordCovered seq target` by index positions in `seq`. -/
theorem wctCoordCovered_cases {h : Nat} (seq : List (Coord h)) (target : Coord h)
    (hcov : wctCoordCovered seq target) :
    (∃ a : Fin seq.length, seq[a] = target) ∨
    (∃ a b : Fin seq.length, a.val < b.val ∧ seq[a].1 = target.1 ∧ seq[b].1 = target.1 ∧
      ∀ i : Fin 4, (wctUnrank target.2 i).val ≤ max (wctUnrank seq[a].2 i).val (wctUnrank seq[b].2 i).val) ∨
    (∃ a b c : Fin seq.length, a.val < b.val ∧ b.val < c.val ∧
      seq[a].1 = target.1 ∧ seq[b].1 = target.1 ∧ seq[c].1 = target.1) := by
  let S : Finset (Fin seq.length) := Finset.univ.filter (fun a => seq[a].1 = target.1)
  have hmemS : ∀ i : Fin 4, ∃ a ∈ S, (wctUnrank target.2 i).val ≤ (wctUnrank seq[a].2 i).val := by
    intro i
    rcases hcov i with ⟨x, hxMem, hx1, hle⟩
    rcases List.mem_iff_getElem.mp hxMem with ⟨idx, hidx, rfl⟩
    exact ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩, hle⟩
  have hpos : 0 < S.card := by
    rcases hmemS 0 with ⟨a, ha, _⟩
    exact Finset.card_pos.mpr ⟨a, ha⟩
  by_cases h1 : S.card = 1
  · left
    rcases Finset.card_eq_one.mp h1 with ⟨a, hSa⟩
    refine ⟨a, Prod.ext ?_ ?_⟩
    · have ha : a ∈ S := by rw [hSa]; exact Finset.mem_singleton_self a
      exact (Finset.mem_filter.mp ha).2
    · apply wct_single_dom_eq
      intro i
      rcases hmemS i with ⟨b, hb, hle⟩
      rw [hSa, Finset.mem_singleton] at hb
      subst hb; exact hle
  · by_cases h2 : S.card = 2
    · right; left
      rcases Finset.card_eq_two.mp h2 with ⟨x, y, hxy, hSxy⟩
      have hxS : x ∈ S := by rw [hSxy]; simp
      have hyS : y ∈ S := by rw [hSxy]; simp
      have hdom : ∀ i : Fin 4, (wctUnrank target.2 i).val ≤
          max (wctUnrank seq[x].2 i).val (wctUnrank seq[y].2 i).val := by
        intro i
        rcases hmemS i with ⟨b, hb, hle⟩
        rw [hSxy, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact le_trans hle (le_max_left _ _)
        · exact le_trans hle (le_max_right _ _)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hlt
      · exact ⟨x, y, hlt, (Finset.mem_filter.mp hxS).2, (Finset.mem_filter.mp hyS).2, hdom⟩
      · exact ⟨y, x, hlt, (Finset.mem_filter.mp hyS).2, (Finset.mem_filter.mp hxS).2,
          fun i => by rw [max_comm]; exact hdom i⟩
    · right; right
      have hge3 : 2 < S.card := by omega
      rcases Finset.two_lt_card.mp hge3 with ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩
      have hx1 : seq[x].1 = target.1 := (Finset.mem_filter.mp hx).2
      have hy1 : seq[y].1 = target.1 := (Finset.mem_filter.mp hy).2
      have hz1 : seq[z].1 = target.1 := (Finset.mem_filter.mp hz).2
      have hne_xy : x.val ≠ y.val := Fin.val_ne_of_ne hxy
      have hne_xz : x.val ≠ z.val := Fin.val_ne_of_ne hxz
      have hne_yz : y.val ≠ z.val := Fin.val_ne_of_ne hyz
      rcases lt_or_gt_of_ne hne_xy with h1 | h1 <;>
      rcases lt_or_gt_of_ne hne_xz with h2 | h2 <;>
      rcases lt_or_gt_of_ne hne_yz with h3 | h3
      · exact ⟨x, y, z, h1, h3, hx1, hy1, hz1⟩
      · exact ⟨x, z, y, h2, h3, hx1, hz1, hy1⟩
      · omega
      · exact ⟨z, x, y, h2, h1, hz1, hx1, hy1⟩
      · exact ⟨y, x, z, h1, h2, hy1, hx1, hz1⟩
      · omega
      · exact ⟨y, z, x, h3, h2, hy1, hz1, hx1⟩
      · exact ⟨z, y, x, h3, h1, hz1, hy1, hx1⟩

/-! ### 5. Exact Marginal Probabilities for `sampleCoord h` and `sampleCoordList h` -/

private theorem expectedValue_congr_fun {α : Type} {p : ProbComp α} {f g : α → ENNReal}
    (h : ∀ x, f x = g x) : expectedValue p f = expectedValue p g :=
  congrArg (expectedValue p) (funext h)

private theorem expectedValue_uniformSample {α : Type} [Fintype α] [SampleableType α]
    (f : α → ENNReal) :
    expectedValue ($ᵗ α : ProbComp α) f = (Fintype.card α : ENNReal)⁻¹ * ∑ a : α, f a := by
  rw [expectedValue_def, tsum_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [probOutput_uniformSample]

private theorem expectedValue_sampleFinPow2 (h : Nat) (f : Fin (2 ^ h) → ENNReal) :
    expectedValue (sampleFinPow2 h) f = ((2 ^ h : ENNReal))⁻¹ * ∑ c : Fin (2 ^ h), f c := by
  rw [expectedValue_def, tsum_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [probOutput_sampleFinPow2]

private theorem probEvent_eq_expectedValue_indicator {α : Type} (p : ProbComp α) (P : α → Prop) :
    Pr[P | p] = expectedValue p (Set.indicator {x | P x} (fun _ => 1)) := by
  rw [probEvent_eq_tsum_indicator, expectedValue_def]
  apply tsum_congr; intro x
  by_cases h : P x <;> simp [Set.indicator, h]

private theorem expectedValue_const' {α : Type} (p : ProbComp α) (c : ENNReal) :
    expectedValue p (fun _ => c) = c :=
  expectedValue_const (by simp) c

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

private theorem expectedValue_bitVec43_ite (pos : BitVec 43) (A B : ENNReal) :
    expectedValue ($ᵗ BitVec 43 : ProbComp (BitVec 43)) (fun p => if p = pos then A else B) =
      (2 ^ 43 : ENNReal)⁻¹ * A + ((2 ^ 43 - 1 : Nat) : ENNReal) * (2 ^ 43 : ENNReal)⁻¹ * B := by
  rw [expectedValue_def]
  have hite : ∀ p : BitVec 43, Pr[= p | ($ᵗ BitVec 43 : ProbComp (BitVec 43))] * (if p = pos then A else B) =
      (if p = pos then (2 ^ 43 : ENNReal)⁻¹ * A else 0) + (if p ≠ pos then (2 ^ 43 : ENNReal)⁻¹ * B else 0) := by
    intro p
    rw [probOutput_uniformSample, card_bitVec_any 43, Nat.cast_pow, Nat.cast_ofNat]
    by_cases hp : p = pos <;> simp [hp]
  simp_rw [hite, ENNReal.tsum_add]
  congr 1
  · rw [tsum_eq_single pos (fun p hp => if_neg hp), if_pos rfl]
  · have hsub : (∑' p : BitVec 43, if p ≠ pos then (2 ^ 43 : ENNReal)⁻¹ * B else 0) =
        ∑' _ : ({p : BitVec 43 | p ≠ pos} : Set (BitVec 43)), ((2 ^ 43 : ENNReal)⁻¹ * B) := by
      rw [tsum_subtype ({p : BitVec 43 | p ≠ pos}) (fun _ => (2 ^ 43 : ENNReal)⁻¹ * B)]
      apply tsum_congr; intro p
      by_cases hp : p ≠ pos
      · simp [hp]
      · simp [hp]
    rw [hsub, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    apply congrArg (· * (2 ^ 43 : ENNReal)⁻¹ * B)
    apply congrArg (Nat.cast (R := ENNReal))
    have hne : Fintype.card ({p : BitVec 43 | p ≠ pos} : Set (BitVec 43)) =
        Fintype.card (BitVec 43) - Fintype.card {p : BitVec 43 // p = pos} :=
      Fintype.card_subtype_compl (fun p => p = pos)
    rw [hne, card_bitVec_any 43, Fintype.card_unique]

private theorem pow2_ennreal_ne_zero (h : Nat) : ((2 ^ h : ENNReal)) ≠ 0 := by positivity
private theorem pow2_ennreal_ne_top (h : Nat) : ((2 ^ h : ENNReal)) ≠ ⊤ := by finiteness

theorem probOutput_sampleCoord (h : Nat) (x : Coord h) :
    Pr[= x | sampleCoord h] = ((2 ^ h : ENNReal) * WCT_M)⁻¹ := by
  rcases x with ⟨c, r⟩
  unfold sampleCoord
  simp only [probOutput_bind_eq_tsum, probOutput_sampleFinPow2, probOutput_uniformSample,
    Fintype.card_fin, probOutput_pure]
  rw [tsum_eq_single c (fun c' hc' => by
    have h0 : (∑' r' : Fin WCT_M, (WCT_M : ENNReal)⁻¹ * (if (c, r) = (c', r') then (1 : ENNReal) else 0)) = 0 :=
      ENNReal.tsum_eq_zero.mpr fun r' => by simp [Prod.ext_iff, Ne.symm hc']
    rw [h0, mul_zero])]
  rw [tsum_eq_single r (fun r' hr' => by simp [Prod.ext_iff, Ne.symm hr'])]
  simp only [↓reduceIte, mul_one]
  rw [ENNReal.mul_inv (Or.inl (pow2_ennreal_ne_zero h)) (Or.inl (pow2_ennreal_ne_top h))]

theorem probOutput_sampleCoords5 (cs : WctCoords) :
    Pr[= cs | sampleCoords5] = ((2 ^ 46 : ENNReal) * (WCT_M : ENNReal) ^ 5)⁻¹ := by
  unfold sampleCoords5
  simp only [probOutput_bind_eq_tsum, probOutput_pure]
  let p0 : Coord 10 := cs 0
  let p1 : Coord 9 := cs 1
  let p2 : Coord 9 := cs 2
  let p3 : Coord 9 := cs 3
  let p4 : Coord 9 := cs 4
  have hne0 : ∀ (c0 : Coord 10), c0 ≠ p0 → ∀ (c1 c2 c3 c4 : Coord 9),
      cs ≠ mkWctCoords c0 c1 c2 c3 c4 := fun c0 h0 c1 c2 c3 c4 h => h0 (congrFun h 0).symm
  have hne1 : ∀ (c1 : Coord 9), c1 ≠ p1 → ∀ (c2 c3 c4 : Coord 9),
      cs ≠ mkWctCoords p0 c1 c2 c3 c4 := fun c1 h1 c2 c3 c4 h => h1 (congrFun h 1).symm
  have hne2 : ∀ (c2 : Coord 9), c2 ≠ p2 → ∀ (c3 c4 : Coord 9),
      cs ≠ mkWctCoords p0 p1 c2 c3 c4 := fun c2 h2 c3 c4 h => h2 (congrFun h 2).symm
  have hne3 : ∀ (c3 : Coord 9), c3 ≠ p3 → ∀ (c4 : Coord 9),
      cs ≠ mkWctCoords p0 p1 p2 c3 c4 := fun c3 h3 c4 h => h3 (congrFun h 3).symm
  have hne4 : ∀ (c4 : Coord 9), c4 ≠ p4 →
      cs ≠ mkWctCoords p0 p1 p2 p3 c4 := fun c4 h4 h => h4 (congrFun h 4).symm
  rw [tsum_eq_single (β := Coord 10) p0 (fun c0 h0 => by simp [hne0 c0 h0])]
  rw [tsum_eq_single (β := Coord 9) p1 (fun c1 h1 => by simp [hne1 c1 h1])]
  rw [tsum_eq_single (β := Coord 9) p2 (fun c2 h2 => by simp [hne2 c2 h2])]
  rw [tsum_eq_single (β := Coord 9) p3 (fun c3 h3 => by simp [hne3 c3 h3])]
  rw [tsum_eq_single (β := Coord 9) p4 (fun c4 h4 => by simp [hne4 c4 h4])]
  have heq : cs = mkWctCoords p0 p1 p2 p3 p4 := by funext j; fin_cases j <;> rfl
  simp only [probOutput_sampleCoord, ← heq, ↓reduceIte, mul_one]
  rw [ENNReal.mul_inv (Or.inl (pow2_ennreal_ne_zero 10)) (Or.inl (pow2_ennreal_ne_top 10)),
      ENNReal.mul_inv (Or.inl (pow2_ennreal_ne_zero 9)) (Or.inl (pow2_ennreal_ne_top 9)),
      ENNReal.mul_inv (Or.inl (pow2_ennreal_ne_zero 46)) (Or.inl (pow2_ennreal_ne_top 46)),
      ENNReal.inv_pow (a := (WCT_M : ENNReal)) (n := 5)]
  have h46 : ((2 ^ 10 : ENNReal))⁻¹ * ((2 ^ 9 : ENNReal))⁻¹ * ((2 ^ 9 : ENNReal))⁻¹ *
      ((2 ^ 9 : ENNReal))⁻¹ * ((2 ^ 9 : ENNReal))⁻¹ = ((2 ^ 46 : ENNReal))⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)),
        ← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)),
        ← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)),
        ← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
    congr 1; ring
  calc
    (((2 ^ 10 : ENNReal))⁻¹ * (WCT_M : ENNReal)⁻¹) *
      ((((2 ^ 9 : ENNReal))⁻¹ * (WCT_M : ENNReal)⁻¹) *
        ((((2 ^ 9 : ENNReal))⁻¹ * (WCT_M : ENNReal)⁻¹) *
          ((((2 ^ 9 : ENNReal))⁻¹ * (WCT_M : ENNReal)⁻¹) *
            (((2 ^ 9 : ENNReal))⁻¹ * (WCT_M : ENNReal)⁻¹))))
      = (((2 ^ 10 : ENNReal))⁻¹ * ((2 ^ 9 : ENNReal))⁻¹ * ((2 ^ 9 : ENNReal))⁻¹ *
          ((2 ^ 9 : ENNReal))⁻¹ * ((2 ^ 9 : ENNReal))⁻¹) *
        ((WCT_M : ENNReal)⁻¹) ^ 5 := by ring
    _ = ((2 ^ 46 : ENNReal))⁻¹ * ((WCT_M : ENNReal)⁻¹) ^ 5 := by rw [h46]

theorem probOutput_sampleGoodDigest (gd : GoodDigest) :
    Pr[= gd | sampleGoodDigest] = ((2 ^ 89 : ENNReal) * (WCT_M : ENNReal) ^ 5)⁻¹ := by
  rcases gd with ⟨pos, cs⟩
  unfold sampleGoodDigest
  simp only [probOutput_bind_eq_tsum, probOutput_uniformSample, card_bitVec_any 43, probOutput_pure]
  rw [tsum_eq_single pos (fun p' hp' => by
    have h0 : (∑' cs' : WctCoords, Pr[= cs' | sampleCoords5] *
        (if (pos, cs) = (p', cs') then (1 : ENNReal) else 0)) = 0 :=
      ENNReal.tsum_eq_zero.mpr fun cs' => by simp [Prod.ext_iff, Ne.symm hp']
    rw [h0, mul_zero])]
  rw [tsum_eq_single cs (fun cs' hcs' => by simp [Prod.ext_iff, Ne.symm hcs'])]
  simp only [probOutput_sampleCoords5, ↓reduceIte, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  rw [ENNReal.mul_inv (Or.inl (pow2_ennreal_ne_zero 46)) (Or.inl (pow2_ennreal_ne_top 46)),
      ENNReal.mul_inv (Or.inl (pow2_ennreal_ne_zero 89)) (Or.inl (pow2_ennreal_ne_top 89)),
      ← mul_assoc]
  congr 1
  rw [← ENNReal.mul_inv (Or.inl (pow2_ennreal_ne_zero 43)) (Or.inl (pow2_ennreal_ne_top 43))]
  congr 1; ring

private theorem expectedValue_sampleCoord (h : Nat) (f : Coord h → ENNReal) :
    expectedValue (sampleCoord h) f =
      ((2 ^ h : ENNReal) * WCT_M)⁻¹ * ∑ c : Fin (2 ^ h), ∑ r : Fin WCT_M, f (c, r) := by
  unfold sampleCoord
  simp only [expectedValue_bind, expectedValue_pure, expectedValue_sampleFinPow2,
    expectedValue_uniformSample, Fintype.card_fin]
  rw [ENNReal.mul_inv (Or.inl (pow2_ennreal_ne_zero h)) (Or.inl (pow2_ennreal_ne_top h))]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => ?_
  ring

private theorem prob_eq_coord (h : Nat) (x : Coord h) :
    Pr[fun t => x = t | sampleCoord h] = ((2 ^ h : ENNReal) * WCT_M)⁻¹ := by
  rw [probEvent_eq_expectedValue_indicator, expectedValue_sampleCoord]
  have hsum : (∑ c : Fin (2 ^ h), ∑ r : Fin WCT_M, Set.indicator {t | x = t} (fun _ => (1 : ENNReal)) (c, r)) = 1 := by
    rw [Finset.sum_eq_single x.1]
    · rw [Finset.sum_eq_single x.2]
      · simp
      · intro r _ hne; simp [Set.indicator, Prod.ext_iff, Ne.symm hne]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro c _ hne
      apply Finset.sum_eq_zero; intro r _
      simp [Set.indicator, Prod.ext_iff, Ne.symm hne]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  rw [hsum, mul_one]

private theorem prob_same_child3 (h : Nat) :
    expectedValue (sampleCoord h) (fun x => expectedValue (sampleCoord h) (fun y =>
      expectedValue (sampleCoord h) (fun z =>
        Pr[fun t => x.1 = t.1 ∧ y.1 = t.1 ∧ z.1 = t.1 | sampleCoord h]))) =
      ((2 ^ h : ENNReal) ^ 3)⁻¹ := by
  have hinner : ∀ x y z : Coord h,
      Pr[fun t => x.1 = t.1 ∧ y.1 = t.1 ∧ z.1 = t.1 | sampleCoord h] =
        if x.1 = y.1 ∧ y.1 = z.1 then ((2 ^ h : ENNReal))⁻¹ else 0 := by
    intro x y z
    rw [probEvent_eq_expectedValue_indicator, expectedValue_sampleCoord]
    by_cases hxy : x.1 = y.1 ∧ y.1 = z.1
    · rw [if_pos hxy]
      have hsum : (∑ c : Fin (2 ^ h), ∑ r : Fin WCT_M,
          Set.indicator {t : Coord h | x.1 = t.1 ∧ y.1 = t.1 ∧ z.1 = t.1} (fun _ => (1 : ENNReal)) (c, r)) = WCT_M := by
        rw [Finset.sum_eq_single x.1]
        · have h1 : ∀ r : Fin WCT_M, Set.indicator {t : Coord h | x.1 = t.1 ∧ y.1 = t.1 ∧ z.1 = t.1}
              (fun _ => (1 : ENNReal)) (x.1, r) = 1 := fun r => by
            simp [Set.indicator, hxy.1, hxy.2]
          simp [h1]
        · intro c _ hne; apply Finset.sum_eq_zero; intro r _
          simp [Set.indicator, Ne.symm hne]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hsum, ENNReal.mul_inv (Or.inl (pow2_ennreal_ne_zero h)) (Or.inl (pow2_ennreal_ne_top h)), mul_assoc,
          ENNReal.inv_mul_cancel (by unfold WCT_M; norm_num) (by unfold WCT_M; finiteness), mul_one]
    · rw [if_neg hxy]
      have hsum : (∑ c : Fin (2 ^ h), ∑ r : Fin WCT_M,
          Set.indicator {t : Coord h | x.1 = t.1 ∧ y.1 = t.1 ∧ z.1 = t.1} (fun _ => (1 : ENNReal)) (c, r)) = 0 := by
        apply Finset.sum_eq_zero; intro c _; apply Finset.sum_eq_zero; intro r _
        have hfalse : ¬ (x.1 = c ∧ y.1 = c ∧ z.1 = c) := by
          rintro ⟨h1, h2, h3⟩; exact hxy ⟨h1.trans h2.symm, h2.trans h3.symm⟩
        simp [Set.indicator, hfalse]
      rw [hsum, mul_zero]
  simp_rw [hinner, expectedValue_sampleCoord]
  have hsumZ : ∀ (cx cy : Fin (2 ^ h)),
      (∑ c : Fin (2 ^ h), ∑ _ : Fin WCT_M, if cx = cy ∧ cy = c then ((2 ^ h : ENNReal))⁻¹ else 0) =
        if cx = cy then WCT_M * ((2 ^ h : ENNReal))⁻¹ else 0 := by
    intro cx cy
    by_cases hxy : cx = cy
    · rw [if_pos hxy, Finset.sum_eq_single cy]
      · simp [hxy]
      · intro c _ hne; simp [Ne.symm hne]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg hxy]
      apply Finset.sum_eq_zero; intro c _; apply Finset.sum_eq_zero; intro r _
      simp only [hxy, false_and, ↓reduceIte]
  simp_rw [hsumZ]
  have hsumY : ∀ (cx : Fin (2 ^ h)),
      (∑ cy : Fin (2 ^ h), ∑ _ : Fin WCT_M,
        ((2 ^ h : ENNReal) * WCT_M)⁻¹ * if cx = cy then WCT_M * ((2 ^ h : ENNReal))⁻¹ else 0) =
        WCT_M * ((2 ^ h : ENNReal) * WCT_M)⁻¹ * (WCT_M * ((2 ^ h : ENNReal))⁻¹) := by
    intro cx
    rw [Finset.sum_eq_single cx]
    · simp [mul_assoc]
    · intro cy _ hne; simp [Ne.symm hne]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  simp_rw [hsumY]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [ENNReal.mul_inv (Or.inl (pow2_ennreal_ne_zero h)) (Or.inl (pow2_ennreal_ne_top h))]
  have hC : ((2 ^ h : ENNReal)) * ((2 ^ h : ENNReal))⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (pow2_ennreal_ne_zero h) (pow2_ennreal_ne_top h)
  have hWctM : (WCT_M : ENNReal) * (WCT_M : ENNReal)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by unfold WCT_M; norm_num) (by unfold WCT_M; finiteness)
  calc
    ((2 ^ h : ENNReal))⁻¹ * (WCT_M : ENNReal)⁻¹ *
      ((2 ^ h : ENNReal) * (WCT_M * (((2 ^ h : ENNReal))⁻¹ * (WCT_M : ENNReal)⁻¹ *
        (WCT_M * (((2 ^ h : ENNReal))⁻¹ * (WCT_M : ENNReal)⁻¹) * (WCT_M * ((2 ^ h : ENNReal))⁻¹)))))
      = ((2 ^ h : ENNReal) * ((2 ^ h : ENNReal))⁻¹) *
        ((WCT_M : ENNReal) * (WCT_M : ENNReal)⁻¹) *
        ((WCT_M : ENNReal) * (WCT_M : ENNReal)⁻¹) *
        ((WCT_M : ENNReal) * (WCT_M : ENNReal)⁻¹) *
        (((2 ^ h : ENNReal))⁻¹ * ((2 ^ h : ENNReal))⁻¹ * ((2 ^ h : ENNReal))⁻¹) := by ring
    _ = ((2 ^ h : ENNReal) ^ 3)⁻¹ := by
        rw [hC, hWctM, one_mul, one_mul, one_mul, one_mul, pow_three,
            ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)),
            ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
        ring

private theorem prob_triple_dom_inner (h : Nat) (x y : Coord h) (P : Fin WCT_M → Prop) [DecidablePred P] :
    Pr[fun t : Coord h => x.1 = t.1 ∧ y.1 = t.1 ∧ P t.2 | sampleCoord h] =
      if x.1 = y.1 then
        ((2 ^ h : ENNReal) * WCT_M)⁻¹ * ((Finset.univ.filter P).card : ENNReal)
      else 0 := by
  rw [probEvent_eq_expectedValue_indicator, expectedValue_sampleCoord]
  by_cases hxy : x.1 = y.1
  · rw [if_pos hxy]
    apply congrArg (((2 ^ h : ENNReal) * WCT_M)⁻¹ * ·)
    rw [Finset.sum_eq_single x.1]
    · rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro r3 _
      by_cases hd : P r3
      · rw [if_pos hd, Set.indicator_of_mem (show (x.1, r3) ∈ {t : Coord h | x.1 = t.1 ∧ y.1 = t.1 ∧ P t.2} from ⟨rfl, hxy.symm, hd⟩)]; simp
      · rw [if_neg hd, Set.indicator_of_notMem (show (x.1, r3) ∉ {t : Coord h | x.1 = t.1 ∧ y.1 = t.1 ∧ P t.2} from fun h' => hd h'.2.2)]; simp
    · intro c _ hne; apply Finset.sum_eq_zero; intro r3 _
      exact Set.indicator_of_notMem (show (c, r3) ∉ {t : Coord h | x.1 = t.1 ∧ y.1 = t.1 ∧ P t.2} from fun h' => hne h'.1.symm) _
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [if_neg hxy]
    have h0 : (∑ c : Fin (2 ^ h), ∑ r3 : Fin WCT_M,
        Set.indicator {t : Coord h | x.1 = t.1 ∧ y.1 = t.1 ∧ P t.2} (fun _ => (1 : ENNReal)) (c, r3)) = 0 := by
      apply Finset.sum_eq_zero; intro c _; apply Finset.sum_eq_zero; intro r3 _
      exact Set.indicator_of_notMem (show (c, r3) ∉ {t : Coord h | x.1 = t.1 ∧ y.1 = t.1 ∧ P t.2} from
        fun h' => hxy (h'.1.trans h'.2.1.symm)) _
    rw [h0, mul_zero]

private theorem prob_triple_dom_le (h : Nat) :
    expectedValue (sampleCoord h) (fun x => expectedValue (sampleCoord h) (fun y =>
      Pr[fun t => x.1 = t.1 ∧ y.1 = t.1 ∧
        ∀ i : Fin 4, (wctUnrank t.2 i).val ≤ max (wctUnrank x.2 i).val (wctUnrank y.2 i).val
        | sampleCoord h])) ≤
      (WCT_TRIPLES : ENNReal) / ((2 ^ h : ENNReal) ^ 2 * (WCT_M : ENNReal) ^ 3) := by
  have hinner : ∀ x y : Coord h,
      Pr[fun t => x.1 = t.1 ∧ y.1 = t.1 ∧
          ∀ i : Fin 4, (wctUnrank t.2 i).val ≤ max (wctUnrank x.2 i).val (wctUnrank y.2 i).val
        | sampleCoord h] =
        if x.1 = y.1 then
          ((2 ^ h : ENNReal) * WCT_M)⁻¹ *
            ((Finset.univ.filter fun r3 : Fin WCT_M =>
              ∀ i : Fin 4, (wctUnrank r3 i).val ≤ max (wctUnrank x.2 i).val (wctUnrank y.2 i).val).card : ENNReal)
        else 0 := fun x y =>
    prob_triple_dom_inner h x y (fun r3 => ∀ i : Fin 4, (wctUnrank r3 i).val ≤ max (wctUnrank x.2 i).val (wctUnrank y.2 i).val)
  simp_rw [hinner, expectedValue_sampleCoord]
  have hsumY : ∀ (cx : Fin (2 ^ h)) (rx : Fin WCT_M),
      (∑ cy : Fin (2 ^ h), ∑ ry : Fin WCT_M,
        if cx = cy then
          ((2 ^ h : ENNReal) * WCT_M)⁻¹ *
            ((Finset.univ.filter fun r3 : Fin WCT_M =>
              ∀ i : Fin 4, (wctUnrank r3 i).val ≤ max (wctUnrank rx i).val (wctUnrank ry i).val).card : ENNReal)
        else 0) =
      ((2 ^ h : ENNReal) * WCT_M)⁻¹ *
        ∑ ry : Fin WCT_M,
          ((Finset.univ.filter fun r3 : Fin WCT_M =>
            ∀ i : Fin 4, (wctUnrank r3 i).val ≤ max (wctUnrank rx i).val (wctUnrank ry i).val).card : ENNReal) := by
    intro cx rx
    rw [Finset.sum_eq_single cx]
    · simp only [↓reduceIte, ← Finset.mul_sum]
    · intro cy _ hne; simp [Ne.symm hne]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  simp_rw [hsumY]
  have hconstC :
      (∑ _ : Fin (2 ^ h), ∑ rx : Fin WCT_M,
        ((2 ^ h : ENNReal) * WCT_M)⁻¹ * (((2 ^ h : ENNReal) * WCT_M)⁻¹ *
          ∑ ry : Fin WCT_M,
            ((Finset.univ.filter fun r3 : Fin WCT_M =>
              ∀ i : Fin 4, (wctUnrank r3 i).val ≤ max (wctUnrank rx i).val (wctUnrank ry i).val).card : ENNReal))) =
      (2 ^ h : ENNReal) * (((2 ^ h : ENNReal) * WCT_M)⁻¹ * (((2 ^ h : ENNReal) * WCT_M)⁻¹ *
        ((∑ r1 : Fin WCT_M, ∑ r2 : Fin WCT_M,
          (Finset.univ.filter fun r3 : Fin WCT_M =>
            ∀ i : Fin 4, (wctUnrank r3 i).val ≤ max (wctUnrank r1 i).val (wctUnrank r2 i).val).card : Nat) : ENNReal))) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
  rw [hconstC]
  have hle : ((∑ r1 : Fin WCT_M, ∑ r2 : Fin WCT_M,
      (Finset.univ.filter fun r3 : Fin WCT_M =>
        ∀ i : Fin 4, (wctUnrank r3 i).val ≤ max (wctUnrank r1 i).val (wctUnrank r2 i).val).card : Nat) : ENNReal) ≤
      (WCT_TRIPLES : ENNReal) := by exact_mod_cast card_wctUnrankDomTriples_le
  have hC : (2 ^ h : ENNReal) * ((2 ^ h : ENNReal))⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (pow2_ennreal_ne_zero h) (pow2_ennreal_ne_top h)
  calc
    ((2 ^ h : ENNReal) * WCT_M)⁻¹ * ((2 ^ h : ENNReal) * (((2 ^ h : ENNReal) * WCT_M)⁻¹ * (((2 ^ h : ENNReal) * WCT_M)⁻¹ *
        ((∑ r1 : Fin WCT_M, ∑ r2 : Fin WCT_M,
          (Finset.univ.filter fun r3 : Fin WCT_M =>
            ∀ i : Fin 4, (wctUnrank r3 i).val ≤ max (wctUnrank r1 i).val (wctUnrank r2 i).val).card : Nat) : ENNReal))))
      ≤ ((2 ^ h : ENNReal) * WCT_M)⁻¹ * ((2 ^ h : ENNReal) * (((2 ^ h : ENNReal) * WCT_M)⁻¹ *
          (((2 ^ h : ENNReal) * WCT_M)⁻¹ * (WCT_TRIPLES : ENNReal)))) := by gcongr
    _ = (WCT_TRIPLES : ENNReal) / ((2 ^ h : ENNReal) ^ 2 * (WCT_M : ENNReal) ^ 3) := by
        rw [div_eq_mul_inv,
            ENNReal.mul_inv (Or.inl (pow2_ennreal_ne_zero h)) (Or.inl (pow2_ennreal_ne_top h)),
            ENNReal.mul_inv (Or.inl (by positivity : ((2 ^ h : ENNReal) ^ 2) ≠ 0)) (Or.inl (by finiteness)),
            ENNReal.inv_pow (a := (2 ^ h : ENNReal)) (n := 2),
            ENNReal.inv_pow (a := (WCT_M : ENNReal)) (n := 3)]
        calc
          (((2 ^ h : ENNReal))⁻¹ * (WCT_M : ENNReal)⁻¹) *
            ((2 ^ h : ENNReal) * ((((2 ^ h : ENNReal))⁻¹ * (WCT_M : ENNReal)⁻¹) *
              ((((2 ^ h : ENNReal))⁻¹ * (WCT_M : ENNReal)⁻¹) * (WCT_TRIPLES : ENNReal))))
            = (WCT_TRIPLES : ENNReal) * ((2 ^ h : ENNReal) * ((2 ^ h : ENNReal))⁻¹) *
              ((((2 ^ h : ENNReal))⁻¹) ^ 2 * ((WCT_M : ENNReal)⁻¹) ^ 3) := by ring
          _ = (WCT_TRIPLES : ENNReal) * ((((2 ^ h : ENNReal))⁻¹) ^ 2 * ((WCT_M : ENNReal)⁻¹) ^ 3) := by
              rw [hC, mul_one]

/-- Support length lemma for `sampleCoordList h r`. -/
private theorem sampleCoordList_length {h : Nat} :
    ∀ {r : Nat} {seq : List (Coord h)}, seq ∈ support (sampleCoordList h r) → seq.length = r := by
  intro r
  induction r with
  | zero => intro seq hs; simp [sampleCoordList] at hs; subst hs; rfl
  | succ r ih =>
    intro seq hs
    simp only [sampleCoordList, mem_support_bind_iff, mem_support_pure_iff] at hs
    rcases hs with ⟨x, _, xs, hxs, rfl⟩
    simp [ih hxs]

/-- Expected value of a function of one coordinate `seq[a]` under `sampleCoordList h r`. -/
private theorem expectedValue_sampleCoordList_get {h : Nat} (f : Coord h → ENNReal) :
    ∀ (r a : Nat) (_ : a < r),
      expectedValue (sampleCoordList h r) (fun seq => if hlt : a < seq.length then f seq[a] else 0) =
        expectedValue (sampleCoord h) f := by
  intro r
  induction r with
  | zero => intro a ha; omega
  | succ r ih =>
    intro a ha
    cases a with
    | zero =>
      simp only [sampleCoordList, expectedValue_bind, expectedValue_pure]
      refine expectedValue_congr_fun fun x => ?_
      simp [expectedValue_const']
    | succ a =>
      simp only [sampleCoordList, expectedValue_bind, expectedValue_pure]
      have hinner : ∀ x : Coord h,
          expectedValue (sampleCoordList h r) (fun xs => if hlt : a + 1 < (x :: xs).length then f (x :: xs)[a + 1] else 0) =
            expectedValue (sampleCoord h) f := by
        intro x
        simpa using ih a (by omega)
      simp_rw [hinner]
      exact expectedValue_const' (sampleCoord h) _

/-- Expected value of a function of two distinct coordinates `seq[a], seq[b]` (`a < b < r`). -/
private theorem expectedValue_sampleCoordList_get2 {h : Nat} (f : Coord h → Coord h → ENNReal) :
    ∀ (r a b : Nat) (_ : a < b) (_ : b < r),
      expectedValue (sampleCoordList h r) (fun seq =>
          if hlt : a < seq.length ∧ b < seq.length then f seq[a] seq[b] else 0) =
        expectedValue (sampleCoord h) (fun x => expectedValue (sampleCoord h) (fun y => f x y)) := by
  intro r
  induction r with
  | zero => intro a b _ hb; omega
  | succ r ih =>
    intro a b hab hb
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b =>
        simp only [sampleCoordList, expectedValue_bind, expectedValue_pure]
        refine expectedValue_congr_fun fun x => ?_
        have hinner := expectedValue_sampleCoordList_get (f x) r b (by omega)
        simpa using hinner
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        simp only [sampleCoordList, expectedValue_bind, expectedValue_pure]
        have hinner : ∀ x : Coord h,
            expectedValue (sampleCoordList h r) (fun xs =>
              if hlt : a + 1 < (x :: xs).length ∧ b + 1 < (x :: xs).length then f (x :: xs)[a + 1] (x :: xs)[b + 1] else 0) =
            expectedValue (sampleCoord h) (fun x => expectedValue (sampleCoord h) (fun y => f x y)) := by
          intro x
          simpa using ih a b (by omega) (by omega)
        simp_rw [hinner]
        exact expectedValue_const' (sampleCoord h) _

/-- Expected value of a function of three distinct coordinates `seq[a], seq[b], seq[c]` (`a < b < c < r`). -/
private theorem expectedValue_sampleCoordList_get3 {h : Nat} (f : Coord h → Coord h → Coord h → ENNReal) :
    ∀ (r a b c : Nat) (_ : a < b) (_ : b < c) (_ : c < r),
      expectedValue (sampleCoordList h r) (fun seq =>
          if hlt : a < seq.length ∧ b < seq.length ∧ c < seq.length then f seq[a] seq[b] seq[c] else 0) =
        expectedValue (sampleCoord h) (fun x => expectedValue (sampleCoord h) (fun y =>
          expectedValue (sampleCoord h) (fun z => f x y z))) := by
  intro r
  induction r with
  | zero => intro a b c _ _ hc; omega
  | succ r ih =>
    intro a b c hab hbc hc
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b =>
        cases c with
        | zero => omega
        | succ c =>
          simp only [sampleCoordList, expectedValue_bind, expectedValue_pure]
          refine expectedValue_congr_fun fun x => ?_
          have hinner := expectedValue_sampleCoordList_get2 (f x) r b c (by omega) (by omega)
          simpa using hinner
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        cases c with
        | zero => omega
        | succ c =>
          simp only [sampleCoordList, expectedValue_bind, expectedValue_pure]
          have hinner : ∀ x : Coord h,
              expectedValue (sampleCoordList h r) (fun xs =>
                if hlt : a + 1 < (x :: xs).length ∧ b + 1 < (x :: xs).length ∧ c + 1 < (x :: xs).length
                then f (x :: xs)[a + 1] (x :: xs)[b + 1] (x :: xs)[c + 1] else 0) =
              expectedValue (sampleCoord h) (fun x => expectedValue (sampleCoord h) (fun y =>
                expectedValue (sampleCoord h) (fun z => f x y z))) := by
            intro x
            simpa using ih a b c (by omega) (by omega) (by omega)
          simp_rw [hinner]
          exact expectedValue_const' (sampleCoord h) _

private theorem card_pairs_lt (r : Nat) :
    (∑ a ∈ Finset.range r, (Finset.range r |>.filter (fun b => a < b)).card) = r.choose 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Nat.choose_succ_succ, Nat.choose_one_right]
    have hlast : (Finset.range (r + 1) |>.filter (fun b => r < b)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b hb; simp only [Finset.mem_range] at hb; omega
    rw [hlast, Nat.add_zero]
    have hstep : ∀ a ∈ Finset.range r,
        (Finset.range (r + 1) |>.filter (fun b => a < b)).card =
          (Finset.range r |>.filter (fun b => a < b)).card + 1 := by
      intro a ha
      have har : a < r := Finset.mem_range.mp ha
      rw [Finset.range_add_one, Finset.filter_insert, if_pos har, Finset.card_insert_of_notMem]
      simp
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, Nat.add_comm]

private theorem card_triples_lt (r : Nat) :
    (∑ a ∈ Finset.range r, ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
      (Finset.range r |>.filter (fun c => b < c)).card) = r.choose 3 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Nat.choose_succ_succ]
    have hlast : (Finset.range (r + 1) |>.filter (fun b => r < b)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro b hb; simp only [Finset.mem_range] at hb; omega
    rw [hlast, Finset.sum_empty, Nat.add_zero]
    have hstep : ∀ a ∈ Finset.range r,
        (∑ b ∈ (Finset.range (r + 1) |>.filter (fun b => a < b)),
          (Finset.range (r + 1) |>.filter (fun c => b < c)).card) =
        (∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
          (Finset.range r |>.filter (fun c => b < c)).card) +
        (Finset.range r |>.filter (fun b => a < b)).card := by
      intro a ha
      have har : a < r := Finset.mem_range.mp ha
      conv_lhs => arg 1; rw [Finset.range_add_one, Finset.filter_insert, if_pos har]
      rw [Finset.sum_insert (by simp)]
      have hrb : (Finset.range (r + 1) |>.filter (fun c => r < c)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro c hc; simp only [Finset.mem_range] at hc; omega
      rw [hrb, Nat.zero_add]
      have hinner : ∀ b ∈ (Finset.range r |>.filter (fun b => a < b)),
          (Finset.range (r + 1) |>.filter (fun c => b < c)).card =
            (Finset.range r |>.filter (fun c => b < c)).card + 1 := by
        intro b hb
        have hbr : b < r := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hbr, Finset.card_insert_of_notMem]
        simp
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih, card_pairs_lt, Nat.add_comm]

private theorem expectedValue_finset_sum {α ι : Type} (p : ProbComp α) (s : Finset ι)
    (f : ι → α → ENNReal) :
    expectedValue p (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, expectedValue p (f i) :=
  expectedValue_finsetSum p s f

private theorem prob_covered_le_sum (h r : Nat) (seq : List (Coord h)) (hlen : seq.length = r) :
    Pr[wctCoordCovered seq | sampleCoord h] ≤
      (∑ a ∈ Finset.range r, if hlt : a < seq.length then Pr[fun t => seq[a] = t | sampleCoord h] else 0) +
      (∑ a ∈ Finset.range r, ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
        if hlt : a < seq.length ∧ b < seq.length then
          Pr[fun t => seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧
            ∀ i : Fin 4, (wctUnrank t.2 i).val ≤ max (wctUnrank seq[a].2 i).val (wctUnrank seq[b].2 i).val
            | sampleCoord h]
        else 0) +
      (∑ a ∈ Finset.range r, ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
        ∑ c ∈ (Finset.range r |>.filter (fun c => b < c)),
        if hlt : a < seq.length ∧ b < seq.length ∧ c < seq.length then
          Pr[fun t => seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧ seq[c].1 = t.1 | sampleCoord h]
        else 0) := by
  rw [probEvent_eq_expectedValue_indicator]
  have h1 : (∑ a ∈ Finset.range r, if hlt : a < seq.length then Pr[fun t => seq[a] = t | sampleCoord h] else 0) =
      expectedValue (sampleCoord h) (fun t =>
        ∑ a ∈ Finset.range r, if hlt : a < seq.length then Set.indicator {t | seq[a] = t} (fun _ => (1 : ENNReal)) t else 0) := by
    rw [expectedValue_finset_sum]
    apply Finset.sum_congr rfl; intro a _
    split_ifs with hlt
    · exact probEvent_eq_expectedValue_indicator _ _
    · simp [expectedValue_const']
  have h2 : (∑ a ∈ Finset.range r, ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
        if hlt : a < seq.length ∧ b < seq.length then
          Pr[fun t => seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧
            ∀ i : Fin 4, (wctUnrank t.2 i).val ≤ max (wctUnrank seq[a].2 i).val (wctUnrank seq[b].2 i).val
            | sampleCoord h]
        else 0) =
      expectedValue (sampleCoord h) (fun t =>
        ∑ a ∈ Finset.range r, ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
          if hlt : a < seq.length ∧ b < seq.length then
            Set.indicator {t | seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧
              ∀ i : Fin 4, (wctUnrank t.2 i).val ≤ max (wctUnrank seq[a].2 i).val (wctUnrank seq[b].2 i).val}
              (fun _ => (1 : ENNReal)) t
          else 0) := by
    rw [expectedValue_finset_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [expectedValue_finset_sum]
    apply Finset.sum_congr rfl; intro b _
    split_ifs with hlt
    · exact probEvent_eq_expectedValue_indicator _ _
    · simp [expectedValue_const']
  have h3 : (∑ a ∈ Finset.range r, ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
        ∑ c ∈ (Finset.range r |>.filter (fun c => b < c)),
        if hlt : a < seq.length ∧ b < seq.length ∧ c < seq.length then
          Pr[fun t => seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧ seq[c].1 = t.1 | sampleCoord h]
        else 0) =
      expectedValue (sampleCoord h) (fun t =>
        ∑ a ∈ Finset.range r, ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
          ∑ c ∈ (Finset.range r |>.filter (fun c => b < c)),
            if hlt : a < seq.length ∧ b < seq.length ∧ c < seq.length then
              Set.indicator {t | seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧ seq[c].1 = t.1} (fun _ => (1 : ENNReal)) t
            else 0) := by
    rw [expectedValue_finset_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [expectedValue_finset_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [expectedValue_finset_sum]
    apply Finset.sum_congr rfl; intro c _
    split_ifs with hlt
    · exact probEvent_eq_expectedValue_indicator _ _
    · simp [expectedValue_const']
  rw [h1, h2, h3, ← expectedValue_add, ← expectedValue_add]
  apply expectedValue_mono; intro t
  by_cases hcov : wctCoordCovered seq t
  · rw [Set.indicator_of_mem (show t ∈ {x | wctCoordCovered seq x} from hcov)]
    rcases wctCoordCovered_cases seq t hcov with ⟨a, ha⟩ | ⟨a, b, hab, ha1, hb1, hdom⟩ | ⟨a, b, c, hab, hbc, ha1, hb1, hc1⟩
    · refine le_trans ?_ (le_add_right (le_add_right le_rfl))
      have haMem : a.val ∈ Finset.range r := Finset.mem_range.mpr (hlen ▸ a.isLt)
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) haMem)
      rw [dif_pos a.isLt, Set.indicator_of_mem (show t ∈ {t | seq[a.val] = t} from ha)]
    · refine le_trans ?_ (le_add_right (le_add_left le_rfl))
      have haMem : a.val ∈ Finset.range r := Finset.mem_range.mpr (hlen ▸ a.isLt)
      have hbMem : b.val ∈ (Finset.range r |>.filter (fun b => a.val < b)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlen ▸ b.isLt), hab⟩
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) haMem)
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) hbMem)
      rw [dif_pos ⟨a.isLt, b.isLt⟩, Set.indicator_of_mem (show t ∈ {u : Coord h | seq[a.val].1 = u.1 ∧ seq[b.val].1 = u.1 ∧ ∀ i : Fin 4, (wctUnrank u.2 i).val ≤ max (wctUnrank seq[a.val].2 i).val (wctUnrank seq[b.val].2 i).val} from ⟨ha1, hb1, hdom⟩)]
    · refine le_trans ?_ (le_add_left le_rfl)
      have haMem : a.val ∈ Finset.range r := Finset.mem_range.mpr (hlen ▸ a.isLt)
      have hbMem : b.val ∈ (Finset.range r |>.filter (fun b => a.val < b)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlen ▸ b.isLt), hab⟩
      have hcMem : c.val ∈ (Finset.range r |>.filter (fun c => b.val < c)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlen ▸ c.isLt), hbc⟩
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) haMem)
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) hbMem)
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) hcMem)
      rw [dif_pos ⟨a.isLt, b.isLt, c.isLt⟩, Set.indicator_of_mem (show t ∈ {t | seq[a.val].1 = t.1 ∧ seq[b.val].1 = t.1 ∧ seq[c.val].1 = t.1} from ⟨ha1, hb1, hc1⟩)]
  · rw [Set.indicator_of_notMem (show t ∉ {x | wctCoordCovered seq x} from hcov)]; exact bot_le

/-- Cast a nonnegative rational into `ENNReal`. -/
noncomputable def ratToENNReal (q : ℚ) : ENNReal := ENNReal.ofReal (q : ℝ)

private theorem ratToENNReal_add {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ratToENNReal (a + b) = ratToENNReal a + ratToENNReal b := by
  unfold ratToENNReal; rw [Rat.cast_add, ENNReal.ofReal_add (by exact_mod_cast ha) (by exact_mod_cast hb)]

private theorem ratToENNReal_mul {a b : ℚ} (ha : 0 ≤ a) :
    ratToENNReal (a * b) = ratToENNReal a * ratToENNReal b := by
  unfold ratToENNReal; rw [Rat.cast_mul, ENNReal.ofReal_mul (by exact_mod_cast ha)]

private theorem ratToENNReal_pow {a : ℚ} (ha : 0 ≤ a) (k : Nat) :
    ratToENNReal (a ^ k) = (ratToENNReal a) ^ k := by
  unfold ratToENNReal; rw [Rat.cast_pow, ENNReal.ofReal_pow (by exact_mod_cast ha)]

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

/-- Exact 1-tree expectation bound for any tree height `h`:
    `E[Pr[wctCoordCovered seq | sampleCoord h]] ≤ wctTreeBound h r`. -/
theorem expected_one_tree_le (h r : Nat) :
    expectedValue (sampleCoordList h r) (fun seq => Pr[wctCoordCovered seq | sampleCoord h]) ≤
      ratToENNReal (wctTreeBound h r) := by
  have hstep1 :
      expectedValue (sampleCoordList h r) (fun seq => Pr[wctCoordCovered seq | sampleCoord h]) ≤
      (r : ENNReal) * ((2 ^ h : ENNReal) * WCT_M)⁻¹ +
      (r.choose 2 : ENNReal) * ((WCT_TRIPLES : ENNReal) / ((2 ^ h : ENNReal) ^ 2 * (WCT_M : ENNReal) ^ 3)) +
      (r.choose 3 : ENNReal) * ((2 ^ h : ENNReal) ^ 3)⁻¹ := by
    calc
      expectedValue (sampleCoordList h r) (fun seq => Pr[wctCoordCovered seq | sampleCoord h])
        ≤ expectedValue (sampleCoordList h r) (fun seq =>
            (∑ a ∈ Finset.range r, if hlt : a < seq.length then Pr[fun t => seq[a] = t | sampleCoord h] else 0) +
            (∑ a ∈ Finset.range r, ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
              if hlt : a < seq.length ∧ b < seq.length then
                Pr[fun t => seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧
                  ∀ i : Fin 4, (wctUnrank t.2 i).val ≤ max (wctUnrank seq[a].2 i).val (wctUnrank seq[b].2 i).val
                  | sampleCoord h]
              else 0) +
            (∑ a ∈ Finset.range r, ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
              ∑ c ∈ (Finset.range r |>.filter (fun c => b < c)),
              if hlt : a < seq.length ∧ b < seq.length ∧ c < seq.length then
                Pr[fun t => seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧ seq[c].1 = t.1 | sampleCoord h]
              else 0)) := by
            apply expectedValue_mono_of_support; intro seq hseq
            exact prob_covered_le_sum h r seq (sampleCoordList_length hseq)
      _ ≤ (r : ENNReal) * ((2 ^ h : ENNReal) * WCT_M)⁻¹ +
          (r.choose 2 : ENNReal) * ((WCT_TRIPLES : ENNReal) / ((2 ^ h : ENNReal) ^ 2 * (WCT_M : ENNReal) ^ 3)) +
          (r.choose 3 : ENNReal) * ((2 ^ h : ENNReal) ^ 3)⁻¹ := by
            rw [expectedValue_add, expectedValue_add]
            refine add_le_add (add_le_add ?_ ?_) ?_
            · rw [expectedValue_finset_sum]
              have hterm : ∀ a ∈ Finset.range r,
                  expectedValue (sampleCoordList h r) (fun seq => if hlt : a < seq.length then Pr[fun t => seq[a] = t | sampleCoord h] else 0) =
                    ((2 ^ h : ENNReal) * WCT_M)⁻¹ := by
                intro a ha
                rw [expectedValue_sampleCoordList_get (fun x => Pr[fun t => x = t | sampleCoord h]) r a (Finset.mem_range.mp ha)]
                simp_rw [prob_eq_coord]; exact expectedValue_const' _ _
              rw [Finset.sum_congr rfl hterm]; simp
            · rw [expectedValue_finset_sum]
              have hsum2 : (∑ a ∈ Finset.range r, expectedValue (sampleCoordList h r) (fun seq =>
                  ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
                    if hlt : a < seq.length ∧ b < seq.length then
                      Pr[fun t => seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧
                        ∀ i : Fin 4, (wctUnrank t.2 i).val ≤ max (wctUnrank seq[a].2 i).val (wctUnrank seq[b].2 i).val
                        | sampleCoord h]
                    else 0)) ≤
                  ∑ a ∈ Finset.range r, ∑ _ ∈ (Finset.range r |>.filter (fun b => a < b)),
                    ((WCT_TRIPLES : ENNReal) / ((2 ^ h : ENNReal) ^ 2 * (WCT_M : ENNReal) ^ 3)) := by
                apply Finset.sum_le_sum; intro a _
                rw [expectedValue_finset_sum]
                apply Finset.sum_le_sum; intro b hb
                have hlt : a < b := (Finset.mem_filter.mp hb).2
                have hbr : b < r := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
                rw [expectedValue_sampleCoordList_get2 (fun x y => Pr[fun t => x.1 = t.1 ∧ y.1 = t.1 ∧
                  ∀ i : Fin 4, (wctUnrank t.2 i).val ≤ max (wctUnrank x.2 i).val (wctUnrank y.2 i).val | sampleCoord h]) r a b hlt hbr]
                exact prob_triple_dom_le h
              refine hsum2.trans ?_
              simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Nat.cast_sum, card_pairs_lt]
              exact le_rfl
            · rw [expectedValue_finset_sum]
              have hsum3 : (∑ a ∈ Finset.range r, expectedValue (sampleCoordList h r) (fun seq =>
                  ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
                    ∑ c ∈ (Finset.range r |>.filter (fun c => b < c)),
                      if hlt : a < seq.length ∧ b < seq.length ∧ c < seq.length then
                        Pr[fun t => seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧ seq[c].1 = t.1 | sampleCoord h]
                      else 0)) =
                  ∑ a ∈ Finset.range r, ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
                    ∑ _ ∈ (Finset.range r |>.filter (fun c => b < c)),
                      ((2 ^ h : ENNReal) ^ 3)⁻¹ := by
                apply Finset.sum_congr rfl; intro a _
                rw [expectedValue_finset_sum]
                apply Finset.sum_congr rfl; intro b hb
                rw [expectedValue_finset_sum]
                apply Finset.sum_congr rfl; intro c hc
                have hab : a < b := (Finset.mem_filter.mp hb).2
                have hbc : b < c := (Finset.mem_filter.mp hc).2
                have hcr : c < r := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
                rw [expectedValue_sampleCoordList_get3 (fun x y z => Pr[fun t => x.1 = t.1 ∧ y.1 = t.1 ∧ z.1 = t.1 | sampleCoord h]) r a b c hab hbc hcr]
                exact prob_same_child3 h
              rw [hsum3]
              simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Nat.cast_sum, card_triples_lt]
              exact le_rfl
  refine hstep1.trans ?_
  have hrat :
      (r : ℚ) / ((2 ^ h : ℚ) * (WCT_M : ℚ)) +
      (r.choose 2 : ℚ) * ((WCT_TRIPLES : ℚ) / ((2 ^ h : ℚ) ^ 2 * (WCT_M : ℚ) ^ 3)) +
      (r.choose 3 : ℚ) / ((2 ^ h : ℚ) ^ 3) = wctTreeBound h r := by
    have hc1 : falling r 1 = (r : ℚ) := by simp [falling]
    have hc2 : (r.choose 2 : ℚ) = falling r 2 / 2 := by
      unfold falling; rw [Nat.choose_eq_descFactorial_div_factorial]
      have hdvd : 2 ∣ r.descFactorial 2 := Nat.factorial_dvd_descFactorial r 2
      have hcast : ((r.descFactorial 2 / 2 : Nat) : ℚ) * 2 = (r.descFactorial 2 : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      linarith
    have hc3 : (r.choose 3 : ℚ) = falling r 3 / 6 := by
      unfold falling; rw [Nat.choose_eq_descFactorial_div_factorial]
      have hdvd : 6 ∣ r.descFactorial 3 := Nat.factorial_dvd_descFactorial r 3
      have hcast : ((r.descFactorial 3 / 6 : Nat) : ℚ) * 6 = (r.descFactorial 3 : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      linarith
    rw [← hc1, hc2, hc3]
    unfold wctTreeBound wctA1 wctA2 wctA3 wctDen
    have h2 : (2 : ℚ) ^ h ≠ 0 := by positivity
    have hM : (WCT_M : ℚ) ≠ 0 := by unfold WCT_M; positivity
    push_cast
    field_simp
    ring
  have heq :
      (r : ENNReal) * ((2 ^ h : ENNReal) * WCT_M)⁻¹ +
      (r.choose 2 : ENNReal) * ((WCT_TRIPLES : ENNReal) / ((2 ^ h : ENNReal) ^ 2 * (WCT_M : ENNReal) ^ 3)) +
      (r.choose 3 : ENNReal) * ((2 ^ h : ENNReal) ^ 3)⁻¹ =
      ratToENNReal ((r : ℚ) / ((2 ^ h : ℚ) * (WCT_M : ℚ)) +
        (r.choose 2 : ℚ) * ((WCT_TRIPLES : ℚ) / ((2 ^ h : ℚ) ^ 2 * (WCT_M : ℚ) ^ 3)) +
        (r.choose 3 : ℚ) / ((2 ^ h : ℚ) ^ 3)) := by
    rw [ratToENNReal_add (by unfold WCT_M WCT_TRIPLES; positivity) (by positivity),
        ratToENNReal_add (by unfold WCT_M; positivity) (by unfold WCT_M WCT_TRIPLES; positivity),
        ratToENNReal_mul (by positivity)]
    congr 1
    · congr 1
      · rw [show ((2 ^ h : ℚ) * (WCT_M : ℚ)) = ((2 ^ h * WCT_M : Nat) : ℚ) by push_cast; rfl,
            ratToENNReal_div_nat _ _ (by unfold WCT_M; positivity)]
        rw [div_eq_mul_inv]; congr 1; congr 1; push_cast; rfl
      · rw [ratToENNReal_nat,
            show ((2 ^ h : ℚ) ^ 2 * (WCT_M : ℚ) ^ 3) = (((2 ^ h) ^ 2 * WCT_M ^ 3 : Nat) : ℚ) by push_cast; rfl,
            ratToENNReal_div_nat _ _ (by unfold WCT_M; positivity)]
        congr 1; congr 1; push_cast; rfl
    · rw [show ((2 ^ h : ℚ) ^ 3) = (((2 ^ h) ^ 3 : Nat) : ℚ) by push_cast; rfl,
          ratToENNReal_div_nat _ _ (by positivity)]
      rw [div_eq_mul_inv]; congr 1; congr 1; push_cast; rfl
  rw [heq, hrat]

/-! ### 6. Five-Tree Mixed-Height Independence & Binomial Tape Reduction -/

private theorem prob_coords5_prod (rows : List WctCoords) :
    Pr[fun t : WctCoords => ∀ j : Fin 5, wctCoordCovered (rows.map (· j)) (t j) | sampleCoords5] =
      ∏ j : Fin 5, Pr[wctCoordCovered (rows.map (· j)) | sampleCoord (wctH j)] := by
  have hiff : ∀ (c0 : Coord 10) (c1 c2 c3 c4 : Coord 9),
      (∀ j : Fin 5, wctCoordCovered (rows.map (· j)) (mkWctCoords c0 c1 c2 c3 c4 j)) ↔
        wctCoordCovered (rows.map (· 0)) c0 ∧
        wctCoordCovered (rows.map (· 1)) c1 ∧
        wctCoordCovered (rows.map (· 2)) c2 ∧
        wctCoordCovered (rows.map (· 3)) c3 ∧
        wctCoordCovered (rows.map (· 4)) c4 := by
    intro c0 c1 c2 c3 c4
    constructor
    · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4⟩
    · rintro ⟨h0, h1, h2, h3, h4⟩ j
      fin_cases j <;> assumption
  unfold sampleCoords5
  simp only [probEvent_bind_eq_expectedValue, probEvent_pure]
  simp_rw [hiff]
  have hmul : ∀ {h : Nat} (p : ProbComp (Coord h)) (Q : Coord h → Prop) [DecidablePred Q] (f : ENNReal),
      expectedValue p (fun c => if Q c then f else 0) = Pr[Q | p] * f := by
    intro h p Q _ f
    rw [probEvent_eq_expectedValue_indicator, ← expectedValue_mul_const]
    apply expectedValue_congr_fun; intro c
    by_cases hc : Q c <;> simp [Set.indicator, hc]
  have h5 : ∀ (c0 : Coord 10) (c1 c2 c3 : Coord 9),
      expectedValue (sampleCoord 9) (fun c4 =>
        if wctCoordCovered (rows.map (· 0)) c0 ∧ wctCoordCovered (rows.map (· 1)) c1 ∧
           wctCoordCovered (rows.map (· 2)) c2 ∧ wctCoordCovered (rows.map (· 3)) c3 ∧
           wctCoordCovered (rows.map (· 4)) c4 then (1 : ENNReal) else 0) =
      if wctCoordCovered (rows.map (· 0)) c0 ∧ wctCoordCovered (rows.map (· 1)) c1 ∧
         wctCoordCovered (rows.map (· 2)) c2 ∧ wctCoordCovered (rows.map (· 3)) c3 then
        Pr[wctCoordCovered (rows.map (· 4)) | sampleCoord 9] else 0 := by
    intro c0 c1 c2 c3
    by_cases h : wctCoordCovered (rows.map (· 0)) c0 ∧ wctCoordCovered (rows.map (· 1)) c1 ∧
        wctCoordCovered (rows.map (· 2)) c2 ∧ wctCoordCovered (rows.map (· 3)) c3
    · simp only [h, true_and, ↓reduceIte]
      simpa using hmul (sampleCoord 9) (wctCoordCovered (rows.map (· 4))) 1
    · rw [if_neg h]
      have h0 : ∀ c4 : Coord 9, (if wctCoordCovered (rows.map (· 0)) c0 ∧ wctCoordCovered (rows.map (· 1)) c1 ∧
          wctCoordCovered (rows.map (· 2)) c2 ∧ wctCoordCovered (rows.map (· 3)) c3 ∧
          wctCoordCovered (rows.map (· 4)) c4 then (1 : ENNReal) else 0) = 0 :=
        fun c4 => if_neg (fun ⟨a, b, c, d, _⟩ => h ⟨a, b, c, d⟩)
      simp_rw [h0]; exact expectedValue_const' _ 0
  simp_rw [h5]
  have h4 : ∀ (c0 : Coord 10) (c1 c2 : Coord 9),
      expectedValue (sampleCoord 9) (fun c3 =>
        if wctCoordCovered (rows.map (· 0)) c0 ∧ wctCoordCovered (rows.map (· 1)) c1 ∧
           wctCoordCovered (rows.map (· 2)) c2 ∧ wctCoordCovered (rows.map (· 3)) c3 then
          Pr[wctCoordCovered (rows.map (· 4)) | sampleCoord 9] else 0) =
      if wctCoordCovered (rows.map (· 0)) c0 ∧ wctCoordCovered (rows.map (· 1)) c1 ∧
         wctCoordCovered (rows.map (· 2)) c2 then
        Pr[wctCoordCovered (rows.map (· 3)) | sampleCoord 9] * Pr[wctCoordCovered (rows.map (· 4)) | sampleCoord 9]
      else 0 := by
    intro c0 c1 c2
    by_cases h : wctCoordCovered (rows.map (· 0)) c0 ∧ wctCoordCovered (rows.map (· 1)) c1 ∧
        wctCoordCovered (rows.map (· 2)) c2
    · simp only [h, true_and, ↓reduceIte]; exact hmul (sampleCoord 9) _ _
    · rw [if_neg h]
      have h0 : ∀ c3 : Coord 9, (if wctCoordCovered (rows.map (· 0)) c0 ∧ wctCoordCovered (rows.map (· 1)) c1 ∧
          wctCoordCovered (rows.map (· 2)) c2 ∧ wctCoordCovered (rows.map (· 3)) c3 then
          Pr[wctCoordCovered (rows.map (· 4)) | sampleCoord 9] else 0) = 0 :=
        fun c3 => if_neg (fun ⟨a, b, c, _⟩ => h ⟨a, b, c⟩)
      simp_rw [h0]; exact expectedValue_const' _ 0
  simp_rw [h4]
  have h3 : ∀ (c0 : Coord 10) (c1 : Coord 9),
      expectedValue (sampleCoord 9) (fun c2 =>
        if wctCoordCovered (rows.map (· 0)) c0 ∧ wctCoordCovered (rows.map (· 1)) c1 ∧
           wctCoordCovered (rows.map (· 2)) c2 then
          Pr[wctCoordCovered (rows.map (· 3)) | sampleCoord 9] * Pr[wctCoordCovered (rows.map (· 4)) | sampleCoord 9]
        else 0) =
      if wctCoordCovered (rows.map (· 0)) c0 ∧ wctCoordCovered (rows.map (· 1)) c1 then
        Pr[wctCoordCovered (rows.map (· 2)) | sampleCoord 9] *
          (Pr[wctCoordCovered (rows.map (· 3)) | sampleCoord 9] * Pr[wctCoordCovered (rows.map (· 4)) | sampleCoord 9])
      else 0 := by
    intro c0 c1
    by_cases h : wctCoordCovered (rows.map (· 0)) c0 ∧ wctCoordCovered (rows.map (· 1)) c1
    · simp only [h, true_and, ↓reduceIte]; exact hmul (sampleCoord 9) _ _
    · rw [if_neg h]
      have h0 : ∀ c2 : Coord 9, (if wctCoordCovered (rows.map (· 0)) c0 ∧ wctCoordCovered (rows.map (· 1)) c1 ∧
          wctCoordCovered (rows.map (· 2)) c2 then
          Pr[wctCoordCovered (rows.map (· 3)) | sampleCoord 9] * Pr[wctCoordCovered (rows.map (· 4)) | sampleCoord 9]
          else 0) = 0 :=
        fun c2 => if_neg (fun ⟨a, b, _⟩ => h ⟨a, b⟩)
      simp_rw [h0]; exact expectedValue_const' _ 0
  simp_rw [h3]
  have h2 : ∀ c0 : Coord 10,
      expectedValue (sampleCoord 9) (fun c1 =>
        if wctCoordCovered (rows.map (· 0)) c0 ∧ wctCoordCovered (rows.map (· 1)) c1 then
          Pr[wctCoordCovered (rows.map (· 2)) | sampleCoord 9] *
            (Pr[wctCoordCovered (rows.map (· 3)) | sampleCoord 9] * Pr[wctCoordCovered (rows.map (· 4)) | sampleCoord 9])
        else 0) =
      if wctCoordCovered (rows.map (· 0)) c0 then
        Pr[wctCoordCovered (rows.map (· 1)) | sampleCoord 9] *
          (Pr[wctCoordCovered (rows.map (· 2)) | sampleCoord 9] *
            (Pr[wctCoordCovered (rows.map (· 3)) | sampleCoord 9] * Pr[wctCoordCovered (rows.map (· 4)) | sampleCoord 9]))
      else 0 := by
    intro c0
    by_cases h : wctCoordCovered (rows.map (· 0)) c0
    · simp only [h, true_and, ↓reduceIte]; exact hmul (sampleCoord 9) _ _
    · simp [h, expectedValue_const']
  simp_rw [h2]
  rw [hmul (sampleCoord 10), Fin.prod_univ_five]
  change Pr[wctCoordCovered (rows.map (· 0)) | sampleCoord 10] *
    (Pr[wctCoordCovered (rows.map (· 1)) | sampleCoord 9] *
      (Pr[wctCoordCovered (rows.map (· 2)) | sampleCoord 9] *
        (Pr[wctCoordCovered (rows.map (· 3)) | sampleCoord 9] *
          Pr[wctCoordCovered (rows.map (· 4)) | sampleCoord 9]))) =
    Pr[wctCoordCovered (rows.map (· 0)) | sampleCoord 10] *
    Pr[wctCoordCovered (rows.map (· 1)) | sampleCoord 9] *
    Pr[wctCoordCovered (rows.map (· 2)) | sampleCoord 9] *
    Pr[wctCoordCovered (rows.map (· 3)) | sampleCoord 9] *
    Pr[wctCoordCovered (rows.map (· 4)) | sampleCoord 9]
  ring

/-- `sampleCoords5List r` factors as 1 copy of `sampleCoordList 10 r` and 4 copies of `sampleCoordList 9 r`. -/
private theorem expectedValue_coords5List_prod
    (f0 : List (Coord 10) → ENNReal) (f1 f2 f3 f4 : List (Coord 9) → ENNReal) :
    ∀ r : Nat,
      expectedValue (sampleCoords5List r) (fun rows =>
        f0 (rows.map (· 0)) * f1 (rows.map (· 1)) * f2 (rows.map (· 2)) *
        f3 (rows.map (· 3)) * f4 (rows.map (· 4))) =
      expectedValue (sampleCoordList 10 r) f0 *
      expectedValue (sampleCoordList 9 r) f1 *
      expectedValue (sampleCoordList 9 r) f2 *
      expectedValue (sampleCoordList 9 r) f3 *
      expectedValue (sampleCoordList 9 r) f4 := by
  intro r
  induction r generalizing f0 f1 f2 f3 f4 with
  | zero =>
    simp only [sampleCoords5List, sampleCoordList, expectedValue_pure]
    rfl
  | succ r ih =>
    simp only [sampleCoords5List, sampleCoords5, expectedValue_bind, expectedValue_pure]
    have hstep : ∀ (c0 : Coord 10) (c1 c2 c3 c4 : Coord 9),
        expectedValue (sampleCoords5List r) (fun xs =>
          f0 ((mkWctCoords c0 c1 c2 c3 c4 :: xs).map (· 0)) *
          f1 ((mkWctCoords c0 c1 c2 c3 c4 :: xs).map (· 1)) *
          f2 ((mkWctCoords c0 c1 c2 c3 c4 :: xs).map (· 2)) *
          f3 ((mkWctCoords c0 c1 c2 c3 c4 :: xs).map (· 3)) *
          f4 ((mkWctCoords c0 c1 c2 c3 c4 :: xs).map (· 4))) =
        expectedValue (sampleCoordList 10 r) (fun l => f0 (c0 :: l)) *
        expectedValue (sampleCoordList 9 r) (fun l => f1 (c1 :: l)) *
        expectedValue (sampleCoordList 9 r) (fun l => f2 (c2 :: l)) *
        expectedValue (sampleCoordList 9 r) (fun l => f3 (c3 :: l)) *
        expectedValue (sampleCoordList 9 r) (fun l => f4 (c4 :: l)) := by
      intro c0 c1 c2 c3 c4
      exact ih (fun l => f0 (c0 :: l)) (fun l => f1 (c1 :: l)) (fun l => f2 (c2 :: l))
        (fun l => f3 (c3 :: l)) (fun l => f4 (c4 :: l))
    simp_rw [hstep]
    simp only [expectedValue_const_mul, expectedValue_mul_const, sampleCoordList,
      expectedValue_bind, expectedValue_pure]

/-- Exact 5-tree coverage expectation at a fixed leaf with `r` hits. -/
noncomputable def exactTree5 (r : Nat) : ENNReal :=
  expectedValue (sampleCoords5List r) (fun rows =>
    Pr[fun t : WctCoords => ∀ j : Fin 5, wctCoordCovered (rows.map (· j)) (t j) | sampleCoords5])

theorem exactTree5_le (r : Nat) :
    exactTree5 r ≤ ratToENNReal (wctTreeProd5 r) := by
  unfold exactTree5
  have heq : (fun rows : List WctCoords =>
      Pr[fun t : WctCoords => ∀ j : Fin 5, wctCoordCovered (rows.map (· j)) (t j) | sampleCoords5]) =
      (fun rows =>
        Pr[wctCoordCovered (rows.map (· 0)) | sampleCoord 10] *
        Pr[wctCoordCovered (rows.map (· 1)) | sampleCoord 9] *
        Pr[wctCoordCovered (rows.map (· 2)) | sampleCoord 9] *
        Pr[wctCoordCovered (rows.map (· 3)) | sampleCoord 9] *
        Pr[wctCoordCovered (rows.map (· 4)) | sampleCoord 9]) := by
    funext rows
    rw [prob_coords5_prod, Fin.prod_univ_five]
    rfl
  rw [heq]
  have hfac := expectedValue_coords5List_prod
    (fun l => Pr[wctCoordCovered l | sampleCoord 10])
    (fun l => Pr[wctCoordCovered l | sampleCoord 9])
    (fun l => Pr[wctCoordCovered l | sampleCoord 9])
    (fun l => Pr[wctCoordCovered l | sampleCoord 9])
    (fun l => Pr[wctCoordCovered l | sampleCoord 9]) r
  have hpow :
      expectedValue (sampleCoordList 10 r) (fun l => Pr[wctCoordCovered l | sampleCoord 10]) *
      expectedValue (sampleCoordList 9 r) (fun l => Pr[wctCoordCovered l | sampleCoord 9]) *
      expectedValue (sampleCoordList 9 r) (fun l => Pr[wctCoordCovered l | sampleCoord 9]) *
      expectedValue (sampleCoordList 9 r) (fun l => Pr[wctCoordCovered l | sampleCoord 9]) *
      expectedValue (sampleCoordList 9 r) (fun l => Pr[wctCoordCovered l | sampleCoord 9]) =
      expectedValue (sampleCoordList 10 r) (fun l => Pr[wctCoordCovered l | sampleCoord 10]) *
      (expectedValue (sampleCoordList 9 r) (fun l => Pr[wctCoordCovered l | sampleCoord 9])) ^ 4 := by ring
  rw [hfac, hpow, wctTreeProd5, ratToENNReal_mul (wctTreeBound_nonneg 10 r),
      ratToENNReal_pow (wctTreeBound_nonneg 9 r) 4]
  exact mul_le_mul' (expected_one_tree_le 10 r) (pow_le_pow_left' (expected_one_tree_le 9 r) 4)

private theorem expected_tape_with_prefix (pos : BitVec 43) :
    ∀ (n k : Nat),
      expectedValue (sampleCoords5List k) (fun pref =>
        expectedValue (sampleTape n) (fun history =>
          Pr[fun t : WctCoords =>
            ∀ j : Fin 5, wctCoordCovered ((pref ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
            | sampleCoords5])) ≤
      ratToENNReal (average (1 / 2 ^ 43) n (fun r => wctTreeProd5 (k + r))) := by
  intro n
  induction n with
  | zero =>
    intro k
    simp only [sampleTape, expectedValue_pure, List.filter_nil, List.map_nil, List.append_nil,
      average, Nat.add_zero]
    exact exactTree5_le k
  | succ n ih =>
    intro k
    have hstep :
        expectedValue (sampleCoords5List k) (fun pref =>
          expectedValue (sampleTape (n + 1)) (fun history =>
            Pr[fun t : WctCoords =>
              ∀ j : Fin 5, wctCoordCovered ((pref ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
              | sampleCoords5])) =
        ratToENNReal (1 - 1 / 2 ^ 43) *
          expectedValue (sampleCoords5List k) (fun pref =>
            expectedValue (sampleTape n) (fun history =>
              Pr[fun t : WctCoords =>
                ∀ j : Fin 5, wctCoordCovered ((pref ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
                | sampleCoords5])) +
        ratToENNReal (1 / 2 ^ 43) *
          expectedValue (sampleCoords5List (k + 1)) (fun pref =>
            expectedValue (sampleTape n) (fun history =>
              Pr[fun t : WctCoords =>
                ∀ j : Fin 5, wctCoordCovered ((pref ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
                | sampleCoords5])) := by
      have hperm : ∀ (pref : List WctCoords) (c : WctCoords) (rest : List WctCoords) (t : WctCoords),
          (∀ j : Fin 5, wctCoordCovered ((pref ++ c :: rest).map (· j)) (t j)) ↔
          (∀ j : Fin 5, wctCoordCovered (((c :: pref) ++ rest).map (· j)) (t j)) := by
        intro pref c rest t
        apply forall_congr'; intro j
        apply forall_congr'; intro i
        apply exists_congr; intro x
        have hmem : x ∈ (pref ++ c :: rest).map (· j) ↔ x ∈ ((c :: pref) ++ rest).map (· j) := by
          simp only [List.mem_map, List.mem_append, List.mem_cons]
          constructor
          · rintro ⟨y, hy | hy | hy, rfl⟩
            · exact ⟨y, Or.inl (Or.inr hy), rfl⟩
            · exact ⟨y, Or.inl (Or.inl hy), rfl⟩
            · exact ⟨y, Or.inr hy, rfl⟩
          · rintro ⟨y, (hy | hy) | hy, rfl⟩
            · exact ⟨y, Or.inr (Or.inl hy), rfl⟩
            · exact ⟨y, Or.inl hy, rfl⟩
            · exact ⟨y, Or.inr (Or.inr hy), rfl⟩
        rw [hmem]
      have hp1 : ratToENNReal (1 / 2 ^ 43) = (2 ^ 43 : ENNReal)⁻¹ := by
        rw [show (1 / 2 ^ 43 : ℚ) = ((1 : Nat) : ℚ) / ((2 ^ 43 : Nat) : ℚ) by push_cast; norm_num,
            ratToENNReal_div_nat _ _ (by positivity)]
        rw [div_eq_mul_inv, Nat.cast_one, one_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hp0 : ratToENNReal (1 - 1 / 2 ^ 43) = ((2 ^ 43 - 1 : Nat) : ENNReal) * (2 ^ 43 : ENNReal)⁻¹ := by
        have hq : (1 - 1 / 2 ^ 43 : ℚ) = ((2 ^ 43 - 1 : Nat) : ℚ) / ((2 ^ 43 : Nat) : ℚ) := by
          rw [Nat.cast_sub (by norm_num : 1 ≤ 2 ^ 43)]; push_cast; ring
        rw [hq, ratToENNReal_div_nat _ _ (by positivity), div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]
      have hinner : ∀ pref : List WctCoords,
          expectedValue (sampleTape (n + 1)) (fun history =>
            Pr[fun t : WctCoords =>
              ∀ j : Fin 5, wctCoordCovered ((pref ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
              | sampleCoords5]) =
          ((2 ^ 43 - 1 : Nat) : ENNReal) * (2 ^ 43 : ENNReal)⁻¹ *
            expectedValue (sampleTape n) (fun history =>
              Pr[fun t : WctCoords =>
                ∀ j : Fin 5, wctCoordCovered ((pref ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
                | sampleCoords5]) +
          (2 ^ 43 : ENNReal)⁻¹ *
            expectedValue sampleCoords5 (fun c =>
              expectedValue (sampleTape n) (fun history =>
                Pr[fun t : WctCoords =>
                  ∀ j : Fin 5, wctCoordCovered (((c :: pref) ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
                  | sampleCoords5])) := by
        intro pref
        simp only [sampleTape, sampleGoodDigest, expectedValue_bind, expectedValue_pure]
        have hite : ∀ p' : BitVec 43,
            expectedValue sampleCoords5 (fun c =>
              expectedValue (sampleTape n) (fun history =>
                Pr[fun t : WctCoords =>
                  ∀ j : Fin 5, wctCoordCovered ((pref ++ (((p', c) :: history).filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
                  | sampleCoords5])) =
            if p' = pos then
              expectedValue sampleCoords5 (fun c =>
                expectedValue (sampleTape n) (fun history =>
                  Pr[fun t : WctCoords =>
                    ∀ j : Fin 5, wctCoordCovered (((c :: pref) ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
                    | sampleCoords5]))
            else
              expectedValue (sampleTape n) (fun history =>
                Pr[fun t : WctCoords =>
                  ∀ j : Fin 5, wctCoordCovered ((pref ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
                  | sampleCoords5]) := by
          intro p'
          by_cases heq : p' = pos
          · rw [if_pos heq]
            apply expectedValue_congr_fun; intro c
            apply expectedValue_congr_fun; intro history
            simp only [List.filter_cons, decide_eq_true_eq.mpr heq, ↓reduceIte, List.map_cons]
            exact probEvent_ext fun t _ => hperm pref c _ t
          · rw [if_neg heq]
            have hconst : ∀ c : WctCoords,
                expectedValue (sampleTape n) (fun history =>
                  Pr[fun t : WctCoords =>
                    ∀ j : Fin 5, wctCoordCovered ((pref ++ (((p', c) :: history).filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
                    | sampleCoords5]) =
                expectedValue (sampleTape n) (fun history =>
                  Pr[fun t : WctCoords =>
                    ∀ j : Fin 5, wctCoordCovered ((pref ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
                    | sampleCoords5]) := fun c => by
              simp only [List.filter_cons, decide_eq_false_iff_not.mpr heq, Bool.false_eq_true, ↓reduceIte]
            simp_rw [hconst]
            exact expectedValue_const' sampleCoords5 _
        simp_rw [hite]
        rw [expectedValue_bitVec43_ite, add_comm]
      simp_rw [hinner, expectedValue_add, expectedValue_const_mul, hp0, hp1]
      congr 1; congr 1
      rw [sampleCoords5List, expectedValue_bind]
      simp_rw [expectedValue_bind, expectedValue_pure]
      exact expectedValue_comm' _ _ _
    rw [hstep, average, ratToENNReal_add (by
          have : 0 ≤ average (1 / 2 ^ 43) n (fun r => wctTreeProd5 (k + r)) :=
            le_trans (by rw [average_const]) (average_mono (by norm_num) (by norm_num) n (fun _ => wctTreeProd5_nonneg _))
          exact mul_nonneg (by norm_num) this)
        (by
          have : 0 ≤ average (1 / 2 ^ 43) n (fun r => wctTreeProd5 (k + (r + 1))) :=
            le_trans (by rw [average_const]) (average_mono (by norm_num) (by norm_num) n (fun _ => wctTreeProd5_nonneg _))
          exact mul_nonneg (by norm_num) this),
        ratToENNReal_mul (by norm_num), ratToENNReal_mul (by norm_num)]
    refine add_le_add (mul_le_mul' le_rfl (ih k)) (mul_le_mul' le_rfl ?_)
    have hshift : (fun r => wctTreeProd5 (k + (r + 1))) = (fun r => wctTreeProd5 ((k + 1) + r)) := by
      funext r; congr 1; omega
    rw [hshift]
    exact ih (k + 1)

/-- Link `coverageDensity` (over `$ᵗ BitVec 256`) to `sampleGoodDigest` via the exact bijection `splitHMsg`. -/
theorem coverageDensity_eq_div_gate (history : List GoodDigest) :
    coverageDensity history = ((WCT_M : ENNReal) ^ 5 / 2 ^ 90) * Pr[wctDigestCovered history | sampleGoodDigest] := by
  unfold coverageDensity
  rw [probEvent_eq_tsum_indicator, probEvent_eq_tsum_indicator]
  have hu256 : ∀ a : BitVec 256, Pr[= a | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = ((2 ^ 256 : Nat) : ENNReal)⁻¹ := by
    intro a; rw [probOutput_uniformSample, card_bitVec_any 256]
  simp_rw [hu256, probOutput_sampleGoodDigest]
  rw [← Equiv.tsum_eq splitHMsg.symm]
  have hiff : ∀ x : BitVec 15 × RawDigest × BitVec 77,
      hMsgCovered history (splitHMsg.symm x) ↔
        x.1 = 0 ∧ ∃ gd : GoodDigest, x.2.1 = embedGoodDigest gd ∧ wctDigestCovered history gd := by
    intro ⟨g, rd, rest⟩
    unfold hMsgCovered
    cases hdec : decodeHMsg (splitHMsg.symm (g, rd, rest)) with
    | none =>
      simp only [false_iff, not_and, not_exists]
      intro hg gd hrd _
      rw [hg, hrd, decodeHMsg_splitHMsg_symm] at hdec
      cases hdec
    | some gd =>
      obtain ⟨hg, hrd⟩ := (decodeHMsg_some_iff _ gd).mp hdec
      rw [splitHMsg.apply_symm_apply] at hg hrd
      dsimp only at hg hrd
      constructor
      · intro hcov; exact ⟨hg, gd, hrd, hcov⟩
      · rintro ⟨_, gd', hrd', hcov⟩
        have hgdEq : gd = gd' := embedGoodDigest_inj (hrd.symm.trans hrd')
        rwa [hgdEq]
  have htsum1 : (∑' x : BitVec 15 × RawDigest × BitVec 77,
      Set.indicator {a | hMsgCovered history a} (fun _ => ((2 ^ 256 : Nat) : ENNReal)⁻¹) (splitHMsg.symm x)) =
      ∑' gd : GoodDigest,
        Set.indicator {gd | wctDigestCovered history gd} (fun _ => (2 ^ 77 : ENNReal) * ((2 ^ 256 : Nat) : ENNReal)⁻¹) gd := by
    rw [ENNReal.tsum_prod', tsum_eq_single (0 : BitVec 15)]
    · rw [ENNReal.tsum_prod']
      let H : RawDigest → ENNReal := fun rd =>
        ∑' rest : BitVec 77,
          Set.indicator {a | hMsgCovered history a} (fun _ => ((2 ^ 256 : Nat) : ENNReal)⁻¹)
            (splitHMsg.symm (0, rd, rest))
      have hH_zero : ∀ rd : RawDigest, rd ∉ Set.range embedGoodDigest → H rd = 0 := by
        intro rd hrd
        refine ENNReal.tsum_eq_zero.mpr fun rest => ?_
        exact Set.indicator_of_notMem (s := {a | hMsgCovered history a}) (fun hm => by
          obtain ⟨_, gd, hEq, _⟩ := (hiff (0, rd, rest)).mp hm
          exact hrd ⟨gd, hEq.symm⟩) _
      have hH_ind : (∑' rd : RawDigest, H rd) = ∑' rd : RawDigest, (Set.range embedGoodDigest).indicator H rd := by
        apply tsum_congr; intro rd
        by_cases hr : rd ∈ Set.range embedGoodDigest
        · rw [Set.indicator_of_mem hr]
        · rw [Set.indicator_of_notMem hr, hH_zero rd hr]
      have hrange : (∑' rd : RawDigest, H rd) = ∑' gd : GoodDigest, H (embedGoodDigest gd) := by
        rw [hH_ind, ← tsum_subtype (Set.range embedGoodDigest) H]
        exact ((Equiv.ofInjective embedGoodDigest embedGoodDigest_inj).tsum_eq (fun y => H y.1)).symm
      rw [show (∑' rd : RawDigest, ∑' rest : BitVec 77,
          Set.indicator {a | hMsgCovered history a} (fun _ => ((2 ^ 256 : Nat) : ENNReal)⁻¹)
            (splitHMsg.symm (0, rd, rest))) = ∑' rd : RawDigest, H rd from rfl, hrange]
      apply tsum_congr; intro gd
      dsimp only [H]
      by_cases hcov : wctDigestCovered history gd
      · rw [Set.indicator_of_mem (show gd ∈ {gd | wctDigestCovered history gd} from hcov)]
        have hall : ∀ rest : BitVec 77,
            Set.indicator {a | hMsgCovered history a} (fun _ => ((2 ^ 256 : Nat) : ENNReal)⁻¹)
              (splitHMsg.symm (0, embedGoodDigest gd, rest)) = ((2 ^ 256 : Nat) : ENNReal)⁻¹ := fun rest =>
          Set.indicator_of_mem (s := {a | hMsgCovered history a})
            ((hiff (0, embedGoodDigest gd, rest)).mpr ⟨rfl, gd, rfl, hcov⟩) _
        simp_rw [hall]
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, card_bitVec_any 77, nsmul_eq_mul]
        congr 1; norm_num
      · rw [Set.indicator_of_notMem (show gd ∉ {gd | wctDigestCovered history gd} from hcov)]
        have hnone : ∀ rest : BitVec 77,
            Set.indicator {a | hMsgCovered history a} (fun _ => ((2 ^ 256 : Nat) : ENNReal)⁻¹)
              (splitHMsg.symm (0, embedGoodDigest gd, rest)) = 0 := fun rest =>
          Set.indicator_of_notMem (s := {a | hMsgCovered history a}) (fun hm => by
            obtain ⟨_, gd', hEq, hcov'⟩ := (hiff (0, embedGoodDigest gd, rest)).mp hm
            exact hcov (embedGoodDigest_inj hEq ▸ hcov')) _
        simp_rw [hnone, tsum_zero]
    · intro g hg
      have h0 : ∀ p : RawDigest × BitVec 77,
          Set.indicator {a | hMsgCovered history a} (fun _ => ((2 ^ 256 : Nat) : ENNReal)⁻¹) (splitHMsg.symm (g, p)) = 0 :=
        fun p => Set.indicator_of_notMem (s := {a | hMsgCovered history a}) (fun hm => hg ((hiff (g, p)).mp hm).1) _
      simp_rw [h0, tsum_zero]
  rw [htsum1, ← ENNReal.tsum_mul_left]
  apply tsum_congr; intro gd
  by_cases hcov : wctDigestCovered history gd
  · rw [Set.indicator_of_mem (show gd ∈ {gd | wctDigestCovered history gd} from hcov),
        Set.indicator_of_mem (show gd ∈ {gd | wctDigestCovered history gd} from hcov)]
    have hM : (WCT_M : ENNReal) ^ 5 * ((WCT_M : ENNReal) ^ 5)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by unfold WCT_M; norm_num) (by unfold WCT_M; finiteness)
    have hpow : ((2 ^ 256 : Nat) : ENNReal) = (2 ^ 77 : ENNReal) * ((2 ^ 90 : ENNReal) * (2 ^ 89 : ENNReal)) := by
      push_cast; norm_num
    rw [hpow, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    rw [div_eq_mul_inv,
        ENNReal.mul_inv (Or.inl (by norm_num : (2 ^ 89 : ENNReal) ≠ 0)) (Or.inl (by finiteness))]
    calc (2 ^ 90 : ENNReal)⁻¹ * (2 ^ 89 : ENNReal)⁻¹
        = ((WCT_M : ENNReal) ^ 5 * ((WCT_M : ENNReal) ^ 5)⁻¹) *
            ((2 ^ 90 : ENNReal)⁻¹ * (2 ^ 89 : ENNReal)⁻¹) := by rw [hM, one_mul]
      _ = (WCT_M : ENNReal) ^ 5 * (2 ^ 90 : ENNReal)⁻¹ *
            ((2 ^ 89 : ENNReal)⁻¹ * ((WCT_M : ENNReal) ^ 5)⁻¹) := by ring
  · rw [Set.indicator_of_notMem (show gd ∉ {gd | wctDigestCovered history gd} from hcov),
        Set.indicator_of_notMem (show gd ∉ {gd | wctDigestCovered history gd} from hcov), mul_zero]

/-- **Main Occupancy Theorem**: Over `n ≤ 2^40` independent signed `GoodDigest`s, the expected
    per-query coverage probability of a fresh uniform 256-bit `H_msg` answer is at most `1 / 2^129`. -/
theorem expected_coverageDensity_le (n : Nat) (hn : n ≤ LIFETIME) :
    expectedValue (sampleTape n) coverageDensity ≤ (1 : ENNReal) / 2 ^ 129 := by
  rw [show coverageDensity = fun h => ((WCT_M : ENNReal) ^ 5 / 2 ^ 90) * Pr[wctDigestCovered h | sampleGoodDigest] from
        funext coverageDensity_eq_div_gate,
      expectedValue_const_mul]
  have hgd :
      expectedValue (sampleTape n) (fun history => Pr[wctDigestCovered history | sampleGoodDigest]) ≤
      ratToENNReal (average (1 / 2 ^ 43) n wctTreeProd5) := by
    have hrewrite :
        expectedValue (sampleTape n) (fun history => Pr[wctDigestCovered history | sampleGoodDigest]) =
        expectedValue ($ᵗ BitVec 43 : ProbComp (BitVec 43)) (fun pos =>
          expectedValue (sampleTape n) (fun history =>
            Pr[fun t : WctCoords =>
              ∀ j : Fin 5, wctCoordCovered ((history.filter (fun h => h.1 = pos)).map (fun h => h.2 j)) (t j)
              | sampleCoords5])) := by
      have h1 : ∀ history, Pr[wctDigestCovered history | sampleGoodDigest] =
          expectedValue ($ᵗ BitVec 43 : ProbComp (BitVec 43)) (fun pos =>
            Pr[fun t : WctCoords =>
              ∀ j : Fin 5, wctCoordCovered ((history.filter (fun h => h.1 = pos)).map (fun h => h.2 j)) (t j)
              | sampleCoords5]) := by
        intro history
        unfold sampleGoodDigest wctDigestCovered
        rw [probEvent_bind_eq_expectedValue]
        apply expectedValue_congr_fun; intro pos
        simp only [probEvent_bind_eq_expectedValue, probEvent_pure]
        rw [probEvent_eq_expectedValue_indicator]
        apply expectedValue_congr_fun; intro t
        by_cases h : ∀ j : Fin 5, wctCoordCovered ((history.filter (fun h => h.1 = pos)).map (fun h => h.2 j)) (t j) <;>
          simp [Set.indicator, h]
      simp_rw [h1]
      exact expectedValue_comm' _ _ _
    rw [hrewrite]
    calc
      expectedValue ($ᵗ BitVec 43 : ProbComp (BitVec 43)) (fun pos =>
          expectedValue (sampleTape n) (fun history =>
            Pr[fun t : WctCoords =>
              ∀ j : Fin 5, wctCoordCovered ((history.filter (fun h => h.1 = pos)).map (fun h => h.2 j)) (t j)
              | sampleCoords5]))
        ≤ expectedValue ($ᵗ BitVec 43 : ProbComp (BitVec 43)) (fun _ =>
            ratToENNReal (average (1 / 2 ^ 43) n wctTreeProd5)) := by
          apply expectedValue_mono; intro pos
          have h0 := expected_tape_with_prefix pos n 0
          simp only [sampleCoords5List, expectedValue_pure, List.nil_append, List.map_map, Nat.zero_add] at h0
          exact h0
      _ = ratToENNReal (average (1 / 2 ^ 43) n wctTreeProd5) :=
          expectedValue_const' _ _
  calc
    ((WCT_M : ENNReal) ^ 5 / 2 ^ 90) * expectedValue (sampleTape n) (fun history => Pr[wctDigestCovered history | sampleGoodDigest])
      ≤ ((WCT_M : ENNReal) ^ 5 / 2 ^ 90) * ratToENNReal (average (1 / 2 ^ 43) n wctTreeProd5) :=
        mul_le_mul' le_rfl hgd
    _ = ratToENNReal (((WCT_M : ℚ) ^ 5 / 2 ^ 90) * average (1 / 2 ^ 43) n wctTreeProd5) := by
        rw [ratToENNReal_mul (by unfold WCT_M; positivity)]
        congr 1
        rw [show ((WCT_M : ℚ) ^ 5 / 2 ^ 90) = ((WCT_M ^ 5 : Nat) : ℚ) / ((2 ^ 90 : Nat) : ℚ) by push_cast; rfl,
            ratToENNReal_div_nat _ _ (by positivity)]
        push_cast; norm_num
    _ ≤ ratToENNReal (1 / 2 ^ 129) := ratToENNReal_mono (wct_occupancy_rat_le n hn)
    _ = (1 : ENNReal) / 2 ^ 129 := by
        rw [show (1 / 2 ^ 129 : ℚ) = ((1 : Nat) : ℚ) / ((2 ^ 129 : Nat) : ℚ) by push_cast; norm_num,
            ratToENNReal_div_nat _ _ (by positivity)]
        rw [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]

theorem expected_coverage_scaled (n coeff : Nat)
    (hr : ((WCT_M : ℚ)^5/2^90) * average (1/2^43) n wctTreeProd5 ≤ (coeff:ℚ)/2^142) :
    expectedValue (sampleTape n) coverageDensity ≤ (coeff:ENNReal)/2^142 := by
  rw [show coverageDensity = fun h => ((WCT_M : ENNReal) ^ 5 / 2 ^ 90) * Pr[wctDigestCovered h | sampleGoodDigest] from
        funext coverageDensity_eq_div_gate,
      expectedValue_const_mul]
  have hgd :
      expectedValue (sampleTape n) (fun history => Pr[wctDigestCovered history | sampleGoodDigest]) ≤
      ratToENNReal (average (1 / 2 ^ 43) n wctTreeProd5) := by
    have hrewrite :
        expectedValue (sampleTape n) (fun history => Pr[wctDigestCovered history | sampleGoodDigest]) =
        expectedValue ($ᵗ BitVec 43 : ProbComp (BitVec 43)) (fun pos =>
          expectedValue (sampleTape n) (fun history =>
            Pr[fun t : WctCoords =>
              ∀ j : Fin 5, wctCoordCovered ((history.filter (fun h => h.1 = pos)).map (fun h => h.2 j)) (t j)
              | sampleCoords5])) := by
      have h1 : ∀ history, Pr[wctDigestCovered history | sampleGoodDigest] =
          expectedValue ($ᵗ BitVec 43 : ProbComp (BitVec 43)) (fun pos =>
            Pr[fun t : WctCoords =>
              ∀ j : Fin 5, wctCoordCovered ((history.filter (fun h => h.1 = pos)).map (fun h => h.2 j)) (t j)
              | sampleCoords5]) := by
        intro history
        unfold sampleGoodDigest wctDigestCovered
        rw [probEvent_bind_eq_expectedValue]
        apply expectedValue_congr_fun; intro pos
        simp only [probEvent_bind_eq_expectedValue, probEvent_pure]
        rw [probEvent_eq_expectedValue_indicator]
        apply expectedValue_congr_fun; intro t
        by_cases h : ∀ j : Fin 5, wctCoordCovered ((history.filter (fun h => h.1 = pos)).map (fun h => h.2 j)) (t j) <;>
          simp [Set.indicator, h]
      simp_rw [h1]
      exact expectedValue_comm' _ _ _
    rw [hrewrite]
    calc
      expectedValue ($ᵗ BitVec 43 : ProbComp (BitVec 43)) (fun pos =>
          expectedValue (sampleTape n) (fun history =>
            Pr[fun t : WctCoords =>
              ∀ j : Fin 5, wctCoordCovered ((history.filter (fun h => h.1 = pos)).map (fun h => h.2 j)) (t j)
              | sampleCoords5]))
        ≤ expectedValue ($ᵗ BitVec 43 : ProbComp (BitVec 43)) (fun _ =>
            ratToENNReal (average (1 / 2 ^ 43) n wctTreeProd5)) := by
          apply expectedValue_mono; intro pos
          have h0 := expected_tape_with_prefix pos n 0
          simp only [sampleCoords5List, expectedValue_pure, List.nil_append, List.map_map, Nat.zero_add] at h0
          exact h0
      _ = ratToENNReal (average (1 / 2 ^ 43) n wctTreeProd5) :=
          expectedValue_const' _ _
  calc
    ((WCT_M : ENNReal) ^ 5 / 2 ^ 90) * expectedValue (sampleTape n) (fun history => Pr[wctDigestCovered history | sampleGoodDigest])
      ≤ ((WCT_M : ENNReal) ^ 5 / 2 ^ 90) * ratToENNReal (average (1 / 2 ^ 43) n wctTreeProd5) :=
        mul_le_mul' le_rfl hgd
    _ = ratToENNReal (((WCT_M : ℚ) ^ 5 / 2 ^ 90) * average (1 / 2 ^ 43) n wctTreeProd5) := by
        rw [ratToENNReal_mul (by unfold WCT_M; positivity)]
        congr 1
        rw [show ((WCT_M : ℚ) ^ 5 / 2 ^ 90) = ((WCT_M ^ 5 : Nat) : ℚ) / ((2 ^ 90 : Nat) : ℚ) by push_cast; rfl,
            ratToENNReal_div_nat _ _ (by positivity)]
        push_cast; norm_num
    _ ≤ ratToENNReal ((coeff:ℚ) / 2^142) := ratToENNReal_mono hr
    _ = (coeff:ENNReal) / 2^142 := by
        rw [show (coeff:ℚ) / 2^142 = (coeff:ℚ) / ((2^142 : Nat):ℚ) by push_cast; rfl,
          ratToENNReal_div_nat _ _ (by positivity)]
        norm_num

end ShrincsGolfCandidate.Wct5.Security.WctOccupancy

#print axioms ShrincsGolfCandidate.Wct5.Security.WctOccupancy.wct_occupancy_rat_le
#print axioms ShrincsGolfCandidate.Wct5.Security.WctOccupancy.expected_coverageDensity_le
