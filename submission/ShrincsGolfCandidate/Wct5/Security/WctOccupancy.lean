import ShrincsGolfCandidate.Wct5.WctTriples
import ShrincsGolfCandidate.Wct5.Codebook
import Mathlib.RingTheory.Polynomial.Pochhammer
import VCVio.EvalDist.Expectation

/-!
# Exact 2-Shape WCT5-H43 Occupancy Bound (`E_h[coverageDensity(h)] ≤ 1 / 2^129`)

Proves the exact rational binomial occupancy bound for `M2-3424` (`WCT5-H43`):
- `LIFETIME = 2^40`, `H = 43` (`p = 2^-43`, `λ = n * p ≤ 1/8`).
- `k = 5` independent 2-shape WCT trees (`C = 512 = 2^9`):
  - 2 Shape-A trees (`j ∈ {0, 1}`): `L_A = 4, W_A = 32, V_A = 43, M_A = 13,724, T_A = 193,846,263,252`
  - 3 Shape-B trees (`j ∈ {2, 3, 4}`): `L_B = 5, W_B = 24, V_B = 35, M_B = 75,426, T_B = 16,058,301,810,096`
- `H_msg` acceptance gate `g = 39 / 2^19`, total digest acceptance density
  `p_gate = 39 * M_A^2 * M_B^3 / 2^98`.
- Using `WctTriples.card_wctUnrankADomTriples_le` and `card_wctUnrankBDomTriples_le`,
  with common denominator `D = 3 * 2^27`:
  - Shape A: `(786432 * f1 + 790419 * f2 + 6862 * f3) / (M_A * 3 * 2^27)`
  - Shape B: `(786432 * f1 + 2167798 * f2 + 37713 * f3) / (M_B * 3 * 2^27)`
- Expanding `A(r)^2 * B(r)^3` in the falling-factorial basis with nonnegative integer coefficients
  and evaluating via `average_falling` yields:
    `expectedValue (sampleTape n) coverageDensity ≤ 1 / 2^129`
  (in fact `≈ 0.9699 / 2^129`, exact rational arithmetic, zero floating-point approximations).
-/

namespace ShrincsGolfCandidate.Wct5.Security.WctOccupancy

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Codebook
open ShrincsGolfCandidate.Wct5.WctTriples
open scoped BigOperators ENNReal

set_option maxHeartbeats 800000
attribute [local irreducible] wctUnrankA wctUnrankB wctUnrankFun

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
    | zero => simp [average, falling_zero_right, average_const]
    | succ j =>
      rw [average, average_congr p n (fun r => falling_step r j), average_add, average_mul,
          ih (j + 1), ih j, falling_step n j, pow_succ]
      ring

theorem falling_le_pow (n j : Nat) : falling n j ≤ (n : ℚ) ^ j := by
  unfold falling; exact_mod_cast n.descFactorial_le_pow j

/-! ### 2. Falling-Factorial Integer Polynomial Arithmetic (2-Shape Asymmetric) -/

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

def stepWctPoly (a1 a2 a3 : Nat) (cs : List Nat) : List Nat :=
  stepWctPolyAux a1 a2 a3 0 cs []

/-- Exact falling-factorial expansion of `numA(r)^2 * numB(r)^3`. -/
def wctPoly5 : List Nat :=
  stepWctPoly 786432 2167798 37713
    (stepWctPoly 786432 2167798 37713
      (stepWctPoly 786432 2167798 37713
        (stepWctPoly 786432 790419 6862
          (stepWctPoly 786432 790419 6862 [1]))))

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
    (786432 * falling r 1 + 790419 * falling r 2 + 6862 * falling r 3) ^ 2 *
    (786432 * falling r 1 + 2167798 * falling r 2 + 37713 * falling r 3) ^ 3 =
      evalFallingIdx r 0 wctPoly5 := by
  unfold wctPoly5
  simp only [stepWctPoly_spec, evalFallingIdx, Nat.cast_one, Nat.cast_ofNat, falling_zero_right,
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
    39 * scaledEighthSum 0 wctPoly5 ≤ (3 * 2 ^ 27) ^ 5 * 2 ^ 14 := by decide

/-- Rational per-tree upper bound function for Shape A (`4 × 32`) after `r` hits. -/
def wctTreeBoundA (r : Nat) : ℚ :=
  (786432 * falling r 1 + 790419 * falling r 2 + 6862 * falling r 3) / ((WCT_M_A : ℚ) * (3 * 2 ^ 27))

/-- Rational per-tree upper bound function for Shape B (`5 × 24`) after `r` hits. -/
def wctTreeBoundB (r : Nat) : ℚ :=
  (786432 * falling r 1 + 2167798 * falling r 2 + 37713 * falling r 3) / ((WCT_M_B : ℚ) * (3 * 2 ^ 27))

theorem wctTreeBoundA_nonneg (r : Nat) : 0 ≤ wctTreeBoundA r := by
  unfold wctTreeBoundA falling WCT_M_A; positivity

theorem wctTreeBoundB_nonneg (r : Nat) : 0 ≤ wctTreeBoundB r := by
  unfold wctTreeBoundB falling WCT_M_B; positivity

/-- Core rational occupancy bound:
    `(39 * M_A^2 * M_B^3 / 2^98) * E_{R ~ Bin(n, 2^-43)}[wctTreeBoundA(R)^2 * wctTreeBoundB(R)^3] ≤ 2^-129`. -/
theorem wct_occupancy_rat_le (n : Nat) (hn : n ≤ LIFETIME) :
    ((39 : ℚ) * (WCT_M_A : ℚ) ^ 2 * (WCT_M_B : ℚ) ^ 3 / 2 ^ 98) *
      average (1 / 2 ^ 43) n (fun r => wctTreeBoundA r ^ 2 * wctTreeBoundB r ^ 3) ≤ 1 / 2 ^ 129 := by
  let denom : ℚ := (WCT_M_A : ℚ) ^ 2 * (WCT_M_B : ℚ) ^ 3 * (3 * 2 ^ 27 : ℚ) ^ 5
  have h5 : ∀ r, wctTreeBoundA r ^ 2 * wctTreeBoundB r ^ 3 = evalFallingIdx r 0 wctPoly5 / denom := by
    intro r
    unfold wctTreeBoundA wctTreeBoundB
    rw [div_pow, div_pow, ← mul_div_mul_comm, wctPoly5_spec]
    dsimp only [denom]; ring
  rw [average_congr _ n h5]
  have hdiv : average (1 / 2 ^ 43) n (fun r => evalFallingIdx r 0 wctPoly5 / denom) =
      denom⁻¹ * average (1 / 2 ^ 43) n (fun r => evalFallingIdx r 0 wctPoly5) := by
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
  have hbound : average (1 / 2 ^ 43) n (fun r => evalFallingIdx r 0 wctPoly5) ≤
      ((3 * 2 ^ 27 : ℚ) ^ 5 * 2 ^ 14) / (39 * 8 ^ 15) := by
    have h4' : (scaledEighthSum 0 wctPoly5 : ℚ) ≤ ((3 * 2 ^ 27 : ℚ) ^ 5 * 2 ^ 14) / 39 := by
      have h4cast : (39 : ℚ) * (scaledEighthSum 0 wctPoly5 : ℚ) ≤ (3 * 2 ^ 27 : ℚ) ^ 5 * 2 ^ 14 := by
        exact_mod_cast scaledEighthSum_wctPoly5_le
      linarith
    calc average (1 / 2 ^ 43) n (fun r => evalFallingIdx r 0 wctPoly5)
        ≤ evalPowIdx (1 / 8) 0 wctPoly5 := h1.trans h2
      _ = (scaledEighthSum 0 wctPoly5 : ℚ) / 8 ^ 15 := h3
      _ ≤ (((3 * 2 ^ 27 : ℚ) ^ 5 * 2 ^ 14) / 39) / 8 ^ 15 := div_le_div_of_nonneg_right h4' (by positivity)
      _ = ((3 * 2 ^ 27 : ℚ) ^ 5 * 2 ^ 14) / (39 * 8 ^ 15) := by ring
  have hmul := mul_le_mul_of_nonneg_left hbound
    (by dsimp only [denom]; unfold WCT_M_A WCT_M_B; positivity :
      (0 : ℚ) ≤ ((39 : ℚ) * (WCT_M_A : ℚ) ^ 2 * (WCT_M_B : ℚ) ^ 3 / 2 ^ 98) * denom⁻¹)
  calc ((39 : ℚ) * (WCT_M_A : ℚ) ^ 2 * (WCT_M_B : ℚ) ^ 3 / 2 ^ 98) *
          (denom⁻¹ * average (1 / 2 ^ 43) n (fun r => evalFallingIdx r 0 wctPoly5))
      = ((39 : ℚ) * (WCT_M_A : ℚ) ^ 2 * (WCT_M_B : ℚ) ^ 3 / 2 ^ 98) * denom⁻¹ *
          average (1 / 2 ^ 43) n (fun r => evalFallingIdx r 0 wctPoly5) := by ring
    _ ≤ ((39 : ℚ) * (WCT_M_A : ℚ) ^ 2 * (WCT_M_B : ℚ) ^ 3 / 2 ^ 98) * denom⁻¹ *
          (((3 * 2 ^ 27 : ℚ) ^ 5 * 2 ^ 14) / (39 * 8 ^ 15)) := hmul
    _ = 1 / 2 ^ 129 := by dsimp only [denom]; unfold WCT_M_A WCT_M_B; norm_num

/-! ### 3. Coverage Events and Sampling Distributions (2-Shape Forest) -/

instance : SampleableType (Fin WCT_M_A) := inferInstanceAs (SampleableType (Fin 13724))
instance : SampleableType (Fin WCT_M_B) := inferInstanceAs (SampleableType (Fin 75426))

abbrev CoordA := Fin 512 × Fin WCT_M_A
abbrev CoordB := Fin 512 × Fin WCT_M_B
abbrev Coords5 := (j : Fin 5) → Fin 512 × Fin (wctM j.val)

/-- Construct a 5-tree dependent coordinate vector from 2 Shape-A and 3 Shape-B coordinates. -/
def mkCoords5 (c0 c1 : CoordA) (c2 c3 c4 : CoordB) : Coords5
  | ⟨0, _⟩ => c0
  | ⟨1, _⟩ => c1
  | ⟨2, _⟩ => c2
  | ⟨3, _⟩ => c3
  | ⟨4, _⟩ => c4

/-- Generic single-tree covering predicate for an `L`-chain unranking function on `Fin M`. -/
def wctCoordCoveredGen {M L : Nat} (unrank : Fin M → Fin L → Nat)
    (seq : List (Fin 512 × Fin M)) (target : Fin 512 × Fin M) : Prop :=
  ∀ i : Fin L, ∃ x ∈ seq, x.1 = target.1 ∧ unrank target.2 i ≤ unrank x.2 i

instance {M L : Nat} (unrank : Fin M → Fin L → Nat) (seq : List (Fin 512 × Fin M)) (target : Fin 512 × Fin M) :
    Decidable (wctCoordCoveredGen unrank seq target) := by
  unfold wctCoordCoveredGen; infer_instance

/-- Target `(child, rank)` in WCT tree `j` is covered by `seq` iff every chain `i ∈ Fin (wctLc j)`
    is dominated by some revealed leaf in `seq` at the same `child`. -/
def wctCoordCovered (j : Fin 5) (seq : List (Fin 512 × Fin (wctM j.val)))
    (target : Fin 512 × Fin (wctM j.val)) : Prop :=
  ∀ i : Fin (wctLc j.val), ∃ x ∈ seq, x.1 = target.1 ∧
    wctUnrankFun j.val target.2 i.val ≤ wctUnrankFun j.val x.2 i.val

instance (j : Fin 5) (seq : List (Fin 512 × Fin (wctM j.val))) (target : Fin 512 × Fin (wctM j.val)) :
    Decidable (wctCoordCovered j seq target) := by
  unfold wctCoordCovered; infer_instance

/-- A `GoodDigest` `(pos, coords)` is covered by `history` iff all 5 WCT coordinates are covered
    by the history entries that landed on hypertree position `pos`. -/
def wctDigestCovered (history : List GoodDigest) (gd : GoodDigest) : Prop :=
  ∀ j : Fin 5, wctCoordCovered j ((history.filter (fun h => h.1 = gd.1)).map (fun h => h.2 j)) (gd.2 j)

instance (history : List GoodDigest) (gd : GoodDigest) : Decidable (wctDigestCovered history gd) := by
  unfold wctDigestCovered; infer_instance

/-- Fresh 256-bit `H_msg` answer decodes (passes `39 / 2^19` gate) AND is covered by `history`. -/
def hMsgCovered (history : List GoodDigest) (ans : BitVec 256) : Prop :=
  match decodeHMsg ans with
  | none => False
  | some gd => wctDigestCovered history gd

instance (history : List GoodDigest) (ans : BitVec 256) : Decidable (hMsgCovered history ans) := by
  unfold hMsgCovered
  cases decodeHMsg ans <;> infer_instance

noncomputable def sampleCoordGen (M : Nat) [SampleableType (Fin M)] : ProbComp (Fin 512 × Fin M) := do
  let c ← ($ᵗ Fin 512 : ProbComp (Fin 512))
  let r ← ($ᵗ Fin M : ProbComp (Fin M))
  pure (c, r)

noncomputable abbrev sampleCoordA : ProbComp CoordA := sampleCoordGen WCT_M_A
noncomputable abbrev sampleCoordB : ProbComp CoordB := sampleCoordGen WCT_M_B

noncomputable def sampleCoords5 : ProbComp Coords5 := do
  let c0 ← sampleCoordA
  let c1 ← sampleCoordA
  let c2 ← sampleCoordB
  let c3 ← sampleCoordB
  let c4 ← sampleCoordB
  pure (mkCoords5 c0 c1 c2 c3 c4)

noncomputable def sampleGoodDigest : ProbComp GoodDigest := do
  let pos ← ($ᵗ BitVec 43 : ProbComp (BitVec 43))
  let cs ← sampleCoords5
  pure (pos, cs)

/-- Sample `r` i.i.d. single-tree coordinates on `Fin 512 × Fin M`. -/
noncomputable def sampleCoordListGen (M : Nat) [SampleableType (Fin M)] : Nat → ProbComp (List (Fin 512 × Fin M))
  | 0 => pure []
  | r + 1 => do
      let x ← sampleCoordGen M
      let xs ← sampleCoordListGen M r
      pure (x :: xs)

/-- Sample `r` i.i.d. 5-tree coordinate rows. -/
noncomputable def sampleCoords5List : Nat → ProbComp (List Coords5)
  | 0 => pure []
  | r + 1 => do
      let x ← sampleCoords5
      let xs ← sampleCoords5List r
      pure (x :: xs)

/-- Sample `n` i.i.d. `GoodDigest`s (modeling `n` independent signed messages). -/
noncomputable def sampleTape : Nat → ProbComp (List GoodDigest)
  | 0 => pure []
  | n + 1 => do
      let gd ← sampleGoodDigest
      let rest ← sampleTape n
      pure (gd :: rest)

/-- Per-query forgery coverage density of a uniform 256-bit `H_msg` output given signed `history`. -/
noncomputable def coverageDensity (history : List GoodDigest) : ENNReal :=
  Pr[hMsgCovered history | ($ᵗ BitVec 256 : ProbComp (BitVec 256))]

/-! ### 4. Generic Deterministic 1-Tree Union Bound (1-Hit, 2-Hit, ≥3-Hit) -/

private theorem wctA_single_dom_eq {r1 r2 : Fin WCT_M_A}
    (h : ∀ i : Fin 4, (wctUnrankA r2 i).val ≤ (wctUnrankA r1 i).val) : r1 = r2 := by
  apply wctUnrankA_inj
  have hsum : ∑ i : Fin 4, (wctUnrankA r2 i).val = ∑ i : Fin 4, (wctUnrankA r1 i).val := by
    rw [show (∑ i : Fin 4, (wctUnrankA r2 i).val) = wctSumA (wctUnrankA r2) from rfl,
        show (∑ i : Fin 4, (wctUnrankA r1 i).val) = wctSumA (wctUnrankA r1) from rfl,
        wctUnrankA_sum r2, wctUnrankA_sum r1]
  have heq : ∀ i : Fin 4, (wctUnrankA r2 i).val = (wctUnrankA r1 i).val := by
    intro i
    by_contra hne
    have hlt : (wctUnrankA r2 i).val < (wctUnrankA r1 i).val := Nat.lt_of_le_of_ne (h i) hne
    have hsumLt : ∑ j : Fin 4, (wctUnrankA r2 j).val < ∑ j : Fin 4, (wctUnrankA r1 j).val :=
      Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ i, hlt⟩
    omega
  funext i; exact Fin.ext (heq i).symm

private theorem wctB_single_dom_eq {r1 r2 : Fin WCT_M_B}
    (h : ∀ i : Fin 5, (wctUnrankB r2 i).val ≤ (wctUnrankB r1 i).val) : r1 = r2 := by
  apply wctUnrankB_inj
  have hsum : ∑ i : Fin 5, (wctUnrankB r2 i).val = ∑ i : Fin 5, (wctUnrankB r1 i).val := by
    rw [show (∑ i : Fin 5, (wctUnrankB r2 i).val) = wctSumB (wctUnrankB r2) from rfl,
        show (∑ i : Fin 5, (wctUnrankB r1 i).val) = wctSumB (wctUnrankB r1) from rfl,
        wctUnrankB_sum r2, wctUnrankB_sum r1]
  have heq : ∀ i : Fin 5, (wctUnrankB r2 i).val = (wctUnrankB r1 i).val := by
    intro i
    by_contra hne
    have hlt : (wctUnrankB r2 i).val < (wctUnrankB r1 i).val := Nat.lt_of_le_of_ne (h i) hne
    have hsumLt : ∑ j : Fin 5, (wctUnrankB r2 j).val < ∑ j : Fin 5, (wctUnrankB r1 j).val :=
      Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ i, hlt⟩
    omega
  funext i; exact Fin.ext (heq i).symm

/-- Deterministic 3-case breakdown of `wctCoordCoveredGen unrank seq target` by index positions in `seq`. -/
theorem wctCoordCoveredGen_cases {M L : Nat} (hLpos : 0 < L)
    (unrank : Fin M → Fin L → Nat)
    (hincomp : ∀ {r1 r2 : Fin M}, (∀ i : Fin L, unrank r2 i ≤ unrank r1 i) → r1 = r2)
    (seq : List (Fin 512 × Fin M)) (target : Fin 512 × Fin M)
    (hcov : wctCoordCoveredGen unrank seq target) :
    (∃ a : Fin seq.length, seq[a] = target) ∨
    (∃ a b : Fin seq.length, a.val < b.val ∧ seq[a].1 = target.1 ∧ seq[b].1 = target.1 ∧
      ∀ i : Fin L, unrank target.2 i ≤ max (unrank seq[a].2 i) (unrank seq[b].2 i)) ∨
    (∃ a b c : Fin seq.length, a.val < b.val ∧ b.val < c.val ∧
      seq[a].1 = target.1 ∧ seq[b].1 = target.1 ∧ seq[c].1 = target.1) := by
  let S : Finset (Fin seq.length) := Finset.univ.filter (fun a => seq[a].1 = target.1)
  have hmemS : ∀ i : Fin L, ∃ a ∈ S, unrank target.2 i ≤ unrank seq[a].2 i := by
    intro i
    rcases hcov i with ⟨x, hxMem, hx1, hle⟩
    rcases List.mem_iff_getElem.mp hxMem with ⟨idx, hidx, rfl⟩
    exact ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩, hle⟩
  have hpos : 0 < S.card := by
    rcases hmemS ⟨0, hLpos⟩ with ⟨a, ha, _⟩
    exact Finset.card_pos.mpr ⟨a, ha⟩
  by_cases h1 : S.card = 1
  · left
    rcases Finset.card_eq_one.mp h1 with ⟨a, hSa⟩
    refine ⟨a, Prod.ext ?_ ?_⟩
    · have ha : a ∈ S := by rw [hSa]; exact Finset.mem_singleton_self a
      exact (Finset.mem_filter.mp ha).2
    · apply hincomp
      intro i
      rcases hmemS i with ⟨b, hb, hle⟩
      rw [hSa, Finset.mem_singleton] at hb
      subst hb; exact hle
  · by_cases h2 : S.card = 2
    · right; left
      rcases Finset.card_eq_two.mp h2 with ⟨x, y, hxy, hSxy⟩
      have hxS : x ∈ S := by rw [hSxy]; simp
      have hyS : y ∈ S := by rw [hSxy]; simp
      have hdom : ∀ i : Fin L, unrank target.2 i ≤ max (unrank seq[x].2 i) (unrank seq[y].2 i) := by
        intro i
        rcases hmemS i with ⟨b, hb, hle⟩
        rw [hSxy, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact le_trans hle (le_max_left _ _)
        · exact le_trans hle (le_max_right _ _)
      have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨x, y, hlt, (Finset.mem_filter.mp hxS).2, (Finset.mem_filter.mp hyS).2, hdom⟩
      · refine ⟨y, x, hgt, (Finset.mem_filter.mp hyS).2, (Finset.mem_filter.mp hxS).2, fun i => ?_⟩
        rw [max_comm]; exact hdom i
    · right; right
      have h3 : 3 ≤ S.card := by omega
      rcases Finset.two_lt_card.mp (by omega : 2 < S.card) with ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩
      have hne1 : x.val ≠ y.val := fun h => hxy (Fin.ext h)
      have hne2 : x.val ≠ z.val := fun h => hxz (Fin.ext h)
      have hne3 : y.val ≠ z.val := fun h => hyz (Fin.ext h)
      have hfx : seq[x].1 = target.1 := (Finset.mem_filter.mp hx).2
      have hfy : seq[y].1 = target.1 := (Finset.mem_filter.mp hy).2
      have hfz : seq[z].1 = target.1 := (Finset.mem_filter.mp hz).2
      rcases Nat.lt_or_gt_of_ne hne1 with hxy' | hyx'
      · rcases Nat.lt_or_gt_of_ne hne3 with hyz' | hzy'
        · exact ⟨x, y, z, hxy', hyz', hfx, hfy, hfz⟩
        · rcases Nat.lt_or_gt_of_ne hne2 with hxz' | hzx'
          · exact ⟨x, z, y, hxz', hzy', hfx, hfz, hfy⟩
          · exact ⟨z, x, y, hzx', hxy', hfz, hfx, hfy⟩
      · rcases Nat.lt_or_gt_of_ne hne2 with hxz' | hzx'
        · exact ⟨y, x, z, hyx', hxz', hfy, hfx, hfz⟩
        · rcases Nat.lt_or_gt_of_ne hne3 with hyz' | hzy'
          · exact ⟨y, z, x, hyz', hzx', hfy, hfz, hfx⟩
          · exact ⟨z, y, x, hzy', hyx', hfz, hfy, hfx⟩

/-! ### 5. Exact Marginal Probabilities for `sampleCoordGen` and `sampleCoordListGen` -/

private theorem expectedValue_congr_fun {α : Type} {p : ProbComp α} {f g : α → ENNReal}
    (h : ∀ x, f x = g x) : expectedValue p f = expectedValue p g :=
  congrArg (expectedValue p) (funext h)

private theorem expectedValue_uniformSample {α : Type} [Fintype α] [SampleableType α]
    (f : α → ENNReal) :
    expectedValue ($ᵗ α : ProbComp α) f = ((Fintype.card α : ENNReal))⁻¹ * ∑ x : α, f x := by
  rw [expectedValue_def, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [probOutput_uniformSample]

private theorem probEvent_eq_expectedValue_indicator {α : Type} (p : ProbComp α) (P : α → Prop) :
    Pr[P | p] = expectedValue p (Set.indicator {x | P x} (fun _ => (1 : ENNReal))) := by
  rw [probEvent_eq_tsum_indicator, expectedValue_def]
  refine tsum_congr fun x => ?_
  by_cases hx : P x <;> simp [Set.indicator, hx]

private theorem expectedValue_const' {α : Type} (p : ProbComp α) (c : ENNReal) :
    expectedValue p (fun _ => c) = c := by
  simp [expectedValue_const]

private theorem expectedValue_comm' {α β : Type} (mx : ProbComp α) (my : ProbComp β)
    (f : α → β → ENNReal) :
    expectedValue mx (fun x => expectedValue my (fun y => f x y)) =
    expectedValue my (fun y => expectedValue mx (fun x => f x y)) := by
  simp only [expectedValue_def, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun y => tsum_congr fun x => ?_
  ring

private theorem expectedValue_const_mul {α : Type} (p : ProbComp α) (c : ENNReal) (f : α → ENNReal) :
    expectedValue p (fun x => c * f x) = c * expectedValue p f := by
  simp only [expectedValue_def, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => by ring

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

private theorem expectedValue_sampleCoordGen (M : Nat) [SampleableType (Fin M)]
    (f : Fin 512 × Fin M → ENNReal) :
    expectedValue (sampleCoordGen M) f =
      ((512 : ENNReal) * M)⁻¹ * ∑ c : Fin 512, ∑ r : Fin M, f (c, r) := by
  unfold sampleCoordGen
  simp only [expectedValue_bind, expectedValue_pure, expectedValue_uniformSample, Fintype.card_fin, Nat.cast_ofNat]
  rw [ENNReal.mul_inv (Or.inl (by norm_num : (512 : ENNReal) ≠ 0)) (Or.inl (by finiteness : (512 : ENNReal) ≠ ⊤))]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => ?_
  ring

private theorem prob_eq_coordGen (M : Nat) [SampleableType (Fin M)] (x : Fin 512 × Fin M) :
    Pr[fun t => x = t | sampleCoordGen M] = ((512 : ENNReal) * M)⁻¹ := by
  rw [probEvent_eq_expectedValue_indicator, expectedValue_sampleCoordGen]
  have hsum : (∑ c : Fin 512, ∑ r : Fin M, Set.indicator {t | x = t} (fun _ => (1 : ENNReal)) (c, r)) = 1 := by
    rw [Finset.sum_eq_single x.1]
    · rw [Finset.sum_eq_single x.2]
      · simp
      · intro r _ hne; simp [Set.indicator, Prod.ext_iff, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hne
      apply Finset.sum_eq_zero; intro r _
      simp [Set.indicator, Prod.ext_iff, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, mul_one]

private theorem prob_same_child3Gen (M : Nat) [SampleableType (Fin M)] (hM : 0 < M) :
    expectedValue (sampleCoordGen M) (fun x => expectedValue (sampleCoordGen M) (fun y =>
      expectedValue (sampleCoordGen M) (fun z =>
        Pr[fun t => x.1 = t.1 ∧ y.1 = t.1 ∧ z.1 = t.1 | sampleCoordGen M]))) =
      ((512 : ENNReal) ^ 3)⁻¹ := by
  have hMne0 : (M : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hMtop : (M : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top M
  have hinner : ∀ x y z : Fin 512 × Fin M,
      Pr[fun t : Fin 512 × Fin M => x.1 = t.1 ∧ y.1 = t.1 ∧ z.1 = t.1 | sampleCoordGen M] =
        if x.1 = y.1 ∧ y.1 = z.1 then (512 : ENNReal)⁻¹ else 0 := by
    intro x y z
    rw [probEvent_eq_expectedValue_indicator, expectedValue_sampleCoordGen]
    by_cases hxy : x.1 = y.1 ∧ y.1 = z.1
    · rw [if_pos hxy]
      have hsum : (∑ c : Fin 512, ∑ r : Fin M,
          Set.indicator {t : Fin 512 × Fin M | x.1 = t.1 ∧ y.1 = t.1 ∧ z.1 = t.1} (fun _ => (1 : ENNReal)) (c, r)) = M := by
        rw [Finset.sum_eq_single x.1]
        · have h1 : ∀ r : Fin M,
              Set.indicator {t : Fin 512 × Fin M | x.1 = t.1 ∧ y.1 = t.1 ∧ z.1 = t.1} (fun _ => (1 : ENNReal)) (x.1, r) = 1 :=
            fun r => Set.indicator_of_mem (show (x.1, r) ∈ {t : Fin 512 × Fin M | x.1 = t.1 ∧ y.1 = t.1 ∧ z.1 = t.1}
              from ⟨rfl, hxy.1.symm, (hxy.1.trans hxy.2).symm⟩) _
          simp_rw [h1]
          simp [Finset.sum_const, nsmul_eq_mul]
        · intro c _ hne
          apply Finset.sum_eq_zero; intro r _
          exact Set.indicator_of_notMem (show (c, r) ∉ {t : Fin 512 × Fin M | x.1 = t.1 ∧ y.1 = t.1 ∧ z.1 = t.1}
            from fun h => hne h.1.symm) _
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, ENNReal.mul_inv (Or.inl (by norm_num : (512 : ENNReal) ≠ 0)) (Or.inl (by finiteness : (512 : ENNReal) ≠ ⊤)),
          mul_assoc, ENNReal.inv_mul_cancel hMne0 hMtop, mul_one]
    · rw [if_neg hxy]
      have hsum : (∑ c : Fin 512, ∑ r : Fin M,
          Set.indicator {t : Fin 512 × Fin M | x.1 = t.1 ∧ y.1 = t.1 ∧ z.1 = t.1} (fun _ => (1 : ENNReal)) (c, r)) = 0 := by
        apply Finset.sum_eq_zero; intro c _; apply Finset.sum_eq_zero; intro r _
        have hfalse : ¬ (x.1 = c ∧ y.1 = c ∧ z.1 = c) := by
          rintro ⟨h1, h2, h3⟩; exact hxy ⟨h1.trans h2.symm, h2.trans h3.symm⟩
        simp [Set.indicator, hfalse]
      rw [hsum, mul_zero]
  simp_rw [hinner, expectedValue_sampleCoordGen]
  have hsumZ : ∀ (cx cy : Fin 512),
      (∑ c : Fin 512, ∑ _ : Fin M, if cx = cy ∧ cy = c then (512 : ENNReal)⁻¹ else 0) =
        if cx = cy then M * (512 : ENNReal)⁻¹ else 0 := by
    intro cx cy
    by_cases hxy : cx = cy
    · rw [if_pos hxy, Finset.sum_eq_single cy]
      · simp [hxy]
      · intro c _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hxy]
      apply Finset.sum_eq_zero; intro c _; apply Finset.sum_eq_zero; intro r _
      simp only [hxy, false_and, ↓reduceIte]
  simp_rw [hsumZ]
  have hsumY : ∀ (cx : Fin 512),
      (∑ cy : Fin 512, ∑ _ : Fin M,
        ((512 : ENNReal) * M)⁻¹ * if cx = cy then M * (512 : ENNReal)⁻¹ else 0) =
        M * ((512 : ENNReal) * M)⁻¹ * (M * (512 : ENNReal)⁻¹) := by
    intro cx
    rw [Finset.sum_eq_single cx]
    · simp [mul_assoc]
    · intro cy _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hsumY]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [ENNReal.mul_inv (Or.inl (by norm_num : (512 : ENNReal) ≠ 0)) (Or.inl (by finiteness : (512 : ENNReal) ≠ ⊤))]
  have h512 : (512 : ENNReal) * (512 : ENNReal)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hMcan : (M : ENNReal) * (M : ENNReal)⁻¹ = 1 := ENNReal.mul_inv_cancel hMne0 hMtop
  calc
    (512 : ENNReal)⁻¹ * (M : ENNReal)⁻¹ *
      (512 * (M * ((512 : ENNReal)⁻¹ * (M : ENNReal)⁻¹ *
        (M * ((512 : ENNReal)⁻¹ * (M : ENNReal)⁻¹) * (M * (512 : ENNReal)⁻¹)))))
      = ((512 : ENNReal) * (512 : ENNReal)⁻¹) *
        ((M : ENNReal) * (M : ENNReal)⁻¹) *
        ((M : ENNReal) * (M : ENNReal)⁻¹) *
        ((M : ENNReal) * (M : ENNReal)⁻¹) *
        ((512 : ENNReal)⁻¹ * (512 : ENNReal)⁻¹ * (512 : ENNReal)⁻¹) := by ring
    _ = ((512 : ENNReal) ^ 3)⁻¹ := by
        rw [h512, hMcan, one_mul, one_mul, one_mul, one_mul, pow_three,
            ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
            ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        ring

private theorem prob_triple_dom_innerGen (M : Nat) [SampleableType (Fin M)]
    (x y : Fin 512 × Fin M) (P : Fin M → Prop) [DecidablePred P] :
    Pr[fun t : Fin 512 × Fin M => x.1 = t.1 ∧ y.1 = t.1 ∧ P t.2 | sampleCoordGen M] =
      if x.1 = y.1 then
        ((512 : ENNReal) * M)⁻¹ * ((Finset.univ.filter P).card : ENNReal)
      else 0 := by
  rw [probEvent_eq_expectedValue_indicator, expectedValue_sampleCoordGen]
  by_cases hxy : x.1 = y.1
  · rw [if_pos hxy]
    apply congrArg (((512 : ENNReal) * M)⁻¹ * ·)
    rw [Finset.sum_eq_single x.1]
    · rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro r3 _
      by_cases hd : P r3
      · rw [if_pos hd, Set.indicator_of_mem (show (x.1, r3) ∈ {t : Fin 512 × Fin M | x.1 = t.1 ∧ y.1 = t.1 ∧ P t.2} from ⟨rfl, hxy.symm, hd⟩)]; simp
      · rw [if_neg hd, Set.indicator_of_notMem (show (x.1, r3) ∉ {t : Fin 512 × Fin M | x.1 = t.1 ∧ y.1 = t.1 ∧ P t.2} from fun h => hd h.2.2)]; simp
    · intro c _ hne; apply Finset.sum_eq_zero; intro r3 _
      exact Set.indicator_of_notMem (show (c, r3) ∉ {t : Fin 512 × Fin M | x.1 = t.1 ∧ y.1 = t.1 ∧ P t.2} from fun h => hne h.1.symm) _
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hxy]
    have h0 : (∑ c : Fin 512, ∑ r3 : Fin M,
        Set.indicator {t : Fin 512 × Fin M | x.1 = t.1 ∧ y.1 = t.1 ∧ P t.2} (fun _ => (1 : ENNReal)) (c, r3)) = 0 := by
      apply Finset.sum_eq_zero; intro c _; apply Finset.sum_eq_zero; intro r3 _
      exact Set.indicator_of_notMem (show (c, r3) ∉ {t : Fin 512 × Fin M | x.1 = t.1 ∧ y.1 = t.1 ∧ P t.2} from
        fun h => hxy (h.1.trans h.2.1.symm)) _
    rw [h0, mul_zero]

private theorem prob_triple_dom_leGen {M L T : Nat} [SampleableType (Fin M)] (hM : 0 < M)
    (unrank : Fin M → Fin L → Nat)
    (hT : (∑ r1 : Fin M, ∑ r2 : Fin M,
      (Finset.univ.filter fun r3 : Fin M => ∀ i : Fin L, unrank r3 i ≤ max (unrank r1 i) (unrank r2 i)).card) ≤ T) :
    expectedValue (sampleCoordGen M) (fun x => expectedValue (sampleCoordGen M) (fun y =>
      Pr[fun t => x.1 = t.1 ∧ y.1 = t.1 ∧
        ∀ i : Fin L, unrank t.2 i ≤ max (unrank x.2 i) (unrank y.2 i)
        | sampleCoordGen M])) ≤
      (T : ENNReal) / (512 ^ 2 * (M : ENNReal) ^ 3) := by
  have hMne0 : (M : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hMtop : (M : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top M
  have hinner : ∀ x y : Fin 512 × Fin M,
      Pr[fun t => x.1 = t.1 ∧ y.1 = t.1 ∧
          ∀ i : Fin L, unrank t.2 i ≤ max (unrank x.2 i) (unrank y.2 i)
        | sampleCoordGen M] =
        if x.1 = y.1 then
          ((512 : ENNReal) * M)⁻¹ *
            ((Finset.univ.filter fun r3 : Fin M =>
              ∀ i : Fin L, unrank r3 i ≤ max (unrank x.2 i) (unrank y.2 i)).card : ENNReal)
        else 0 := fun x y =>
    prob_triple_dom_innerGen M x y (fun r3 => ∀ i : Fin L, unrank r3 i ≤ max (unrank x.2 i) (unrank y.2 i))
  simp_rw [hinner, expectedValue_sampleCoordGen]
  let cnt : Fin M → Fin M → ENNReal := fun r1 r2 =>
    ((Finset.univ.filter fun r3 : Fin M =>
      ∀ i : Fin L, unrank r3 i ≤ max (unrank r1 i) (unrank r2 i)).card : ENNReal)
  have hsumY : ∀ (cx : Fin 512) (rx : Fin M),
      (∑ cy : Fin 512, ∑ ry : Fin M, if cx = cy then ((512 : ENNReal) * M)⁻¹ * cnt rx ry else 0) =
        ((512 : ENNReal) * M)⁻¹ * ∑ ry : Fin M, cnt rx ry := by
    intro cx rx
    rw [Finset.sum_eq_single cx]
    · simp only [↓reduceIte, ← Finset.mul_sum]
    · intro cy _ hne; apply Finset.sum_eq_zero; intro ry _; rw [if_neg (Ne.symm hne)]
    · intro h; exact absurd (Finset.mem_univ _) h
  change ((512 : ENNReal) * M)⁻¹ * ∑ cx : Fin 512, ∑ rx : Fin M,
      ((512 : ENNReal) * M)⁻¹ * ∑ cy : Fin 512, ∑ ry : Fin M,
        (if cx = cy then ((512 : ENNReal) * M)⁻¹ * cnt rx ry else 0) ≤ _
  simp_rw [hsumY]
  have hpull :
      (∑ rx : Fin M, ((512 : ENNReal) * M)⁻¹ * (((512 : ENNReal) * M)⁻¹ * ∑ ry : Fin M, cnt rx ry)) =
        (((512 : ENNReal) * M)⁻¹ * ((512 : ENNReal) * M)⁻¹) * ∑ rx : Fin M, ∑ ry : Fin M, cnt rx ry := by
    simp only [← mul_assoc, ← Finset.mul_sum]
  simp_rw [hpull]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hcard : (∑ rx : Fin M, ∑ ry : Fin M, cnt rx ry) ≤ (T : ENNReal) := by
    dsimp only [cnt]
    simp_rw [← Nat.cast_sum]
    exact_mod_cast hT
  have h512 : (512 : ENNReal) * (512 : ENNReal)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hcoef :
      ((512 : ENNReal) * M)⁻¹ * (512 * (((512 : ENNReal) * M)⁻¹ * ((512 : ENNReal) * M)⁻¹)) =
        (512 ^ 2 * (M : ENNReal) ^ 3)⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl (by norm_num : (512 : ENNReal) ≠ 0)) (Or.inl (by norm_num)),
        ENNReal.mul_inv (Or.inl (by norm_num : (512 : ENNReal) ^ 2 ≠ 0)) (Or.inl (by norm_num)),
        pow_two, pow_three,
        ENNReal.mul_inv (Or.inl (by norm_num : (512 : ENNReal) ≠ 0)) (Or.inl (by norm_num)),
        ENNReal.mul_inv (Or.inl hMne0) (Or.inl hMtop),
        ENNReal.mul_inv (Or.inl hMne0) (Or.inl hMtop)]
    calc
      (512 : ENNReal)⁻¹ * (M : ENNReal)⁻¹ *
        (512 * ((512 : ENNReal)⁻¹ * (M : ENNReal)⁻¹ * ((512 : ENNReal)⁻¹ * (M : ENNReal)⁻¹)))
        = ((512 : ENNReal) * (512 : ENNReal)⁻¹) *
          ((512 : ENNReal)⁻¹ * (512 : ENNReal)⁻¹ * ((M : ENNReal)⁻¹ * (M : ENNReal)⁻¹ * (M : ENNReal)⁻¹)) := by ring
      _ = (512 : ENNReal)⁻¹ * (512 : ENNReal)⁻¹ * ((M : ENNReal)⁻¹ * (M : ENNReal)⁻¹ * (M : ENNReal)⁻¹) := by
          rw [h512, one_mul]
      _ = (512 : ENNReal)⁻¹ * (512 : ENNReal)⁻¹ * ((M : ENNReal)⁻¹ * ((M : ENNReal)⁻¹ * (M : ENNReal)⁻¹)) := by
          ring
  calc
    ((512 : ENNReal) * M)⁻¹ *
      (512 * ((((512 : ENNReal) * M)⁻¹ * ((512 : ENNReal) * M)⁻¹) * ∑ rx : Fin M, ∑ ry : Fin M, cnt rx ry))
      = (((512 : ENNReal) * M)⁻¹ * (512 * (((512 : ENNReal) * M)⁻¹ * ((512 : ENNReal) * M)⁻¹))) *
          ∑ rx : Fin M, ∑ ry : Fin M, cnt rx ry := by ring
    _ = (512 ^ 2 * (M : ENNReal) ^ 3)⁻¹ * ∑ rx : Fin M, ∑ ry : Fin M, cnt rx ry := by rw [hcoef]
    _ ≤ (512 ^ 2 * (M : ENNReal) ^ 3)⁻¹ * (T : ENNReal) := mul_le_mul' le_rfl hcard
    _ = (T : ENNReal) / (512 ^ 2 * (M : ENNReal) ^ 3) := by rw [div_eq_mul_inv, mul_comm]

private theorem sampleCoordListGen_length (M : Nat) [SampleableType (Fin M)] :
    ∀ (r : Nat) (seq : List (Fin 512 × Fin M)),
      seq ∈ support (sampleCoordListGen M r) → seq.length = r := by
  intro r
  induction r with
  | zero =>
    intro seq h
    simp only [sampleCoordListGen, support_pure, Set.mem_singleton_iff] at h
    subst h; rfl
  | succ r ih =>
    intro seq h
    simp only [sampleCoordListGen, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
    rcases h with ⟨x, _, xs, hxs, rfl⟩
    simp [ih xs hxs]

private theorem expectedValue_sampleCoordListGen_get (M : Nat) [SampleableType (Fin M)]
    (f : Fin 512 × Fin M → ENNReal) :
    ∀ (r a : Nat), a < r →
      expectedValue (sampleCoordListGen M r) (fun seq => if h : a < seq.length then f seq[a] else 0) =
        expectedValue (sampleCoordGen M) f := by
  intro r
  induction r with
  | zero => intro a ha; omega
  | succ r ih =>
    intro a ha
    cases a with
    | zero =>
      simp only [sampleCoordListGen, expectedValue_bind, expectedValue_pure, List.length_cons,
        Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
      apply expectedValue_congr_fun; intro x
      exact expectedValue_const' _ _
    | succ a =>
      simp only [sampleCoordListGen, expectedValue_bind, expectedValue_pure, List.length_cons,
        Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      exact (expectedValue_congr_fun fun _ => ih a (by omega)).trans (expectedValue_const' _ _)

private theorem expectedValue_sampleCoordListGen_get2 (M : Nat) [SampleableType (Fin M)]
    (f : Fin 512 × Fin M → Fin 512 × Fin M → ENNReal) :
    ∀ (r a b : Nat), a < b → b < r →
      expectedValue (sampleCoordListGen M r)
        (fun seq => if h : a < seq.length ∧ b < seq.length then f seq[a] seq[b] else 0) =
        expectedValue (sampleCoordGen M) (fun x => expectedValue (sampleCoordGen M) (fun y => f x y)) := by
  intro r
  induction r with
  | zero => intro a b _ hbr; omega
  | succ r ih =>
    intro a b hab hbr
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b =>
        simp only [sampleCoordListGen, expectedValue_bind, expectedValue_pure, List.length_cons,
          Nat.zero_lt_succ, Nat.succ_lt_succ_iff, true_and, List.getElem_cons_zero, List.getElem_cons_succ]
        apply expectedValue_congr_fun; intro x
        exact expectedValue_sampleCoordListGen_get M (f x) r b (by omega)
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        simp only [sampleCoordListGen, expectedValue_bind, expectedValue_pure, List.length_cons,
          Nat.succ_lt_succ_iff, List.getElem_cons_succ]
        exact (expectedValue_congr_fun fun _ => ih a b (by omega) (by omega)).trans (expectedValue_const' _ _)

private theorem expectedValue_sampleCoordListGen_get3 (M : Nat) [SampleableType (Fin M)]
    (f : Fin 512 × Fin M → Fin 512 × Fin M → Fin 512 × Fin M → ENNReal) :
    ∀ (r a b c : Nat), a < b → b < c → c < r →
      expectedValue (sampleCoordListGen M r)
        (fun seq => if h : a < seq.length ∧ b < seq.length ∧ c < seq.length then f seq[a] seq[b] seq[c] else 0) =
        expectedValue (sampleCoordGen M) (fun x => expectedValue (sampleCoordGen M) (fun y =>
          expectedValue (sampleCoordGen M) (fun z => f x y z))) := by
  intro r
  induction r with
  | zero => intro a b c _ _ hcr; omega
  | succ r ih =>
    intro a b c hab hbc hcr
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b =>
        cases c with
        | zero => omega
        | succ c =>
          simp only [sampleCoordListGen, expectedValue_bind, expectedValue_pure, List.length_cons,
            Nat.zero_lt_succ, Nat.succ_lt_succ_iff, true_and, List.getElem_cons_zero, List.getElem_cons_succ]
          apply expectedValue_congr_fun; intro x
          exact expectedValue_sampleCoordListGen_get2 M (f x) r b c (by omega) (by omega)
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        cases c with
        | zero => omega
        | succ c =>
          simp only [sampleCoordListGen, expectedValue_bind, expectedValue_pure, List.length_cons,
            Nat.succ_lt_succ_iff, List.getElem_cons_succ]
          exact (expectedValue_congr_fun fun _ => ih a b c (by omega) (by omega) (by omega)).trans (expectedValue_const' _ _)

private theorem card_pairs_lt (r : Nat) :
    (∑ a ∈ Finset.range r, (Finset.range r |>.filter (fun b => a < b)).card) = r.choose 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Nat.choose_succ_succ, Nat.choose_one_right]
    have hrr : (Finset.range (r + 1) |>.filter (fun b => r < b)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b hb; simp only [Finset.mem_range] at hb; omega
    rw [hrr, Nat.add_zero]
    have hstep : ∀ a ∈ Finset.range r,
        (Finset.range (r + 1) |>.filter (fun b => a < b)).card =
          (Finset.range r |>.filter (fun b => a < b)).card + 1 := by
      intro a ha
      have har : a < r := Finset.mem_range.mp ha
      rw [Finset.range_add_one, Finset.filter_insert, if_pos har, Finset.card_insert_of_notMem]
      simp
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih, Finset.sum_const, Finset.card_range,
        smul_eq_mul, mul_one, Nat.add_comm]

private theorem card_triples_lt (r : Nat) :
    (∑ a ∈ Finset.range r, ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
      (Finset.range r |>.filter (fun c => b < c)).card) = r.choose 3 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Nat.choose_succ_succ]
    have hrr : (Finset.range (r + 1) |>.filter (fun b => r < b)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro b hb; simp only [Finset.mem_range] at hb; omega
    rw [hrr, Finset.sum_empty, Nat.add_zero]
    have hstep : ∀ a ∈ Finset.range r,
        (∑ b ∈ (Finset.range (r + 1) |>.filter (fun b => a < b)),
          (Finset.range (r + 1) |>.filter (fun c => b < c)).card) =
        (∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
          (Finset.range r |>.filter (fun c => b < c)).card) +
        (Finset.range r |>.filter (fun b => a < b)).card := by
      intro a ha
      have har : a < r := Finset.mem_range.mp ha
      rw [Finset.range_add_one, Finset.filter_insert, if_pos har, Finset.sum_insert (by simp)]
      have hrb : ((insert r (Finset.range r)).filter (fun c => r < c)).card = 0 := by
        rw [← Finset.range_add_one, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c hc; simp only [Finset.mem_range] at hc; omega
      rw [hrb, Nat.zero_add]
      have hinner : ∀ b ∈ (Finset.range r |>.filter (fun b => a < b)),
          (Finset.range (r + 1) |>.filter (fun c => b < c)).card =
            (Finset.range r |>.filter (fun c => b < c)).card + 1 := by
        intro b hb
        have hbr : b < r := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hbr, Finset.card_insert_of_notMem]
        simp
      simp_rw [← Finset.range_add_one]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih, card_pairs_lt, Nat.add_comm]

private theorem expectedValue_finset_sum {α ι : Type} (p : ProbComp α) (s : Finset ι)
    (f : ι → α → ENNReal) :
    expectedValue p (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, expectedValue p (f i) :=
  expectedValue_finsetSum p s f

private theorem prob_covered_le_sumGen {M L : Nat} [SampleableType (Fin M)] (hLpos : 0 < L)
    (unrank : Fin M → Fin L → Nat)
    (hincomp : ∀ {r1 r2 : Fin M}, (∀ i : Fin L, unrank r2 i ≤ unrank r1 i) → r1 = r2)
    (r : Nat) (seq : List (Fin 512 × Fin M)) (hlen : seq.length = r) :
    Pr[wctCoordCoveredGen unrank seq | sampleCoordGen M] ≤
      (∑ a ∈ Finset.range r, if h : a < seq.length then Pr[fun t => seq[a] = t | sampleCoordGen M] else 0) +
      (∑ a ∈ Finset.range r, ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
        if h : a < seq.length ∧ b < seq.length then
          Pr[fun t => seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧
            ∀ i : Fin L, unrank t.2 i ≤ max (unrank seq[a].2 i) (unrank seq[b].2 i)
            | sampleCoordGen M]
        else 0) +
      (∑ a ∈ Finset.range r, ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
        ∑ c ∈ (Finset.range r |>.filter (fun c => b < c)),
        if h : a < seq.length ∧ b < seq.length ∧ c < seq.length then
          Pr[fun t => seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧ seq[c].1 = t.1 | sampleCoordGen M]
        else 0) := by
  rw [probEvent_eq_expectedValue_indicator]
  have h1 : (∑ a ∈ Finset.range r, if h : a < seq.length then Pr[fun t => seq[a] = t | sampleCoordGen M] else 0) =
      expectedValue (sampleCoordGen M) (fun t =>
        ∑ a ∈ Finset.range r, if h : a < seq.length then Set.indicator {t | seq[a] = t} (fun _ => (1 : ENNReal)) t else 0) := by
    rw [expectedValue_finset_sum]
    apply Finset.sum_congr rfl; intro a _
    split_ifs with h
    · exact probEvent_eq_expectedValue_indicator _ _
    · simp [expectedValue_const']
  have h2 : (∑ a ∈ Finset.range r, ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
        if h : a < seq.length ∧ b < seq.length then
          Pr[fun t => seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧
            ∀ i : Fin L, unrank t.2 i ≤ max (unrank seq[a].2 i) (unrank seq[b].2 i)
            | sampleCoordGen M]
        else 0) =
      expectedValue (sampleCoordGen M) (fun t =>
        ∑ a ∈ Finset.range r, ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
          if h : a < seq.length ∧ b < seq.length then
            Set.indicator {t | seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧
              ∀ i : Fin L, unrank t.2 i ≤ max (unrank seq[a].2 i) (unrank seq[b].2 i)}
              (fun _ => (1 : ENNReal)) t
          else 0) := by
    rw [expectedValue_finset_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [expectedValue_finset_sum]
    apply Finset.sum_congr rfl; intro b _
    split_ifs with h
    · exact probEvent_eq_expectedValue_indicator _ _
    · simp [expectedValue_const']
  have h3 : (∑ a ∈ Finset.range r, ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
        ∑ c ∈ (Finset.range r |>.filter (fun c => b < c)),
        if h : a < seq.length ∧ b < seq.length ∧ c < seq.length then
          Pr[fun t => seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧ seq[c].1 = t.1 | sampleCoordGen M]
        else 0) =
      expectedValue (sampleCoordGen M) (fun t =>
        ∑ a ∈ Finset.range r, ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
          ∑ c ∈ (Finset.range r |>.filter (fun c => b < c)),
            if h : a < seq.length ∧ b < seq.length ∧ c < seq.length then
              Set.indicator {t | seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧ seq[c].1 = t.1} (fun _ => (1 : ENNReal)) t
            else 0) := by
    rw [expectedValue_finset_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [expectedValue_finset_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [expectedValue_finset_sum]
    apply Finset.sum_congr rfl; intro c _
    split_ifs with h
    · exact probEvent_eq_expectedValue_indicator _ _
    · simp [expectedValue_const']
  rw [h1, h2, h3, ← expectedValue_add, ← expectedValue_add]
  apply expectedValue_mono; intro t
  by_cases hcov : wctCoordCoveredGen unrank seq t
  · rw [Set.indicator_of_mem (show t ∈ {t | wctCoordCoveredGen unrank seq t} from hcov)]
    rcases wctCoordCoveredGen_cases hLpos unrank hincomp seq t hcov with
      ⟨a, haEq⟩ | ⟨a, b, hab, ha1, hb1, hdom⟩ | ⟨a, b, c, hab, hbc, ha1, hb1, hc1⟩
    · refine le_trans (le_trans ?_ le_self_add) le_self_add
      have haR : a.val ∈ Finset.range r := Finset.mem_range.mpr (by omega)
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) haR)
      rw [dif_pos a.isLt, Set.indicator_of_mem (show t ∈ {t | seq[a.val] = t} from haEq)]
    · refine le_trans (le_trans ?_ le_add_self) le_self_add
      have haR : a.val ∈ Finset.range r := Finset.mem_range.mpr (by omega)
      have hbF : b.val ∈ (Finset.range r |>.filter (fun x => a.val < x)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hab⟩
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) haR)
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) hbF)
      rw [dif_pos ⟨a.isLt, b.isLt⟩, Set.indicator_of_mem (show t ∈ {t : Fin 512 × Fin M |
        seq[a.val].1 = t.1 ∧ seq[b.val].1 = t.1 ∧
        ∀ i : Fin L, unrank t.2 i ≤ max (unrank seq[a.val].2 i) (unrank seq[b.val].2 i)} from ⟨ha1, hb1, hdom⟩)]
    · refine le_trans ?_ le_add_self
      have haR : a.val ∈ Finset.range r := Finset.mem_range.mpr (by omega)
      have hbF : b.val ∈ (Finset.range r |>.filter (fun x => a.val < x)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hab⟩
      have hcF : c.val ∈ (Finset.range r |>.filter (fun x => b.val < x)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbc⟩
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) haR)
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) hbF)
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) hcF)
      rw [dif_pos ⟨a.isLt, b.isLt, c.isLt⟩, Set.indicator_of_mem (show t ∈ {t : Fin 512 × Fin M |
        seq[a.val].1 = t.1 ∧ seq[b.val].1 = t.1 ∧ seq[c.val].1 = t.1} from ⟨ha1, hb1, hc1⟩)]
  · rw [Set.indicator_of_notMem (show t ∉ {t | wctCoordCoveredGen unrank seq t} from hcov)]
    exact by positivity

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
      ENNReal.ofReal_div_of_pos (by exact_mod_cast hb),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- Generic expected 1-tree coverage bound for `r` i.i.d. samples on `Fin 512 × Fin M`. -/
private theorem expected_one_tree_le_gen {M L T a2 a3 : Nat} [SampleableType (Fin M)]
    (hM : 0 < M) (hLpos : 0 < L)
    (unrank : Fin M → Fin L → Nat)
    (hincomp : ∀ {r1 r2 : Fin M}, (∀ i : Fin L, unrank r2 i ≤ unrank r1 i) → r1 = r2)
    (hT : (∑ r1 : Fin M, ∑ r2 : Fin M,
      (Finset.univ.filter fun r3 : Fin M => ∀ i : Fin L, unrank r3 i ≤ max (unrank r1 i) (unrank r2 i)).card) ≤ T)
    (h12 : (T : ℚ) / (512 ^ 2 * (M : ℚ) ^ 3) ≤ 2 * (a2 : ℚ) / ((M : ℚ) * (3 * 2 ^ 27)))
    (h3 : (1 : ℚ) / (512 ^ 3) ≤ 6 * (a3 : ℚ) / ((M : ℚ) * (3 * 2 ^ 27)))
    (r : Nat) :
    expectedValue (sampleCoordListGen M r) (fun seq => Pr[wctCoordCoveredGen unrank seq | sampleCoordGen M]) ≤
      ratToENNReal ((786432 * falling r 1 + (a2 : ℚ) * falling r 2 + (a3 : ℚ) * falling r 3) /
        ((M : ℚ) * (3 * 2 ^ 27))) := by
  have hstep1 :
      expectedValue (sampleCoordListGen M r) (fun seq => Pr[wctCoordCoveredGen unrank seq | sampleCoordGen M]) ≤
        (r : ENNReal) * ((512 : ENNReal) * M)⁻¹ +
        (r.choose 2 : ENNReal) * ((T : ENNReal) / (512 ^ 2 * (M : ENNReal) ^ 3)) +
        (r.choose 3 : ENNReal) * ((512 : ENNReal) ^ 3)⁻¹ := by
    calc
      expectedValue (sampleCoordListGen M r) (fun seq => Pr[wctCoordCoveredGen unrank seq | sampleCoordGen M])
        ≤ expectedValue (sampleCoordListGen M r) (fun seq =>
            (∑ a ∈ Finset.range r, if h : a < seq.length then Pr[fun t => seq[a] = t | sampleCoordGen M] else 0) +
            (∑ a ∈ Finset.range r, ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
              if h : a < seq.length ∧ b < seq.length then
                Pr[fun t => seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧
                  ∀ i : Fin L, unrank t.2 i ≤ max (unrank seq[a].2 i) (unrank seq[b].2 i)
                  | sampleCoordGen M]
              else 0) +
            (∑ a ∈ Finset.range r, ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
              ∑ c ∈ (Finset.range r |>.filter (fun c => b < c)),
              if h : a < seq.length ∧ b < seq.length ∧ c < seq.length then
                Pr[fun t => seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧ seq[c].1 = t.1 | sampleCoordGen M]
              else 0)) := by
            rw [expectedValue_def, expectedValue_def]
            apply ENNReal.tsum_le_tsum; intro seq
            rcases eq_or_ne (Pr[= seq | sampleCoordListGen M r]) 0 with h0 | h0
            · rw [h0, zero_mul, zero_mul]
            · exact mul_le_mul' le_rfl (prob_covered_le_sumGen hLpos unrank hincomp r seq
                (sampleCoordListGen_length M r seq (by
                  by_contra hnot
                  exact h0 ((probOutput_eq_zero_iff _ _).mpr hnot))))
      _ = expectedValue (sampleCoordListGen M r) (fun seq =>
            ∑ a ∈ Finset.range r, if h : a < seq.length then Pr[fun t => seq[a] = t | sampleCoordGen M] else 0) +
          expectedValue (sampleCoordListGen M r) (fun seq =>
            ∑ a ∈ Finset.range r, ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
              if h : a < seq.length ∧ b < seq.length then
                Pr[fun t => seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧
                  ∀ i : Fin L, unrank t.2 i ≤ max (unrank seq[a].2 i) (unrank seq[b].2 i)
                  | sampleCoordGen M]
              else 0) +
          expectedValue (sampleCoordListGen M r) (fun seq =>
            ∑ a ∈ Finset.range r, ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
              ∑ c ∈ (Finset.range r |>.filter (fun c => b < c)),
              if h : a < seq.length ∧ b < seq.length ∧ c < seq.length then
                Pr[fun t => seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧ seq[c].1 = t.1 | sampleCoordGen M]
              else 0) := by
            rw [expectedValue_add, expectedValue_add]
      _ ≤ (r : ENNReal) * ((512 : ENNReal) * M)⁻¹ +
          (r.choose 2 : ENNReal) * ((T : ENNReal) / (512 ^ 2 * (M : ENNReal) ^ 3)) +
          (r.choose 3 : ENNReal) * ((512 : ENNReal) ^ 3)⁻¹ := by
            refine add_le_add (add_le_add ?_ ?_) ?_
            · rw [expectedValue_finset_sum]
              have hsum1 : (∑ a ∈ Finset.range r,
                  expectedValue (sampleCoordListGen M r)
                    (fun seq => if h : a < seq.length then Pr[fun t => seq[a] = t | sampleCoordGen M] else 0)) =
                  ∑ _ ∈ Finset.range r, ((512 : ENNReal) * M)⁻¹ := by
                apply Finset.sum_congr rfl; intro a ha
                rw [expectedValue_sampleCoordListGen_get M (fun x => Pr[fun t => x = t | sampleCoordGen M]) r a (Finset.mem_range.mp ha)]
                simp_rw [prob_eq_coordGen M]
                exact expectedValue_const' _ _
              rw [hsum1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            · rw [expectedValue_finset_sum]
              have hsum2 : (∑ a ∈ Finset.range r, expectedValue (sampleCoordListGen M r) (fun seq =>
                  ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
                    if h : a < seq.length ∧ b < seq.length then
                      Pr[fun t => seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧
                        ∀ i : Fin L, unrank t.2 i ≤ max (unrank seq[a].2 i) (unrank seq[b].2 i)
                        | sampleCoordGen M]
                    else 0)) ≤
                  ∑ a ∈ Finset.range r, ∑ _ ∈ (Finset.range r |>.filter (fun b => a < b)),
                    ((T : ENNReal) / (512 ^ 2 * (M : ENNReal) ^ 3)) := by
                apply Finset.sum_le_sum; intro a ha
                rw [expectedValue_finset_sum]
                apply Finset.sum_le_sum; intro b hb
                have hab : a < b := (Finset.mem_filter.mp hb).2
                have hbr : b < r := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
                rw [expectedValue_sampleCoordListGen_get2 M
                  (fun x y => Pr[fun t => x.1 = t.1 ∧ y.1 = t.1 ∧
                    ∀ i : Fin L, unrank t.2 i ≤ max (unrank x.2 i) (unrank y.2 i)
                    | sampleCoordGen M]) r a b hab hbr]
                exact prob_triple_dom_leGen hM unrank hT
              refine hsum2.trans ?_
              simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Nat.cast_sum, card_pairs_lt]
              exact le_rfl
            · rw [expectedValue_finset_sum]
              have hsum3 : (∑ a ∈ Finset.range r, expectedValue (sampleCoordListGen M r) (fun seq =>
                  ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
                    ∑ c ∈ (Finset.range r |>.filter (fun c => b < c)),
                      if h : a < seq.length ∧ b < seq.length ∧ c < seq.length then
                        Pr[fun t => seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧ seq[c].1 = t.1 | sampleCoordGen M]
                      else 0)) =
                  ∑ a ∈ Finset.range r, ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
                    ∑ _ ∈ (Finset.range r |>.filter (fun c => b < c)),
                      ((512 : ENNReal) ^ 3)⁻¹ := by
                apply Finset.sum_congr rfl; intro a ha
                rw [expectedValue_finset_sum]
                apply Finset.sum_congr rfl; intro b hb
                rw [expectedValue_finset_sum]
                apply Finset.sum_congr rfl; intro c hc
                have hab : a < b := (Finset.mem_filter.mp hb).2
                have hbc : b < c := (Finset.mem_filter.mp hc).2
                have hcr : c < r := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
                rw [expectedValue_sampleCoordListGen_get3 M (fun x y z => Pr[fun t => x.1 = t.1 ∧ y.1 = t.1 ∧ z.1 = t.1 | sampleCoordGen M]) r a b c hab hbc hcr]
                exact prob_same_child3Gen M hM
              rw [hsum3]
              simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Nat.cast_sum, card_triples_lt]
              exact le_rfl
  refine hstep1.trans ?_
  have hMposQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  have hrat :
      (r : ℚ) / (512 * (M : ℚ)) +
      (r.choose 2 : ℚ) * ((T : ℚ) / (512 ^ 2 * (M : ℚ) ^ 3)) +
      (r.choose 3 : ℚ) / (512 ^ 3) ≤
      (786432 * falling r 1 + (a2 : ℚ) * falling r 2 + (a3 : ℚ) * falling r 3) / ((M : ℚ) * (3 * 2 ^ 27)) := by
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
    have h1eq : (r : ℚ) / (512 * (M : ℚ)) = (786432 * falling r 1) / ((M : ℚ) * (3 * 2 ^ 27)) := by
      rw [hc1]; field_simp; ring
    have h2le : (r.choose 2 : ℚ) * ((T : ℚ) / (512 ^ 2 * (M : ℚ) ^ 3)) ≤
        ((a2 : ℚ) * falling r 2) / ((M : ℚ) * (3 * 2 ^ 27)) := by
      calc (r.choose 2 : ℚ) * ((T : ℚ) / (512 ^ 2 * (M : ℚ) ^ 3))
          ≤ (r.choose 2 : ℚ) * (2 * (a2 : ℚ) / ((M : ℚ) * (3 * 2 ^ 27))) :=
            mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg _)
        _ = ((a2 : ℚ) * falling r 2) / ((M : ℚ) * (3 * 2 ^ 27)) := by
            rw [hc2]; ring
    have h3le : (r.choose 3 : ℚ) / (512 ^ 3) ≤
        ((a3 : ℚ) * falling r 3) / ((M : ℚ) * (3 * 2 ^ 27)) := by
      calc (r.choose 3 : ℚ) / (512 ^ 3)
          = (r.choose 3 : ℚ) * (1 / 512 ^ 3) := by ring
        _ ≤ (r.choose 3 : ℚ) * (6 * (a3 : ℚ) / ((M : ℚ) * (3 * 2 ^ 27))) :=
            mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
        _ = ((a3 : ℚ) * falling r 3) / ((M : ℚ) * (3 * 2 ^ 27)) := by
            rw [hc3]; ring
    rw [add_div, add_div, h1eq]
    exact add_le_add (add_le_add le_rfl h2le) h3le
  have heq :
      (r : ENNReal) * ((512 : ENNReal) * M)⁻¹ +
      (r.choose 2 : ENNReal) * ((T : ENNReal) / (512 ^ 2 * (M : ENNReal) ^ 3)) +
      (r.choose 3 : ENNReal) * ((512 : ENNReal) ^ 3)⁻¹ =
      ratToENNReal ((r : ℚ) / (512 * (M : ℚ)) +
        (r.choose 2 : ℚ) * ((T : ℚ) / (512 ^ 2 * (M : ℚ) ^ 3)) +
        (r.choose 3 : ℚ) / (512 ^ 3)) := by
    rw [ratToENNReal_add (by positivity) (by positivity),
        ratToENNReal_add (by positivity) (by positivity),
        ratToENNReal_mul (by positivity)]
    congr 1
    · congr 1
      · rw [show (512 * (M : ℚ)) = ((512 * M : Nat) : ℚ) by push_cast; rfl,
            ratToENNReal_div_nat _ _ (by positivity)]
        rw [div_eq_mul_inv]; congr 1; congr 1; push_cast; rfl
      · rw [ratToENNReal_nat,
            show (512 ^ 2 * (M : ℚ) ^ 3) = ((512 ^ 2 * M ^ 3 : Nat) : ℚ) by push_cast; rfl,
            ratToENNReal_div_nat _ _ (by positivity)]
        congr 1; congr 1; push_cast; norm_num
    · rw [show (512 ^ 3 : ℚ) = ((512 ^ 3 : Nat) : ℚ) by norm_num, ratToENNReal_div_nat _ _ (by decide)]
      rw [div_eq_mul_inv]; congr 1; congr 1; norm_num
  rw [heq]
  exact ratToENNReal_mono hrat

theorem expected_one_tree_le_A (r : Nat) :
    expectedValue (sampleCoordListGen WCT_M_A r)
      (fun seq => Pr[wctCoordCoveredGen (fun x i => (wctUnrankA x i).val) seq | sampleCoordA]) ≤
      ratToENNReal (wctTreeBoundA r) :=
  expected_one_tree_le_gen (M := WCT_M_A) (L := 4) (T := WCT_TRIPLES_A) (a2 := 790419) (a3 := 6862)
    (by unfold WCT_M_A; decide) (by decide)
    (fun x i => (wctUnrankA x i).val)
    (fun h => wctA_single_dom_eq h)
    card_wctUnrankADomTriples_le
    (by unfold WCT_TRIPLES_A WCT_M_A; norm_num)
    (by unfold WCT_M_A; norm_num)
    r

theorem expected_one_tree_le_B (r : Nat) :
    expectedValue (sampleCoordListGen WCT_M_B r)
      (fun seq => Pr[wctCoordCoveredGen (fun x i => (wctUnrankB x i).val) seq | sampleCoordB]) ≤
      ratToENNReal (wctTreeBoundB r) :=
  expected_one_tree_le_gen (M := WCT_M_B) (L := 5) (T := WCT_TRIPLES_B) (a2 := 2167798) (a3 := 37713)
    (by unfold WCT_M_B; decide) (by decide)
    (fun x i => (wctUnrankB x i).val)
    (fun h => wctB_single_dom_eq h)
    card_wctUnrankBDomTriples_le
    (by unfold WCT_TRIPLES_B WCT_M_B; norm_num)
    (by unfold WCT_M_B; norm_num)
    r

/-! ### 6. Five-Tree Independence (2A + 3B) & Binomial Tape Reduction -/

private theorem wctCoordCovered_0 (seq : List CoordA) (t : CoordA) :
    wctCoordCovered ⟨0, by decide⟩ seq t ↔ wctCoordCoveredGen (fun x i => (wctUnrankA x i).val) seq t := by
  unfold wctCoordCovered wctCoordCoveredGen
  apply forall_congr'; intro i
  have hi : i.val < WCT_LC_A := i.isLt
  apply exists_congr; intro x
  simp only [wctUnrankFun, show (0 : Nat) < 2 by decide, ↓reduceDIte, hi]
  rfl

private theorem wctCoordCovered_1 (seq : List CoordA) (t : CoordA) :
    wctCoordCovered ⟨1, by decide⟩ seq t ↔ wctCoordCoveredGen (fun x i => (wctUnrankA x i).val) seq t := by
  unfold wctCoordCovered wctCoordCoveredGen
  apply forall_congr'; intro i
  have hi : i.val < WCT_LC_A := i.isLt
  apply exists_congr; intro x
  simp only [wctUnrankFun, show (1 : Nat) < 2 by decide, ↓reduceDIte, hi]
  rfl

private theorem wctCoordCovered_2 (seq : List CoordB) (t : CoordB) :
    wctCoordCovered ⟨2, by decide⟩ seq t ↔ wctCoordCoveredGen (fun x i => (wctUnrankB x i).val) seq t := by
  unfold wctCoordCovered wctCoordCoveredGen
  apply forall_congr'; intro i
  have hi : i.val < WCT_LC_B := i.isLt
  apply exists_congr; intro x
  simp only [wctUnrankFun, show ¬ ((2 : Nat) < 2) by decide, ↓reduceDIte, hi]
  rfl

private theorem wctCoordCovered_3 (seq : List CoordB) (t : CoordB) :
    wctCoordCovered ⟨3, by decide⟩ seq t ↔ wctCoordCoveredGen (fun x i => (wctUnrankB x i).val) seq t := by
  unfold wctCoordCovered wctCoordCoveredGen
  apply forall_congr'; intro i
  have hi : i.val < WCT_LC_B := i.isLt
  apply exists_congr; intro x
  simp only [wctUnrankFun, show ¬ ((3 : Nat) < 2) by decide, ↓reduceDIte, hi]
  rfl

private theorem wctCoordCovered_4 (seq : List CoordB) (t : CoordB) :
    wctCoordCovered ⟨4, by decide⟩ seq t ↔ wctCoordCoveredGen (fun x i => (wctUnrankB x i).val) seq t := by
  unfold wctCoordCovered wctCoordCoveredGen
  apply forall_congr'; intro i
  have hi : i.val < WCT_LC_B := i.isLt
  apply exists_congr; intro x
  simp only [wctUnrankFun, show ¬ ((4 : Nat) < 2) by decide, ↓reduceDIte, hi]
  rfl

private def proj0 (x : Coords5) : CoordA := x ⟨0, by decide⟩
private def proj1 (x : Coords5) : CoordA := x ⟨1, by decide⟩
private def proj2 (x : Coords5) : CoordB := x ⟨2, by decide⟩
private def proj3 (x : Coords5) : CoordB := x ⟨3, by decide⟩
private def proj4 (x : Coords5) : CoordB := x ⟨4, by decide⟩

private theorem prob_coords5_prod (rows : List Coords5) :
    Pr[fun t : Coords5 => ∀ j : Fin 5, wctCoordCovered j (rows.map (· j)) (t j) | sampleCoords5] =
      Pr[wctCoordCoveredGen (fun x i => (wctUnrankA x i).val) (rows.map proj0) | sampleCoordA] *
      Pr[wctCoordCoveredGen (fun x i => (wctUnrankA x i).val) (rows.map proj1) | sampleCoordA] *
      Pr[wctCoordCoveredGen (fun x i => (wctUnrankB x i).val) (rows.map proj2) | sampleCoordB] *
      Pr[wctCoordCoveredGen (fun x i => (wctUnrankB x i).val) (rows.map proj3) | sampleCoordB] *
      Pr[wctCoordCoveredGen (fun x i => (wctUnrankB x i).val) (rows.map proj4) | sampleCoordB] := by
  let P0 : CoordA → Prop := wctCoordCoveredGen (fun x i => (wctUnrankA x i).val) (rows.map proj0)
  let P1 : CoordA → Prop := wctCoordCoveredGen (fun x i => (wctUnrankA x i).val) (rows.map proj1)
  let P2 : CoordB → Prop := wctCoordCoveredGen (fun x i => (wctUnrankB x i).val) (rows.map proj2)
  let P3 : CoordB → Prop := wctCoordCoveredGen (fun x i => (wctUnrankB x i).val) (rows.map proj3)
  let P4 : CoordB → Prop := wctCoordCoveredGen (fun x i => (wctUnrankB x i).val) (rows.map proj4)
  have hiff : ∀ c0 c1 : CoordA, ∀ c2 c3 c4 : CoordB,
      (∀ j : Fin 5, wctCoordCovered j (rows.map (· j)) (mkCoords5 c0 c1 c2 c3 c4 j)) ↔
        P0 c0 ∧ P1 c1 ∧ P2 c2 ∧ P3 c3 ∧ P4 c4 := by
    intro c0 c1 c2 c3 c4
    constructor
    · intro h
      exact ⟨(wctCoordCovered_0 _ c0).mp (h ⟨0, by decide⟩),
             (wctCoordCovered_1 _ c1).mp (h ⟨1, by decide⟩),
             (wctCoordCovered_2 _ c2).mp (h ⟨2, by decide⟩),
             (wctCoordCovered_3 _ c3).mp (h ⟨3, by decide⟩),
             (wctCoordCovered_4 _ c4).mp (h ⟨4, by decide⟩)⟩
    · rintro ⟨h0, h1, h2, h3, h4⟩ j
      fin_cases j
      · exact (wctCoordCovered_0 _ c0).mpr h0
      · exact (wctCoordCovered_1 _ c1).mpr h1
      · exact (wctCoordCovered_2 _ c2).mpr h2
      · exact (wctCoordCovered_3 _ c3).mpr h3
      · exact (wctCoordCovered_4 _ c4).mpr h4
  unfold sampleCoords5
  simp only [probEvent_bind_eq_expectedValue, probEvent_pure]
  simp_rw [hiff]
  have hmul : ∀ {α : Type} (p : ProbComp α) (Q : α → Prop) [DecidablePred Q] (f : ENNReal),
      expectedValue p (fun c => if Q c then f else 0) = Pr[Q | p] * f := by
    intro α p Q _ f
    rw [probEvent_eq_expectedValue_indicator, ← expectedValue_mul_const]
    apply expectedValue_congr_fun; intro c
    by_cases hc : Q c <;> simp [Set.indicator, hc]
  have hstep : ∀ {α : Type} (p : ProbComp α) (Q : α → Prop) [DecidablePred Q] (A : Prop) [Decidable A] (f : ENNReal),
      expectedValue p (fun c => if A ∧ Q c then f else 0) = if A then Pr[Q | p] * f else 0 := by
    intro α p Q _ A _ f
    by_cases hA : A
    · simp only [hA, true_and, ↓reduceIte]; exact hmul p Q f
    · simp only [hA, false_and, ↓reduceIte, expectedValue_const']
  have h5 : ∀ c0 c1 c2 c3,
      expectedValue sampleCoordB (fun c4 => if P0 c0 ∧ P1 c1 ∧ P2 c2 ∧ P3 c3 ∧ P4 c4 then (1 : ENNReal) else 0) =
      if P0 c0 ∧ P1 c1 ∧ P2 c2 ∧ P3 c3 then Pr[P4 | sampleCoordB] * 1 else 0 := fun c0 c1 c2 c3 => by
    have heq : (fun c4 => if P0 c0 ∧ P1 c1 ∧ P2 c2 ∧ P3 c3 ∧ P4 c4 then (1 : ENNReal) else 0) =
        (fun c4 => if (P0 c0 ∧ P1 c1 ∧ P2 c2 ∧ P3 c3) ∧ P4 c4 then (1 : ENNReal) else 0) := by
      funext c4; exact if_congr (by tauto) rfl rfl
    rw [heq]; exact hstep sampleCoordB P4 (P0 c0 ∧ P1 c1 ∧ P2 c2 ∧ P3 c3) 1
  simp_rw [h5]
  have h4 : ∀ c0 c1 c2,
      expectedValue sampleCoordB (fun c3 => if P0 c0 ∧ P1 c1 ∧ P2 c2 ∧ P3 c3 then Pr[P4 | sampleCoordB] * 1 else 0) =
      if P0 c0 ∧ P1 c1 ∧ P2 c2 then Pr[P3 | sampleCoordB] * (Pr[P4 | sampleCoordB] * 1) else 0 := fun c0 c1 c2 => by
    have heq : (fun c3 => if P0 c0 ∧ P1 c1 ∧ P2 c2 ∧ P3 c3 then Pr[P4 | sampleCoordB] * 1 else 0) =
        (fun c3 => if (P0 c0 ∧ P1 c1 ∧ P2 c2) ∧ P3 c3 then Pr[P4 | sampleCoordB] * 1 else 0) := by
      funext c3; exact if_congr (by tauto) rfl rfl
    rw [heq]; exact hstep sampleCoordB P3 (P0 c0 ∧ P1 c1 ∧ P2 c2) (Pr[P4 | sampleCoordB] * 1)
  simp_rw [h4]
  have h3 : ∀ c0 c1,
      expectedValue sampleCoordB (fun c2 => if P0 c0 ∧ P1 c1 ∧ P2 c2 then Pr[P3 | sampleCoordB] * (Pr[P4 | sampleCoordB] * 1) else 0) =
      if P0 c0 ∧ P1 c1 then Pr[P2 | sampleCoordB] * (Pr[P3 | sampleCoordB] * (Pr[P4 | sampleCoordB] * 1)) else 0 := fun c0 c1 => by
    have heq : (fun c2 => if P0 c0 ∧ P1 c1 ∧ P2 c2 then Pr[P3 | sampleCoordB] * (Pr[P4 | sampleCoordB] * 1) else 0) =
        (fun c2 => if (P0 c0 ∧ P1 c1) ∧ P2 c2 then Pr[P3 | sampleCoordB] * (Pr[P4 | sampleCoordB] * 1) else 0) := by
      funext c2; exact if_congr (by tauto) rfl rfl
    rw [heq]; exact hstep sampleCoordB P2 (P0 c0 ∧ P1 c1) (Pr[P3 | sampleCoordB] * (Pr[P4 | sampleCoordB] * 1))
  simp_rw [h3]
  have h2 : ∀ c0,
      expectedValue sampleCoordA (fun c1 => if P0 c0 ∧ P1 c1 then Pr[P2 | sampleCoordB] * (Pr[P3 | sampleCoordB] * (Pr[P4 | sampleCoordB] * 1)) else 0) =
      if P0 c0 then Pr[P1 | sampleCoordA] * (Pr[P2 | sampleCoordB] * (Pr[P3 | sampleCoordB] * (Pr[P4 | sampleCoordB] * 1))) else 0 := fun c0 =>
    hstep sampleCoordA P1 (P0 c0) (Pr[P2 | sampleCoordB] * (Pr[P3 | sampleCoordB] * (Pr[P4 | sampleCoordB] * 1)))
  simp_rw [h2]
  rw [hmul sampleCoordA P0]
  ring

/-- `sampleCoords5List r` factors as 2 independent Shape-A copies and 3 independent Shape-B copies. -/
private theorem expectedValue_coords5List_prod (f0 f1 : List CoordA → ENNReal) (f2 f3 f4 : List CoordB → ENNReal) :
    ∀ r : Nat,
      expectedValue (sampleCoords5List r) (fun rows =>
        f0 (rows.map proj0) * f1 (rows.map proj1) *
        f2 (rows.map proj2) * f3 (rows.map proj3) *
        f4 (rows.map proj4)) =
      expectedValue (sampleCoordListGen WCT_M_A r) f0 *
      expectedValue (sampleCoordListGen WCT_M_A r) f1 *
      expectedValue (sampleCoordListGen WCT_M_B r) f2 *
      expectedValue (sampleCoordListGen WCT_M_B r) f3 *
      expectedValue (sampleCoordListGen WCT_M_B r) f4 := by
  intro r
  induction r generalizing f0 f1 f2 f3 f4 with
  | zero => simp [sampleCoords5List, sampleCoordListGen]
  | succ r ih =>
    simp only [sampleCoords5List, sampleCoords5, expectedValue_bind, expectedValue_pure]
    have hstep : ∀ c0 c1 : CoordA, ∀ c2 c3 c4 : CoordB,
        expectedValue (sampleCoords5List r) (fun xs =>
          f0 (c0 :: xs.map proj0) * f1 (c1 :: xs.map proj1) *
          f2 (c2 :: xs.map proj2) * f3 (c3 :: xs.map proj3) *
          f4 (c4 :: xs.map proj4)) =
        expectedValue (sampleCoordListGen WCT_M_A r) (fun l => f0 (c0 :: l)) *
        expectedValue (sampleCoordListGen WCT_M_A r) (fun l => f1 (c1 :: l)) *
        expectedValue (sampleCoordListGen WCT_M_B r) (fun l => f2 (c2 :: l)) *
        expectedValue (sampleCoordListGen WCT_M_B r) (fun l => f3 (c3 :: l)) *
        expectedValue (sampleCoordListGen WCT_M_B r) (fun l => f4 (c4 :: l)) := by
      intro c0 c1 c2 c3 c4
      exact ih (fun l => f0 (c0 :: l)) (fun l => f1 (c1 :: l)) (fun l => f2 (c2 :: l))
        (fun l => f3 (c3 :: l)) (fun l => f4 (c4 :: l))
    simp only [List.map_cons, proj0, proj1, proj2, proj3, proj4, mkCoords5]
    change expectedValue sampleCoordA (fun c0 => expectedValue sampleCoordA (fun c1 =>
      expectedValue sampleCoordB (fun c2 => expectedValue sampleCoordB (fun c3 =>
      expectedValue sampleCoordB (fun c4 => expectedValue (sampleCoords5List r) (fun xs =>
        f0 (c0 :: xs.map proj0) * f1 (c1 :: xs.map proj1) *
        f2 (c2 :: xs.map proj2) * f3 (c3 :: xs.map proj3) *
        f4 (c4 :: xs.map proj4))))))) = _
    simp_rw [hstep]
    simp only [expectedValue_const_mul, expectedValue_mul_const, sampleCoordListGen,
      expectedValue_bind, expectedValue_pure]

/-- Exact 5-tree coverage expectation at a fixed leaf with `r` hits. -/
noncomputable def exactTree5 (r : Nat) : ENNReal :=
  expectedValue (sampleCoords5List r) (fun rows =>
    Pr[fun t : Coords5 => ∀ j : Fin 5, wctCoordCovered j (rows.map (· j)) (t j) | sampleCoords5])

theorem exactTree5_le (r : Nat) :
    exactTree5 r ≤ ratToENNReal (wctTreeBoundA r ^ 2 * wctTreeBoundB r ^ 3) := by
  unfold exactTree5
  have heq : (fun rows : List Coords5 =>
      Pr[fun t : Coords5 => ∀ j : Fin 5, wctCoordCovered j (rows.map (· j)) (t j) | sampleCoords5]) =
      (fun rows =>
        Pr[wctCoordCoveredGen (fun x i => (wctUnrankA x i).val) (rows.map proj0) | sampleCoordA] *
        Pr[wctCoordCoveredGen (fun x i => (wctUnrankA x i).val) (rows.map proj1) | sampleCoordA] *
        Pr[wctCoordCoveredGen (fun x i => (wctUnrankB x i).val) (rows.map proj2) | sampleCoordB] *
        Pr[wctCoordCoveredGen (fun x i => (wctUnrankB x i).val) (rows.map proj3) | sampleCoordB] *
        Pr[wctCoordCoveredGen (fun x i => (wctUnrankB x i).val) (rows.map proj4) | sampleCoordB]) := by
    funext rows; exact prob_coords5_prod rows
  rw [heq]
  have hfac := expectedValue_coords5List_prod
    (fun l => Pr[wctCoordCoveredGen (fun x i => (wctUnrankA x i).val) l | sampleCoordA])
    (fun l => Pr[wctCoordCoveredGen (fun x i => (wctUnrankA x i).val) l | sampleCoordA])
    (fun l => Pr[wctCoordCoveredGen (fun x i => (wctUnrankB x i).val) l | sampleCoordB])
    (fun l => Pr[wctCoordCoveredGen (fun x i => (wctUnrankB x i).val) l | sampleCoordB])
    (fun l => Pr[wctCoordCoveredGen (fun x i => (wctUnrankB x i).val) l | sampleCoordB]) r
  rw [hfac, ratToENNReal_mul (pow_nonneg (wctTreeBoundA_nonneg r) 2),
      ratToENNReal_pow (wctTreeBoundA_nonneg r) 2,
      ratToENNReal_pow (wctTreeBoundB_nonneg r) 3]
  set ea := expectedValue (sampleCoordListGen WCT_M_A r)
    (fun l => Pr[wctCoordCoveredGen (fun x i => (wctUnrankA x i).val) l | sampleCoordA])
  set eb := expectedValue (sampleCoordListGen WCT_M_B r)
    (fun l => Pr[wctCoordCoveredGen (fun x i => (wctUnrankB x i).val) l | sampleCoordB])
  have hpow : ea * ea * eb * eb * eb = ea ^ 2 * eb ^ 3 := by ring
  rw [hpow]
  exact mul_le_mul' (pow_le_pow_left' (expected_one_tree_le_A r) 2)
    (pow_le_pow_left' (expected_one_tree_le_B r) 3)

private theorem expected_tape_with_prefix (pos : BitVec 43) :
    ∀ (n k : Nat),
      expectedValue (sampleCoords5List k) (fun pref =>
        expectedValue (sampleTape n) (fun history =>
          Pr[fun t : Coords5 =>
            ∀ j : Fin 5, wctCoordCovered j ((pref ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
            | sampleCoords5])) ≤
      ratToENNReal (average (1 / 2 ^ 43) n (fun r => wctTreeBoundA (k + r) ^ 2 * wctTreeBoundB (k + r) ^ 3)) := by
  intro n
  induction n with
  | zero =>
    intro k
    simp only [sampleTape, expectedValue_pure, List.filter_nil, List.map_nil, List.append_nil,
      average, Nat.add_zero]
    exact exactTree5_le k
  | succ n ih =>
    intro k
    have hp0 : ((2 ^ 43 - 1 : Nat) : ENNReal) * (2 ^ 43 : ENNReal)⁻¹ = ratToENNReal (1 - 1 / 2 ^ 43) := by
      have hq : (1 - 1 / 2 ^ 43 : ℚ) = ((2 ^ 43 - 1 : Nat) : ℚ) / ((2 ^ 43 : Nat) : ℚ) := by norm_num
      rw [hq, ratToENNReal_div_nat _ _ (by decide), div_eq_mul_inv]
      norm_num
    have hp1 : (2 ^ 43 : ENNReal)⁻¹ = ratToENNReal (1 / 2 ^ 43) := by
      have hq : (1 / 2 ^ 43 : ℚ) = ((1 : Nat) : ℚ) / ((2 ^ 43 : Nat) : ℚ) := by norm_num
      rw [hq, ratToENNReal_div_nat _ _ (by decide), div_eq_mul_inv]
      norm_num
    have hperm : ∀ (pref : List Coords5) (c : Coords5) (rest : List Coords5) (t : Coords5),
        (∀ j : Fin 5, wctCoordCovered j ((pref ++ c :: rest).map (· j)) (t j)) ↔
        (∀ j : Fin 5, wctCoordCovered j (((c :: pref) ++ rest).map (· j)) (t j)) := by
      intro pref c rest t
      apply forall_congr'; intro j
      apply forall_congr'; intro i
      apply exists_congr; intro x
      have hmem : x ∈ (pref ++ c :: rest).map (· j) ↔ x ∈ ((c :: pref) ++ rest).map (· j) := by
        simp only [List.mem_map, List.mem_append, List.mem_cons]
        constructor
        · rintro ⟨y, hy | hyc | hy, rfl⟩
          · exact ⟨y, Or.inl (Or.inr hy), rfl⟩
          · exact ⟨y, Or.inl (Or.inl hyc), rfl⟩
          · exact ⟨y, Or.inr hy, rfl⟩
        · rintro ⟨y, (hyc | hy) | hy, rfl⟩
          · exact ⟨y, Or.inr (Or.inl hyc), rfl⟩
          · exact ⟨y, Or.inl hy, rfl⟩
          · exact ⟨y, Or.inr (Or.inr hy), rfl⟩
      rw [hmem]
    have hstep :
        expectedValue (sampleCoords5List k) (fun pref =>
          expectedValue (sampleTape (n + 1)) (fun history =>
            Pr[fun t : Coords5 =>
              ∀ j : Fin 5, wctCoordCovered j ((pref ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
              | sampleCoords5])) =
        ratToENNReal (1 - 1 / 2 ^ 43) *
          expectedValue (sampleCoords5List k) (fun pref =>
            expectedValue (sampleTape n) (fun history =>
              Pr[fun t : Coords5 =>
                ∀ j : Fin 5, wctCoordCovered j ((pref ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
                | sampleCoords5])) +
        ratToENNReal (1 / 2 ^ 43) *
          expectedValue (sampleCoords5List (k + 1)) (fun pref =>
            expectedValue (sampleTape n) (fun history =>
              Pr[fun t : Coords5 =>
                ∀ j : Fin 5, wctCoordCovered j ((pref ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
                | sampleCoords5])) := by
      have hinner : ∀ pref : List Coords5,
          expectedValue (sampleTape (n + 1)) (fun history =>
            Pr[fun t : Coords5 =>
              ∀ j : Fin 5, wctCoordCovered j ((pref ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
              | sampleCoords5]) =
          ((2 ^ 43 - 1 : Nat) : ENNReal) * (2 ^ 43 : ENNReal)⁻¹ *
            expectedValue (sampleTape n) (fun history =>
              Pr[fun t : Coords5 =>
                ∀ j : Fin 5, wctCoordCovered j ((pref ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
                | sampleCoords5]) +
          (2 ^ 43 : ENNReal)⁻¹ *
            expectedValue sampleCoords5 (fun c =>
              expectedValue (sampleTape n) (fun history =>
                Pr[fun t : Coords5 =>
                  ∀ j : Fin 5, wctCoordCovered j (((c :: pref) ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
                  | sampleCoords5])) := by
        intro pref
        simp only [sampleTape, sampleGoodDigest, expectedValue_bind, expectedValue_pure]
        have hite : ∀ p' : BitVec 43,
            expectedValue sampleCoords5 (fun c =>
              expectedValue (sampleTape n) (fun history =>
                Pr[fun t : Coords5 =>
                  ∀ j : Fin 5, wctCoordCovered j ((pref ++ (((p', c) :: history).filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
                  | sampleCoords5])) =
            if p' = pos then
              expectedValue sampleCoords5 (fun c =>
                expectedValue (sampleTape n) (fun history =>
                  Pr[fun t : Coords5 =>
                    ∀ j : Fin 5, wctCoordCovered j (((c :: pref) ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
                    | sampleCoords5]))
            else
              expectedValue (sampleTape n) (fun history =>
                Pr[fun t : Coords5 =>
                  ∀ j : Fin 5, wctCoordCovered j ((pref ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
                  | sampleCoords5]) := by
          intro p'
          by_cases heq : p' = pos
          · rw [if_pos heq]
            apply expectedValue_congr_fun; intro c
            apply expectedValue_congr_fun; intro history
            simp only [List.filter_cons, decide_eq_true_eq.mpr heq, ↓reduceIte, List.map_cons]
            exact probEvent_ext fun t _ => hperm pref c _ t
          · rw [if_neg heq]
            have hconst : ∀ c : Coords5,
                expectedValue (sampleTape n) (fun history =>
                  Pr[fun t : Coords5 =>
                    ∀ j : Fin 5, wctCoordCovered j ((pref ++ (((p', c) :: history).filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
                    | sampleCoords5]) =
                expectedValue (sampleTape n) (fun history =>
                  Pr[fun t : Coords5 =>
                    ∀ j : Fin 5, wctCoordCovered j ((pref ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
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
          have : 0 ≤ average (1 / 2 ^ 43) n (fun r => wctTreeBoundA (k + r) ^ 2 * wctTreeBoundB (k + r) ^ 3) :=
            le_trans (by rw [average_const]) (average_mono (by norm_num) (by norm_num) n (fun _ =>
              mul_nonneg (pow_nonneg (wctTreeBoundA_nonneg _) 2) (pow_nonneg (wctTreeBoundB_nonneg _) 3)))
          exact mul_nonneg (by norm_num) this)
        (by
          have : 0 ≤ average (1 / 2 ^ 43) n (fun r => wctTreeBoundA (k + (r + 1)) ^ 2 * wctTreeBoundB (k + (r + 1)) ^ 3) :=
            le_trans (by rw [average_const]) (average_mono (by norm_num) (by norm_num) n (fun _ =>
              mul_nonneg (pow_nonneg (wctTreeBoundA_nonneg _) 2) (pow_nonneg (wctTreeBoundB_nonneg _) 3)))
          exact mul_nonneg (by norm_num) this),
        ratToENNReal_mul (by norm_num), ratToENNReal_mul (by norm_num)]
    refine add_le_add (mul_le_mul' le_rfl (ih k)) (mul_le_mul' le_rfl ?_)
    have hshift : (fun r => wctTreeBoundA (k + (r + 1)) ^ 2 * wctTreeBoundB (k + (r + 1)) ^ 3) =
        (fun r => wctTreeBoundA ((k + 1) + r) ^ 2 * wctTreeBoundB ((k + 1) + r) ^ 3) := by
      funext r; rw [show k + (r + 1) = (k + 1) + r by omega]
    rw [hshift]
    exact ih (k + 1)

theorem probOutput_sampleGoodDigest (gd : GoodDigest) :
    Pr[= gd | sampleGoodDigest] =
      ((2 ^ 43 : ENNReal) * ((512 * (WCT_M_A : ENNReal)) ^ 2 * (512 * (WCT_M_B : ENNReal)) ^ 3))⁻¹ := by
  rcases gd with ⟨pos, cs⟩
  have hcGen : ∀ (M : Nat) [SampleableType (Fin M)] (x : Fin 512 × Fin M),
      Pr[= x | sampleCoordGen M] = ((512 : ENNReal) * M)⁻¹ := by
    intro M _ ⟨c, r⟩
    unfold sampleCoordGen
    simp only [probOutput_bind_eq_tsum, probOutput_uniformSample, Fintype.card_fin, Nat.cast_ofNat, probOutput_pure]
    rw [tsum_eq_single c (fun c' hc' => by
      have h0 : (∑' r' : Fin M, (M : ENNReal)⁻¹ * (if (c, r) = (c', r') then (1 : ENNReal) else 0)) = 0 :=
        ENNReal.tsum_eq_zero.mpr fun r' => by simp [Prod.ext_iff, Ne.symm hc']
      rw [h0, mul_zero])]
    rw [tsum_eq_single r (fun r' hr' => by simp [Prod.ext_iff, Ne.symm hr'])]
    simp only [↓reduceIte, mul_one]
    rw [ENNReal.mul_inv (Or.inl (by norm_num : (512 : ENNReal) ≠ 0)) (Or.inl (by finiteness : (512 : ENNReal) ≠ ⊤))]
  have hcs : Pr[= cs | sampleCoords5] =
      (((512 * (WCT_M_A : ENNReal)) ^ 2 * (512 * (WCT_M_B : ENNReal)) ^ 3))⁻¹ := by
    unfold sampleCoords5
    simp only [probOutput_bind_eq_tsum, probOutput_pure]
    rw [tsum_eq_single (proj0 cs) (fun c0 h0 => by
      have hne : ∀ c1 c2 c3 c4, cs ≠ mkCoords5 c0 c1 c2 c3 c4 := fun c1 c2 c3 c4 heq =>
        h0 (congrArg proj0 heq).symm
      simp only [hne, ↓reduceIte, mul_zero, tsum_zero])]
    rw [tsum_eq_single (proj1 cs) (fun c1 h1 => by
      have hne : ∀ c2 c3 c4, cs ≠ mkCoords5 (proj0 cs) c1 c2 c3 c4 := fun c2 c3 c4 heq =>
        h1 (congrArg proj1 heq).symm
      simp only [hne, ↓reduceIte, mul_zero, tsum_zero])]
    rw [tsum_eq_single (proj2 cs) (fun c2 h2 => by
      have hne : ∀ c3 c4, cs ≠ mkCoords5 (proj0 cs) (proj1 cs) c2 c3 c4 := fun c3 c4 heq =>
        h2 (congrArg proj2 heq).symm
      simp only [hne, ↓reduceIte, mul_zero, tsum_zero])]
    rw [tsum_eq_single (proj3 cs) (fun c3 h3 => by
      have hne : ∀ c4, cs ≠ mkCoords5 (proj0 cs) (proj1 cs) (proj2 cs) c3 c4 := fun c4 heq =>
        h3 (congrArg proj3 heq).symm
      simp only [hne, ↓reduceIte, mul_zero, tsum_zero])]
    rw [tsum_eq_single (proj4 cs) (fun c4 h4 => by
      have hne : cs ≠ mkCoords5 (proj0 cs) (proj1 cs) (proj2 cs) (proj3 cs) c4 := fun heq =>
        h4 (congrArg proj4 heq).symm
      simp only [hne, ↓reduceIte, mul_zero])]
    have heq : cs = mkCoords5 (proj0 cs) (proj1 cs) (proj2 cs) (proj3 cs) (proj4 cs) := by
      funext j; fin_cases j <;> rfl
    rw [if_pos heq, mul_one]
    simp only [sampleCoordA, sampleCoordB, hcGen]
    have hA : (512 * (WCT_M_A : ENNReal)) ^ 2 ≠ 0 ∧ (512 * (WCT_M_A : ENNReal)) ^ 2 ≠ ⊤ :=
      ⟨by unfold WCT_M_A; norm_num, by unfold WCT_M_A; finiteness⟩
    rw [ENNReal.mul_inv (Or.inl hA.1) (Or.inl hA.2), ENNReal.inv_pow, ENNReal.inv_pow]
    ring
  unfold sampleGoodDigest
  simp only [probOutput_bind_eq_tsum, probOutput_uniformSample, card_bitVec_any 43, probOutput_pure]
  rw [tsum_eq_single pos (fun p' hp' => by
    have h0 : (∑' cs' : Coords5, Pr[= cs' | sampleCoords5] *
        (if (pos, cs) = (p', cs') then (1 : ENNReal) else 0)) = 0 :=
      ENNReal.tsum_eq_zero.mpr fun cs' => by simp [Prod.ext_iff, Ne.symm hp']
    rw [h0, mul_zero])]
  rw [tsum_eq_single cs (fun cs' hcs' => by simp [Prod.ext_iff, Ne.symm hcs'])]
  simp only [hcs, ↓reduceIte, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  rw [ENNReal.mul_inv (Or.inl (by positivity : (2 ^ 43 : ENNReal) ≠ 0))
    (Or.inl (by finiteness : (2 ^ 43 : ENNReal) ≠ ⊤))]

/-- Link `coverageDensity` (over `$ᵗ BitVec 256`) to `sampleGoodDigest` via `Codebook.card_decodeHMsg_eq_some`. -/
theorem coverageDensity_eq_div_gate (history : List GoodDigest) :
    coverageDensity history =
      ((39 : ENNReal) * (WCT_M_A : ENNReal) ^ 2 * (WCT_M_B : ENNReal) ^ 3 / 2 ^ 98) *
        Pr[wctDigestCovered history | sampleGoodDigest] := by
  unfold coverageDensity
  rw [probEvent_eq_tsum_indicator, probEvent_eq_tsum_indicator]
  have h256 : ∀ a : BitVec 256, Pr[= a | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = ((2 ^ 256 : Nat) : ENNReal)⁻¹ :=
    fun a => by rw [probOutput_uniformSample, card_bitVec_any 256]
  simp_rw [h256, probOutput_sampleGoodDigest]
  rw [tsum_fintype, tsum_fintype]
  have hfib : (∑ a : BitVec 256,
        Set.indicator {a | hMsgCovered history a} (fun _ => ((2 ^ 256 : Nat) : ENNReal)⁻¹) a) =
      ∑ gd : GoodDigest,
        Set.indicator {gd | wctDigestCovered history gd}
          (fun _ => ((G_NUM * 2 ^ 70 : Nat) : ENNReal) * ((2 ^ 256 : Nat) : ENNReal)⁻¹) gd := by
    have hpart : (∑ a : BitVec 256,
          Set.indicator {a | hMsgCovered history a} (fun _ => ((2 ^ 256 : Nat) : ENNReal)⁻¹) a) =
        ∑ ogd : Option GoodDigest, ∑ a ∈ Finset.univ.filter (fun a : BitVec 256 => decodeHMsg a = ogd),
          Set.indicator {a | hMsgCovered history a} (fun _ => ((2 ^ 256 : Nat) : ENNReal)⁻¹) a := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := decodeHMsg) (fun _ _ => Finset.mem_univ _)]
    rw [hpart, Fintype.sum_option]
    have hnone : (∑ a ∈ Finset.univ.filter (fun a : BitVec 256 => decodeHMsg a = none),
        Set.indicator {a | hMsgCovered history a} (fun _ => ((2 ^ 256 : Nat) : ENNReal)⁻¹) a) = 0 := by
      apply Finset.sum_eq_zero; intro a ha
      have hd : decodeHMsg a = none := (Finset.mem_filter.mp ha).2
      exact Set.indicator_of_notMem (by simp [hMsgCovered, hd]) _
    rw [hnone, zero_add]
    apply Finset.sum_congr rfl; intro gd _
    by_cases hcov : wctDigestCovered history gd
    · rw [Set.indicator_of_mem (show gd ∈ {gd | wctDigestCovered history gd} from hcov)]
      have hall : ∀ a ∈ Finset.univ.filter (fun a : BitVec 256 => decodeHMsg a = some gd),
          Set.indicator {a | hMsgCovered history a} (fun _ => ((2 ^ 256 : Nat) : ENNReal)⁻¹) a =
            ((2 ^ 256 : Nat) : ENNReal)⁻¹ := by
        intro a ha
        have hd : decodeHMsg a = some gd := (Finset.mem_filter.mp ha).2
        exact Set.indicator_of_mem (by simp [hMsgCovered, hd, hcov]) _
      rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, card_decodeHMsg_eq_some gd]
    · rw [Set.indicator_of_notMem (show gd ∉ {gd | wctDigestCovered history gd} from hcov)]
      apply Finset.sum_eq_zero; intro a ha
      have hd : decodeHMsg a = some gd := (Finset.mem_filter.mp ha).2
      exact Set.indicator_of_notMem (by simp [hMsgCovered, hd, hcov]) _
  rw [hfib, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro gd _
  by_cases hcov : wctDigestCovered history gd
  · rw [Set.indicator_of_mem (show gd ∈ {gd | wctDigestCovered history gd} from hcov),
        Set.indicator_of_mem (show gd ∈ {gd | wctDigestCovered history gd} from hcov)]
    have hMA0 : (WCT_M_A : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold WCT_M_A; decide)
    have hMB0 : (WCT_M_B : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold WCT_M_B; decide)
    have hMAtop : (WCT_M_A : ENNReal) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
    have hMBtop : (WCT_M_B : ENNReal) ^ 3 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
    have h512_2_top : (512 : ENNReal) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    have h512_3_top : (512 : ENNReal) ^ 3 ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    have h2_43_top : (2 : ENNReal) ^ 43 ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    have h2_70_top : (2 : ENNReal) ^ 70 ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    have h2_98_top : (2 : ENNReal) ^ 98 ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    have hMA : (WCT_M_A : ENNReal) ^ 2 * ((WCT_M_A : ENNReal) ^ 2)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (pow_ne_zero 2 hMA0) hMAtop
    have hMB : (WCT_M_B : ENNReal) ^ 3 * ((WCT_M_B : ENNReal) ^ 3)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (pow_ne_zero 3 hMB0) hMBtop
    have hpow : ((2 ^ 256 : Nat) : ENNReal) =
        (2 ^ 70 : ENNReal) * ((2 ^ 98 : ENNReal) * ((2 ^ 43 : ENNReal) * (512 ^ 2 * 512 ^ 3))) := by
      have h512eq : (512 : ENNReal) = 2 ^ 9 := by norm_num
      rw [h512eq, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_mul,
          ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    rw [show ((G_NUM * 2 ^ 70 : Nat) : ENNReal) = (39 : ENNReal) * (2 ^ 70 : ENNReal) by
          unfold G_NUM; rw [Nat.cast_mul, Nat.cast_pow]; norm_num,
        hpow,
        ENNReal.mul_inv (Or.inl (pow_ne_zero 70 (by norm_num))) (Or.inl h2_70_top),
        ENNReal.mul_inv (Or.inl (pow_ne_zero 98 (by norm_num))) (Or.inl h2_98_top),
        ENNReal.mul_inv (Or.inl (pow_ne_zero 43 (by norm_num))) (Or.inl h2_43_top),
        ENNReal.mul_inv (Or.inl (pow_ne_zero 2 (by norm_num))) (Or.inl h512_2_top),
        mul_assoc (39 : ENNReal), ← mul_assoc (2 ^ 70 : ENNReal),
        ENNReal.mul_inv_cancel (pow_ne_zero 70 (by norm_num)) h2_70_top, one_mul]
    rw [div_eq_mul_inv, mul_pow, mul_pow,
        ENNReal.mul_inv (Or.inl (pow_ne_zero 43 (by norm_num))) (Or.inl h2_43_top),
        ENNReal.mul_inv (Or.inl (mul_ne_zero (pow_ne_zero 2 (by norm_num)) (pow_ne_zero 2 hMA0)))
          (Or.inl (ENNReal.mul_ne_top h512_2_top hMAtop)),
        ENNReal.mul_inv (Or.inl (pow_ne_zero 2 (by norm_num))) (Or.inl h512_2_top),
        ENNReal.mul_inv (Or.inl (pow_ne_zero 3 (by norm_num))) (Or.inl h512_3_top)]
    calc
      (39 : ENNReal) * ((2 ^ 98 : ENNReal)⁻¹ * ((2 ^ 43 : ENNReal)⁻¹ * ((512 ^ 2 : ENNReal)⁻¹ * (512 ^ 3 : ENNReal)⁻¹)))
        = ((WCT_M_A : ENNReal) ^ 2 * ((WCT_M_A : ENNReal) ^ 2)⁻¹) *
          ((WCT_M_B : ENNReal) ^ 3 * ((WCT_M_B : ENNReal) ^ 3)⁻¹) *
          ((39 : ENNReal) * ((2 ^ 98 : ENNReal)⁻¹ * ((2 ^ 43 : ENNReal)⁻¹ * ((512 ^ 2 : ENNReal)⁻¹ * (512 ^ 3 : ENNReal)⁻¹)))) := by
            rw [hMA, hMB, one_mul, one_mul]
      _ = 39 * (WCT_M_A : ENNReal) ^ 2 * (WCT_M_B : ENNReal) ^ 3 * (2 ^ 98 : ENNReal)⁻¹ *
          ((2 ^ 43 : ENNReal)⁻¹ * ((512 ^ 2 : ENNReal)⁻¹ * ((WCT_M_A : ENNReal) ^ 2)⁻¹ *
            ((512 ^ 3 : ENNReal)⁻¹ * ((WCT_M_B : ENNReal) ^ 3)⁻¹))) := by ring
  · rw [Set.indicator_of_notMem (show gd ∉ {gd | wctDigestCovered history gd} from hcov),
        Set.indicator_of_notMem (show gd ∉ {gd | wctDigestCovered history gd} from hcov), mul_zero]

/-- **Main Occupancy Theorem**: Over `n ≤ 2^40` independent signed `GoodDigest`s, the expected
    per-query coverage probability of a fresh uniform 256-bit `H_msg` answer is at most `1 / 2^129`. -/
theorem expected_coverageDensity_le (n : Nat) (hn : n ≤ LIFETIME) :
    expectedValue (sampleTape n) coverageDensity ≤ (1 : ENNReal) / 2 ^ 129 := by
  rw [show coverageDensity = fun h =>
          ((39 : ENNReal) * (WCT_M_A : ENNReal) ^ 2 * (WCT_M_B : ENNReal) ^ 3 / 2 ^ 98) *
            Pr[wctDigestCovered h | sampleGoodDigest] from
        funext coverageDensity_eq_div_gate,
      expectedValue_const_mul]
  have hgd :
      expectedValue (sampleTape n) (fun history => Pr[wctDigestCovered history | sampleGoodDigest]) ≤
      ratToENNReal (average (1 / 2 ^ 43) n (fun r => wctTreeBoundA r ^ 2 * wctTreeBoundB r ^ 3)) := by
    have hrewrite :
        expectedValue (sampleTape n) (fun history => Pr[wctDigestCovered history | sampleGoodDigest]) =
        expectedValue ($ᵗ BitVec 43 : ProbComp (BitVec 43)) (fun pos =>
          expectedValue (sampleTape n) (fun history =>
            Pr[fun t : Coords5 =>
              ∀ j : Fin 5, wctCoordCovered j ((history.filter (fun h => h.1 = pos)).map (fun h => h.2 j)) (t j)
              | sampleCoords5])) := by
      have h1 : ∀ history, Pr[wctDigestCovered history | sampleGoodDigest] =
          expectedValue ($ᵗ BitVec 43 : ProbComp (BitVec 43)) (fun pos =>
            Pr[fun t : Coords5 =>
              ∀ j : Fin 5, wctCoordCovered j ((history.filter (fun h => h.1 = pos)).map (fun h => h.2 j)) (t j)
              | sampleCoords5]) := by
        intro history
        unfold sampleGoodDigest wctDigestCovered
        rw [probEvent_bind_eq_expectedValue]
        apply expectedValue_congr_fun; intro pos
        simp only [probEvent_bind_eq_expectedValue, probEvent_pure]
        rw [probEvent_eq_expectedValue_indicator]
        apply expectedValue_congr_fun; intro t
        by_cases h : ∀ j : Fin 5, wctCoordCovered j ((history.filter (fun h => h.1 = pos)).map (fun h => h.2 j)) (t j) <;>
          simp [Set.indicator, h]
      simp_rw [h1]
      exact expectedValue_comm' _ _ _
    rw [hrewrite]
    calc
      expectedValue ($ᵗ BitVec 43 : ProbComp (BitVec 43)) (fun pos =>
          expectedValue (sampleTape n) (fun history =>
            Pr[fun t : Coords5 =>
              ∀ j : Fin 5, wctCoordCovered j ((history.filter (fun h => h.1 = pos)).map (fun h => h.2 j)) (t j)
              | sampleCoords5]))
        ≤ expectedValue ($ᵗ BitVec 43 : ProbComp (BitVec 43)) (fun _ =>
            ratToENNReal (average (1 / 2 ^ 43) n (fun r => wctTreeBoundA r ^ 2 * wctTreeBoundB r ^ 3))) := by
          apply expectedValue_mono; intro pos
          have h0 := expected_tape_with_prefix pos n 0
          simp only [sampleCoords5List, expectedValue_pure, List.nil_append, List.map_map, Nat.zero_add] at h0
          exact h0
      _ = ratToENNReal (average (1 / 2 ^ 43) n (fun r => wctTreeBoundA r ^ 2 * wctTreeBoundB r ^ 3)) :=
          expectedValue_const' _ _
  calc
    ((39 : ENNReal) * (WCT_M_A : ENNReal) ^ 2 * (WCT_M_B : ENNReal) ^ 3 / 2 ^ 98) *
        expectedValue (sampleTape n) (fun history => Pr[wctDigestCovered history | sampleGoodDigest])
      ≤ ((39 : ENNReal) * (WCT_M_A : ENNReal) ^ 2 * (WCT_M_B : ENNReal) ^ 3 / 2 ^ 98) *
          ratToENNReal (average (1 / 2 ^ 43) n (fun r => wctTreeBoundA r ^ 2 * wctTreeBoundB r ^ 3)) :=
        mul_le_mul' le_rfl hgd
    _ = ratToENNReal (((39 : ℚ) * (WCT_M_A : ℚ) ^ 2 * (WCT_M_B : ℚ) ^ 3 / 2 ^ 98) *
          average (1 / 2 ^ 43) n (fun r => wctTreeBoundA r ^ 2 * wctTreeBoundB r ^ 3)) := by
        rw [ratToENNReal_mul (by unfold WCT_M_A WCT_M_B; positivity)]
        congr 1
        rw [show ((39 : ℚ) * (WCT_M_A : ℚ) ^ 2 * (WCT_M_B : ℚ) ^ 3 / 2 ^ 98) =
              ((39 * WCT_M_A ^ 2 * WCT_M_B ^ 3 : Nat) : ℚ) / ((2 ^ 98 : Nat) : ℚ) by push_cast; rfl,
            ratToENNReal_div_nat _ _ (by positivity)]
        push_cast; norm_num
    _ ≤ ratToENNReal (1 / 2 ^ 129) := ratToENNReal_mono (wct_occupancy_rat_le n hn)
    _ = (1 : ENNReal) / 2 ^ 129 := by
        rw [show (1 / 2 ^ 129 : ℚ) = ((1 : Nat) : ℚ) / ((2 ^ 129 : Nat) : ℚ) by push_cast; norm_num,
            ratToENNReal_div_nat _ _ (by positivity)]
        rw [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]

end ShrincsGolfCandidate.Wct5.Security.WctOccupancy
