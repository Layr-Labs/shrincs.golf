import ShrincsGolfCandidate.Wct5.WctTriples
import ShrincsGolfCandidate.Wct5.Codebook
import Mathlib.RingTheory.Polynomial.Pochhammer
import VCVio.EvalDist.Expectation

/-!
# Exact WCT5-H42 Occupancy Bound (`E_h[coverageDensity(h)] ≤ 49 / 2^135`)

Proves the exact rational binomial occupancy bound for `WCT5-H42`:
- `LIFETIME = 2^40`, `H = 42` (`p = 2^-42`, `λ = n * p ≤ 1/4`).
- `k = 5` independent WCT trees (`C = 512 = 2^9`, `M = WCT_M = 82,076`), `14`-bit zero gate + 5x `WCT_M / 2^17` acceptance gate (`WCT_M^5 / 2^99`).
- Using `WctTriples.card_wctUnrankDomTriples_le` (`WCT_TRIPLES = 18,795,432,234,266`), each single WCT tree after `r` hits at a hypertree leaf has
  expected coverage probability bounded by
    `(393216 * falling r 1 + 1071399 * falling r 2 + 20519 * falling r 3) / (WCT_M * 3 * 2^26)`.
- Expanding the 5th power in the falling-factorial basis with nonnegative integer coefficients
  and evaluating via `average_falling` yields:
    `expectedValue (sampleTape n) coverageDensity ≤ 49 / 2^135`
  (in fact `≈ 0.7623 / 2^129`, with zero floating-point approximations).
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

/-! ### 2. Falling-Factorial Integer Polynomial Arithmetic -/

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

/-- Multiply a falling-factorial polynomial by `393216 * falling r 1 + 1071399 * falling r 2 + 20519 * falling r 3`. -/
def stepWctPolyAux (j : Nat) : List Nat → List Nat → List Nat
  | [], acc => acc
  | c :: cs, acc =>
    let acc1 := addAt (addAt acc (j + 1) (393216 * c)) j (393216 * c * j)
    let acc2 := addAt (addAt (addAt acc1 (j + 2) (1071399 * c)) (j + 1) (1071399 * c * (2 * j))) j (1071399 * c * (j * (j - 1)))
    let acc3 := addAt (addAt (addAt (addAt acc2 (j + 3) (20519 * c)) (j + 2) (20519 * c * (3 * j))) (j + 1) (20519 * c * (3 * j * (j - 1)))) j (20519 * c * (j * (j - 1) * (j - 2)))
    stepWctPolyAux (j + 1) cs acc3

def stepWctPoly (cs : List Nat) : List Nat := stepWctPolyAux 0 cs []

def wctPoly5 : List Nat := Nat.iterate stepWctPoly 5 [1]

private theorem stepWctPolyAux_spec (r : Nat) :
    ∀ (cs : List Nat) (j : Nat) (acc : List Nat),
      evalFallingIdx r 0 (stepWctPolyAux j cs acc) =
        evalFallingIdx r 0 acc +
          (393216 * falling r 1 + 1071399 * falling r 2 + 20519 * falling r 3) * evalFallingIdx r j cs := by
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
    linear_combination -(393216 * (c : ℚ)) * h1 - (1071399 * (c : ℚ)) * h2 - (20519 * (c : ℚ)) * h3

private theorem stepWctPoly_spec (r : Nat) (cs : List Nat) :
    evalFallingIdx r 0 (stepWctPoly cs) =
      (393216 * falling r 1 + 1071399 * falling r 2 + 20519 * falling r 3) * evalFallingIdx r 0 cs := by
  unfold stepWctPoly
  rw [stepWctPolyAux_spec]
  simp [evalFallingIdx]

theorem wctPoly5_spec (r : Nat) :
    (393216 * falling r 1 + 1071399 * falling r 2 + 20519 * falling r 3) ^ 5 = evalFallingIdx r 0 wctPoly5 := by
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

/-- Integer numerator `4^15 * evalPowIdx (1/4) 0 cs` for fast kernel verification. -/
def scaledQuarterSum : Nat → List Nat → Nat
  | _, [] => 0
  | j, c :: cs => c * 4 ^ (15 - j) + scaledQuarterSum (j + 1) cs

private theorem evalPowIdx_quarter_eq :
    ∀ (cs : List Nat) (j : Nat), j + cs.length ≤ 16 →
      evalPowIdx (1 / 4) j cs = (scaledQuarterSum j cs : ℚ) / 4 ^ 15 := by
  intro cs
  induction cs with
  | nil => intro j _; simp [evalPowIdx, scaledQuarterSum]
  | cons c cs ih =>
    intro j hj
    simp only [List.length_cons] at hj
    simp only [evalPowIdx, scaledQuarterSum, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [ih (j + 1) (by omega), add_div]
    congr 1
    have hpow : (4 : ℚ) ^ (15 - j) * (4 : ℚ) ^ j = 4 ^ 15 := by
      rw [← pow_add, show 15 - j + j = 15 by omega]
    rw [one_div, inv_pow, div_eq_mul_inv, ← hpow, mul_inv]
    have h4 : (4 : ℚ) ^ (15 - j) ≠ 0 := by positivity
    field_simp

private theorem wctPoly5_len : wctPoly5.length = 16 := rfl

private theorem scaledQuarterSum_wctPoly5_le :
    64 * scaledQuarterSum 0 wctPoly5 ≤ 49 * (3 * 2 ^ 26) ^ 5 := by decide

/-- Rational per-tree upper bound function for `r` hits at a hypertree leaf. -/
def wctTreeBound (r : Nat) : ℚ :=
  (393216 * falling r 1 + 1071399 * falling r 2 + 20519 * falling r 3) / ((WCT_M : ℚ) * (3 * 2 ^ 26))

theorem wctTreeBound_nonneg (r : Nat) : 0 ≤ wctTreeBound r := by
  unfold wctTreeBound falling WCT_M; positivity

/-- Core rational occupancy bound: `(WCT_M^5 / 2^99) * E_{R ~ Bin(n, 2^-42)}[(wctTreeBound R)^5] ≤ 49/2^135`. -/
theorem wct_occupancy_rat_le (n : Nat) (hn : n ≤ LIFETIME) :
    ((WCT_M : ℚ) ^ 5 / 2 ^ 99) * average (1 / 2 ^ 42) n (fun r => (wctTreeBound r) ^ 5) ≤ 49 / 2 ^ 135 := by
  have h5 : ∀ r, (wctTreeBound r) ^ 5 = evalFallingIdx r 0 wctPoly5 / ((WCT_M : ℚ) * (3 * 2 ^ 26)) ^ 5 := by
    intro r; unfold wctTreeBound; rw [div_pow, wctPoly5_spec]
  rw [average_congr _ n h5]
  have hdiv : average (1 / 2 ^ 42) n (fun r => evalFallingIdx r 0 wctPoly5 / ((WCT_M : ℚ) * (3 * 2 ^ 26)) ^ 5) =
      (((WCT_M : ℚ) * (3 * 2 ^ 26)) ^ 5)⁻¹ * average (1 / 2 ^ 42) n (fun r => evalFallingIdx r 0 wctPoly5) := by
    rw [← average_mul]
    exact average_congr _ n (fun r => by ring)
  rw [hdiv]
  have h1 : average (1 / 2 ^ 42) n (fun r => evalFallingIdx r 0 wctPoly5) ≤
      evalPowIdx ((n : ℚ) * (1 / 2 ^ 42)) 0 wctPoly5 :=
    average_evalFallingIdx_le (by norm_num) n wctPoly5 0
  have hnp : (n : ℚ) * (1 / 2 ^ 42) ≤ 1 / 4 := by
    have hn' : (n : ℚ) ≤ 2 ^ 40 := by exact_mod_cast hn
    linarith
  have h2 : evalPowIdx ((n : ℚ) * (1 / 2 ^ 42)) 0 wctPoly5 ≤ evalPowIdx (1 / 4) 0 wctPoly5 :=
    evalPowIdx_mono (by positivity) hnp wctPoly5 0
  have h3 : evalPowIdx (1 / 4) 0 wctPoly5 = (scaledQuarterSum 0 wctPoly5 : ℚ) / 4 ^ 15 :=
    evalPowIdx_quarter_eq wctPoly5 0 (by rw [wctPoly5_len])
  have h4 : (64 : ℚ) * scaledQuarterSum 0 wctPoly5 ≤ 49 * (3 * 2 ^ 26) ^ 5 := by
    exact_mod_cast scaledQuarterSum_wctPoly5_le
  have hbound : average (1 / 2 ^ 42) n (fun r => evalFallingIdx r 0 wctPoly5) ≤
      (49 / 64) * ((3 * 2 ^ 26 : ℚ) ^ 5) / 4 ^ 15 := by
    calc average (1 / 2 ^ 42) n (fun r => evalFallingIdx r 0 wctPoly5)
        ≤ evalPowIdx (1 / 4) 0 wctPoly5 := h1.trans h2
      _ = (scaledQuarterSum 0 wctPoly5 : ℚ) / 4 ^ 15 := h3
      _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          linarith only [h4]
  have hmul := mul_le_mul_of_nonneg_left hbound
    (by unfold WCT_M; positivity : (0 : ℚ) ≤ ((WCT_M : ℚ) ^ 5 / 2 ^ 99) * (((WCT_M : ℚ) * (3 * 2 ^ 26)) ^ 5)⁻¹)
  calc ((WCT_M : ℚ) ^ 5 / 2 ^ 99) * ((((WCT_M : ℚ) * (3 * 2 ^ 26)) ^ 5)⁻¹ * average (1 / 2 ^ 42) n (fun r => evalFallingIdx r 0 wctPoly5))
      = ((WCT_M : ℚ) ^ 5 / 2 ^ 99) * (((WCT_M : ℚ) * (3 * 2 ^ 26)) ^ 5)⁻¹ * average (1 / 2 ^ 42) n (fun r => evalFallingIdx r 0 wctPoly5) := by ring
    _ ≤ ((WCT_M : ℚ) ^ 5 / 2 ^ 99) * (((WCT_M : ℚ) * (3 * 2 ^ 26)) ^ 5)⁻¹ * ((49 / 64) * ((3 * 2 ^ 26 : ℚ) ^ 5) / 4 ^ 15) := hmul
    _ = 49 / 2 ^ 135 := by unfold WCT_M; norm_num

/-! ### 3. Coverage Events and Sampling Distributions -/

instance : SampleableType (Fin WCT_M) := inferInstanceAs (SampleableType (Fin 82076))

abbrev Coord := Fin 512 × Fin WCT_M

/-- Target `(child, rank)` in one WCT tree is covered by `seq` iff every chain `i ∈ Fin 5`
    is dominated by some revealed leaf in `seq` at the same `child`. -/
def wctCoordCovered (seq : List Coord) (target : Coord) : Prop :=
  ∀ i : Fin 5, ∃ x ∈ seq, x.1 = target.1 ∧ (wctUnrank target.2 i).val ≤ (wctUnrank x.2 i).val

instance (seq : List Coord) (target : Coord) : Decidable (wctCoordCovered seq target) := by
  unfold wctCoordCovered; infer_instance

/-- A `GoodDigest` `(pos, coords)` is covered by `history` iff all 5 WCT coordinates are covered
    by the history entries that landed on hypertree position `pos`. -/
def wctDigestCovered (history : List GoodDigest) (gd : GoodDigest) : Prop :=
  ∀ j : Fin 5, wctCoordCovered ((history.filter (fun h => h.1 = gd.1)).map (fun h => h.2 j)) (gd.2 j)

instance (history : List GoodDigest) (gd : GoodDigest) : Decidable (wctDigestCovered history gd) := by
  unfold wctDigestCovered; infer_instance

/-- Fresh 256-bit `H_msg` answer decodes (passes 16-bit zero gate) AND is covered by `history`. -/
def hMsgCovered (history : List GoodDigest) (ans : BitVec 256) : Prop :=
  match decodeHMsg ans with
  | none => False
  | some gd => wctDigestCovered history gd

instance (history : List GoodDigest) (ans : BitVec 256) : Decidable (hMsgCovered history ans) := by
  unfold hMsgCovered
  cases decodeHMsg ans <;> infer_instance

noncomputable def sampleCoord : ProbComp Coord := do
  let c ← ($ᵗ Fin 512 : ProbComp (Fin 512))
  let r ← ($ᵗ Fin WCT_M : ProbComp (Fin WCT_M))
  pure (c, r)

noncomputable def sampleCoords5 : ProbComp (Fin 5 → Coord) := do
  let c0 ← sampleCoord
  let c1 ← sampleCoord
  let c2 ← sampleCoord
  let c3 ← sampleCoord
  let c4 ← sampleCoord
  pure ![c0, c1, c2, c3, c4]

noncomputable def sampleGoodDigest : ProbComp GoodDigest := do
  let pos ← ($ᵗ BitVec 42 : ProbComp (BitVec 42))
  let cs ← sampleCoords5
  pure (pos, cs)

/-- Sample `r` i.i.d. single-tree coordinates. -/
noncomputable def sampleCoordList : Nat → ProbComp (List Coord)
  | 0 => pure []
  | r + 1 => do
      let x ← sampleCoord
      let xs ← sampleCoordList r
      pure (x :: xs)

/-- Sample `r` i.i.d. 5-tree coordinate tuples. -/
noncomputable def sampleCoords5List : Nat → ProbComp (List (Fin 5 → Coord))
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

/-- Exact coverage density of a single fresh uniform 256-bit `H_msg` query against `history`. -/
noncomputable def coverageDensity (history : List GoodDigest) : ENNReal :=
  Pr[hMsgCovered history | ($ᵗ BitVec 256 : ProbComp (BitVec 256))]

/-! ### 4. Deterministic 1-Tree Union Bound (1-Hit, 2-Hit, ≥3-Hit) -/

private theorem wct_single_dom_eq {r1 r2 : Fin WCT_M}
    (h : ∀ i : Fin 5, (wctUnrank r2 i).val ≤ (wctUnrank r1 i).val) : r1 = r2 := by
  apply wctUnrank_inj
  have hsum : ∑ i : Fin 5, (wctUnrank r2 i).val = ∑ i : Fin 5, (wctUnrank r1 i).val := by
    rw [show (∑ i : Fin 5, (wctUnrank r2 i).val) = wctSum (wctUnrank r2) from rfl,
        show (∑ i : Fin 5, (wctUnrank r1 i).val) = wctSum (wctUnrank r1) from rfl,
        wctUnrank_sum r2, wctUnrank_sum r1]
  have heq : ∀ i : Fin 5, (wctUnrank r2 i).val = (wctUnrank r1 i).val := by
    intro i
    by_contra hne
    have hlt : (wctUnrank r2 i).val < (wctUnrank r1 i).val := Nat.lt_of_le_of_ne (h i) hne
    have hsumLt : ∑ j : Fin 5, (wctUnrank r2 j).val < ∑ j : Fin 5, (wctUnrank r1 j).val :=
      Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ i, hlt⟩
    omega
  funext i; exact Fin.ext (heq i).symm

/-- Deterministic 3-case breakdown of `wctCoordCovered seq target` by index positions in `seq`. -/
theorem wctCoordCovered_cases (seq : List Coord) (target : Coord)
    (hcov : wctCoordCovered seq target) :
    (∃ a : Fin seq.length, seq[a] = target) ∨
    (∃ a b : Fin seq.length, a.val < b.val ∧ seq[a].1 = target.1 ∧ seq[b].1 = target.1 ∧
      ∀ i : Fin 5, (wctUnrank target.2 i).val ≤ max (wctUnrank seq[a].2 i).val (wctUnrank seq[b].2 i).val) ∨
    (∃ a b c : Fin seq.length, a.val < b.val ∧ b.val < c.val ∧
      seq[a].1 = target.1 ∧ seq[b].1 = target.1 ∧ seq[c].1 = target.1) := by
  let S : Finset (Fin seq.length) := Finset.univ.filter (fun a => seq[a].1 = target.1)
  have hmemS : ∀ i : Fin 5, ∃ a ∈ S, (wctUnrank target.2 i).val ≤ (wctUnrank seq[a].2 i).val := by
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
      have hdom : ∀ i : Fin 5, (wctUnrank target.2 i).val ≤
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

/-! ### 5. Exact Marginal Probabilities for `sampleCoord` and `sampleCoordList` -/

private theorem expectedValue_congr_fun {α : Type} {p : ProbComp α} {f g : α → ENNReal}
    (h : ∀ x, f x = g x) : expectedValue p f = expectedValue p g :=
  congrArg (expectedValue p) (funext h)

private theorem expectedValue_uniformSample {α : Type} [Fintype α] [SampleableType α]
    (f : α → ENNReal) :
    expectedValue ($ᵗ α : ProbComp α) f = (Fintype.card α : ENNReal)⁻¹ * ∑ a : α, f a := by
  rw [expectedValue_def, tsum_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [probOutput_uniformSample]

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

private theorem expectedValue_bitVec42_ite (pos : BitVec 42) (A B : ENNReal) :
    expectedValue ($ᵗ BitVec 42 : ProbComp (BitVec 42)) (fun p => if p = pos then A else B) =
      (2 ^ 42 : ENNReal)⁻¹ * A + ((2 ^ 42 - 1 : Nat) : ENNReal) * (2 ^ 42 : ENNReal)⁻¹ * B := by
  rw [expectedValue_def]
  have hite : ∀ p : BitVec 42, Pr[= p | ($ᵗ BitVec 42 : ProbComp (BitVec 42))] * (if p = pos then A else B) =
      (if p = pos then (2 ^ 42 : ENNReal)⁻¹ * A else 0) + (if p ≠ pos then (2 ^ 42 : ENNReal)⁻¹ * B else 0) := by
    intro p
    rw [probOutput_uniformSample, card_bitVec_any 42, Nat.cast_pow, Nat.cast_ofNat]
    by_cases hp : p = pos <;> simp [hp]
  simp_rw [hite, ENNReal.tsum_add]
  congr 1
  · rw [tsum_eq_single pos (fun p hp => if_neg hp), if_pos rfl]
  · have hsub : (∑' p : BitVec 42, if p ≠ pos then (2 ^ 42 : ENNReal)⁻¹ * B else 0) =
        ∑' _ : ({p : BitVec 42 | p ≠ pos} : Set (BitVec 42)), ((2 ^ 42 : ENNReal)⁻¹ * B) := by
      rw [tsum_subtype ({p : BitVec 42 | p ≠ pos}) (fun _ => (2 ^ 42 : ENNReal)⁻¹ * B)]
      apply tsum_congr; intro p
      by_cases hp : p ≠ pos
      · simp [hp]
      · simp [hp]
    rw [hsub, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    apply congrArg (· * (2 ^ 42 : ENNReal)⁻¹ * B)
    apply congrArg (Nat.cast (R := ENNReal))
    have hne : Fintype.card ({p : BitVec 42 | p ≠ pos} : Set (BitVec 42)) =
        Fintype.card (BitVec 42) - Fintype.card {p : BitVec 42 // p = pos} :=
      Fintype.card_subtype_compl (fun p => p = pos)
    rw [hne, card_bitVec_any 42, Fintype.card_unique]

private theorem expectedValue_sampleCoord (f : Coord → ENNReal) :
    expectedValue sampleCoord f =
      ((512 : ENNReal) * WCT_M)⁻¹ * ∑ c : Fin 512, ∑ r : Fin WCT_M, f (c, r) := by
  unfold sampleCoord
  simp only [expectedValue_bind, expectedValue_pure, expectedValue_uniformSample, Fintype.card_fin, Nat.cast_ofNat]
  rw [ENNReal.mul_inv (Or.inl (by norm_num : (512 : ENNReal) ≠ 0)) (Or.inl (by finiteness : (512 : ENNReal) ≠ ⊤))]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => ?_
  ring

private theorem prob_eq_coord (x : Coord) :
    Pr[fun t => x = t | sampleCoord] = ((512 : ENNReal) * WCT_M)⁻¹ := by
  rw [probEvent_eq_expectedValue_indicator, expectedValue_sampleCoord]
  have hsum : (∑ c : Fin 512, ∑ r : Fin WCT_M, Set.indicator {t | x = t} (fun _ => (1 : ENNReal)) (c, r)) = 1 := by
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

private theorem prob_same_child3 :
    expectedValue sampleCoord (fun x => expectedValue sampleCoord (fun y =>
      expectedValue sampleCoord (fun z =>
        Pr[fun t => x.1 = t.1 ∧ y.1 = t.1 ∧ z.1 = t.1 | sampleCoord]))) =
      ((512 : ENNReal) ^ 3)⁻¹ := by
  have hinner : ∀ x y z : Coord,
      Pr[fun t => x.1 = t.1 ∧ y.1 = t.1 ∧ z.1 = t.1 | sampleCoord] =
        if x.1 = y.1 ∧ y.1 = z.1 then (512 : ENNReal)⁻¹ else 0 := by
    intro x y z
    rw [probEvent_eq_expectedValue_indicator, expectedValue_sampleCoord]
    by_cases hxy : x.1 = y.1 ∧ y.1 = z.1
    · rw [if_pos hxy]
      have hsum : (∑ c : Fin 512, ∑ r : Fin WCT_M,
          Set.indicator {t : Coord | x.1 = t.1 ∧ y.1 = t.1 ∧ z.1 = t.1} (fun _ => (1 : ENNReal)) (c, r)) = WCT_M := by
        rw [Finset.sum_eq_single x.1]
        · have h1 : ∀ r : Fin WCT_M, Set.indicator {t : Coord | x.1 = t.1 ∧ y.1 = t.1 ∧ z.1 = t.1}
              (fun _ => (1 : ENNReal)) (x.1, r) = 1 := fun r => by
            simp [Set.indicator, hxy.1, hxy.2]
          simp [h1]
        · intro c _ hne; apply Finset.sum_eq_zero; intro r _
          simp [Set.indicator, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_assoc,
          ENNReal.inv_mul_cancel (by unfold WCT_M; norm_num) (by unfold WCT_M; finiteness), mul_one]
    · rw [if_neg hxy]
      have hsum : (∑ c : Fin 512, ∑ r : Fin WCT_M,
          Set.indicator {t : Coord | x.1 = t.1 ∧ y.1 = t.1 ∧ z.1 = t.1} (fun _ => (1 : ENNReal)) (c, r)) = 0 := by
        apply Finset.sum_eq_zero; intro c _; apply Finset.sum_eq_zero; intro r _
        have hfalse : ¬ (x.1 = c ∧ y.1 = c ∧ z.1 = c) := by
          rintro ⟨h1, h2, h3⟩; exact hxy ⟨h1.trans h2.symm, h2.trans h3.symm⟩
        simp [Set.indicator, hfalse]
      rw [hsum, mul_zero]
  simp_rw [hinner, expectedValue_sampleCoord]
  have hsumZ : ∀ (cx cy : Fin 512),
      (∑ c : Fin 512, ∑ _ : Fin WCT_M, if cx = cy ∧ cy = c then (512 : ENNReal)⁻¹ else 0) =
        if cx = cy then WCT_M * (512 : ENNReal)⁻¹ else 0 := by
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
      (∑ cy : Fin 512, ∑ _ : Fin WCT_M,
        ((512 : ENNReal) * WCT_M)⁻¹ * if cx = cy then WCT_M * (512 : ENNReal)⁻¹ else 0) =
        WCT_M * ((512 : ENNReal) * WCT_M)⁻¹ * (WCT_M * (512 : ENNReal)⁻¹) := by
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
  have hWctM : (WCT_M : ENNReal) * (WCT_M : ENNReal)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by unfold WCT_M; norm_num) (by unfold WCT_M; finiteness)
  calc
    (512 : ENNReal)⁻¹ * (WCT_M : ENNReal)⁻¹ *
      (512 * (WCT_M * ((512 : ENNReal)⁻¹ * (WCT_M : ENNReal)⁻¹ *
        (WCT_M * ((512 : ENNReal)⁻¹ * (WCT_M : ENNReal)⁻¹) * (WCT_M * (512 : ENNReal)⁻¹)))))
      = ((512 : ENNReal) * (512 : ENNReal)⁻¹) *
        ((WCT_M : ENNReal) * (WCT_M : ENNReal)⁻¹) *
        ((WCT_M : ENNReal) * (WCT_M : ENNReal)⁻¹) *
        ((WCT_M : ENNReal) * (WCT_M : ENNReal)⁻¹) *
        ((512 : ENNReal)⁻¹ * (512 : ENNReal)⁻¹ * (512 : ENNReal)⁻¹) := by ring
    _ = ((512 : ENNReal) ^ 3)⁻¹ := by
        rw [h512, hWctM, one_mul, one_mul, one_mul, one_mul, pow_three,
            ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
            ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        ring

private theorem prob_triple_dom_inner (x y : Coord) (P : Fin WCT_M → Prop) [DecidablePred P] :
    Pr[fun t : Coord => x.1 = t.1 ∧ y.1 = t.1 ∧ P t.2 | sampleCoord] =
      if x.1 = y.1 then
        ((512 : ENNReal) * WCT_M)⁻¹ * ((Finset.univ.filter P).card : ENNReal)
      else 0 := by
  rw [probEvent_eq_expectedValue_indicator, expectedValue_sampleCoord]
  by_cases hxy : x.1 = y.1
  · rw [if_pos hxy]
    apply congrArg (((512 : ENNReal) * WCT_M)⁻¹ * ·)
    rw [Finset.sum_eq_single x.1]
    · rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro r3 _
      by_cases hd : P r3
      · rw [if_pos hd, Set.indicator_of_mem (show (x.1, r3) ∈ {t : Coord | x.1 = t.1 ∧ y.1 = t.1 ∧ P t.2} from ⟨rfl, hxy.symm, hd⟩)]; simp
      · rw [if_neg hd, Set.indicator_of_notMem (show (x.1, r3) ∉ {t : Coord | x.1 = t.1 ∧ y.1 = t.1 ∧ P t.2} from fun h => hd h.2.2)]; simp
    · intro c _ hne; apply Finset.sum_eq_zero; intro r3 _
      exact Set.indicator_of_notMem (show (c, r3) ∉ {t : Coord | x.1 = t.1 ∧ y.1 = t.1 ∧ P t.2} from fun h => hne h.1.symm) _
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hxy]
    have h0 : (∑ c : Fin 512, ∑ r3 : Fin WCT_M,
        Set.indicator {t : Coord | x.1 = t.1 ∧ y.1 = t.1 ∧ P t.2} (fun _ => (1 : ENNReal)) (c, r3)) = 0 := by
      apply Finset.sum_eq_zero; intro c _; apply Finset.sum_eq_zero; intro r3 _
      exact Set.indicator_of_notMem (show (c, r3) ∉ {t : Coord | x.1 = t.1 ∧ y.1 = t.1 ∧ P t.2} from
        fun h => hxy (h.1.trans h.2.1.symm)) _
    rw [h0, mul_zero]

private theorem prob_triple_dom_le :
    expectedValue sampleCoord (fun x => expectedValue sampleCoord (fun y =>
      Pr[fun t => x.1 = t.1 ∧ y.1 = t.1 ∧
        ∀ i : Fin 5, (wctUnrank t.2 i).val ≤ max (wctUnrank x.2 i).val (wctUnrank y.2 i).val
        | sampleCoord])) ≤
      (WCT_TRIPLES : ENNReal) / (512 ^ 2 * (WCT_M : ENNReal) ^ 3) := by
  have hinner : ∀ x y : Coord,
      Pr[fun t => x.1 = t.1 ∧ y.1 = t.1 ∧
          ∀ i : Fin 5, (wctUnrank t.2 i).val ≤ max (wctUnrank x.2 i).val (wctUnrank y.2 i).val
        | sampleCoord] =
        if x.1 = y.1 then
          ((512 : ENNReal) * WCT_M)⁻¹ *
            ((Finset.univ.filter fun r3 : Fin WCT_M =>
              ∀ i : Fin 5, (wctUnrank r3 i).val ≤ max (wctUnrank x.2 i).val (wctUnrank y.2 i).val).card : ENNReal)
        else 0 := fun x y =>
    prob_triple_dom_inner x y (fun r3 => ∀ i : Fin 5, (wctUnrank r3 i).val ≤ max (wctUnrank x.2 i).val (wctUnrank y.2 i).val)
  simp_rw [hinner, expectedValue_sampleCoord]
  have hsumY : ∀ (cx : Fin 512) (rx : Fin WCT_M),
      (∑ cy : Fin 512, ∑ ry : Fin WCT_M,
        if cx = cy then
          ((512 : ENNReal) * WCT_M)⁻¹ *
            ((Finset.univ.filter fun r3 : Fin WCT_M =>
              ∀ i : Fin 5, (wctUnrank r3 i).val ≤ max (wctUnrank rx i).val (wctUnrank ry i).val).card : ENNReal)
        else 0) =
      ((512 : ENNReal) * WCT_M)⁻¹ *
        ∑ ry : Fin WCT_M,
          ((Finset.univ.filter fun r3 : Fin WCT_M =>
            ∀ i : Fin 5, (wctUnrank r3 i).val ≤ max (wctUnrank rx i).val (wctUnrank ry i).val).card : ENNReal) := by
    intro cx rx
    rw [Finset.sum_eq_single cx]
    · simp only [↓reduceIte, ← Finset.mul_sum]
    · intro cy _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hsumY]
  have hconstC :
      (∑ _ : Fin 512, ∑ rx : Fin WCT_M,
        ((512 : ENNReal) * WCT_M)⁻¹ * (((512 : ENNReal) * WCT_M)⁻¹ *
          ∑ ry : Fin WCT_M,
            ((Finset.univ.filter fun r3 : Fin WCT_M =>
              ∀ i : Fin 5, (wctUnrank r3 i).val ≤ max (wctUnrank rx i).val (wctUnrank ry i).val).card : ENNReal))) =
      512 * (((512 : ENNReal) * WCT_M)⁻¹ * (((512 : ENNReal) * WCT_M)⁻¹ *
        ((∑ r1 : Fin WCT_M, ∑ r2 : Fin WCT_M,
          (Finset.univ.filter fun r3 : Fin WCT_M =>
            ∀ i : Fin 5, (wctUnrank r3 i).val ≤ max (wctUnrank r1 i).val (wctUnrank r2 i).val).card : Nat) : ENNReal))) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, Nat.cast_sum, Nat.cast_ofNat]
  rw [hconstC]
  have hle : ((∑ r1 : Fin WCT_M, ∑ r2 : Fin WCT_M,
      (Finset.univ.filter fun r3 : Fin WCT_M =>
        ∀ i : Fin 5, (wctUnrank r3 i).val ≤ max (wctUnrank r1 i).val (wctUnrank r2 i).val).card : Nat) : ENNReal) ≤
      (WCT_TRIPLES : ENNReal) := by exact_mod_cast card_wctUnrankDomTriples_le
  have h512 : (512 : ENNReal) * (512 : ENNReal)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc
    ((512 : ENNReal) * WCT_M)⁻¹ * (512 * (((512 : ENNReal) * WCT_M)⁻¹ * (((512 : ENNReal) * WCT_M)⁻¹ *
        ((∑ r1 : Fin WCT_M, ∑ r2 : Fin WCT_M,
          (Finset.univ.filter fun r3 : Fin WCT_M =>
            ∀ i : Fin 5, (wctUnrank r3 i).val ≤ max (wctUnrank r1 i).val (wctUnrank r2 i).val).card : Nat) : ENNReal))))
      ≤ ((512 : ENNReal) * WCT_M)⁻¹ * (512 * (((512 : ENNReal) * WCT_M)⁻¹ *
          (((512 : ENNReal) * WCT_M)⁻¹ * (WCT_TRIPLES : ENNReal)))) := by gcongr
    _ = (WCT_TRIPLES : ENNReal) / (512 ^ 2 * (WCT_M : ENNReal) ^ 3) := by
        rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
            ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
            ENNReal.inv_pow, ENNReal.inv_pow]
        calc
          ((512 : ENNReal)⁻¹ * (WCT_M : ENNReal)⁻¹) *
            (512 * (((512 : ENNReal)⁻¹ * (WCT_M : ENNReal)⁻¹) *
              (((512 : ENNReal)⁻¹ * (WCT_M : ENNReal)⁻¹) * (WCT_TRIPLES : ENNReal))))
            = (WCT_TRIPLES : ENNReal) * ((512 : ENNReal) * (512 : ENNReal)⁻¹) *
              (((512 : ENNReal)⁻¹) ^ 2 * ((WCT_M : ENNReal)⁻¹) ^ 3) := by ring
          _ = (WCT_TRIPLES : ENNReal) * (((512 : ENNReal)⁻¹) ^ 2 * ((WCT_M : ENNReal)⁻¹) ^ 3) := by
              rw [h512, mul_one]

/-- Support length lemma for `sampleCoordList r`. -/
private theorem sampleCoordList_length :
    ∀ {r : Nat} {seq : List Coord}, seq ∈ support (sampleCoordList r) → seq.length = r := by
  intro r
  induction r with
  | zero => intro seq h; simp [sampleCoordList] at h; subst h; rfl
  | succ r ih =>
    intro seq h
    simp only [sampleCoordList, mem_support_bind_iff, mem_support_pure_iff] at h
    rcases h with ⟨x, _, xs, hxs, rfl⟩
    simp [ih hxs]

/-- Expected value of a function of one coordinate `seq[a]` under `sampleCoordList r`. -/
private theorem expectedValue_sampleCoordList_get (f : Coord → ENNReal) :
    ∀ (r a : Nat) (_ : a < r),
      expectedValue (sampleCoordList r) (fun seq => if h : a < seq.length then f seq[a] else 0) =
        expectedValue sampleCoord f := by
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
      have hinner : ∀ x : Coord,
          expectedValue (sampleCoordList r) (fun xs => if h : a + 1 < (x :: xs).length then f (x :: xs)[a + 1] else 0) =
            expectedValue sampleCoord f := by
        intro x
        simpa using ih a (by omega)
      simp_rw [hinner]
      exact expectedValue_const' sampleCoord _

/-- Expected value of a function of two distinct coordinates `seq[a], seq[b]` (`a < b < r`). -/
private theorem expectedValue_sampleCoordList_get2 (f : Coord → Coord → ENNReal) :
    ∀ (r a b : Nat) (_ : a < b) (_ : b < r),
      expectedValue (sampleCoordList r) (fun seq =>
          if h : a < seq.length ∧ b < seq.length then f seq[a] seq[b] else 0) =
        expectedValue sampleCoord (fun x => expectedValue sampleCoord (fun y => f x y)) := by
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
        have hinner : ∀ x : Coord,
            expectedValue (sampleCoordList r) (fun xs =>
              if h : a + 1 < (x :: xs).length ∧ b + 1 < (x :: xs).length then f (x :: xs)[a + 1] (x :: xs)[b + 1] else 0) =
            expectedValue sampleCoord (fun x => expectedValue sampleCoord (fun y => f x y)) := by
          intro x
          simpa using ih a b (by omega) (by omega)
        simp_rw [hinner]
        exact expectedValue_const' sampleCoord _

/-- Expected value of a function of three distinct coordinates `seq[a], seq[b], seq[c]` (`a < b < c < r`). -/
private theorem expectedValue_sampleCoordList_get3 (f : Coord → Coord → Coord → ENNReal) :
    ∀ (r a b c : Nat) (_ : a < b) (_ : b < c) (_ : c < r),
      expectedValue (sampleCoordList r) (fun seq =>
          if h : a < seq.length ∧ b < seq.length ∧ c < seq.length then f seq[a] seq[b] seq[c] else 0) =
        expectedValue sampleCoord (fun x => expectedValue sampleCoord (fun y =>
          expectedValue sampleCoord (fun z => f x y z))) := by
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
          have hinner : ∀ x : Coord,
              expectedValue (sampleCoordList r) (fun xs =>
                if h : a + 1 < (x :: xs).length ∧ b + 1 < (x :: xs).length ∧ c + 1 < (x :: xs).length
                then f (x :: xs)[a + 1] (x :: xs)[b + 1] (x :: xs)[c + 1] else 0) =
              expectedValue sampleCoord (fun x => expectedValue sampleCoord (fun y =>
                expectedValue sampleCoord (fun z => f x y z))) := by
            intro x
            simpa using ih a b c (by omega) (by omega) (by omega)
          simp_rw [hinner]
          exact expectedValue_const' sampleCoord _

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

private theorem prob_covered_le_sum (r : Nat) (seq : List Coord) (hlen : seq.length = r) :
    Pr[wctCoordCovered seq | sampleCoord] ≤
      (∑ a ∈ Finset.range r, if h : a < seq.length then Pr[fun t => seq[a] = t | sampleCoord] else 0) +
      (∑ a ∈ Finset.range r, ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
        if h : a < seq.length ∧ b < seq.length then
          Pr[fun t => seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧
            ∀ i : Fin 5, (wctUnrank t.2 i).val ≤ max (wctUnrank seq[a].2 i).val (wctUnrank seq[b].2 i).val
            | sampleCoord]
        else 0) +
      (∑ a ∈ Finset.range r, ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
        ∑ c ∈ (Finset.range r |>.filter (fun c => b < c)),
        if h : a < seq.length ∧ b < seq.length ∧ c < seq.length then
          Pr[fun t => seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧ seq[c].1 = t.1 | sampleCoord]
        else 0) := by
  rw [probEvent_eq_expectedValue_indicator]
  have h1 : (∑ a ∈ Finset.range r, if h : a < seq.length then Pr[fun t => seq[a] = t | sampleCoord] else 0) =
      expectedValue sampleCoord (fun t =>
        ∑ a ∈ Finset.range r, if h : a < seq.length then Set.indicator {t | seq[a] = t} (fun _ => (1 : ENNReal)) t else 0) := by
    rw [expectedValue_finset_sum]
    apply Finset.sum_congr rfl; intro a _
    split_ifs with h
    · exact probEvent_eq_expectedValue_indicator _ _
    · simp [expectedValue_const']
  have h2 : (∑ a ∈ Finset.range r, ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
        if h : a < seq.length ∧ b < seq.length then
          Pr[fun t => seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧
            ∀ i : Fin 5, (wctUnrank t.2 i).val ≤ max (wctUnrank seq[a].2 i).val (wctUnrank seq[b].2 i).val
            | sampleCoord]
        else 0) =
      expectedValue sampleCoord (fun t =>
        ∑ a ∈ Finset.range r, ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
          if h : a < seq.length ∧ b < seq.length then
            Set.indicator {t | seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧
              ∀ i : Fin 5, (wctUnrank t.2 i).val ≤ max (wctUnrank seq[a].2 i).val (wctUnrank seq[b].2 i).val}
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
          Pr[fun t => seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧ seq[c].1 = t.1 | sampleCoord]
        else 0) =
      expectedValue sampleCoord (fun t =>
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
      rw [dif_pos ⟨a.isLt, b.isLt⟩, Set.indicator_of_mem (show t ∈ {u : Coord | seq[a.val].1 = u.1 ∧ seq[b.val].1 = u.1 ∧ ∀ i : Fin 5, (wctUnrank u.2 i).val ≤ max (wctUnrank seq[a.val].2 i).val (wctUnrank seq[b.val].2 i).val} from ⟨ha1, hb1, hdom⟩)]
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

/-- Exact 1-tree expectation bound: `E[Pr[wctCoordCovered seq | sampleCoord]] ≤ wctTreeBound r`. -/
theorem expected_one_tree_le (r : Nat) :
    expectedValue (sampleCoordList r) (fun seq => Pr[wctCoordCovered seq | sampleCoord]) ≤
      ratToENNReal (wctTreeBound r) := by
  have hstep1 :
      expectedValue (sampleCoordList r) (fun seq => Pr[wctCoordCovered seq | sampleCoord]) ≤
      (r : ENNReal) * ((512 : ENNReal) * WCT_M)⁻¹ +
      (r.choose 2 : ENNReal) * ((WCT_TRIPLES : ENNReal) / (512 ^ 2 * (WCT_M : ENNReal) ^ 3)) +
      (r.choose 3 : ENNReal) * ((512 : ENNReal) ^ 3)⁻¹ := by
    calc
      expectedValue (sampleCoordList r) (fun seq => Pr[wctCoordCovered seq | sampleCoord])
        ≤ expectedValue (sampleCoordList r) (fun seq =>
            (∑ a ∈ Finset.range r, if h : a < seq.length then Pr[fun t => seq[a] = t | sampleCoord] else 0) +
            (∑ a ∈ Finset.range r, ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
              if h : a < seq.length ∧ b < seq.length then
                Pr[fun t => seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧
                  ∀ i : Fin 5, (wctUnrank t.2 i).val ≤ max (wctUnrank seq[a].2 i).val (wctUnrank seq[b].2 i).val
                  | sampleCoord]
              else 0) +
            (∑ a ∈ Finset.range r, ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
              ∑ c ∈ (Finset.range r |>.filter (fun c => b < c)),
              if h : a < seq.length ∧ b < seq.length ∧ c < seq.length then
                Pr[fun t => seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧ seq[c].1 = t.1 | sampleCoord]
              else 0)) := by
            apply expectedValue_mono_of_support; intro seq hseq
            exact prob_covered_le_sum r seq (sampleCoordList_length hseq)
      _ ≤ (r : ENNReal) * ((512 : ENNReal) * WCT_M)⁻¹ +
          (r.choose 2 : ENNReal) * ((WCT_TRIPLES : ENNReal) / (512 ^ 2 * (WCT_M : ENNReal) ^ 3)) +
          (r.choose 3 : ENNReal) * ((512 : ENNReal) ^ 3)⁻¹ := by
            rw [expectedValue_add, expectedValue_add]
            refine add_le_add (add_le_add ?_ ?_) ?_
            · rw [expectedValue_finset_sum]
              have hterm : ∀ a ∈ Finset.range r,
                  expectedValue (sampleCoordList r) (fun seq => if h : a < seq.length then Pr[fun t => seq[a] = t | sampleCoord] else 0) =
                    ((512 : ENNReal) * WCT_M)⁻¹ := by
                intro a ha
                rw [expectedValue_sampleCoordList_get (fun x => Pr[fun t => x = t | sampleCoord]) r a (Finset.mem_range.mp ha)]
                simp_rw [prob_eq_coord]; exact expectedValue_const' _ _
              rw [Finset.sum_congr rfl hterm]; simp
            · rw [expectedValue_finset_sum]
              have hsum2 : (∑ a ∈ Finset.range r, expectedValue (sampleCoordList r) (fun seq =>
                  ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
                    if h : a < seq.length ∧ b < seq.length then
                      Pr[fun t => seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧
                        ∀ i : Fin 5, (wctUnrank t.2 i).val ≤ max (wctUnrank seq[a].2 i).val (wctUnrank seq[b].2 i).val
                        | sampleCoord]
                    else 0)) ≤
                  ∑ a ∈ Finset.range r, ∑ _ ∈ (Finset.range r |>.filter (fun b => a < b)),
                    ((WCT_TRIPLES : ENNReal) / (512 ^ 2 * (WCT_M : ENNReal) ^ 3)) := by
                apply Finset.sum_le_sum; intro a ha
                rw [expectedValue_finset_sum]
                apply Finset.sum_le_sum; intro b hb
                have hlt : a < b := (Finset.mem_filter.mp hb).2
                have hbr : b < r := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
                rw [expectedValue_sampleCoordList_get2 (fun x y => Pr[fun t => x.1 = t.1 ∧ y.1 = t.1 ∧
                  ∀ i : Fin 5, (wctUnrank t.2 i).val ≤ max (wctUnrank x.2 i).val (wctUnrank y.2 i).val | sampleCoord]) r a b hlt hbr]
                exact prob_triple_dom_le
              refine hsum2.trans ?_
              simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Nat.cast_sum, card_pairs_lt]
              exact le_rfl
            · rw [expectedValue_finset_sum]
              have hsum3 : (∑ a ∈ Finset.range r, expectedValue (sampleCoordList r) (fun seq =>
                  ∑ b ∈ (Finset.range r |>.filter (fun b => a < b)),
                    ∑ c ∈ (Finset.range r |>.filter (fun c => b < c)),
                      if h : a < seq.length ∧ b < seq.length ∧ c < seq.length then
                        Pr[fun t => seq[a].1 = t.1 ∧ seq[b].1 = t.1 ∧ seq[c].1 = t.1 | sampleCoord]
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
                rw [expectedValue_sampleCoordList_get3 (fun x y z => Pr[fun t => x.1 = t.1 ∧ y.1 = t.1 ∧ z.1 = t.1 | sampleCoord]) r a b c hab hbc hcr]
                exact prob_same_child3
              rw [hsum3]
              simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Nat.cast_sum, card_triples_lt]
              exact le_rfl
  refine hstep1.trans ?_
  have h12 : (WCT_TRIPLES : ℚ) / (512 ^ 2 * (WCT_M : ℚ) ^ 3) ≤ 2 * 1071399 / ((WCT_M : ℚ) * (3 * 2 ^ 26)) := by
    unfold WCT_TRIPLES WCT_M; norm_num
  have hrat :
      (r : ℚ) / (512 * (WCT_M : ℚ)) +
      (r.choose 2 : ℚ) * ((WCT_TRIPLES : ℚ) / (512 ^ 2 * (WCT_M : ℚ) ^ 3)) +
      (r.choose 3 : ℚ) / (512 ^ 3) ≤ wctTreeBound r := by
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
    have hmul2 : (r.choose 2 : ℚ) * ((WCT_TRIPLES : ℚ) / (512 ^ 2 * (WCT_M : ℚ) ^ 3)) ≤
        (r.choose 2 : ℚ) * (2 * 1071399 / ((WCT_M : ℚ) * (3 * 2 ^ 26))) :=
      mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg _)
    unfold wctTreeBound
    rw [hc1]
    unfold WCT_M at hmul2 ⊢
    linarith [hc2, hc3, hmul2]
  have heq :
      (r : ENNReal) * ((512 : ENNReal) * WCT_M)⁻¹ +
      (r.choose 2 : ENNReal) * ((WCT_TRIPLES : ENNReal) / (512 ^ 2 * (WCT_M : ENNReal) ^ 3)) +
      (r.choose 3 : ENNReal) * ((512 : ENNReal) ^ 3)⁻¹ =
      ratToENNReal ((r : ℚ) / (512 * (WCT_M : ℚ)) +
        (r.choose 2 : ℚ) * ((WCT_TRIPLES : ℚ) / (512 ^ 2 * (WCT_M : ℚ) ^ 3)) +
        (r.choose 3 : ℚ) / (512 ^ 3)) := by
    rw [ratToENNReal_add (by unfold WCT_M; positivity) (by positivity),
        ratToENNReal_add (by unfold WCT_M; positivity) (by unfold WCT_M; positivity),
        ratToENNReal_mul (by positivity)]
    congr 1
    · congr 1
      · rw [show (512 * (WCT_M : ℚ)) = ((512 * WCT_M : Nat) : ℚ) by push_cast; rfl,
            ratToENNReal_div_nat _ _ (by unfold WCT_M; decide)]
        rw [div_eq_mul_inv]; congr 1; congr 1; push_cast; rfl
      · rw [ratToENNReal_nat,
            show (512 ^ 2 * (WCT_M : ℚ) ^ 3) = ((512 ^ 2 * WCT_M ^ 3 : Nat) : ℚ) by push_cast; rfl,
            ratToENNReal_div_nat _ _ (by unfold WCT_M; decide)]
        congr 1; congr 1; push_cast; norm_num
    · rw [show (512 ^ 3 : ℚ) = ((512 ^ 3 : Nat) : ℚ) by norm_num, ratToENNReal_div_nat _ _ (by decide)]
      rw [div_eq_mul_inv]; congr 1; congr 1; norm_num
  rw [heq]
  exact ratToENNReal_mono hrat

/-! ### 6. Five-Tree Independence & Binomial Tape Reduction -/

private theorem prob_coords5_prod (rows : List (Fin 5 → Coord)) :
    Pr[fun t : Fin 5 → Coord => ∀ j : Fin 5, wctCoordCovered (rows.map (· j)) (t j) | sampleCoords5] =
      ∏ j : Fin 5, Pr[wctCoordCovered (rows.map (· j)) | sampleCoord] := by
  have hiff : ∀ c0 c1 c2 c3 c4 : Coord,
      (∀ j : Fin 5, wctCoordCovered (rows.map (· j)) (![c0, c1, c2, c3, c4] j)) ↔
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
  have hmul : ∀ (p : ProbComp Coord) (Q : Coord → Prop) [DecidablePred Q] (f : ENNReal),
      expectedValue p (fun c => if Q c then f else 0) = Pr[Q | p] * f := by
    intro p Q _ f
    rw [probEvent_eq_expectedValue_indicator, ← expectedValue_mul_const]
    apply expectedValue_congr_fun; intro c
    by_cases hc : Q c <;> simp [Set.indicator, hc]
  have h5 : ∀ c0 c1 c2 c3 : Coord,
      expectedValue sampleCoord (fun c4 =>
        if wctCoordCovered (rows.map (· 0)) c0 ∧ wctCoordCovered (rows.map (· 1)) c1 ∧
           wctCoordCovered (rows.map (· 2)) c2 ∧ wctCoordCovered (rows.map (· 3)) c3 ∧
           wctCoordCovered (rows.map (· 4)) c4 then (1 : ENNReal) else 0) =
      if wctCoordCovered (rows.map (· 0)) c0 ∧ wctCoordCovered (rows.map (· 1)) c1 ∧
         wctCoordCovered (rows.map (· 2)) c2 ∧ wctCoordCovered (rows.map (· 3)) c3 then
        Pr[wctCoordCovered (rows.map (· 4)) | sampleCoord] else 0 := by
    intro c0 c1 c2 c3
    by_cases h : wctCoordCovered (rows.map (· 0)) c0 ∧ wctCoordCovered (rows.map (· 1)) c1 ∧
        wctCoordCovered (rows.map (· 2)) c2 ∧ wctCoordCovered (rows.map (· 3)) c3
    · simp only [h, true_and, ↓reduceIte]
      simpa using hmul sampleCoord (wctCoordCovered (rows.map (· 4))) 1
    · rw [if_neg h]
      have h0 : ∀ c4, (if wctCoordCovered (rows.map (· 0)) c0 ∧ wctCoordCovered (rows.map (· 1)) c1 ∧
          wctCoordCovered (rows.map (· 2)) c2 ∧ wctCoordCovered (rows.map (· 3)) c3 ∧
          wctCoordCovered (rows.map (· 4)) c4 then (1 : ENNReal) else 0) = 0 :=
        fun c4 => if_neg (fun ⟨a, b, c, d, _⟩ => h ⟨a, b, c, d⟩)
      simp_rw [h0]; exact expectedValue_const' _ 0
  simp_rw [h5]
  have h4 : ∀ c0 c1 c2 : Coord,
      expectedValue sampleCoord (fun c3 =>
        if wctCoordCovered (rows.map (· 0)) c0 ∧ wctCoordCovered (rows.map (· 1)) c1 ∧
           wctCoordCovered (rows.map (· 2)) c2 ∧ wctCoordCovered (rows.map (· 3)) c3 then
          Pr[wctCoordCovered (rows.map (· 4)) | sampleCoord] else 0) =
      if wctCoordCovered (rows.map (· 0)) c0 ∧ wctCoordCovered (rows.map (· 1)) c1 ∧
         wctCoordCovered (rows.map (· 2)) c2 then
        Pr[wctCoordCovered (rows.map (· 3)) | sampleCoord] * Pr[wctCoordCovered (rows.map (· 4)) | sampleCoord]
      else 0 := by
    intro c0 c1 c2
    by_cases h : wctCoordCovered (rows.map (· 0)) c0 ∧ wctCoordCovered (rows.map (· 1)) c1 ∧
        wctCoordCovered (rows.map (· 2)) c2
    · simp only [h, true_and, ↓reduceIte]; exact hmul sampleCoord _ _
    · rw [if_neg h]
      have h0 : ∀ c3, (if wctCoordCovered (rows.map (· 0)) c0 ∧ wctCoordCovered (rows.map (· 1)) c1 ∧
          wctCoordCovered (rows.map (· 2)) c2 ∧ wctCoordCovered (rows.map (· 3)) c3 then
          Pr[wctCoordCovered (rows.map (· 4)) | sampleCoord] else 0) = 0 :=
        fun c3 => if_neg (fun ⟨a, b, c, _⟩ => h ⟨a, b, c⟩)
      simp_rw [h0]; exact expectedValue_const' _ 0
  simp_rw [h4]
  have h3 : ∀ c0 c1 : Coord,
      expectedValue sampleCoord (fun c2 =>
        if wctCoordCovered (rows.map (· 0)) c0 ∧ wctCoordCovered (rows.map (· 1)) c1 ∧
           wctCoordCovered (rows.map (· 2)) c2 then
          Pr[wctCoordCovered (rows.map (· 3)) | sampleCoord] * Pr[wctCoordCovered (rows.map (· 4)) | sampleCoord]
        else 0) =
      if wctCoordCovered (rows.map (· 0)) c0 ∧ wctCoordCovered (rows.map (· 1)) c1 then
        Pr[wctCoordCovered (rows.map (· 2)) | sampleCoord] *
          (Pr[wctCoordCovered (rows.map (· 3)) | sampleCoord] * Pr[wctCoordCovered (rows.map (· 4)) | sampleCoord])
      else 0 := by
    intro c0 c1
    by_cases h : wctCoordCovered (rows.map (· 0)) c0 ∧ wctCoordCovered (rows.map (· 1)) c1
    · simp only [h, true_and, ↓reduceIte]; exact hmul sampleCoord _ _
    · rw [if_neg h]
      have h0 : ∀ c2, (if wctCoordCovered (rows.map (· 0)) c0 ∧ wctCoordCovered (rows.map (· 1)) c1 ∧
          wctCoordCovered (rows.map (· 2)) c2 then
          Pr[wctCoordCovered (rows.map (· 3)) | sampleCoord] * Pr[wctCoordCovered (rows.map (· 4)) | sampleCoord]
          else 0) = 0 :=
        fun c2 => if_neg (fun ⟨a, b, _⟩ => h ⟨a, b⟩)
      simp_rw [h0]; exact expectedValue_const' _ 0
  simp_rw [h3]
  have h2 : ∀ c0 : Coord,
      expectedValue sampleCoord (fun c1 =>
        if wctCoordCovered (rows.map (· 0)) c0 ∧ wctCoordCovered (rows.map (· 1)) c1 then
          Pr[wctCoordCovered (rows.map (· 2)) | sampleCoord] *
            (Pr[wctCoordCovered (rows.map (· 3)) | sampleCoord] * Pr[wctCoordCovered (rows.map (· 4)) | sampleCoord])
        else 0) =
      if wctCoordCovered (rows.map (· 0)) c0 then
        Pr[wctCoordCovered (rows.map (· 1)) | sampleCoord] *
          (Pr[wctCoordCovered (rows.map (· 2)) | sampleCoord] *
            (Pr[wctCoordCovered (rows.map (· 3)) | sampleCoord] * Pr[wctCoordCovered (rows.map (· 4)) | sampleCoord]))
      else 0 := by
    intro c0
    by_cases h : wctCoordCovered (rows.map (· 0)) c0
    · simp only [h, true_and, ↓reduceIte]; exact hmul sampleCoord _ _
    · simp [h, expectedValue_const']
  simp_rw [h2]
  rw [hmul, Fin.prod_univ_five]
  ring

/-- `sampleCoords5List r` factors as 5 independent copies of `sampleCoordList r`. -/
private theorem expectedValue_coords5List_prod (f0 f1 f2 f3 f4 : List Coord → ENNReal) :
    ∀ r : Nat,
      expectedValue (sampleCoords5List r) (fun rows =>
        f0 (rows.map (· 0)) * f1 (rows.map (· 1)) * f2 (rows.map (· 2)) *
        f3 (rows.map (· 3)) * f4 (rows.map (· 4))) =
      expectedValue (sampleCoordList r) f0 *
      expectedValue (sampleCoordList r) f1 *
      expectedValue (sampleCoordList r) f2 *
      expectedValue (sampleCoordList r) f3 *
      expectedValue (sampleCoordList r) f4 := by
  intro r
  induction r generalizing f0 f1 f2 f3 f4 with
  | zero => simp [sampleCoords5List, sampleCoordList]
  | succ r ih =>
    simp only [sampleCoords5List, sampleCoords5, expectedValue_bind, expectedValue_pure]
    have hstep : ∀ c0 c1 c2 c3 c4 : Coord,
        expectedValue (sampleCoords5List r) (fun xs =>
          f0 (c0 :: xs.map (· 0)) * f1 (c1 :: xs.map (· 1)) * f2 (c2 :: xs.map (· 2)) *
          f3 (c3 :: xs.map (· 3)) * f4 (c4 :: xs.map (· 4))) =
        expectedValue (sampleCoordList r) (fun l => f0 (c0 :: l)) *
        expectedValue (sampleCoordList r) (fun l => f1 (c1 :: l)) *
        expectedValue (sampleCoordList r) (fun l => f2 (c2 :: l)) *
        expectedValue (sampleCoordList r) (fun l => f3 (c3 :: l)) *
        expectedValue (sampleCoordList r) (fun l => f4 (c4 :: l)) := by
      intro c0 c1 c2 c3 c4
      exact ih (fun l => f0 (c0 :: l)) (fun l => f1 (c1 :: l)) (fun l => f2 (c2 :: l))
        (fun l => f3 (c3 :: l)) (fun l => f4 (c4 :: l))
    simp only [List.map_cons, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    simp_rw [hstep]
    simp only [expectedValue_const_mul, expectedValue_mul_const, sampleCoordList,
      expectedValue_bind, expectedValue_pure]

/-- Exact 5-tree coverage expectation at a fixed leaf with `r` hits. -/
noncomputable def exactTree5 (r : Nat) : ENNReal :=
  expectedValue (sampleCoords5List r) (fun rows =>
    Pr[fun t : Fin 5 → Coord => ∀ j : Fin 5, wctCoordCovered (rows.map (· j)) (t j) | sampleCoords5])

theorem exactTree5_le (r : Nat) :
    exactTree5 r ≤ ratToENNReal ((wctTreeBound r) ^ 5) := by
  unfold exactTree5
  have heq : (fun rows : List (Fin 5 → Coord) =>
      Pr[fun t : Fin 5 → Coord => ∀ j : Fin 5, wctCoordCovered (rows.map (· j)) (t j) | sampleCoords5]) =
      (fun rows =>
        Pr[wctCoordCovered (rows.map (· 0)) | sampleCoord] *
        Pr[wctCoordCovered (rows.map (· 1)) | sampleCoord] *
        Pr[wctCoordCovered (rows.map (· 2)) | sampleCoord] *
        Pr[wctCoordCovered (rows.map (· 3)) | sampleCoord] *
        Pr[wctCoordCovered (rows.map (· 4)) | sampleCoord]) := by
    funext rows
    rw [prob_coords5_prod, Fin.prod_univ_five]
  rw [heq]
  have hfac := expectedValue_coords5List_prod
    (fun l => Pr[wctCoordCovered l | sampleCoord])
    (fun l => Pr[wctCoordCovered l | sampleCoord])
    (fun l => Pr[wctCoordCovered l | sampleCoord])
    (fun l => Pr[wctCoordCovered l | sampleCoord])
    (fun l => Pr[wctCoordCovered l | sampleCoord]) r
  have hpow : (expectedValue (sampleCoordList r) (fun l => Pr[wctCoordCovered l | sampleCoord])) ^ 5 =
      expectedValue (sampleCoordList r) (fun l => Pr[wctCoordCovered l | sampleCoord]) *
      expectedValue (sampleCoordList r) (fun l => Pr[wctCoordCovered l | sampleCoord]) *
      expectedValue (sampleCoordList r) (fun l => Pr[wctCoordCovered l | sampleCoord]) *
      expectedValue (sampleCoordList r) (fun l => Pr[wctCoordCovered l | sampleCoord]) *
      expectedValue (sampleCoordList r) (fun l => Pr[wctCoordCovered l | sampleCoord]) := by ring
  rw [hfac, ← hpow, ratToENNReal_pow (wctTreeBound_nonneg r) 5]
  exact pow_le_pow_left' (expected_one_tree_le r) 5

private theorem expected_tape_with_prefix (pos : BitVec 42) :
    ∀ (n k : Nat),
      expectedValue (sampleCoords5List k) (fun pref =>
        expectedValue (sampleTape n) (fun history =>
          Pr[fun t : Fin 5 → Coord =>
            ∀ j : Fin 5, wctCoordCovered ((pref ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
            | sampleCoords5])) ≤
      ratToENNReal (average (1 / 2 ^ 42) n (fun r => (wctTreeBound (k + r)) ^ 5)) := by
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
            Pr[fun t : Fin 5 → Coord =>
              ∀ j : Fin 5, wctCoordCovered ((pref ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
              | sampleCoords5])) =
        ratToENNReal (1 - 1 / 2 ^ 42) *
          expectedValue (sampleCoords5List k) (fun pref =>
            expectedValue (sampleTape n) (fun history =>
              Pr[fun t : Fin 5 → Coord =>
                ∀ j : Fin 5, wctCoordCovered ((pref ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
                | sampleCoords5])) +
        ratToENNReal (1 / 2 ^ 42) *
          expectedValue (sampleCoords5List (k + 1)) (fun pref =>
            expectedValue (sampleTape n) (fun history =>
              Pr[fun t : Fin 5 → Coord =>
                ∀ j : Fin 5, wctCoordCovered ((pref ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
                | sampleCoords5])) := by
      have hperm : ∀ (pref : List (Fin 5 → Coord)) (c : Fin 5 → Coord) (rest : List (Fin 5 → Coord)) (t : Fin 5 → Coord),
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
      have hp1 : ratToENNReal (1 / 2 ^ 42) = (2 ^ 42 : ENNReal)⁻¹ := by
        rw [show (1 / 2 ^ 42 : ℚ) = ((1 : Nat) : ℚ) / ((2 ^ 42 : Nat) : ℚ) by push_cast; norm_num,
            ratToENNReal_div_nat _ _ (by positivity)]
        rw [div_eq_mul_inv, Nat.cast_one, one_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hp0 : ratToENNReal (1 - 1 / 2 ^ 42) = ((2 ^ 42 - 1 : Nat) : ENNReal) * (2 ^ 42 : ENNReal)⁻¹ := by
        have hq : (1 - 1 / 2 ^ 42 : ℚ) = ((2 ^ 42 - 1 : Nat) : ℚ) / ((2 ^ 42 : Nat) : ℚ) := by
          rw [Nat.cast_sub (by norm_num : 1 ≤ 2 ^ 42)]; push_cast; ring
        rw [hq, ratToENNReal_div_nat _ _ (by positivity), div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]
      have hinner : ∀ pref : List (Fin 5 → Coord),
          expectedValue (sampleTape (n + 1)) (fun history =>
            Pr[fun t : Fin 5 → Coord =>
              ∀ j : Fin 5, wctCoordCovered ((pref ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
              | sampleCoords5]) =
          ((2 ^ 42 - 1 : Nat) : ENNReal) * (2 ^ 42 : ENNReal)⁻¹ *
            expectedValue (sampleTape n) (fun history =>
              Pr[fun t : Fin 5 → Coord =>
                ∀ j : Fin 5, wctCoordCovered ((pref ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
                | sampleCoords5]) +
          (2 ^ 42 : ENNReal)⁻¹ *
            expectedValue sampleCoords5 (fun c =>
              expectedValue (sampleTape n) (fun history =>
                Pr[fun t : Fin 5 → Coord =>
                  ∀ j : Fin 5, wctCoordCovered (((c :: pref) ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
                  | sampleCoords5])) := by
        intro pref
        simp only [sampleTape, sampleGoodDigest, expectedValue_bind, expectedValue_pure]
        have hite : ∀ p' : BitVec 42,
            expectedValue sampleCoords5 (fun c =>
              expectedValue (sampleTape n) (fun history =>
                Pr[fun t : Fin 5 → Coord =>
                  ∀ j : Fin 5, wctCoordCovered ((pref ++ (((p', c) :: history).filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
                  | sampleCoords5])) =
            if p' = pos then
              expectedValue sampleCoords5 (fun c =>
                expectedValue (sampleTape n) (fun history =>
                  Pr[fun t : Fin 5 → Coord =>
                    ∀ j : Fin 5, wctCoordCovered (((c :: pref) ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
                    | sampleCoords5]))
            else
              expectedValue (sampleTape n) (fun history =>
                Pr[fun t : Fin 5 → Coord =>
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
            have hconst : ∀ c : Fin 5 → Coord,
                expectedValue (sampleTape n) (fun history =>
                  Pr[fun t : Fin 5 → Coord =>
                    ∀ j : Fin 5, wctCoordCovered ((pref ++ (((p', c) :: history).filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
                    | sampleCoords5]) =
                expectedValue (sampleTape n) (fun history =>
                  Pr[fun t : Fin 5 → Coord =>
                    ∀ j : Fin 5, wctCoordCovered ((pref ++ (history.filter (fun h => h.1 = pos)).map Prod.snd).map (· j)) (t j)
                    | sampleCoords5]) := fun c => by
              simp only [List.filter_cons, decide_eq_false_iff_not.mpr heq, Bool.false_eq_true, ↓reduceIte]
            simp_rw [hconst]
            exact expectedValue_const' sampleCoords5 _
        simp_rw [hite]
        rw [expectedValue_bitVec42_ite, add_comm]
      simp_rw [hinner, expectedValue_add, expectedValue_const_mul, hp0, hp1]
      congr 1; congr 1
      rw [sampleCoords5List, expectedValue_bind]
      simp_rw [expectedValue_bind, expectedValue_pure]
      exact expectedValue_comm' _ _ _
    rw [hstep, average, ratToENNReal_add (by
          have : 0 ≤ average (1 / 2 ^ 42) n (fun r => (wctTreeBound (k + r)) ^ 5) :=
            le_trans (by rw [average_const]) (average_mono (by norm_num) (by norm_num) n (fun _ => pow_nonneg (wctTreeBound_nonneg _) 5))
          exact mul_nonneg (by norm_num) this)
        (by
          have : 0 ≤ average (1 / 2 ^ 42) n (fun r => (wctTreeBound (k + (r + 1))) ^ 5) :=
            le_trans (by rw [average_const]) (average_mono (by norm_num) (by norm_num) n (fun _ => pow_nonneg (wctTreeBound_nonneg _) 5))
          exact mul_nonneg (by norm_num) this),
        ratToENNReal_mul (by norm_num), ratToENNReal_mul (by norm_num)]
    refine add_le_add (mul_le_mul' le_rfl (ih k)) (mul_le_mul' le_rfl ?_)
    have hshift : (fun r => (wctTreeBound (k + (r + 1))) ^ 5) = (fun r => (wctTreeBound ((k + 1) + r)) ^ 5) := by
      funext r; congr 2; omega
    rw [hshift]
    exact ih (k + 1)

/-- Link `coverageDensity` (over `$ᵗ BitVec 256`) to `sampleGoodDigest` via the exact bijection `splitHMsg`. -/
theorem coverageDensity_eq_div_gate (history : List GoodDigest) :
    coverageDensity history = ((WCT_M : ENNReal) ^ 5 / 2 ^ 99) * Pr[wctDigestCovered history | sampleGoodDigest] := by
  have hsample : ∀ gd : GoodDigest, probOutput sampleGoodDigest gd = ((2 ^ 42 : ENNReal) * (512 * WCT_M) ^ 5)⁻¹ := by
    intro ⟨pos, cs⟩
    have hcs : probOutput sampleCoords5 cs = ((512 * WCT_M : ENNReal) ^ 5)⁻¹ := by
      have hc : ∀ x : Coord, probOutput sampleCoord x = ((512 * WCT_M : ENNReal))⁻¹ := by
        intro ⟨c, r⟩
        unfold sampleCoord
        simp only [probOutput_bind_eq_tsum, probOutput_uniformSample, Fintype.card_fin, Nat.cast_ofNat, probOutput_pure]
        rw [tsum_eq_single c (fun c' hc' => by
          have h0 : (∑' r' : Fin WCT_M, (WCT_M : ENNReal)⁻¹ * (if (c, r) = (c', r') then (1 : ENNReal) else 0)) = 0 :=
            ENNReal.tsum_eq_zero.mpr fun r' => by simp [Prod.ext_iff, Ne.symm hc']
          rw [h0, mul_zero])]
        rw [tsum_eq_single r (fun r' hr' => by simp [Prod.ext_iff, Ne.symm hr'])]
        simp only [↓reduceIte, mul_one]
        rw [ENNReal.mul_inv (Or.inl (by norm_num : (512 : ENNReal) ≠ 0)) (Or.inl (by finiteness : (512 : ENNReal) ≠ ⊤))]
      unfold sampleCoords5
      simp only [probOutput_bind_eq_tsum, probOutput_pure]
      have hvec : ∀ c0 c1 c2 c3 c4 : Coord, (cs = ![c0, c1, c2, c3, c4]) ↔
          c0 = cs 0 ∧ c1 = cs 1 ∧ c2 = cs 2 ∧ c3 = cs 3 ∧ c4 = cs 4 := by
        intro c0 c1 c2 c3 c4
        constructor
        · intro h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
          funext j; fin_cases j <;> rfl
      simp_rw [hvec]
      rw [tsum_eq_single (cs 0) (fun c0 h0 => by simp [h0])]
      rw [tsum_eq_single (cs 1) (fun c1 h1 => by simp [h1])]
      rw [tsum_eq_single (cs 2) (fun c2 h2 => by simp [h2])]
      rw [tsum_eq_single (cs 3) (fun c3 h3 => by simp [h3])]
      rw [tsum_eq_single (cs 4) (fun c4 h4 => by simp [h4])]
      simp only [hc, true_and, ↓reduceIte, mul_one, ENNReal.inv_pow]
      ring
    unfold sampleGoodDigest
    simp only [probOutput_bind_eq_tsum, probOutput_uniformSample, card_bitVec_any 42, probOutput_pure]
    rw [tsum_eq_single pos (fun p' hp' => by
      have h0 : (∑' cs' : Fin 5 → Coord, Pr[= cs' | sampleCoords5] * (if (pos, cs) = (p', cs') then (1 : ENNReal) else 0)) = 0 :=
        ENNReal.tsum_eq_zero.mpr fun cs' => by simp [Prod.ext_iff, Ne.symm hp']
      rw [h0, mul_zero])]
    rw [tsum_eq_single cs (fun cs' hcs' => by simp [Prod.ext_iff, Ne.symm hcs'])]
    simp only [hcs, ↓reduceIte, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [ENNReal.mul_inv (Or.inl (by positivity : (2 ^ 42 : ENNReal) ≠ 0)) (Or.inl (by finiteness : (2 ^ 42 : ENNReal) ≠ ⊤))]
  unfold coverageDensity
  rw [probEvent_eq_tsum_indicator, probEvent_eq_tsum_indicator]
  have hu256 : ∀ a : BitVec 256, Pr[= a | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = ((2 ^ 256 : Nat) : ENNReal)⁻¹ := by
    intro a; rw [probOutput_uniformSample, card_bitVec_any 256]
  simp_rw [hu256, hsample]
  rw [← Equiv.tsum_eq splitHMsg.symm]
  have hiff : ∀ x : BitVec 14 × RawDigest × BitVec 70,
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
  have htsum1 : (∑' x : BitVec 14 × RawDigest × BitVec 70,
      Set.indicator {a | hMsgCovered history a} (fun _ => ((2 ^ 256 : Nat) : ENNReal)⁻¹) (splitHMsg.symm x)) =
      ∑' gd : GoodDigest,
        Set.indicator {gd | wctDigestCovered history gd} (fun _ => (2 ^ 70 : ENNReal) * ((2 ^ 256 : Nat) : ENNReal)⁻¹) gd := by
    rw [ENNReal.tsum_prod', tsum_eq_single (0 : BitVec 14)]
    · rw [ENNReal.tsum_prod']
      let H : RawDigest → ENNReal := fun rd =>
        ∑' rest : BitVec 70,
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
      rw [show (∑' rd : RawDigest, ∑' rest : BitVec 70,
          Set.indicator {a | hMsgCovered history a} (fun _ => ((2 ^ 256 : Nat) : ENNReal)⁻¹)
            (splitHMsg.symm (0, rd, rest))) = ∑' rd : RawDigest, H rd from rfl, hrange]
      apply tsum_congr; intro gd
      dsimp only [H]
      by_cases hcov : wctDigestCovered history gd
      · rw [Set.indicator_of_mem (show gd ∈ {gd | wctDigestCovered history gd} from hcov)]
        have hall : ∀ rest : BitVec 70,
            Set.indicator {a | hMsgCovered history a} (fun _ => ((2 ^ 256 : Nat) : ENNReal)⁻¹)
              (splitHMsg.symm (0, embedGoodDigest gd, rest)) = ((2 ^ 256 : Nat) : ENNReal)⁻¹ := fun rest =>
          Set.indicator_of_mem (s := {a | hMsgCovered history a})
            ((hiff (0, embedGoodDigest gd, rest)).mpr ⟨rfl, gd, rfl, hcov⟩) _
        simp_rw [hall]
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, card_bitVec_any 70, nsmul_eq_mul]
        congr 1; norm_num
      · rw [Set.indicator_of_notMem (show gd ∉ {gd | wctDigestCovered history gd} from hcov)]
        have hnone : ∀ rest : BitVec 70,
            Set.indicator {a | hMsgCovered history a} (fun _ => ((2 ^ 256 : Nat) : ENNReal)⁻¹)
              (splitHMsg.symm (0, embedGoodDigest gd, rest)) = 0 := fun rest =>
          Set.indicator_of_notMem (s := {a | hMsgCovered history a}) (fun hm => by
            obtain ⟨_, gd', hEq, hcov'⟩ := (hiff (0, embedGoodDigest gd, rest)).mp hm
            exact hcov (embedGoodDigest_inj hEq ▸ hcov')) _
        simp_rw [hnone, tsum_zero]
    · intro g hg
      have h0 : ∀ p : RawDigest × BitVec 70,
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
    have hpow : ((2 ^ 256 : Nat) : ENNReal) = (2 ^ 70 : ENNReal) * ((2 ^ 99 : ENNReal) * ((2 ^ 42 : ENNReal) * 512 ^ 5)) := by
      push_cast; norm_num
    rw [hpow, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    rw [div_eq_mul_inv, mul_pow,
        ENNReal.mul_inv (Or.inl (by norm_num : (2 ^ 42 : ENNReal) ≠ 0)) (Or.inl (by finiteness)),
        ENNReal.mul_inv (Or.inl (by norm_num : (512 ^ 5 : ENNReal) ≠ 0)) (Or.inl (by finiteness))]
    calc (2 ^ 99 : ENNReal)⁻¹ * ((2 ^ 42 : ENNReal)⁻¹ * (512 ^ 5 : ENNReal)⁻¹)
        = ((WCT_M : ENNReal) ^ 5 * ((WCT_M : ENNReal) ^ 5)⁻¹) *
            ((2 ^ 99 : ENNReal)⁻¹ * ((2 ^ 42 : ENNReal)⁻¹ * (512 ^ 5 : ENNReal)⁻¹)) := by rw [hM, one_mul]
      _ = (WCT_M : ENNReal) ^ 5 * (2 ^ 99 : ENNReal)⁻¹ *
            ((2 ^ 42 : ENNReal)⁻¹ * ((512 ^ 5 : ENNReal)⁻¹ * ((WCT_M : ENNReal) ^ 5)⁻¹)) := by ring
  · rw [Set.indicator_of_notMem (show gd ∉ {gd | wctDigestCovered history gd} from hcov),
        Set.indicator_of_notMem (show gd ∉ {gd | wctDigestCovered history gd} from hcov), mul_zero]

/-- **Main Occupancy Theorem**: Over `n ≤ 2^40` independent signed `GoodDigest`s, the expected
    per-query coverage probability of a fresh uniform 256-bit `H_msg` answer is at most `49 / 2^135`. -/
theorem expected_coverageDensity_sharp (n : Nat) (hn : n ≤ LIFETIME) :
    expectedValue (sampleTape n) coverageDensity ≤ (49 : ENNReal) / 2 ^ 135 := by
  rw [show coverageDensity = fun h => ((WCT_M : ENNReal) ^ 5 / 2 ^ 99) * Pr[wctDigestCovered h | sampleGoodDigest] from
        funext coverageDensity_eq_div_gate,
      expectedValue_const_mul]
  have hgd :
      expectedValue (sampleTape n) (fun history => Pr[wctDigestCovered history | sampleGoodDigest]) ≤
      ratToENNReal (average (1 / 2 ^ 42) n (fun r => (wctTreeBound r) ^ 5)) := by
    have hrewrite :
        expectedValue (sampleTape n) (fun history => Pr[wctDigestCovered history | sampleGoodDigest]) =
        expectedValue ($ᵗ BitVec 42 : ProbComp (BitVec 42)) (fun pos =>
          expectedValue (sampleTape n) (fun history =>
            Pr[fun t : Fin 5 → Coord =>
              ∀ j : Fin 5, wctCoordCovered ((history.filter (fun h => h.1 = pos)).map (fun h => h.2 j)) (t j)
              | sampleCoords5])) := by
      have h1 : ∀ history, Pr[wctDigestCovered history | sampleGoodDigest] =
          expectedValue ($ᵗ BitVec 42 : ProbComp (BitVec 42)) (fun pos =>
            Pr[fun t : Fin 5 → Coord =>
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
      expectedValue ($ᵗ BitVec 42 : ProbComp (BitVec 42)) (fun pos =>
          expectedValue (sampleTape n) (fun history =>
            Pr[fun t : Fin 5 → Coord =>
              ∀ j : Fin 5, wctCoordCovered ((history.filter (fun h => h.1 = pos)).map (fun h => h.2 j)) (t j)
              | sampleCoords5]))
        ≤ expectedValue ($ᵗ BitVec 42 : ProbComp (BitVec 42)) (fun _ =>
            ratToENNReal (average (1 / 2 ^ 42) n (fun r => (wctTreeBound r) ^ 5))) := by
          apply expectedValue_mono; intro pos
          have h0 := expected_tape_with_prefix pos n 0
          simp only [sampleCoords5List, expectedValue_pure, List.nil_append, List.map_map, Nat.zero_add] at h0
          exact h0
      _ = ratToENNReal (average (1 / 2 ^ 42) n (fun r => (wctTreeBound r) ^ 5)) :=
          expectedValue_const' _ _
  calc
    ((WCT_M : ENNReal) ^ 5 / 2 ^ 99) * expectedValue (sampleTape n) (fun history => Pr[wctDigestCovered history | sampleGoodDigest])
      ≤ ((WCT_M : ENNReal) ^ 5 / 2 ^ 99) * ratToENNReal (average (1 / 2 ^ 42) n (fun r => (wctTreeBound r) ^ 5)) :=
        mul_le_mul' le_rfl hgd
    _ = ratToENNReal (((WCT_M : ℚ) ^ 5 / 2 ^ 99) * average (1 / 2 ^ 42) n (fun r => (wctTreeBound r) ^ 5)) := by
        rw [ratToENNReal_mul (by unfold WCT_M; positivity)]
        congr 1
        rw [show ((WCT_M : ℚ) ^ 5 / 2 ^ 99) = ((WCT_M ^ 5 : Nat) : ℚ) / ((2 ^ 99 : Nat) : ℚ) by push_cast; rfl,
            ratToENNReal_div_nat _ _ (by positivity)]
        push_cast; norm_num
    _ ≤ ratToENNReal (49 / 2 ^ 135) := ratToENNReal_mono (wct_occupancy_rat_le n hn)
    _ = (49 : ENNReal) / 2 ^ 135 := by
        rw [show (49 / 2 ^ 135 : ℚ) = ((49 : Nat) : ℚ) / ((2 ^ 135 : Nat) : ℚ) by push_cast; norm_num,
            ratToENNReal_div_nat _ _ (by positivity)]
        norm_num

theorem expected_coverageDensity_le (n : Nat) (hn : n ≤ LIFETIME) :
    expectedValue (sampleTape n) coverageDensity ≤ (1 : ENNReal)/2^129 := by
  refine (expected_coverageDensity_sharp n hn).trans ?_
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_div]

end ShrincsGolfCandidate.Wct5.Security.WctOccupancy

#print axioms ShrincsGolfCandidate.Wct5.Security.WctOccupancy.wct_occupancy_rat_le
#print axioms ShrincsGolfCandidate.Wct5.Security.WctOccupancy.expected_coverageDensity_le

