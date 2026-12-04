/-
MIX stream: the certified constant is tight.  A lower bound of the same functional.

`Mix/Numeric.lean` proves `expCov cbar (1/128) 4 (1/2^39) (2^40) ≤ EbarNum / 2^176`.  This file proves

    EloNum / 2^176 ≤ expCov cbar (1/128) 4 (1/2^39) (2^40),      EloNum = 18102380465704039995,

so the functional of the certificate (cover exact for `x ≤ 5`, `1` beyond) is known to a relative `1.5e-10`:
the bounding steps of the upper bound cost nothing, and the only way to a smaller constant is a better cover
law.  Consequences at the gate:

* `frozen_price_gt_delta32`: at the frozen `tau = 119,008` the price of THIS cover law is above `31/32`, so
  `delta = 1/32` cannot be proved from `cover(1..5)` and `cover ≤ 1`, whatever the bounding steps;
* `tauDelta32_optimal`: the same already at `tau = 118,585`: the threshold `118,584` of `price_le_delta32`
  is the largest possible for this cover law.

Steps: loads above 40 dropped; `(1 - p)^(N - L) ≥ (1 - p)^N`; `(1 - p)^N ≥ 1 / (41 terms of the binomial
expansion of (1 + 1/(2^39 - 1))^(2^40) + geometric tail)`; sums rounded at `2^-320`; one kernel check.
-/
import ShrincsGolfCandidate.BigRung.Mix.Bound

namespace ShrincsGolfCandidate.BigRung.Mix

open Finset

/-- The tape length `2^40`, kept folded in the terms that the kernel evaluates. -/
def tapeN : ℕ := 2 ^ 40

/-- Numerator of the head term `C(2^40, L) 2^(-39 L) · instCov cbar (1/128) 4 L`. -/
def lowNum (L : ℕ) : ℕ := tapeN.descFactorial L * treeNum L ^ 4

/-- Its denominator. -/
def lowDen (L : ℕ) : ℕ := L.factorial * (2 ^ 39) ^ L * (128 ^ L * covDen) ^ 4

/-- Numerator of the `k`-th term `C(2^40, k) / (2^39 - 1)^k` of the expansion of `(1 + 1/(2^39 - 1))^(2^40)`
(the denominator is `survDen k`). -/
def expNum (k : ℕ) : ℕ := tapeN.descFactorial k

theorem lowDen_pos (L : ℕ) : 0 < lowDen L := by
  unfold lowDen
  have := covDen_pos
  positivity

/-- Numerator of the certified lower bound `EloNum / 2^176 = 2^-112.0271867727`. -/
def EloNum : ℕ := 18102380465704039995

/-- Kernel check: `EloNum / 2^176 · (expansion rounded up + tail) ≤ head rounded down`, denominators cleared. -/
theorem low_cert :
    EloNum * (sumUp scale expNum survDen 41 * (2 ^ 39 - 1) ^ 41 * (41).factorial
        + 2 * tapeN ^ 41 * scale)
      ≤ 2 ^ 176 * sumDn scale lowNum lowDen 41 * (2 ^ 39 - 1) ^ 41 * (41).factorial := by
  decide +kernel

private theorem lo_arith (E Bs s F A m c b : ℕ) (hs : 0 < s) (hF : 0 < F) (hm : 0 < m) (hb : 0 < b)
    (h : E * (Bs * m * F + 2 * c * s) ≤ b * A * m * F) :
    (E : ℚ) / b * ((Bs : ℚ) / s + 2 * ((c : ℚ) / m / F)) ≤ (A : ℚ) / s := by
  have hs' : (0 : ℚ) < s := by exact_mod_cast hs
  have hF' : (0 : ℚ) < F := by exact_mod_cast hF
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have h' : (E : ℚ) * (Bs * m * F + 2 * c * s) ≤ b * A * m * F := by exact_mod_cast h
  have e : (A : ℚ) / s - (E : ℚ) / b * ((Bs : ℚ) / s + 2 * ((c : ℚ) / m / F))
      = (b * A * m * F - E * (Bs * m * F + 2 * c * s)) / (b * s * m * F) := by
    field_simp
  have hpos : (0 : ℚ) < b * s * m * F := by positivity
  have := div_nonneg (sub_nonneg.mpr h') hpos.le
  rw [← e] at this
  linarith

/-- **Lower bound of the certificate's functional.** -/
theorem expCov_cbar_ge :
    (EloNum : ℚ) / 2 ^ 176 ≤ expCov cbar (1 / 128) 4 (1 / 2 ^ 39) (2 ^ 40) := by
  have hq0 : (0 : ℚ) ≤ 1 / 128 := by norm_num
  have hq1 : (1 : ℚ) / 128 ≤ 1 := by norm_num
  have hp0 : (0 : ℚ) ≤ 1 / 2 ^ 39 := by positivity
  have hS : (0 : ℚ) < scale := by exact_mod_cast scale_pos
  have hD : (0 : ℚ) < covDen := by exact_mod_cast covDen_pos
  have hr : ((1 : ℚ) / 2 ^ 39) / (1 - 1 / 2 ^ 39) = 1 / ((2 ^ 39 - 1 : ℕ) : ℚ) := by norm_num
  have hm : ((2 ^ 39 - 1 : ℕ) : ℚ) ≠ 0 := by norm_num
  have hN : (tapeN : ℚ) = 2 ^ 40 := by norm_num [tapeN]
  -- the head, from below
  have h1 := head_le_binomExp (p := 1 / 2 ^ 39) hp0 (by norm_num) (N := tapeN) (L1 := 40)
    (by norm_num [tapeN]) (f := instCov cbar (1 / 128) 4)
    fun L => instCov_nonneg hq0 hq1 cbar_nonneg 4 L
  have hterm : ∀ L, (tapeN.choose L : ℚ) * (1 / 2 ^ 39) ^ L * instCov cbar (1 / 128) 4 L
      = (lowNum L : ℚ) / lowDen L := by
    intro L
    have hk : (L.factorial : ℚ) ≠ 0 := by positivity
    rw [instCov_cbar_eq]
    unfold lowNum lowDen
    rw [Nat.descFactorial_eq_factorial_mul_choose, one_div_pow]
    push_cast
    field_simp
    ring
  have hA : (sumDn scale lowNum lowDen 41 : ℚ) / scale
      ≤ ∑ L ∈ range (40 + 1), (tapeN.choose L : ℚ) * (1 / 2 ^ 39) ^ L * instCov cbar (1 / 128) 4 L := by
    rw [Finset.sum_congr rfl fun L _ => hterm L]
    exact sumDn_le_sum scale lowNum lowDen scale_pos lowDen_pos 41
  -- the survival probability, from below
  have h2 := one_le_survival_mul (p := 1 / 2 ^ 39) hp0 (by norm_num) (n := tapeN) (K := 40)
    (by norm_num [tapeN]) (by rw [hr, hN]; norm_num)
  have hterm2 : ∀ k, (tapeN.choose k : ℚ) * ((1 / 2 ^ 39 : ℚ) / (1 - 1 / 2 ^ 39)) ^ k
      = (expNum k : ℚ) / survDen k := by
    intro k
    have hk : (k.factorial : ℚ) ≠ 0 := by positivity
    rw [hr]
    unfold expNum survDen
    rw [Nat.descFactorial_eq_factorial_mul_choose, one_div_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
    generalize ((2 ^ 39 - 1 : ℕ) : ℚ) = m at hm ⊢
    field_simp
  have hB : ∑ k ∈ range (40 + 1), (tapeN.choose k : ℚ) * ((1 / 2 ^ 39 : ℚ) / (1 - 1 / 2 ^ 39)) ^ k
      ≤ (sumUp scale expNum survDen 41 : ℚ) / scale := by
    rw [Finset.sum_congr rfl fun k _ => hterm2 k]
    exact sum_le_sumUp scale expNum survDen scale_pos survDen_pos 41
  have hR : ((tapeN : ℚ) * ((1 / 2 ^ 39 : ℚ) / (1 - 1 / 2 ^ 39))) ^ (40 + 1) / ((40 + 1).factorial : ℚ)
      = ((tapeN ^ 41 : ℕ) : ℚ) / (((2 ^ 39 - 1) ^ 41 : ℕ) : ℚ) / ((41).factorial : ℚ) := by
    rw [hr, mul_one_div, div_pow, Nat.cast_pow, Nat.cast_pow]
  have key := lo_arith EloNum (sumUp scale expNum survDen 41) scale (41).factorial
    (sumDn scale lowNum lowDen 41) ((2 ^ 39 - 1) ^ 41) (tapeN ^ 41) (2 ^ 176) scale_pos
    (Nat.factorial_pos 41) (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num)) low_cert
  rw [show ((2 ^ 176 : ℕ) : ℚ) = 2 ^ 176 by rw [Nat.cast_pow, Nat.cast_ofNat]] at key
  have hx0 : (0 : ℚ) ≤ (1 - 1 / 2 ^ 39 : ℚ) ^ tapeN := pow_nonneg (by norm_num) tapeN
  have hE0 : (0 : ℚ) ≤ (EloNum : ℚ) / 2 ^ 176 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  rw [hR] at h2
  have h3 : (1 : ℚ) ≤ (1 - 1 / 2 ^ 39 : ℚ) ^ tapeN
      * ((sumUp scale expNum survDen 41 : ℚ) / scale
        + 2 * (((tapeN ^ 41 : ℕ) : ℚ) / (((2 ^ 39 - 1) ^ 41 : ℕ) : ℚ) / ((41).factorial : ℚ))) :=
    h2.trans (mul_le_mul_of_nonneg_left (add_le_add hB (le_refl _)) hx0)
  have e1 := mul_le_mul_of_nonneg_left h3 hE0
  rw [mul_one, mul_left_comm] at e1
  have e3 := mul_le_mul_of_nonneg_left key hx0
  have e4 := mul_le_mul_of_nonneg_left hA hx0
  exact e1.trans (e3.trans (e4.trans h1))

/-- At the frozen gate the price of the certificate's cover law is above `31/32`: `delta = 1/32` cannot be
derived from `cover(1..5)` and `cover ≤ 1` beyond. -/
theorem frozen_price_gt_delta32 :
    31 / 32 < 2 ^ 128 * gate tauFrozen * expCov cbar (1 / 128) 4 (1 / 2 ^ 39) (2 ^ 40) :=
  lt_of_lt_of_le (by norm_num [gate, cardC, EloNum, tauFrozen])
    (mul_le_mul_of_nonneg_left expCov_cbar_ge (mul_nonneg (by positivity) (gate_nonneg _)))

/-- `118,584` is the largest gate threshold with `delta = 1/32` for this cover law. -/
theorem tauDelta32_optimal :
    31 / 32 < 2 ^ 128 * gate (tauDelta32 + 1) * expCov cbar (1 / 128) 4 (1 / 2 ^ 39) (2 ^ 40) :=
  lt_of_lt_of_le (by norm_num [gate, cardC, EloNum, tauDelta32])
    (mul_le_mul_of_nonneg_left expCov_cbar_ge (mul_nonneg (by positivity) (gate_nonneg _)))

end ShrincsGolfCandidate.BigRung.Mix
