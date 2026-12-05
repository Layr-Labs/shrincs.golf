import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-!
# FABLE-T1 · Max-form bound `E[max(c, Y)] ≤ (c + μ + √(V + (c − μ)²)) / 2`

Standalone (Mathlib only).  For a real random variable `Y` on a finite probability space with
`E[Y] ≤ μ` and `Var(Y) ≤ V`:

    E[max(c, Y)] ≤ (c + μ + √(V + (c − μ)²)) / 2.                      (`expect_max_le`)

Proof: `max(c, y) = (c + y + |y − c|) / 2`, `E|Y − c| ≤ √E[(Y − c)²] = √(Var Y + (E Y − c)²)`, and
`m ↦ m + √(V + (m − c)²)` is non-decreasing in `m` and in `V` (`mean_add_sqrt_mono`), so the true
mean / variance may be replaced by their certified upper bounds.

No sign, boundedness or `ρ ≥ 1` hypothesis is needed.  The brief's second-moment form
(`E[Y²] ≤ ρ μ²`) is the corollary `expect_max_le_of_second_moment` (`Var Y ≤ E[Y²]`).

The exact rational check of `wave_e_redteam/wel_mf.py` (`maxform_allow`, lower-rounded `isqrt`) is
mirrored by `maxformAllow`; `maxformAllow_sound` and `maxform_certificate` show that any
`μ ≤ maxformAllow U c h ρ` satisfies the forge clause `h + E[max(c, Y)] ≤ 4·U`.
-/

namespace ShrincsGolfCandidate.Fable.T1.MaxFormBound

open Finset

/-! ### 1. Pure real inequalities -/

theorem max_eq_half_add_abs (c y : ℝ) : max c y = (c + y + |y - c|) / 2 := by
  rcases le_total c y with h | h
  · rw [max_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring

/-- The max-form envelope `m + √(V + (m − c)²)` is monotone in the mean and in the variance bound. -/
theorem mean_add_sqrt_mono {m μ V V' c : ℝ} (hm : m ≤ μ) (hV : V ≤ V') (hV' : 0 ≤ V') :
    m + √(V + (m - c) ^ 2) ≤ μ + √(V' + (μ - c) ^ 2) := by
  have hBsq : √(V' + (μ - c) ^ 2) ^ 2 = V' + (μ - c) ^ 2 := Real.sq_sqrt (by positivity)
  have hBabs : |μ - c| ≤ √(V' + (μ - c) ^ 2) := Real.abs_le_sqrt (by linarith)
  have hB1 : -(μ - c) ≤ √(V' + (μ - c) ^ 2) := (neg_le_abs _).trans hBabs
  have hB0 : 0 ≤ √(V' + (μ - c) ^ 2) := Real.sqrt_nonneg _
  have key : √(V + (m - c) ^ 2) ≤ √(V' + (μ - c) ^ 2) + (μ - m) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr hm)
      (by linarith : (0 : ℝ) ≤ √(V' + (μ - c) ^ 2) + (μ - c))]
  linarith

/-- The max-form constraint in polynomial (square-root free) form:
`ρ μ² + 4 (a − c) μ ≤ 4 a (a − c)` implies `(c + μ + √(ρ μ² + (c − μ)²)) / 2 ≤ a`. -/
theorem maxForm_le_of_quadratic {a c μ ρ : ℝ} (hc : 0 ≤ c) (hca : c ≤ a) (hρ : 0 < ρ)
    (hq : ρ * μ ^ 2 + 4 * (a - c) * μ ≤ 4 * a * (a - c)) :
    (c + μ + √(ρ * μ ^ 2 + (c - μ) ^ 2)) / 2 ≤ a := by
  have hX : 0 ≤ 2 * a - c - μ := by
    by_contra hneg
    have h1 : a < μ := by linarith
    have h2 : 0 ≤ (a - c) * (μ - a) := mul_nonneg (by linarith) (by linarith)
    have h3 : 0 < ρ * μ ^ 2 := mul_pos hρ (pow_pos (by linarith) 2)
    nlinarith
  have hs : √(ρ * μ ^ 2 + (c - μ) ^ 2) ≤ 2 * a - c - μ := by
    rw [Real.sqrt_le_iff]
    exact ⟨hX, by nlinarith⟩
  linarith

/-! ### 2. Finite probability spaces -/

variable {Ω : Type*} [Fintype Ω]

/-- `E_w[Y] = ∑ ω, w ω · Y ω` for a weight function `w` on a finite type. -/
def expect (w : Ω → ℝ) (Y : Ω → ℝ) : ℝ := ∑ ω, w ω * Y ω

theorem expect_sq_sub (w : Ω → ℝ) (hw1 : ∑ ω, w ω = 1) (g : Ω → ℝ) (t : ℝ) :
    (expect w fun ω => (g ω - t) ^ 2) = (expect w fun ω => g ω ^ 2) - 2 * t * expect w g + t ^ 2 := by
  have h : (expect w fun ω => (g ω - t) ^ 2)
      = (expect w fun ω => g ω ^ 2) - 2 * t * expect w g + t ^ 2 * ∑ ω, w ω := by
    simp only [expect]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  rw [h, hw1, mul_one]

theorem expect_sq_sub_nonneg (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (g : Ω → ℝ) (t : ℝ) :
    0 ≤ expect w fun ω => (g ω - t) ^ 2 :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hw ω) (sq_nonneg _)

/-- The variance `E[Y²] − E[Y]²` is non-negative. -/
theorem variance_nonneg (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (Y : Ω → ℝ) :
    0 ≤ (expect w fun ω => Y ω ^ 2) - expect w Y ^ 2 := by
  have h0 := expect_sq_sub_nonneg w hw Y (expect w Y)
  rw [expect_sq_sub w hw1] at h0
  nlinarith

/-- `E|Z| ≤ √E[Z²]` (Cauchy–Schwarz / Jensen on a finite probability space). -/
theorem expect_abs_le_sqrt (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (Z : Ω → ℝ) :
    (expect w fun ω => |Z ω|) ≤ √(expect w fun ω => Z ω ^ 2) := by
  have h0 := expect_sq_sub_nonneg w hw (fun ω => |Z ω|) (expect w fun ω => |Z ω|)
  rw [expect_sq_sub w hw1] at h0
  have habs : (expect w fun ω => |Z ω| ^ 2) = expect w fun ω => Z ω ^ 2 := by
    simp only [sq_abs]
  rw [habs] at h0
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))

/-- **Max-form bound.**  On a finite probability space, `E[Y] ≤ μ` and `Var(Y) ≤ V` give
`E[max(c, Y)] ≤ (c + μ + √(V + (c − μ)²)) / 2`. -/
theorem expect_max_le (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (Y : Ω → ℝ)
    {c μ V : ℝ} (hμ : expect w Y ≤ μ)
    (hV : (expect w fun ω => Y ω ^ 2) - expect w Y ^ 2 ≤ V) :
    (expect w fun ω => max c (Y ω)) ≤ (c + μ + √(V + (c - μ) ^ 2)) / 2 := by
  set m := expect w Y with hm
  have hsplit : (expect w fun ω => max c (Y ω))
      = (c + m + expect w fun ω => |Y ω - c|) / 2 := by
    have h : (expect w fun ω => max c (Y ω))
        = (c * ∑ ω, w ω + expect w Y + expect w fun ω => |Y ω - c|) / 2 := by
      simp only [expect]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun ω _ => by rw [max_eq_half_add_abs]; ring
    rw [h, hw1, mul_one]
  have habs := expect_abs_le_sqrt w hw hw1 fun ω => Y ω - c
  have hsq : (expect w fun ω => (Y ω - c) ^ 2)
      = ((expect w fun ω => Y ω ^ 2) - m ^ 2) + (m - c) ^ 2 := by
    rw [expect_sq_sub w hw1]; ring
  rw [hsq] at habs
  have hmono := mean_add_sqrt_mono (c := c) hμ hV ((variance_nonneg w hw hw1 Y).trans hV)
  rw [hsplit, show (c - μ) ^ 2 = (μ - c) ^ 2 by ring]
  linarith

/-- The brief's form: `E[Y] ≤ μ` and `E[Y²] ≤ ρ μ²` give
`E[max(c, Y)] ≤ (c + μ + √(ρ μ² + (c − μ)²)) / 2`. -/
theorem expect_max_le_of_second_moment (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (Y : Ω → ℝ) {c μ ρ : ℝ} (hμ : expect w Y ≤ μ)
    (h2 : (expect w fun ω => Y ω ^ 2) ≤ ρ * μ ^ 2) :
    (expect w fun ω => max c (Y ω)) ≤ (c + μ + √(ρ * μ ^ 2 + (c - μ) ^ 2)) / 2 :=
  expect_max_le w hw hw1 Y hμ (by nlinarith [sq_nonneg (expect w Y)])

/-! ### 3. The exact rational check of `wel_mf.py` -/

/-- `isqrt_frac_lo(X, K) = isqrt(⌊X · 2^(2K)⌋) / 2^K`: a lower-rounded square root in `ℚ`. -/
def isqrtFracLo (X : ℚ) (K : ℕ := 96) : ℚ := (Nat.sqrt ⌊X * 2 ^ (2 * K)⌋.toNat : ℚ) / 2 ^ K

theorem isqrtFracLo_nonneg (X : ℚ) (K : ℕ) : 0 ≤ isqrtFracLo X K := by
  unfold isqrtFracLo; positivity

theorem isqrtFracLo_sq_le {X : ℚ} (hX : 0 ≤ X) (K : ℕ) : isqrtFracLo X K ^ 2 ≤ X := by
  unfold isqrtFracLo
  have hfl : (0 : ℤ) ≤ ⌊X * 2 ^ (2 * K)⌋ := Int.floor_nonneg.mpr (by positivity)
  have h1 : ((Nat.sqrt ⌊X * 2 ^ (2 * K)⌋.toNat : ℕ) : ℚ) ^ 2 ≤ X * 2 ^ (2 * K) := by
    have hn : (Nat.sqrt ⌊X * 2 ^ (2 * K)⌋.toNat) ^ 2 ≤ ⌊X * 2 ^ (2 * K)⌋.toNat := Nat.sqrt_le' _
    have hq : (((Nat.sqrt ⌊X * 2 ^ (2 * K)⌋.toNat) ^ 2 : ℕ) : ℚ) ≤ (⌊X * 2 ^ (2 * K)⌋.toNat : ℚ) := by
      exact_mod_cast hn
    have hz : ((⌊X * 2 ^ (2 * K)⌋.toNat : ℕ) : ℚ) = ((⌊X * 2 ^ (2 * K)⌋ : ℤ) : ℚ) := by
      have := Int.toNat_of_nonneg hfl
      exact_mod_cast this
    have hfloor : ((⌊X * 2 ^ (2 * K)⌋ : ℤ) : ℚ) ≤ X * 2 ^ (2 * K) := Int.floor_le _
    push_cast at hq
    linarith
  have hpow : ((2 : ℚ) ^ K) ^ 2 = 2 ^ (2 * K) := by rw [← pow_mul, mul_comm]
  rw [div_pow, hpow, div_le_iff₀ (by positivity)]
  exact h1

/-- Mirror of `wel_mf.maxform_allow(c, h, rho)` with unit `U` (`U = 2^-129` in the evaluator):
the lower-rounded largest `μ` with `h + (c + μ + √(ρ μ² + (c − μ)²)) / 2 ≤ 4U`. -/
def maxformAllow (U c h ρ : ℚ) : ℚ :=
  if 4 * U - h - c ≤ 0 then 0
  else
    max 0 ((2 / ρ) * (-((4 * U - h - c) / U)
      + isqrtFracLo (((4 * U - h - c) / U) * ((4 * U - h - c) / U)
          + ρ * ((4 * U - h) / U) * ((4 * U - h - c) / U)))) * U

/-- Any `0 ≤ μ ≤ maxformAllow U c h ρ` satisfies the polynomial max-form constraint. -/
theorem maxformAllow_quadratic {U c h ρ μ : ℚ} (hU : 0 < U) (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hs : c + h ≤ 4 * U) (hμ0 : 0 ≤ μ) (hμ : μ ≤ maxformAllow U c h ρ) :
    ρ * μ ^ 2 + 4 * (4 * U - h - c) * μ ≤ 4 * (4 * U - h) * (4 * U - h - c) := by
  unfold maxformAllow at hμ
  have ha0 : 0 ≤ 4 * U - h := by linarith
  split_ifs at hμ with hs0
  · have hμz : μ = 0 := le_antisymm hμ hμ0
    have hsz : 4 * U - h - c = 0 := by linarith
    rw [hμz, hsz]; simp
  · replace hs0 := not_le.mp hs0
    set s := (4 * U - h - c) / U with hsdef
    set a := (4 * U - h) / U with hadef
    set r := isqrtFracLo (s * s + ρ * a * s) with hrdef
    have hs1 : 0 < s := div_pos hs0 hU
    have ha1 : 0 ≤ a := div_nonneg ha0 hU.le
    have hr0 : 0 ≤ r := isqrtFracLo_nonneg _ _
    have hr2 : r ^ 2 ≤ s * s + ρ * a * s :=
      isqrtFracLo_sq_le (by positivity) _
    -- scaled variables
    have hsU : 4 * U - h - c = s * U := by rw [hsdef]; field_simp
    have haU : 4 * U - h = a * U := by rw [hadef]; field_simp
    obtain ⟨ν, hν0, hνle, hνμ⟩ : ∃ ν : ℚ, 0 ≤ ν ∧ ν ≤ max 0 ((2 / ρ) * (-s + r)) ∧ μ = ν * U := by
      refine ⟨μ / U, div_nonneg hμ0 hU.le, ?_, by field_simp⟩
      rw [div_le_iff₀ hU]; exact hμ
    -- the scaled quadratic `ρ ν² + 4 s ν ≤ 4 a s`
    have hquad : ρ * ν ^ 2 + 4 * s * ν ≤ 4 * a * s := by
      rcases le_total ((2 / ρ) * (-s + r)) 0 with hneg | hpos
      · rw [max_eq_left hneg] at hνle
        have : ν = 0 := le_antisymm hνle hν0
        rw [this]; simp; positivity
      · rw [max_eq_right hpos] at hνle
        set ν0 := (2 / ρ) * (-s + r) with hν0def
        have hmono : ρ * ν ^ 2 + 4 * s * ν ≤ ρ * ν0 ^ 2 + 4 * s * ν0 := by
          nlinarith [mul_nonneg hν0 hρ.le, mul_nonneg hpos hρ.le,
            mul_nonneg (sub_nonneg.mpr hνle) (add_nonneg hν0 hpos)]
        have heq : ρ * ν0 ^ 2 + 4 * s * ν0 = (4 / ρ) * (r ^ 2 - s ^ 2) := by
          rw [hν0def]; field_simp; ring
        have hle : (4 / ρ) * (r ^ 2 - s ^ 2) ≤ 4 * a * s := by
          have h4 : (4 / ρ) * (r ^ 2 - s ^ 2) ≤ (4 / ρ) * (ρ * a * s) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
          have h5 : (4 / ρ) * (ρ * a * s) = 4 * a * s := by field_simp
          linarith
        linarith
    rw [hsU, haU, hνμ]
    have hU2 : 0 ≤ U ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hquad hU2]

/-- Soundness of the evaluator's allowance: `h + (c + μ + √(ρ μ² + (c − μ)²)) / 2 ≤ 4U` for every
`0 ≤ μ ≤ maxformAllow U c h ρ`. -/
theorem maxformAllow_sound {U c h ρ μ : ℚ} (hU : 0 < U) (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hs : c + h ≤ 4 * U) (hμ0 : 0 ≤ μ) (hμ : μ ≤ maxformAllow U c h ρ) :
    (h : ℝ) + ((c : ℝ) + μ + √((ρ : ℝ) * (μ : ℝ) ^ 2 + ((c : ℝ) - μ) ^ 2)) / 2 ≤ 4 * (U : ℝ) := by
  have hq := maxformAllow_quadratic hU hc hρ hs hμ0 hμ
  have hqR : (ρ : ℝ) * (μ : ℝ) ^ 2 + 4 * ((4 * (U : ℝ) - h) - c) * μ
      ≤ 4 * (4 * (U : ℝ) - h) * ((4 * (U : ℝ) - h) - c) := by exact_mod_cast hq
  have hcR : (0 : ℝ) ≤ c := by exact_mod_cast hc
  have hρR : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hsR : (c : ℝ) ≤ 4 * (U : ℝ) - h := by
    have : (c : ℝ) + h ≤ 4 * (U : ℝ) := by exact_mod_cast hs
    linarith
  have := maxForm_le_of_quadratic hcR hsR hρR hqR
  linarith

/-- **Forge clause.**  With `E[Y] ≤ μ`, `Var(Y) ≤ ρ μ²` and `μ ≤ maxformAllow U c h ρ`
(the exact check performed by `wel_mf.py`), `h + E[max(c, Y)] ≤ 4U`. -/
theorem maxform_certificate (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (Y : Ω → ℝ)
    {U c h ρ μ : ℚ} (hU : 0 < U) (hc : 0 ≤ c) (hρ : 0 < ρ) (hs : c + h ≤ 4 * U)
    (hμ0 : 0 ≤ μ) (hallow : μ ≤ maxformAllow U c h ρ)
    (hmean : expect w Y ≤ μ)
    (hvar : (expect w fun ω => Y ω ^ 2) - expect w Y ^ 2 ≤ (ρ : ℝ) * (μ : ℝ) ^ 2) :
    (h : ℝ) + (expect w fun ω => max (c : ℝ) (Y ω)) ≤ 4 * (U : ℝ) := by
  have h1 := expect_max_le w hw hw1 Y (c := (c : ℝ)) hmean hvar
  have h2 := maxformAllow_sound hU hc hρ hs hμ0 hallow
  linarith

end ShrincsGolfCandidate.Fable.T1.MaxFormBound
