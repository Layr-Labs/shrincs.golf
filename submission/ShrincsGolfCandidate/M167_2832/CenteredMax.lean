import ShrincsGolfCandidate.M167_2832.TruncMaxForm

namespace ShrincsGolfCandidate.M167_2832.CenteredMax

open OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832.VarDecomp
open scoped ENNReal

private theorem max_quadratic_real (c t x : ℝ) :
    (4 * t) * max c x + (2 * c) * x ≤ x ^ 2 + (2 * t) * x + (c + t) ^ 2 := by
  by_cases h : c ≤ x
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (x - c - t)]
  · rw [max_eq_left (le_of_not_ge h)]
    nlinarith [sq_nonneg (x - c + t)]

private theorem ofReal_max (a b : ℝ) :
    ENNReal.ofReal (max a b) = max (ENNReal.ofReal a) (ENNReal.ofReal b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (ENNReal.ofReal_le_ofReal h)]
  · rw [max_eq_left h, max_eq_left (ENNReal.ofReal_le_ofReal h)]

theorem expected_max_centered {α : Type} (d : ProbComp α) (f : α → ℝ≥0∞)
    {c t m u v : ℝ} (hc : 0 ≤ c) (ht : 0 < t) (hm : 0 ≤ m) (hmu : m ≤ u) (hv : 0 ≤ v)
    (hf : ∀ x, f x ≠ ⊤)
    (hmean : expectedValue d f = ENNReal.ofReal m)
    (hvar : expectedValue d (fun x => f x ^ 2) ≤ ENNReal.ofReal (m ^ 2 + v)) :
    expectedValue d (fun x => max (ENNReal.ofReal c) (f x)) ≤
      ENNReal.ofReal ((c + u) / 2 + t / 4 + ((c - u) ^ 2 + v) / (4 * t)) := by
  have hu : 0 ≤ u := le_trans hm hmu
  let shift : ℝ := u - m
  have hs : 0 ≤ shift := sub_nonneg.mpr hmu
  let z : α → ℝ≥0∞ := fun x => f x + ENNReal.ofReal shift
  have hz : ∀ x, z x ≠ ⊤ := fun x => ENNReal.add_ne_top.mpr ⟨hf x, ENNReal.ofReal_ne_top⟩
  have uz : expectedValue d z = ENNReal.ofReal u := by
    change expectedValue d (fun x => f x + ENNReal.ofReal shift) = _
    rw [expectedValue_add, hmean, ev_const', ← ENNReal.ofReal_add hm hs]
    congr 1
    dsimp [shift]
    ring
  have hzsq : (fun x => z x ^ 2) = fun x => f x ^ 2 +
      ENNReal.ofReal (2 * shift) * f x + ENNReal.ofReal (shift ^ 2) := by
    funext x
    have h2 : ENNReal.ofReal (2 * shift) = 2 * ENNReal.ofReal shift := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    rw [h2, ENNReal.ofReal_pow hs]
    dsimp [z]
    ring
  have zv : expectedValue d (fun x => z x ^ 2) ≤ ENNReal.ofReal (u ^ 2 + v) := by
    rw [hzsq, expectedValue_add, expectedValue_add, ev_const_mul, ev_const', hmean]
    refine (add_le_add (add_le_add hvar le_rfl) le_rfl).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [shift]
    nlinarith
  let a : ℝ≥0∞ := ENNReal.ofReal (4 * t)
  let b : ℝ≥0∞ := ENNReal.ofReal (2 * c)
  let e : ℝ≥0∞ := ENNReal.ofReal (2 * t)
  let q : ℝ≥0∞ := ENNReal.ofReal ((c + t) ^ 2)
  have hpoint : ∀ x, a * max (ENNReal.ofReal c) (z x) + b * z x ≤ z x ^ 2 + e * z x + q := by
    intro x
    have eqz : z x = ENNReal.ofReal (z x).toReal := (ENNReal.ofReal_toReal (hz x)).symm
    rw [eqz]
    dsimp [a, b, e, q]
    rw [← ofReal_max, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (max_quadratic_real c t (z x).toReal)
  have h := expectedValue_mono d hpoint
  rw [expectedValue_add, ev_const_mul, ev_const_mul, uz,
      expectedValue_add, expectedValue_add, ev_const_mul, ev_const', uz] at h
  have hsmooth := h.trans (add_le_add (add_le_add zv le_rfl) le_rfl)
  let emax := expectedValue d (fun x => max (ENNReal.ofReal c) (z x))
  have ha0 : a ≠ 0 := by
    dsimp [a]
    exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have htop : emax ≠ ⊤ := by
    intro ht'
    change a * emax + b * ENNReal.ofReal u ≤ _ at hsmooth
    rw [ht', ENNReal.mul_top ha0, top_add] at hsmooth
    exact (by finiteness : ENNReal.ofReal (u ^ 2 + v) + e * ENNReal.ofReal u + q ≠ ⊤) (top_unique hsmooth)
  have hnumeric : (4 * t) * emax.toReal + (2 * c) * u ≤
      (u ^ 2 + v) + (2 * t) * u + (c + t) ^ 2 := by
    change a * emax + b * ENNReal.ofReal u ≤ _ at hsmooth
    have lifted := (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mpr hsmooth
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul] at lifted
    simpa only [a, b, e, q, ENNReal.toReal_ofReal, hu, show 0 ≤ 4 * t by positivity,
      show 0 ≤ 2 * t by positivity, show 0 ≤ 2 * c by positivity,
      show 0 ≤ u ^ 2 + v by positivity, show 0 ≤ (c+t)^2 by positivity] using lifted
  have hmono : expectedValue d (fun x => max (ENNReal.ofReal c) (f x)) ≤ emax := by
    apply expectedValue_mono
    intro x
    exact max_le_max le_rfl (show f x ≤ z x from le_self_add)
  refine hmono.trans ?_
  rw [← ENNReal.ofReal_toReal htop]
  apply ENNReal.ofReal_le_ofReal
  have hden : 0 < 4 * t := by positivity
  have hdiv : ((c - u)^2 + v) / (4*t) * (4*t) = (c-u)^2+v :=
    div_mul_cancel₀ _ hden.ne'
  apply le_of_mul_le_mul_right _ hden
  nlinarith

end ShrincsGolfCandidate.M167_2832.CenteredMax
