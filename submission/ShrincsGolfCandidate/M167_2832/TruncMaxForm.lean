import ShrincsGolfCandidate.M167_2832.VarDecomp
import ShrincsGolfCandidate.M167_2832.Params

/-!
# `M167_2832` Truncated `λ = 0` Pure-Quadratic Max-Form & Support-Bounded `avg2` (`TruncMaxForm.lean`)

Standalone zero-`Occ*`/zero-`Budgets*` mathematical engine for the Path B `S = 2,825 B`
truncated quadratic Max-Form closure:
1. Pointwise & expectation `λ = 0` quadratic max-form (`max c (yLo + yHi) ≤ c + yLo^2 / (4*c) + yHi`).
2. `covDen` additive splitting (`covDen_le_add`) and cons-monotonicity (`cover1R_mono_of_cons`).
3. Support-bounded non-monotone `avg2` bound (`avg2_le_weighted_mul`, `avg2_le_of_support_le`)
   and `secondMoment_covDen_trunc_le`:
   for any `cov` supported on `l.length ≤ K`,
   `E[covDen²] ≤ ((1 - 1/|Pos|)⁻¹)^(2K-1) · E[covDen]² + (1/|Pos|) · E[pairCoverR]`.
4. Exact binomial PMF comparison lemmas (`binom_term_mono_of_le_div` with factor `1` for `n·p₂ ≤ k`,
   and `binom_term_le_ratio` for `M_PR ≤ m ≤ HT_INST` with factor `1014 / 1000`).
-/

namespace ShrincsGolfCandidate.M167_2832.TruncMaxForm

open OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.VarDecomp
open ShrincsGolfCandidate.Fable.T1.NegAssoc (avg avg2 avg_mono_fn)
open scoped BigOperators ENNReal

set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

/-! ### 1. Pointwise & Expectation `λ = 0` Pure-Quadratic Max-Form -/

theorem max_add_le_quad_real {c yLo yHi : ℝ} (hc : 0 < c) (_hyLo : 0 ≤ yLo) (hyHi : 0 ≤ yHi) :
    max c (yLo + yHi) ≤ c + yLo ^ 2 / (4 * c) + yHi := by
  have hquad : max c yLo ≤ c + yLo ^ 2 / (4 * c) := by
    apply max_le
    · have hnn : 0 ≤ yLo ^ 2 / (4 * c) := by positivity
      linarith
    · have h4c : 0 < 4 * c := by linarith
      have hsq : 0 ≤ (yLo - 2 * c) ^ 2 := sq_nonneg _
      have hmul : yLo * (4 * c) ≤ (c + yLo ^ 2 / (4 * c)) * (4 * c) := by
        have hdiv : yLo ^ 2 / (4 * c) * (4 * c) = yLo ^ 2 := div_mul_cancel₀ _ h4c.ne'
        nlinarith
      exact le_of_mul_le_mul_right hmul h4c
  have h1 : max c (yLo + yHi) ≤ max c yLo + yHi := by
    apply max_le
    · exact le_trans (le_max_left c yLo) (le_add_of_nonneg_right hyHi)
    · exact add_le_add (le_max_right c yLo) le_rfl
  linarith

theorem max_add_le_quad_ennreal {c yLo yHi : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤) :
    max c (yLo + yHi) ≤ c + yLo ^ 2 / (4 * c) + yHi := by
  rcases eq_or_ne yLo ⊤ with rfl | hLo
  · have h4ct : (4 : ℝ≥0∞) * c ≠ ⊤ := ENNReal.mul_ne_top (by simp) hct
    have htop : (⊤ : ℝ≥0∞) ^ 2 / (4 * c) = ⊤ := by
      rw [show (⊤ : ℝ≥0∞) ^ 2 = ⊤ by simp, ENNReal.top_div_of_ne_top h4ct]
    rw [htop]; simp
  · rcases eq_or_ne yHi ⊤ with rfl | hHi
    · simp
    · set cR := c.toReal
      set aR := yLo.toReal
      set bR := yHi.toReal
      have hcR_pos : 0 < cR := ENNReal.toReal_pos hc0 hct
      have haR_nn : 0 ≤ aR := ENNReal.toReal_nonneg
      have hbR_nn : 0 ≤ bR := ENNReal.toReal_nonneg
      have hc_eq : c = ENNReal.ofReal cR := (ENNReal.ofReal_toReal hct).symm
      have ha_eq : yLo = ENNReal.ofReal aR := (ENNReal.ofReal_toReal hLo).symm
      have hb_eq : yHi = ENNReal.ofReal bR := (ENNReal.ofReal_toReal hHi).symm
      rw [hc_eq, ha_eq, hb_eq, ← ENNReal.ofReal_add haR_nn hbR_nn,
        ← ENNReal.ofReal_pow haR_nn,
        show (4 : ℝ≥0∞) * ENNReal.ofReal cR = ENNReal.ofReal (4 * cR) by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < 4 * cR),
        ← ENNReal.ofReal_add hcR_pos.le (by positivity),
        ← ENNReal.ofReal_add (by positivity) hbR_nn]
      have hmax : max (ENNReal.ofReal cR) (ENNReal.ofReal (aR + bR)) = ENNReal.ofReal (max cR (aR + bR)) := by
        rcases le_total cR (aR + bR) with h | h
        · rw [max_eq_right h, max_eq_right (ENNReal.ofReal_le_ofReal h)]
        · rw [max_eq_left h, max_eq_left (ENNReal.ofReal_le_ofReal h)]
      rw [hmax]
      exact ENNReal.ofReal_le_ofReal (max_add_le_quad_real hcR_pos haR_nn hbR_nn)

theorem ev_max_le_quad_ofReal {α : Type} (mx : ProbComp α)
    {cR aR m2LoR muHiR : ℝ} (hc : 0 < cR) (ha : 0 ≤ aR) (hm2 : 0 ≤ m2LoR) (hhi : 0 ≤ muHiR)
    (f fLo fHi : α → ℝ≥0∞)
    (hsplit : ∀ x, f x ≤ fLo x + fHi x)
    (hLo2 : expectedValue mx (fun x => fLo x ^ 2) ≤ ENNReal.ofReal m2LoR)
    (hHi : expectedValue mx fHi ≤ ENNReal.ofReal muHiR) :
    expectedValue mx (fun x => max (ENNReal.ofReal cR) (ENNReal.ofReal aR * f x)) ≤
      ENNReal.ofReal (cR + aR ^ 2 / (4 * cR) * m2LoR + aR * muHiR) := by
  have hc0 : ENNReal.ofReal cR ≠ 0 := by
    intro h; exact hc.not_ge (ENNReal.ofReal_eq_zero.mp h)
  have hct : ENNReal.ofReal cR ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcoeff : (ENNReal.ofReal aR) ^ 2 / (4 * ENNReal.ofReal cR) = ENNReal.ofReal (aR ^ 2 / (4 * cR)) := by
    rw [← ENNReal.ofReal_pow ha,
      show (4 : ℝ≥0∞) * ENNReal.ofReal cR = ENNReal.ofReal (4 * cR) by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < 4 * cR)]
  have hpt : ∀ x, max (ENNReal.ofReal cR) (ENNReal.ofReal aR * f x) ≤
      ENNReal.ofReal cR + ENNReal.ofReal (aR ^ 2 / (4 * cR)) * fLo x ^ 2 + ENNReal.ofReal aR * fHi x := by
    intro x
    have h1 : ENNReal.ofReal aR * f x ≤ ENNReal.ofReal aR * fLo x + ENNReal.ofReal aR * fHi x := by
      rw [← mul_add]; exact mul_le_mul' le_rfl (hsplit x)
    refine (max_le_max_left _ h1).trans ?_
    refine (max_add_le_quad_ennreal hc0 hct).trans (le_of_eq ?_)
    rw [mul_pow, ENNReal.mul_div_right_comm, hcoeff]
  calc expectedValue mx (fun x => max (ENNReal.ofReal cR) (ENNReal.ofReal aR * f x))
      ≤ expectedValue mx (fun x =>
          ENNReal.ofReal cR + ENNReal.ofReal (aR ^ 2 / (4 * cR)) * fLo x ^ 2 + ENNReal.ofReal aR * fHi x) :=
        expectedValue_mono mx hpt
    _ = ENNReal.ofReal cR + ENNReal.ofReal (aR ^ 2 / (4 * cR)) * expectedValue mx (fun x => fLo x ^ 2) +
          ENNReal.ofReal aR * expectedValue mx fHi := by
        rw [expectedValue_add, expectedValue_add, ev_const', ev_const_mul, ev_const_mul]
    _ ≤ ENNReal.ofReal cR + ENNReal.ofReal (aR ^ 2 / (4 * cR)) * ENNReal.ofReal m2LoR +
          ENNReal.ofReal aR * ENNReal.ofReal muHiR := by
        gcongr
    _ = ENNReal.ofReal (cR + aR ^ 2 / (4 * cR) * m2LoR + aR * muHiR) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul ha,
          ← ENNReal.ofReal_add hc.le (by positivity),
          ← ENNReal.ofReal_add (by positivity) (mul_nonneg ha hhi)]

/-! ### 1b. Zero-`sqrt` Shifted Cantelli Max-Form (`ev_max_le_cantelli_ofReal`) -/

theorem max_add_le_shifted_real {c t yLo yHi : ℝ} (ht : t < c) (hyHi : 0 ≤ yHi) :
    max c (yLo + yHi) ≤ c + (yLo - t) ^ 2 / (4 * (c - t)) + yHi := by
  have h4 : 0 < 4 * (c - t) := by linarith
  have hquad : max c yLo ≤ c + (yLo - t) ^ 2 / (4 * (c - t)) := by
    apply max_le
    · have hnn : 0 ≤ (yLo - t) ^ 2 / (4 * (c - t)) := by positivity
      linarith
    · have hsq : 0 ≤ (yLo - (2 * c - t)) ^ 2 := sq_nonneg _
      have hmul : yLo * (4 * (c - t)) ≤ (c + (yLo - t) ^ 2 / (4 * (c - t))) * (4 * (c - t)) := by
        have hdiv : (yLo - t) ^ 2 / (4 * (c - t)) * (4 * (c - t)) = (yLo - t) ^ 2 :=
          div_mul_cancel₀ _ h4.ne'
        nlinarith
      exact le_of_mul_le_mul_right hmul h4
  have h1 : max c (yLo + yHi) ≤ max c yLo + yHi := by
    apply max_le
    · exact le_trans (le_max_left c yLo) (le_add_of_nonneg_right hyHi)
    · exact add_le_add (le_max_right c yLo) le_rfl
  linarith

theorem max_add_le_shifted_ennreal_nonneg {cR t : ℝ} (hc : 0 < cR) (ht0 : 0 ≤ t) (htc : t < cR)
    {yLo yHi : ℝ≥0∞} (hyLo : yLo ≠ ⊤) :
    max (ENNReal.ofReal cR) (yLo + yHi) + ENNReal.ofReal (2 * t / (4 * (cR - t))) * yLo ≤
      ENNReal.ofReal (cR + t ^ 2 / (4 * (cR - t))) +
        ENNReal.ofReal (1 / (4 * (cR - t))) * yLo ^ 2 + yHi := by
  rcases eq_or_ne yHi ⊤ with rfl | hHi
  · simp
  · set aR := yLo.toReal
    set bR := yHi.toReal
    have haR_nn : 0 ≤ aR := ENNReal.toReal_nonneg
    have hbR_nn : 0 ≤ bR := ENNReal.toReal_nonneg
    have ha_eq : yLo = ENNReal.ofReal aR := (ENNReal.ofReal_toReal hyLo).symm
    have hb_eq : yHi = ENNReal.ofReal bR := (ENNReal.ofReal_toReal hHi).symm
    have h4 : 0 < 4 * (cR - t) := by linarith
    have hmax : max (ENNReal.ofReal cR) (ENNReal.ofReal (aR + bR)) =
        ENNReal.ofReal (max cR (aR + bR)) := by
      rcases le_total cR (aR + bR) with h | h
      · rw [max_eq_right h, max_eq_right (ENNReal.ofReal_le_ofReal h)]
      · rw [max_eq_left h, max_eq_left (ENNReal.ofReal_le_ofReal h)]
    rw [ha_eq, hb_eq, ← ENNReal.ofReal_add haR_nn hbR_nn, hmax,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * t / (4 * (cR - t))),
      ← ENNReal.ofReal_add (le_trans hc.le (le_max_left _ _)) (by positivity),
      ← ENNReal.ofReal_pow haR_nn,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / (4 * (cR - t))),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) hbR_nn]
    apply ENNReal.ofReal_le_ofReal
    have hpt := max_add_le_shifted_real htc hbR_nn (yLo := aR)
    have hexp : (aR - t) ^ 2 / (4 * (cR - t)) + 2 * t / (4 * (cR - t)) * aR =
        t ^ 2 / (4 * (cR - t)) + 1 / (4 * (cR - t)) * aR ^ 2 := by
      have hnum : (aR - t) ^ 2 + 2 * t * aR = t ^ 2 + 1 * aR ^ 2 := by ring
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div, hnum]
    linarith

theorem max_add_le_shifted_ennreal_neg {cR s : ℝ} (hc : 0 < cR) (hs0 : 0 ≤ s)
    {yLo yHi : ℝ≥0∞} (hyLo : yLo ≠ ⊤) :
    max (ENNReal.ofReal cR) (yLo + yHi) ≤
      ENNReal.ofReal (cR + s ^ 2 / (4 * (cR + s))) +
        ENNReal.ofReal (2 * s / (4 * (cR + s))) * yLo +
        ENNReal.ofReal (1 / (4 * (cR + s))) * yLo ^ 2 + yHi := by
  rcases eq_or_ne yHi ⊤ with rfl | hHi
  · simp
  · set aR := yLo.toReal
    set bR := yHi.toReal
    have haR_nn : 0 ≤ aR := ENNReal.toReal_nonneg
    have hbR_nn : 0 ≤ bR := ENNReal.toReal_nonneg
    have ha_eq : yLo = ENNReal.ofReal aR := (ENNReal.ofReal_toReal hyLo).symm
    have hb_eq : yHi = ENNReal.ofReal bR := (ENNReal.ofReal_toReal hHi).symm
    have h4 : 0 < 4 * (cR + s) := by linarith
    have hmax : max (ENNReal.ofReal cR) (ENNReal.ofReal (aR + bR)) =
        ENNReal.ofReal (max cR (aR + bR)) := by
      rcases le_total cR (aR + bR) with h | h
      · rw [max_eq_right h, max_eq_right (ENNReal.ofReal_le_ofReal h)]
      · rw [max_eq_left h, max_eq_left (ENNReal.ofReal_le_ofReal h)]
    rw [ha_eq, hb_eq, ← ENNReal.ofReal_add haR_nn hbR_nn, hmax,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * s / (4 * (cR + s))),
      ← ENNReal.ofReal_pow haR_nn,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / (4 * (cR + s))),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) hbR_nn]
    apply ENNReal.ofReal_le_ofReal
    have htc : -s < cR := by linarith
    have hpt := max_add_le_shifted_real htc hbR_nn (yLo := aR)
    have hexp : (aR - -s) ^ 2 / (4 * (cR - -s)) =
        s ^ 2 / (4 * (cR + s)) + 2 * s / (4 * (cR + s)) * aR + 1 / (4 * (cR + s)) * aR ^ 2 := by
      have hsub : cR - -s = cR + s := by ring
      have hnum : (aR - -s) ^ 2 = s ^ 2 + 2 * s * aR + 1 * aR ^ 2 := by ring
      rw [hsub, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div, hnum]
    linarith

/-- **Zero-`sqrt` Shifted Cantelli Max-Form:**
    From a mean bound `E[fLo] ≤ muLoUb`, variance bound `E[fLo²] ≤ E[fLo]² + vLoR`, and high-tail
    bound `E[fHi] ≤ muHiR` with `aR · muLoUb < cR` and `aR² · vLoR ≤ 4 · rR · (cR - aR · muLoUb) + 4 · rR²`,
    concludes `E[max cR (aR · f)] ≤ cR + rR + aR · muHiR`. -/
theorem ev_max_le_cantelli_ofReal {α : Type} (mx : ProbComp α)
    {cR aR muLoUb vLoR rR muHiR : ℝ}
    (hc : 0 < cR) (ha : 0 ≤ aR) (hmu : 0 ≤ muLoUb) (hv : 0 ≤ vLoR) (hr : 0 < rR) (hhi : 0 ≤ muHiR)
    (hdMin : aR * muLoUb < cR)
    (hcant : aR ^ 2 * vLoR ≤ 4 * rR * (cR - aR * muLoUb) + 4 * rR ^ 2)
    (f fLo fHi : α → ℝ≥0∞)
    (hfLo_ne_top : ∀ x, fLo x ≠ ⊤)
    (hsplit : ∀ x, f x ≤ fLo x + fHi x)
    (hLo1 : expectedValue mx fLo ≤ ENNReal.ofReal muLoUb)
    (hVar : expectedValue mx (fun x => fLo x ^ 2) ≤ expectedValue mx fLo ^ 2 + ENNReal.ofReal vLoR)
    (hHi : expectedValue mx fHi ≤ ENNReal.ofReal muHiR) :
    expectedValue mx (fun x => max (ENNReal.ofReal cR) (ENNReal.ofReal aR * f x)) ≤
      ENNReal.ofReal (cR + rR + aR * muHiR) := by
  have hE_ne_top : expectedValue mx fLo ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLo1
  set μR : ℝ := (expectedValue mx fLo).toReal
  have hμ_nn : 0 ≤ μR := ENNReal.toReal_nonneg
  have hE_eq : expectedValue mx fLo = ENNReal.ofReal μR := (ENNReal.ofReal_toReal hE_ne_top).symm
  have hμ_le : μR ≤ muLoUb := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLo1
    rwa [ENNReal.toReal_ofReal hmu] at h
  have hE2_le : expectedValue mx (fun x => fLo x ^ 2) ≤ ENNReal.ofReal (μR ^ 2 + vLoR) := by
    refine hVar.trans (le_of_eq ?_)
    rw [hE_eq, ← ENNReal.ofReal_pow hμ_nn, ← ENNReal.ofReal_add (sq_nonneg μR) hv]
  set t : ℝ := aR * μR - 2 * rR
  have htc : t < cR := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hμ_le)]
  have h4 : 0 < 4 * (cR - t) := by linarith
  have hcant_final : (aR ^ 2 * vLoR + (aR * μR - t) ^ 2) / (4 * (cR - t)) ≤ rR := by
    rw [div_le_iff₀ h4]
    have hdiff : aR * μR - t = 2 * rR := by dsimp only [t]; ring
    have hct : cR - t = (cR - aR * μR) + 2 * rR := by dsimp only [t]; ring
    rw [hdiff, hct]
    nlinarith [mul_nonneg (mul_nonneg hr.le ha) (sub_nonneg.mpr hμ_le)]
  have hstep : expectedValue mx (fun x => max (ENNReal.ofReal cR) (ENNReal.ofReal aR * f x)) ≤
      ENNReal.ofReal (cR + (aR ^ 2 * vLoR + (aR * μR - t) ^ 2) / (4 * (cR - t)) + aR * muHiR) := by
    by_cases ht0 : 0 ≤ t
    · have hpt : ∀ x,
          max (ENNReal.ofReal cR) (ENNReal.ofReal aR * f x) +
            ENNReal.ofReal (2 * t / (4 * (cR - t))) * (ENNReal.ofReal aR * fLo x) ≤
          ENNReal.ofReal (cR + t ^ 2 / (4 * (cR - t))) +
            ENNReal.ofReal (1 / (4 * (cR - t))) * (ENNReal.ofReal aR * fLo x) ^ 2 +
            ENNReal.ofReal aR * fHi x := fun x => by
        have h1 : ENNReal.ofReal aR * f x ≤ ENNReal.ofReal aR * fLo x + ENNReal.ofReal aR * fHi x := by
          rw [← mul_add]; exact mul_le_mul' le_rfl (hsplit x)
        have h2 : max (ENNReal.ofReal cR) (ENNReal.ofReal aR * f x) ≤
            max (ENNReal.ofReal cR) (ENNReal.ofReal aR * fLo x + ENNReal.ofReal aR * fHi x) :=
          max_le_max_left _ h1
        have hne : ENNReal.ofReal aR * fLo x ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfLo_ne_top x)
        exact (add_le_add h2 le_rfl).trans (max_add_le_shifted_ennreal_nonneg hc ht0 htc hne)
      have hev := expectedValue_mono mx hpt
      have hsq_rw : (fun x => ENNReal.ofReal (1 / (4 * (cR - t))) * (ENNReal.ofReal aR * fLo x) ^ 2) =
          fun x => ENNReal.ofReal (1 / (4 * (cR - t)) * aR ^ 2) * fLo x ^ 2 :=
        funext fun x => by
          rw [mul_pow, ← ENNReal.ofReal_pow ha, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      rw [expectedValue_add, expectedValue_add, expectedValue_add, hsq_rw,
        ev_const', ev_const_mul, ev_const_mul, ev_const_mul, ev_const_mul, hE_eq,
        ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (by positivity)] at hev
      have hrhs : ENNReal.ofReal (cR + t ^ 2 / (4 * (cR - t))) +
            ENNReal.ofReal (1 / (4 * (cR - t)) * aR ^ 2) * expectedValue mx (fun x => fLo x ^ 2) +
            ENNReal.ofReal aR * expectedValue mx fHi ≤
          ENNReal.ofReal (cR + (aR ^ 2 * vLoR + (aR * μR - t) ^ 2) / (4 * (cR - t)) + aR * muHiR) +
            ENNReal.ofReal (2 * t / (4 * (cR - t)) * (aR * μR)) := by
        have h1 : ENNReal.ofReal (cR + t ^ 2 / (4 * (cR - t))) +
              ENNReal.ofReal (1 / (4 * (cR - t)) * aR ^ 2) * expectedValue mx (fun x => fLo x ^ 2) +
              ENNReal.ofReal aR * expectedValue mx fHi ≤
            ENNReal.ofReal (cR + t ^ 2 / (4 * (cR - t))) +
              ENNReal.ofReal (1 / (4 * (cR - t)) * aR ^ 2) * ENNReal.ofReal (μR ^ 2 + vLoR) +
              ENNReal.ofReal aR * ENNReal.ofReal muHiR := by gcongr
        refine h1.trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul ha,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (mul_nonneg ha hhi),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        have hnum : t ^ 2 + 1 * aR ^ 2 * (μR ^ 2 + vLoR) =
            (aR ^ 2 * vLoR + (aR * μR - t) ^ 2) + 2 * t * (aR * μR) := by ring
        have ha1 : t ^ 2 / (4 * (cR - t)) + 1 / (4 * (cR - t)) * aR ^ 2 * (μR ^ 2 + vLoR) =
            (t ^ 2 + 1 * aR ^ 2 * (μR ^ 2 + vLoR)) / (4 * (cR - t)) := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        have ha2 : (aR ^ 2 * vLoR + (aR * μR - t) ^ 2) / (4 * (cR - t)) +
              2 * t / (4 * (cR - t)) * (aR * μR) =
            ((aR ^ 2 * vLoR + (aR * μR - t) ^ 2) + 2 * t * (aR * μR)) / (4 * (cR - t)) := by
          rw [div_mul_eq_mul_div, ← add_div]
        linarith [ha1, ha2, congrArg (· / (4 * (cR - t))) hnum]
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp (hev.trans hrhs)
    · set s : ℝ := -t
      have hs0 : 0 ≤ s := by linarith
      have h4s : 0 < 4 * (cR + s) := by linarith
      have hpt : ∀ x,
          max (ENNReal.ofReal cR) (ENNReal.ofReal aR * f x) ≤
          ENNReal.ofReal (cR + s ^ 2 / (4 * (cR + s))) +
            ENNReal.ofReal (2 * s / (4 * (cR + s))) * (ENNReal.ofReal aR * fLo x) +
            ENNReal.ofReal (1 / (4 * (cR + s))) * (ENNReal.ofReal aR * fLo x) ^ 2 +
            ENNReal.ofReal aR * fHi x := fun x => by
        have h1 : ENNReal.ofReal aR * f x ≤ ENNReal.ofReal aR * fLo x + ENNReal.ofReal aR * fHi x := by
          rw [← mul_add]; exact mul_le_mul' le_rfl (hsplit x)
        have h2 : max (ENNReal.ofReal cR) (ENNReal.ofReal aR * f x) ≤
            max (ENNReal.ofReal cR) (ENNReal.ofReal aR * fLo x + ENNReal.ofReal aR * fHi x) :=
          max_le_max_left _ h1
        have hne : ENNReal.ofReal aR * fLo x ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfLo_ne_top x)
        exact h2.trans (max_add_le_shifted_ennreal_neg hc hs0 hne)
      have hev := expectedValue_mono mx hpt
      have hsq_rw : (fun x => ENNReal.ofReal (1 / (4 * (cR + s))) * (ENNReal.ofReal aR * fLo x) ^ 2) =
          fun x => ENNReal.ofReal (1 / (4 * (cR + s)) * aR ^ 2) * fLo x ^ 2 :=
        funext fun x => by
          rw [mul_pow, ← ENNReal.ofReal_pow ha, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      rw [expectedValue_add, expectedValue_add, expectedValue_add, hsq_rw,
        ev_const', ev_const_mul, ev_const_mul, ev_const_mul, ev_const_mul, hE_eq] at hev
      refine hev.trans ?_
      have h1 : ENNReal.ofReal (cR + s ^ 2 / (4 * (cR + s))) +
            ENNReal.ofReal (2 * s / (4 * (cR + s))) * (ENNReal.ofReal aR * ENNReal.ofReal μR) +
            ENNReal.ofReal (1 / (4 * (cR + s)) * aR ^ 2) * expectedValue mx (fun x => fLo x ^ 2) +
            ENNReal.ofReal aR * expectedValue mx fHi ≤
          ENNReal.ofReal (cR + s ^ 2 / (4 * (cR + s))) +
            ENNReal.ofReal (2 * s / (4 * (cR + s))) * (ENNReal.ofReal aR * ENNReal.ofReal μR) +
            ENNReal.ofReal (1 / (4 * (cR + s)) * aR ^ 2) * ENNReal.ofReal (μR ^ 2 + vLoR) +
            ENNReal.ofReal aR * ENNReal.ofReal muHiR := by gcongr
      refine h1.trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul ha,
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * s / (4 * (cR + s))),
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / (4 * (cR + s)) * aR ^ 2),
        ← ENNReal.ofReal_mul ha,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg ha hhi)]
      congr 1
      have hsub : cR + s = cR - t := by dsimp only [s]; ring
      have hnum : s ^ 2 + 2 * s * (aR * μR) + 1 * aR ^ 2 * (μR ^ 2 + vLoR) =
          aR ^ 2 * vLoR + (aR * μR - t) ^ 2 := by dsimp only [s]; ring
      have ha1 : s ^ 2 / (4 * (cR + s)) + 2 * s / (4 * (cR + s)) * (aR * μR) +
            1 / (4 * (cR + s)) * aR ^ 2 * (μR ^ 2 + vLoR) =
          (s ^ 2 + 2 * s * (aR * μR) + 1 * aR ^ 2 * (μR ^ 2 + vLoR)) / (4 * (cR + s)) := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div]
      rw [hsub] at ha1 ⊢
      linarith [ha1, congrArg (· / (4 * (cR - t))) hnum]
  exact hstep.trans (ENNReal.ofReal_le_ofReal (by linarith [hcant_final]))

/-! ### 2. `covDen` Splitting & Cons-Monotonicity -/

theorem ind_or_le {P Q : Prop} : VarDecomp.ind (P ∨ Q) ≤ VarDecomp.ind P + VarDecomp.ind Q := by
  unfold VarDecomp.ind
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem covDen_le_add {Pos Body : Type} [Fintype Pos] [DecidableEq Pos]
    (posD : ProbComp Pos) (bd : ProbComp Body)
    (cov covLo covHi : List Body → Body → Prop)
    (hcov : ∀ l b, cov l b → covLo l b ∨ covHi l b) (t : List (Pos × Body)) :
    covDen posD bd cov t ≤ covDen posD bd covLo t + covDen posD bd covHi t := by
  unfold covDen
  rw [← expectedValue_add]
  refine expectedValue_mono _ fun g => ?_
  exact (ind_mono (hcov (bodiesAt g.1 t) g.2)).trans ind_or_le

theorem cfun_cons_ge_of_cons {Body : Type} (bd : ProbComp Body) {cov : List Body → Body → Prop}
    (hcons : ∀ x l b, cov l b → cov (x :: l) b) (x : Body) (l : List Body) :
    cfun bd cov l ≤ cfun bd cov (x :: l) :=
  expectedValue_mono bd fun b => ind_mono (hcons x l b)

theorem cover1_mono_of_cons {Body : Type} (bd : ProbComp Body) {cov : List Body → Body → Prop}
    (hcons : ∀ x l b, cov l b → cov (x :: l) b) (q : ℕ) :
    cover1 bd cov q ≤ cover1 bd cov (q + 1) := by
  unfold cover1
  rw [ev_sampleList_succ]
  calc expectedValue (sampleList bd q) (cfun bd cov)
      = expectedValue bd (fun _ => expectedValue (sampleList bd q) (cfun bd cov)) := (ev_const' _ _).symm
    _ ≤ expectedValue bd (fun x => expectedValue (sampleList bd q) (fun xs => cfun bd cov (x :: xs))) :=
        expectedValue_mono bd fun x => expectedValue_mono _ fun l => cfun_cons_ge_of_cons bd hcons x l

theorem cover1R_mono_of_cons {Body : Type} (bd : ProbComp Body) {cov : List Body → Body → Prop}
    (hcons : ∀ x l b, cov l b → cov (x :: l) b) :
    Monotone (cover1R bd cov) :=
  monotone_nat_of_le_succ fun q =>
    ENNReal.toReal_mono (cover1_ne_top bd (q + 1)) (cover1_mono_of_cons bd hcons q)

/-! ### 3. Support-Bounded Non-Monotone `avg2` & `secondMoment_covDen_trunc_le` -/

theorem avg_const_mul (p c : ℝ) :
    ∀ (n : ℕ) (f : ℕ → ℝ), avg p n (fun k => c * f k) = c * avg p n f
  | 0, _ => rfl
  | n + 1, f => by
      simp only [avg]
      rw [avg_const_mul p c n (fun k => f (k + 1)), avg_const_mul p c n f]
      ring

/-- **Non-monotone weighted `avg2` bound** (`0 ≤ p`, `2p ≤ 1`, non-negative `g, h`):
    `avg2 p p n g h ≤ avg p n ((1 - p)⁻¹ ^ k · g k) · avg p n ((1 - p)⁻¹ ^ k · h k)`.
    Zero monotonicity required! -/
theorem avg2_le_weighted_mul {p : ℝ} (hp0 : 0 ≤ p) (h2p : p + p ≤ 1) :
    ∀ (n : ℕ) (g h : ℕ → ℝ), (∀ k, 0 ≤ g k) → (∀ k, 0 ≤ h k) →
      avg2 p p n g h ≤
        avg p n (fun k => ((1 - p)⁻¹) ^ k * g k) * avg p n (fun k => ((1 - p)⁻¹) ^ k * h k)
  | 0, g, h, _, _ => by simp [avg2, avg]
  | n + 1, g, h, hg, hh => by
      set c : ℝ := (1 - p)⁻¹
      have h1mp_pos : 0 < 1 - p := by linarith
      have hc_nn : 0 ≤ c := inv_nonneg.mpr h1mp_pos.le
      have h1mp_c : (1 - p) * c = 1 := mul_inv_cancel₀ h1mp_pos.ne'
      have ih1 := avg2_le_weighted_mul hp0 h2p n (fun k => g (k + 1)) h (fun k => hg (k + 1)) hh
      have ih2 := avg2_le_weighted_mul hp0 h2p n g (fun k => h (k + 1)) hg (fun k => hh (k + 1))
      have ih3 := avg2_le_weighted_mul hp0 h2p n g h hg hh
      have hp1 : p ≤ 1 := by linarith
      set G0 := avg p n (fun k => c ^ k * g k)
      set G1 := avg p n (fun k => c ^ k * g (k + 1))
      set H0 := avg p n (fun k => c ^ k * h k)
      set H1 := avg p n (fun k => c ^ k * h (k + 1))
      have hG0 : 0 ≤ G0 := avg_nonneg' hp0 hp1 n fun k => mul_nonneg (pow_nonneg hc_nn k) (hg k)
      have hG1 : 0 ≤ G1 := avg_nonneg' hp0 hp1 n fun k => mul_nonneg (pow_nonneg hc_nn k) (hg (k + 1))
      have hH0 : 0 ≤ H0 := avg_nonneg' hp0 hp1 n fun k => mul_nonneg (pow_nonneg hc_nn k) (hh k)
      have hH1 : 0 ≤ H1 := avg_nonneg' hp0 hp1 n fun k => mul_nonneg (pow_nonneg hc_nn k) (hh (k + 1))
      have ih1' : avg2 p p n (fun k => g (k + 1)) h ≤ G1 * H0 := ih1
      have ih2' : avg2 p p n g (fun k => h (k + 1)) ≤ G0 * H1 := ih2
      have ih3' : avg2 p p n g h ≤ G0 * H0 := ih3
      have hshiftG : avg p n (fun k => c ^ (k + 1) * g (k + 1)) = c * G1 := by
        have : (fun k => c ^ (k + 1) * g (k + 1)) = fun k => c * (c ^ k * g (k + 1)) :=
          funext fun k => by rw [pow_succ']; ring
        rw [this, avg_const_mul]
      have hshiftH : avg p n (fun k => c ^ (k + 1) * h (k + 1)) = c * H1 := by
        have : (fun k => c ^ (k + 1) * h (k + 1)) = fun k => c * (c ^ k * h (k + 1)) :=
          funext fun k => by rw [pow_succ']; ring
        rw [this, avg_const_mul]
      simp only [avg2, avg]
      change p * avg2 p p n (fun k => g (k + 1)) h + p * avg2 p p n g (fun k => h (k + 1)) +
          (1 - p - p) * avg2 p p n g h ≤
        (p * avg p n (fun k => c ^ (k + 1) * g (k + 1)) + (1 - p) * G0) *
        (p * avg p n (fun k => c ^ (k + 1) * h (k + 1)) + (1 - p) * H0)
      rw [hshiftG, hshiftH]
      have e1 := mul_le_mul_of_nonneg_left ih1' hp0
      have e2 := mul_le_mul_of_nonneg_left ih2' hp0
      have e3 := mul_le_mul_of_nonneg_left ih3' (by linarith : (0 : ℝ) ≤ 1 - p - p)
      have hpc : p * c * (1 - p) = p := by calc p * c * (1 - p) = p * ((1 - p) * c) := by ring
        _ = p := by rw [h1mp_c, mul_one]
      have hsq1 : 0 ≤ (p * c) * (p * c) * (G1 * H1) := by positivity
      have hsq2 : 0 ≤ p * p * (G0 * H0) := by positivity
      have hfac : (p * (c * G1) + (1 - p) * G0) * (p * (c * H1) + (1 - p) * H0) =
          (p * c) * (p * c) * (G1 * H1) + (p * c * (1 - p)) * (G1 * H0 + G0 * H1) +
            ((1 - p - p) + p * p) * (G0 * H0) := by ring
      rw [hfac, hpc]
      linarith

/-- Support-bounded `avg2` bound: if `g, h` vanish above `K`,
    `avg2 p p n g h ≤ ((1 - p)⁻¹) ^ (2 * K) · (avg p n g · avg p n h)`. -/
theorem avg2_le_of_support_le {p : ℝ} (hp0 : 0 ≤ p) (h2p : p + p ≤ 1) (n K : ℕ)
    {g h : ℕ → ℝ} (hg0 : ∀ k, 0 ≤ g k) (hh0 : ∀ k, 0 ≤ h k)
    (hgK : ∀ k, K < k → g k = 0) (hhK : ∀ k, K < k → h k = 0) :
    avg2 p p n g h ≤ ((1 - p)⁻¹) ^ (2 * K) * (avg p n g * avg p n h) := by
  have hp1 : p ≤ 1 := by linarith
  have h1mp_pos : 0 < 1 - p := by linarith
  have hc_ge1 : (1 : ℝ) ≤ (1 - p)⁻¹ := one_le_inv₀ h1mp_pos |>.mpr (by linarith)
  have h1 : avg p n (fun k => ((1 - p)⁻¹) ^ k * g k) ≤ ((1 - p)⁻¹) ^ K * avg p n g := by
    rw [← avg_const_mul]
    refine avg_mono_fn hp0 hp1 n _ _ fun k => ?_
    by_cases hk : k ≤ K
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc_ge1 hk) (hg0 k)
    · rw [hgK k (Nat.lt_of_not_ge hk), mul_zero, mul_zero]
  have h2 : avg p n (fun k => ((1 - p)⁻¹) ^ k * h k) ≤ ((1 - p)⁻¹) ^ K * avg p n h := by
    rw [← avg_const_mul]
    refine avg_mono_fn hp0 hp1 n _ _ fun k => ?_
    by_cases hk : k ≤ K
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc_ge1 hk) (hh0 k)
    · rw [hhK k (Nat.lt_of_not_ge hk), mul_zero, mul_zero]
  have hwg0 : 0 ≤ avg p n (fun k => ((1 - p)⁻¹) ^ k * g k) :=
    avg_nonneg' hp0 hp1 n fun k => mul_nonneg (pow_nonneg (by positivity) k) (hg0 k)
  have hwh0 : 0 ≤ avg p n (fun k => ((1 - p)⁻¹) ^ k * h k) :=
    avg_nonneg' hp0 hp1 n fun k => mul_nonneg (pow_nonneg (by positivity) k) (hh0 k)
  have hg_nn : 0 ≤ avg p n g := avg_nonneg' hp0 hp1 n hg0
  have hh_nn : 0 ≤ avg p n h := avg_nonneg' hp0 hp1 n hh0
  refine (avg2_le_weighted_mul hp0 h2p n g h hg0 hh0).trans ?_
  calc avg p n (fun k => ((1 - p)⁻¹) ^ k * g k) * avg p n (fun k => ((1 - p)⁻¹) ^ k * h k)
      ≤ (((1 - p)⁻¹) ^ K * avg p n g) * (((1 - p)⁻¹) ^ K * avg p n h) :=
        mul_le_mul h1 h2 hwh0 (mul_nonneg (by positivity) hg_nn)
    _ = ((1 - p)⁻¹) ^ (2 * K) * (avg p n g * avg p n h) := by
        rw [show 2 * K = K + K by omega, pow_add]; ring

theorem ev_sampleList_eq_zero_of_len {Body : Type} (bd : ProbComp Body) :
    ∀ (q : ℕ) (φ : List Body → ℝ≥0∞), (∀ l, l.length = q → φ l = 0) →
      expectedValue (sampleList bd q) φ = 0
  | 0, φ, h => by rw [ev_sampleList_zero, h [] rfl]
  | q + 1, φ, h => by
      rw [ev_sampleList_succ]
      have hinner : ∀ x : Body, expectedValue (sampleList bd q) (fun xs => φ (x :: xs)) = 0 :=
        fun x => ev_sampleList_eq_zero_of_len bd q (fun xs => φ (x :: xs))
          (fun xs hlen => h (x :: xs) (by simp [hlen]))
      simp_rw [hinner]
      exact ev_const' bd 0

theorem cover1R_eq_zero_of_gt {Body : Type} (bd : ProbComp Body) {cov : List Body → Body → Prop}
    {K : ℕ} (hK : ∀ l b, K < l.length → ¬ cov l b) {q : ℕ} (hq : K < q) :
    cover1R bd cov q = 0 := by
  have h1 : cover1 bd cov q = 0 := by
    unfold cover1
    refine ev_sampleList_eq_zero_of_len bd q (cfun bd cov) fun l hlen => ?_
    unfold cfun
    have h0 : (fun b => VarDecomp.ind (cov l b)) = fun _ => 0 :=
      funext fun b => ind_false (hK l b (hlen ▸ hq))
    rw [h0, ev_const']
  simp [cover1R, h1]

theorem pairCoverR_eq_zero_of_gt {Body : Type} (bd : ProbComp Body) {cov : List Body → Body → Prop}
    {K : ℕ} (hK : ∀ l b, K < l.length → ¬ cov l b) {q : ℕ} (hq : K < q) :
    pairCoverR bd cov q = 0 := by
  have h1 : pairCover bd cov q = 0 := by
    unfold pairCover
    refine ev_sampleList_eq_zero_of_len bd q (fun l => cfun bd cov l ^ 2) fun l hlen => ?_
    unfold cfun
    have h0 : (fun b => VarDecomp.ind (cov l b)) = fun _ => 0 :=
      funext fun b => ind_false (hK l b (hlen ▸ hq))
    rw [h0, ev_const']; simp
  simp [pairCoverR, h1]

/-- **Truncated second-moment upper bound** (zero monotonicity required!):
    For any predicate `cov` vanishing for `l.length > K` (`K ≥ 1`) and uniform `posD` on `N ≥ 2` positions,
    `E[covDen²] ≤ ((1 - 1/N)⁻¹)^(2K - 1) · E[covDen]² + (1/N) · E[pairCoverR]`. -/
theorem secondMoment_covDen_trunc_le {Pos Body : Type} [Fintype Pos] [DecidableEq Pos]
    (posD : ProbComp Pos) (bd : ProbComp Body) (cov : List Body → Body → Prop)
    (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : 2 ≤ Fintype.card Pos) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : ∀ l b, K < l.length → ¬ cov l b) (n : ℕ) :
    expectedValue (sampleList (digestD posD bd) n) (fun t => covDen posD bd cov t ^ 2) ≤
      ENNReal.ofReal (
        ((1 - 1 / (Fintype.card Pos : ℝ))⁻¹) ^ (2 * K - 1) *
          avg (1 / (Fintype.card Pos : ℝ)) n (cover1R bd cov) ^ 2 +
        (1 / (Fintype.card Pos : ℝ)) *
          avg (1 / (Fintype.card Pos : ℝ)) n (pairCoverR bd cov)) := by
  set N := Fintype.card Pos
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hp0 : 0 ≤ 1 / (N : ℝ) := by positivity
  have hpp : 1 / (N : ℝ) + 1 / (N : ℝ) ≤ 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    rw [← add_div, div_le_one hN0]; linarith
  have hp1 : 1 / (N : ℝ) ≤ 1 := by linarith
  have h1mp_pos : 0 < 1 - 1 / (N : ℝ) := by linarith
  have hs0 : 0 ≤ avg (1 / (N : ℝ)) n (pairCoverR bd cov) := avg_nonneg' hp0 hp1 n (pairCoverR_nonneg bd)
  have hc1 : cover1 bd cov = fun k => ENNReal.ofReal (cover1R bd cov k) :=
    funext fun k => (ENNReal.ofReal_toReal (cover1_ne_top bd k)).symm
  have hc2 : pairCover bd cov = fun k => ENNReal.ofReal (pairCoverR bd cov k) :=
    funext fun k => (ENNReal.ofReal_toReal (pairCover_ne_top bd k)).symm
  set S := eAvg1 (wN N) (c1N N) n (pairCover bd cov)
  set D := eAvg2 (wN N) (c2N N) n (cover1 bd cov) (cover1 bd cov)
  have h2exact : expectedValue (sampleList (digestD posD bd) n) (fun t => covDen posD bd cov t ^ 2) =
      wN N * S + c1N N * D := by
    have hsq : ∀ t, covDen posD bd cov t ^ 2 =
        ∑ p1, ∑ p2, (wN N * wN N) * (cfun bd cov (bodiesAt p1 t) * cfun bd cov (bodiesAt p2 t)) := by
      intro t; rw [covDen_eq_sum posD bd cov hpos, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => by ring
    simp only [hsq]
    rw [expectedValue_finsetSum]
    simp only [expectedValue_finsetSum, ev_const_mul]
    have hrow : ∀ p1 : Pos,
        ∑ p2, (wN N * wN N) * expectedValue (sampleList (digestD posD bd) n)
          (fun t => cfun bd cov (bodiesAt p1 t) * cfun bd cov (bodiesAt p2 t)) =
        (wN N * wN N) * S + ((N - 1 : ℕ) : ℝ≥0∞) * ((wN N * wN N) * D) := by
      intro p1
      rw [sum_split1 p1 _ ((wN N * wN N) * D)]
      · congr 2
        calc expectedValue (sampleList (digestD posD bd) n)
              (fun t => cfun bd cov (bodiesAt p1 t) * cfun bd cov (bodiesAt p1 t))
            = expectedValue (sampleList (digestD posD bd) n) (fun t => cfun bd cov (bodiesAt p1 t) ^ 2) := by
              congr 1; funext t; ring
          _ = S := ev_at posD bd hpos p1 (fun l => cfun bd cov l ^ 2) n
      · intro p2 hp2; congr 1
        exact ev_at2 posD bd hpos p1 p2 (Ne.symm hp2) (cfun bd cov) (cfun bd cov) n
    simp only [hrow]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hNw := natCast_mul_wN hN1
    calc (N : ℝ≥0∞) * ((wN N * wN N) * S + ((N - 1 : ℕ) : ℝ≥0∞) * ((wN N * wN N) * D))
        = ((N : ℝ≥0∞) * wN N) * (wN N * S) + ((N : ℝ≥0∞) * wN N) * (((N - 1 : ℕ) : ℝ≥0∞) * wN N * D) := by ring
      _ = wN N * S + c1N N * D := by rw [hNw, one_mul, one_mul]; rfl
  have hS : S = ENNReal.ofReal (avg (1 / (N : ℝ)) n (pairCoverR bd cov)) := by
    dsimp only [S]; rw [hc2, wN_eq hN1, c1N_eq hN1, eAvg1_ofReal hp0 hp1 n _ (pairCoverR_nonneg bd)]
  have hD : D ≤ ENNReal.ofReal (((1 - 1 / (N : ℝ))⁻¹) ^ (2 * K) * avg (1 / (N : ℝ)) n (cover1R bd cov) ^ 2) := by
    dsimp only [D]
    rw [hc1, wN_eq hN1, c2N_eq hN, eAvg2_ofReal hp0 hpp n _ _ (cover1R_nonneg bd) (cover1R_nonneg bd)]
    apply ENNReal.ofReal_le_ofReal
    have hsup : ∀ q, K < q → cover1R bd cov q = 0 := fun q hq => cover1R_eq_zero_of_gt bd hK hq
    have h := avg2_le_of_support_le hp0 hpp n K (cover1R_nonneg bd) (cover1R_nonneg bd) hsup hsup
    rwa [← sq] at h
  rw [h2exact, hS]
  calc wN N * ENNReal.ofReal (avg (1 / (N : ℝ)) n (pairCoverR bd cov)) + c1N N * D
      ≤ wN N * ENNReal.ofReal (avg (1 / (N : ℝ)) n (pairCoverR bd cov)) +
          c1N N * ENNReal.ofReal (((1 - 1 / (N : ℝ))⁻¹) ^ (2 * K) * avg (1 / (N : ℝ)) n (cover1R bd cov) ^ 2) := by
        gcongr
    _ = ENNReal.ofReal ((1 / (N : ℝ)) * avg (1 / (N : ℝ)) n (pairCoverR bd cov) +
          (1 - 1 / (N : ℝ)) * (((1 - 1 / (N : ℝ))⁻¹) ^ (2 * K) * avg (1 / (N : ℝ)) n (cover1R bd cov) ^ 2)) := by
        rw [wN_eq hN1, c1N_eq hN1, ← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_mul h1mp_pos.le,
          ← ENNReal.ofReal_add (mul_nonneg hp0 hs0) (by positivity)]
    _ = ENNReal.ofReal (((1 - 1 / (N : ℝ))⁻¹) ^ (2 * K - 1) * avg (1 / (N : ℝ)) n (cover1R bd cov) ^ 2 +
          (1 / (N : ℝ)) * avg (1 / (N : ℝ)) n (pairCoverR bd cov)) := by
        congr 1
        have hpow : (1 - 1 / (N : ℝ)) * ((1 - 1 / (N : ℝ))⁻¹) ^ (2 * K) =
            ((1 - 1 / (N : ℝ))⁻¹) ^ (2 * K - 1) := by
          conv_lhs => rw [show 2 * K = (2 * K - 1) + 1 by omega]
          rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ h1mp_pos.ne', one_mul]
        calc (1 / (N : ℝ)) * avg (1 / (N : ℝ)) n (pairCoverR bd cov) +
              (1 - 1 / (N : ℝ)) * (((1 - 1 / (N : ℝ))⁻¹) ^ (2 * K) * avg (1 / (N : ℝ)) n (cover1R bd cov) ^ 2)
            = ((1 - 1 / (N : ℝ)) * ((1 - 1 / (N : ℝ))⁻¹) ^ (2 * K)) *
                avg (1 / (N : ℝ)) n (cover1R bd cov) ^ 2 +
              (1 / (N : ℝ)) * avg (1 / (N : ℝ)) n (pairCoverR bd cov) := by ring
          _ = _ := by rw [hpow]

/-! ### 4. Exact Binomial PMF Comparison Lemmas (Zero Calculus) -/

/-- Exact monomial monotonicity: for `0 ≤ p₁ ≤ p₂ < 1` and `n · p₂ ≤ k ≤ n`,
    `p₁^k (1 - p₁)^(n - k) ≤ p₂^k (1 - p₂)^(n - k)`. Proved using only `1 + x ≤ exp x`. -/
theorem binom_term_mono_of_le_div {p₁ p₂ : ℝ} (hp1 : 0 ≤ p₁) (h12 : p₁ ≤ p₂) (hp2lt : p₂ < 1)
    {n k : ℕ} (hkn : k ≤ n) (hle : (n : ℝ) * p₂ ≤ (k : ℝ)) :
    p₁ ^ k * (1 - p₁) ^ (n - k) ≤ p₂ ^ k * (1 - p₂) ^ (n - k) := by
  by_cases hp1z : p₁ = 0
  · subst hp1z
    cases k with
    | zero =>
      cases n with
      | zero => simp
      | succ m =>
        have hpos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
        have hle' : ((m + 1 : ℕ) : ℝ) * p₂ ≤ 0 := by simpa using hle
        have hp2z : p₂ = 0 := by nlinarith
        subst hp2z; simp
    | succ k' =>
      simp only [zero_pow (Nat.succ_ne_zero k'), zero_mul]
      exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  · have hp1_pos : 0 < p₁ := lt_of_le_of_ne hp1 (Ne.symm hp1z)
    have hp2_pos : 0 < p₂ := lt_of_lt_of_le hp1_pos h12
    have h1mp2_pos : 0 < 1 - p₂ := by linarith
    set δ : ℝ := p₂ - p₁
    have hδ : 0 ≤ δ := by linarith
    have hr1 : p₁ / p₂ ≤ Real.exp (-δ / p₂) := by
      have heq : p₁ / p₂ = (-δ / p₂) + 1 := by dsimp only [δ]; field_simp [hp2_pos.ne']; ring
      rw [heq]; exact Real.add_one_le_exp _
    have hr2 : (1 - p₁) / (1 - p₂) ≤ Real.exp (δ / (1 - p₂)) := by
      have heq : (1 - p₁) / (1 - p₂) = (δ / (1 - p₂)) + 1 := by dsimp only [δ]; field_simp [h1mp2_pos.ne']; ring
      rw [heq]; exact Real.add_one_le_exp _
    have hpow1 : (p₁ / p₂) ^ k ≤ Real.exp (k * (-δ / p₂)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (div_nonneg hp1 hp2_pos.le) hr1 k
    have hpow2 : ((1 - p₁) / (1 - p₂)) ^ (n - k) ≤ Real.exp ((n - k : ℕ) * (δ / (1 - p₂))) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (div_nonneg (by linarith) h1mp2_pos.le) hr2 (n - k)
    have hexp_le : (k : ℝ) * (-δ / p₂) + ((n - k : ℕ) : ℝ) * (δ / (1 - p₂)) ≤ 0 := by
      rw [Nat.cast_sub hkn]
      have heq : (k : ℝ) * (-δ / p₂) + ((n : ℝ) - (k : ℝ)) * (δ / (1 - p₂)) =
          δ * ((n : ℝ) * p₂ - (k : ℝ)) / (p₂ * (1 - p₂)) := by
        field_simp [hp2_pos.ne', h1mp2_pos.ne']; ring
      rw [heq]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hδ (by linarith))
        (mul_nonneg hp2_pos.le h1mp2_pos.le)
    have hprod : (p₁ / p₂) ^ k * ((1 - p₁) / (1 - p₂)) ^ (n - k) ≤ 1 := by
      calc (p₁ / p₂) ^ k * ((1 - p₁) / (1 - p₂)) ^ (n - k)
          ≤ Real.exp (k * (-δ / p₂)) * Real.exp ((n - k : ℕ) * (δ / (1 - p₂))) :=
            mul_le_mul hpow1 hpow2 (pow_nonneg (div_nonneg (by linarith) h1mp2_pos.le) _) (Real.exp_pos _).le
        _ = Real.exp ((k : ℝ) * (-δ / p₂) + ((n - k : ℕ) : ℝ) * (δ / (1 - p₂))) := (Real.exp_add _ _).symm
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hexp_le
        _ = 1 := Real.exp_zero
    have hden : 0 < p₂ ^ k * (1 - p₂) ^ (n - k) :=
      mul_pos (pow_pos hp2_pos k) (pow_pos h1mp2_pos (n - k))
    have hdiv_eq : (p₁ ^ k * (1 - p₁) ^ (n - k)) / (p₂ ^ k * (1 - p₂) ^ (n - k)) =
        (p₁ / p₂) ^ k * ((1 - p₁) / (1 - p₂)) ^ (n - k) := by
      rw [div_pow, div_pow, div_mul_div_comm]
    rw [← div_le_one hden, hdiv_eq]
    exact hprod

/-- Ratio bound for any `0 ≤ p₁ ≤ p₂ < 1` and `k ≤ n`:
    `p₁^k (1 - p₁)^(n - k) ≤ ((1 - p₁) / (1 - p₂))^(n - k) · p₂^k (1 - p₂)^(n - k)`. -/
theorem binom_term_le_ratio {p₁ p₂ : ℝ} (hp1 : 0 ≤ p₁) (h12 : p₁ ≤ p₂) (hp2lt : p₂ < 1)
    (n k : ℕ) :
    p₁ ^ k * (1 - p₁) ^ (n - k) ≤
      ((1 - p₁) / (1 - p₂)) ^ (n - k) * (p₂ ^ k * (1 - p₂) ^ (n - k)) := by
  have h1mp2_pos : 0 < 1 - p₂ := by linarith
  have h1mp1_nn : 0 ≤ 1 - p₁ := by linarith
  have hpow : ((1 - p₁) / (1 - p₂)) ^ (n - k) * (1 - p₂) ^ (n - k) = (1 - p₁) ^ (n - k) := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ h1mp2_pos.ne')]
  have hpk : p₁ ^ k ≤ p₂ ^ k := pow_le_pow_left₀ hp1 h12 k
  calc p₁ ^ k * (1 - p₁) ^ (n - k)
      ≤ p₂ ^ k * (1 - p₁) ^ (n - k) := mul_le_mul_of_nonneg_right hpk (pow_nonneg h1mp1_nn _)
    _ = ((1 - p₁) / (1 - p₂)) ^ (n - k) * (p₂ ^ k * (1 - p₂) ^ (n - k)) := by
        rw [← hpow]; ring

/-- Helper with free `n : ℕ` so `n` is never unfolded inside an exponent. -/
private theorem pow_sub_le_1070_of_mul_le {base : ℝ} {n k : ℕ} (h1 : 1 ≤ base)
    (hδ : (n : ℝ) * (base - 1) ≤ (9 : ℝ) / 10000) :
    base ^ (n - k) ≤ (1001 : ℝ) / 1000 := by
  have hexp_bound : Real.exp ((9 : ℝ) / 10000) ≤ (1001 : ℝ) / 1000 := by
    have hx : |(9 : ℝ) / 10000| ≤ 1 := by norm_num
    have hb := Real.exp_bound hx (n := 3) (by norm_num)
    have hb' := (abs_sub_le_iff.mp hb).1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb'
    norm_num at hb'
    linarith
  have hbase_nn : 0 ≤ base := by linarith
  calc base ^ (n - k)
      ≤ base ^ n := pow_le_pow_right₀ h1 (Nat.sub_le _ _)
    _ = ((base - 1) + 1) ^ n := by congr 1; ring
    _ ≤ (Real.exp (base - 1)) ^ n := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp (base - 1)) n
    _ = Real.exp ((n : ℝ) * (base - 1)) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp ((9 : ℝ) / 10000) := Real.exp_le_exp.mpr hδ
    _ ≤ (1001 : ℝ) / 1000 := hexp_bound

/-- Concrete upper bound `((1 - 1/m) / (1 - 1/M_PR))^(LOAD_R97 - k) ≤ 1001 / 1000`
    for every `M_PR ≤ m ≤ HT_INST` and every `k ≤ LOAD_R97`. -/
theorem ratio_mpr_htinst_le {m : ℕ} (hlo : M_PR ≤ m) (hhi : m ≤ HT_INST) (k : ℕ) :
    ((1 - 1 / (m : ℝ)) / (1 - 1 / (M_PR : ℝ))) ^ (LOAD_R97 - k) ≤ (1001 : ℝ) / 1000 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by unfold M_PR at hlo; omega)
  have hmpr_pos : (0 : ℝ) < (M_PR : ℝ) := by unfold M_PR; positivity
  have h1mp_pos : (0 : ℝ) < 1 - 1 / (M_PR : ℝ) := by unfold M_PR; norm_num
  have hbase_ge1 : (1 : ℝ) ≤ (1 - 1 / (m : ℝ)) / (1 - 1 / (M_PR : ℝ)) := by
    rw [one_le_div h1mp_pos]
    have : (1 : ℝ) / (m : ℝ) ≤ 1 / (M_PR : ℝ) := one_div_le_one_div_of_le hmpr_pos (by exact_mod_cast hlo)
    linarith
  have hbase_le : (1 - 1 / (m : ℝ)) / (1 - 1 / (M_PR : ℝ)) ≤
      (1 - 1 / (HT_INST : ℝ)) / (1 - 1 / (M_PR : ℝ)) := by
    apply div_le_div_of_nonneg_right _ h1mp_pos.le
    have : (1 : ℝ) / (HT_INST : ℝ) ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le hm_pos (by exact_mod_cast hhi)
    linarith
  have hδ_hi : (LOAD_R97 : ℝ) * ((1 - 1 / (HT_INST : ℝ)) / (1 - 1 / (M_PR : ℝ)) - 1) ≤ (9 : ℝ) / 10000 := by
    unfold LOAD_R97 LIFETIME_SIGN R97_EARLY_CAP HT_INST M_PR
    push_cast; norm_num
  have hδ : (LOAD_R97 : ℝ) * ((1 - 1 / (m : ℝ)) / (1 - 1 / (M_PR : ℝ)) - 1) ≤ (9 : ℝ) / 10000 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hbase_le 1) (Nat.cast_nonneg _)).trans hδ_hi
  exact pow_sub_le_1070_of_mul_le hbase_ge1 hδ

/-- Factor-`1.000` for `k ≥ 6` (any `m ≥ M_PR`) and factor-`1.001` for `k ≤ 5` (`M_PR ≤ m ≤ HT_INST`). -/
theorem binom_load_m_le {m : ℕ} (hlo : M_PR ≤ m) (hhi : m ≤ HT_INST) {k : ℕ} (hk : k ≤ LOAD_R97) :
    (1 / (m : ℝ)) ^ k * (1 - 1 / (m : ℝ)) ^ (LOAD_R97 - k) ≤
      (if 6 ≤ k then (1 : ℝ) else (1001 : ℝ) / 1000) *
        ((1 / (M_PR : ℝ)) ^ k * (1 - 1 / (M_PR : ℝ)) ^ (LOAD_R97 - k)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by unfold M_PR at hlo; omega)
  have hmpr_pos : (0 : ℝ) < (M_PR : ℝ) := by unfold M_PR; positivity
  have hp1 : 0 ≤ 1 / (m : ℝ) := by positivity
  have h12 : 1 / (m : ℝ) ≤ 1 / (M_PR : ℝ) := one_div_le_one_div_of_le hmpr_pos (by exact_mod_cast hlo)
  have hp2lt : 1 / (M_PR : ℝ) < 1 := by unfold M_PR; norm_num
  split_ifs with h6
  · rw [one_mul]
    have hle : (LOAD_R97 : ℝ) * (1 / (M_PR : ℝ)) ≤ (k : ℝ) := by
      have hk6 : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h6
      have hnum : (LOAD_R97 : ℝ) * (1 / (M_PR : ℝ)) ≤ 6 := by
        unfold LOAD_R97 LIFETIME_SIGN R97_EARLY_CAP M_PR; push_cast; norm_num
      linarith
    exact binom_term_mono_of_le_div hp1 h12 hp2lt hk hle
  · refine (binom_term_le_ratio hp1 h12 hp2lt LOAD_R97 k).trans ?_
    exact mul_le_mul_of_nonneg_right (ratio_mpr_htinst_le hlo hhi k)
      (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg (by linarith) _))

/-- Concrete `(1 - 1/m)⁻¹ ^ k ≤ 1000001 / 1000000` for any `m ≥ M_PR` and `k ≤ 100` (covers `2 * Q_SPLIT - 1 = 43`). -/
theorem inv_one_sub_pow_le {m k : ℕ} (hm : M_PR ≤ m) (hk : k ≤ 100) :
    ((1 - 1 / (m : ℝ))⁻¹) ^ k ≤ (1000001 : ℝ) / 1000000 := by
  have hmpr_pos : (0 : ℝ) < (M_PR : ℝ) := by unfold M_PR; positivity
  have h1m_pos : (0 : ℝ) < 1 - 1 / (M_PR : ℝ) := by unfold M_PR; norm_num
  have hle : 1 - 1 / (M_PR : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    have : 1 / (m : ℝ) ≤ 1 / (M_PR : ℝ) := one_div_le_one_div_of_le hmpr_pos (by exact_mod_cast hm)
    linarith
  have hinv : (1 - 1 / (m : ℝ))⁻¹ ≤ (1 - 1 / (M_PR : ℝ))⁻¹ :=
    inv_anti₀ h1m_pos hle
  have hinv_ge1 : (1 : ℝ) ≤ (1 - 1 / (M_PR : ℝ))⁻¹ := by
    rw [one_le_inv₀ h1m_pos]; linarith [show (0 : ℝ) ≤ 1 / (M_PR : ℝ) by positivity]
  set ε : ℝ := (1 - 1 / (M_PR : ℝ))⁻¹ - 1
  have hε_le : (100 : ℝ) * ε ≤ (1 : ℝ) / 10000000 := by
    dsimp only [ε]; unfold M_PR; norm_num
  have hexp_bound : Real.exp ((1 : ℝ) / 10000000) ≤ (1000001 : ℝ) / 1000000 := by
    have hx : |(1 : ℝ) / 10000000| ≤ 1 := by norm_num
    have hb := Real.exp_bound hx (n := 3) (by norm_num)
    have hb' := (abs_sub_le_iff.mp hb).1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb'
    norm_num at hb'
    linarith
  calc ((1 - 1 / (m : ℝ))⁻¹) ^ k
      ≤ ((1 - 1 / (M_PR : ℝ))⁻¹) ^ k := pow_le_pow_left₀ (by positivity) hinv k
    _ ≤ ((1 - 1 / (M_PR : ℝ))⁻¹) ^ 100 := pow_le_pow_right₀ hinv_ge1 hk
    _ = (ε + 1) ^ 100 := by congr 1; dsimp only [ε]; ring
    _ ≤ (Real.exp ε) ^ 100 := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp ε) 100
    _ = Real.exp ((100 : ℝ) * ε) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ Real.exp ((1 : ℝ) / 10000000) := Real.exp_le_exp.mpr hε_le
    _ ≤ (1000001 : ℝ) / 1000000 := hexp_bound

/-- Concrete `(1 - 1/m)⁻¹ ^ 33 ≤ 1000001 / 1000000` for any `m ≥ M_PR`. -/
theorem inv_one_sub_pow33_le {m : ℕ} (hm : M_PR ≤ m) :
    ((1 - 1 / (m : ℝ))⁻¹) ^ 33 ≤ (1000001 : ℝ) / 1000000 :=
  inv_one_sub_pow_le hm (by decide)

end ShrincsGolfCandidate.M167_2832.TruncMaxForm
