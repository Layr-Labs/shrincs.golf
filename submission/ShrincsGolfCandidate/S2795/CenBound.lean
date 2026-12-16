-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import VCVio.OracleComp.ProbComp
import VCVio.EvalDist.Expectation

/-!
# Centred quadratic bound on `E[max(c, Y)]` (`CenBound.lean`), from `CentredBound.lean` of the 2,803 entry

`max c y ≤ c + (y - m)² / (4 (c - m))`, centred at `m = E[Y] - s`: upper bounds on the mean and on the variance are enough.
-/

namespace ShrincsGolfCandidate.S2795.Cen

open OracleComp OracleComp.EvalDist
open scoped BigOperators ENNReal

/-! ### 1. Pointwise -/

theorem max_le_centred_real {c m : ℝ} (y : ℝ) (h : m < c) :
    max c y ≤ c + (y - m) ^ 2 / (4 * (c - m)) := by
  have hd : 0 < 4 * (c - m) := by linarith
  apply max_le
  · have : 0 ≤ (y - m) ^ 2 / (4 * (c - m)) := by positivity
    linarith
  · have : y - c ≤ (y - m) ^ 2 / (4 * (c - m)) := by
      rw [le_div_iff₀ hd]; nlinarith [sq_nonneg (y + m - 2 * c)]
    linarith

/-- Subtraction-free `ℝ≥0∞` form, centred at `m - s`, with `k = 1 / (4 (c - m + s))`. -/
private theorem pointwise_shift {c m s k : ℝ} (hm : 0 ≤ m) (hmc : m < c) (hs : 0 ≤ s)
    (hk : k = 1 / (4 * (c - m + s))) (y : ℝ≥0∞) :
    max (ENNReal.ofReal c) y + ENNReal.ofReal (2 * k * m) * y + ENNReal.ofReal (2 * k * s * m) ≤
      ENNReal.ofReal (c + k * (m ^ 2 + s ^ 2)) + ENNReal.ofReal k * y ^ 2 +
        ENNReal.ofReal (2 * k * s) * y := by
  have hd : 0 < c - m + s := by linarith
  have hk0 : 0 < k := by rw [hk]; positivity
  have hc : 0 ≤ c := by linarith
  rcases eq_or_ne y ⊤ with rfl | hy
  · have : ENNReal.ofReal k * (⊤ : ℝ≥0∞) ^ 2 = ⊤ := by
      rw [ENNReal.top_pow (by norm_num), ENNReal.mul_top (ENNReal.ofReal_pos.mpr hk0).ne']
    rw [this]; simp
  · obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ y = ENNReal.ofReal r :=
      ⟨y.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hy).symm⟩
    rw [← ENNReal.ofReal_max, ← ENNReal.ofReal_pow hr,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hk0.le,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (le_max_of_le_left hc) (by positivity),
      ← ENNReal.ofReal_add (add_nonneg (le_max_of_le_left hc) (by positivity)) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h := max_le_centred_real r (show m - s < c by linarith)
    have he : (r - (m - s)) ^ 2 / (4 * (c - (m - s))) = k * (r - (m - s)) ^ 2 := by
      rw [hk, show c - (m - s) = c - m + s by ring]; ring
    rw [he] at h
    nlinarith

private theorem ev_const_mul {α : Type} (mx : ProbComp α) (c : ℝ≥0∞) (g : α → ℝ≥0∞) :
    expectedValue mx (fun x => c * g x) = c * expectedValue mx g := by
  simp only [mul_comm c]; exact expectedValue_mul_const mx g c

private theorem ev_constB {α : Type} (mx : ProbComp α) (c : ℝ≥0∞) :
    expectedValue mx (fun _ => c) = c :=
  expectedValue_const (by simp) c

private theorem ev_shift {α : Type} (mx : ProbComp α) {c m s k : ℝ} (hm : 0 ≤ m) (hmc : m < c)
    (hs : 0 ≤ s) (hk : k = 1 / (4 * (c - m + s))) (Y : α → ℝ≥0∞) :
    expectedValue mx (fun x => max (ENNReal.ofReal c) (Y x)) +
        ENNReal.ofReal (2 * k * m) * expectedValue mx Y + ENNReal.ofReal (2 * k * s * m) ≤
      ENNReal.ofReal (c + k * (m ^ 2 + s ^ 2)) +
        ENNReal.ofReal k * expectedValue mx (fun x => Y x ^ 2) +
        ENNReal.ofReal (2 * k * s) * expectedValue mx Y := by
  have h := expectedValue_mono mx fun x => pointwise_shift hm hmc hs hk (Y x)
  simpa only [expectedValue_add, ev_constB, ev_const_mul] using h

/-! ### 2. Averaged forms -/

/-- **Upper bounds only.** `E[Y] ≤ μ < c` and `Var(Y) ≤ v` (written `E[Y²] ≤ E[Y]² + v`) give
    `E[max(c, Y)] ≤ c + (v + s²) / (4 (c - μ + s))` for every `s ≥ 0`. -/
theorem ev_max_le_shift {α : Type} (mx : ProbComp α) {cR muR vR s : ℝ}
    (hmu : 0 ≤ muR) (hmuc : muR < cR) (hv : 0 ≤ vR) (hs : 0 ≤ s) (Y : α → ℝ≥0∞)
    (h1 : expectedValue mx Y ≤ ENNReal.ofReal muR)
    (h2 : expectedValue mx (fun x => Y x ^ 2) ≤ expectedValue mx Y ^ 2 + ENNReal.ofReal vR) :
    expectedValue mx (fun x => max (ENNReal.ofReal cR) (Y x)) ≤
      ENNReal.ofReal (cR + (vR + s ^ 2) / (4 * (cR - muR + s))) := by
  obtain ⟨m, hm, hmE⟩ : ∃ m : ℝ, 0 ≤ m ∧ expectedValue mx Y = ENNReal.ofReal m :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)).symm⟩
  rw [hmE] at h1 h2
  have hmmu : m ≤ muR := (ENNReal.ofReal_le_ofReal_iff hmu).mp h1
  have hmc : m < cR := by linarith
  have hd : 0 < cR - m + s := by linarith
  have hd' : 0 < cR - muR + s := by linarith
  have hc : 0 ≤ cR := by linarith
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 1 / (4 * (cR - m + s)) := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; positivity
  have h := ev_shift mx hm hmc hs hk Y
  rw [hmE] at h
  rw [← ENNReal.ofReal_pow hm, ← ENNReal.ofReal_add (by positivity) hv] at h2
  have h3 := h.trans (add_le_add_left (add_le_add_right (mul_le_mul_right h2 (ENNReal.ofReal k)) _) _)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hk0.le,
    ← ENNReal.ofReal_mul (by positivity), add_assoc,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    show cR + k * (m ^ 2 + s ^ 2) + k * (m ^ 2 + vR) + 2 * k * s * m =
      (cR + k * (vR + s ^ 2)) + (2 * k * m * m + 2 * k * s * m) by ring,
    ENNReal.ofReal_add (p := cR + k * (vR + s ^ 2)) (by positivity) (by positivity)] at h3
  refine ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h3).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have : k * (vR + s ^ 2) = (vR + s ^ 2) / (4 * (cR - m + s)) := by rw [hk]; ring
  rw [this]
  gcongr

/-- **Centred bound with a split**: mean and variance of `fLo`, mean of `fHi`. -/
theorem ev_max_le_centred_ofReal {α : Type} (mx : ProbComp α)
    {cR aR muLoR vLoR muHiR s : ℝ} (ha : 0 ≤ aR) (hlo : 0 ≤ muLoR) (hloc : aR * muLoR < cR)
    (hv : 0 ≤ vLoR) (hhi : 0 ≤ muHiR) (hs : 0 ≤ s)
    (f fLo fHi : α → ℝ≥0∞)
    (hsplit : ∀ x, f x ≤ fLo x + fHi x)
    (hLo1 : expectedValue mx fLo ≤ ENNReal.ofReal muLoR)
    (hLo2 : expectedValue mx (fun x => fLo x ^ 2) ≤
      expectedValue mx fLo ^ 2 + ENNReal.ofReal vLoR)
    (hHi : expectedValue mx fHi ≤ ENNReal.ofReal muHiR) :
    expectedValue mx (fun x => max (ENNReal.ofReal cR) (ENNReal.ofReal aR * f x)) ≤
      ENNReal.ofReal (cR + (aR ^ 2 * vLoR + s ^ 2) / (4 * (cR - aR * muLoR + s)) + aR * muHiR) := by
  have hmu : 0 ≤ aR * muLoR := mul_nonneg ha hlo
  have hd : 0 < cR - aR * muLoR + s := by linarith
  have hc : 0 ≤ cR := by linarith
  have hpt : ∀ x, max (ENNReal.ofReal cR) (ENNReal.ofReal aR * f x) ≤
      max (ENNReal.ofReal cR) (ENNReal.ofReal aR * fLo x) + ENNReal.ofReal aR * fHi x := fun x =>
    max_le ((le_max_left _ _).trans le_self_add)
      ((mul_le_mul' le_rfl (hsplit x)).trans
        (by rw [mul_add]; exact add_le_add (le_max_right _ _) le_rfl))
  have hmain := ev_max_le_shift mx hmu hloc (by positivity : 0 ≤ aR ^ 2 * vLoR) hs
    (fun x => ENNReal.ofReal aR * fLo x)
    (by rw [ev_const_mul, ENNReal.ofReal_mul ha]; gcongr)
    (by
      simp only [mul_pow]
      rw [ev_const_mul, ev_const_mul, mul_pow, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow ha, ← mul_add]
      gcongr)
  refine (expectedValue_mono mx hpt).trans ?_
  rw [expectedValue_add, ev_const_mul, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul ha]
  gcongr

end ShrincsGolfCandidate.S2795.Cen
