import VCVio.OracleComp.ProbComp
import VCVio.EvalDist.Expectation

/-!
# Centred quadratic bound on `E[max(c, Y)]` (`CentredBound.lean`)

`TruncMaxForm` uses `max c y ≤ c + y² / (4c)`. Centring the square at `m < c` gives
`max c y ≤ c + (y - m)² / (4 (c - m))`, so the second moment is replaced by the variance.

Which bounds may be relaxed:
* upper bounds on the mean and on the *variance* are enough (`ev_max_le_shift`, `ev_max_le_centred`);
* with an upper bound on the *second moment*, the mean must be bounded from *below*
  (`ev_max_le_of_mean_ge`). The version with two upper bounds is false
  (`centred_secondMoment_upper_false`).

The free shift `s ≥ 0` centres at `E[Y] - s`. `s = 0` is the plain centred bound; the best value is
`s = √((c - μ)² + v) - (c - μ)`.
-/

namespace ShrincsGolfCandidate.M167_2832.CentredBound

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

private theorem ev_const {α : Type} (mx : ProbComp α) (c : ℝ≥0∞) :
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
  simpa only [expectedValue_add, ev_const, ev_const_mul] using h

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

/-- **Upper bounds only, plain centred form** (`s = 0`). -/
theorem ev_max_le_centred {α : Type} (mx : ProbComp α) {cR muR vR : ℝ}
    (hmu : 0 ≤ muR) (hmuc : muR < cR) (hv : 0 ≤ vR) (Y : α → ℝ≥0∞)
    (h1 : expectedValue mx Y ≤ ENNReal.ofReal muR)
    (h2 : expectedValue mx (fun x => Y x ^ 2) ≤ expectedValue mx Y ^ 2 + ENNReal.ofReal vR) :
    expectedValue mx (fun x => max (ENNReal.ofReal cR) (Y x)) ≤
      ENNReal.ofReal (cR + vR / (4 * (cR - muR))) := by
  simpa using ev_max_le_shift mx hmu hmuc hv le_rfl Y h1 h2

/-- **Exact form:** `E[max(c, Y)] ≤ c + Var(Y) / (4 (c - E[Y]))` when `E[Y] < c`. -/
theorem ev_max_le_variance {α : Type} (mx : ProbComp α) {c : ℝ≥0∞} (hct : c ≠ ⊤) (Y : α → ℝ≥0∞)
    (h : expectedValue mx Y < c) :
    expectedValue mx (fun x => max c (Y x)) ≤
      c + (expectedValue mx (fun x => Y x ^ 2) - expectedValue mx Y ^ 2) /
        (4 * (c - expectedValue mx Y)) := by
  have hE : expectedValue mx Y ≠ ⊤ := h.ne_top
  have hden : 4 * (c - expectedValue mx Y) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.sub_ne_top hct)
  rcases eq_or_ne (expectedValue mx (fun x => Y x ^ 2) - expectedValue mx Y ^ 2) ⊤ with hV | hV
  · rw [hV, ENNReal.top_div_of_ne_top hden]; simp
  · have hlt : (expectedValue mx Y).toReal < c.toReal := (ENNReal.toReal_lt_toReal hE hct).mpr h
    have key := ev_max_le_centred mx (cR := c.toReal) (muR := (expectedValue mx Y).toReal)
      (vR := (expectedValue mx (fun x => Y x ^ 2) - expectedValue mx Y ^ 2).toReal)
      ENNReal.toReal_nonneg hlt ENNReal.toReal_nonneg Y (ENNReal.ofReal_toReal hE).ge
      (by rw [ENNReal.ofReal_toReal hV]; exact le_add_tsub)
    have hd : 0 < 4 * (c.toReal - (expectedValue mx Y).toReal) := by linarith
    rwa [ENNReal.ofReal_add ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg hd.le),
      ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hct,
      ENNReal.ofReal_toReal hE, ENNReal.ofReal_toReal hV, ENNReal.ofReal_ofNat] at key

/-- **Second-moment form:** an upper bound on `E[Y²]` needs a *lower* bound `lo ≤ E[Y]`. -/
theorem ev_max_le_of_mean_ge {α : Type} (mx : ProbComp α) {cR loR m2R : ℝ}
    (hlo : 0 ≤ loR) (hloc : loR < cR) (hm2 : loR ^ 2 ≤ m2R) (Y : α → ℝ≥0∞)
    (h1 : ENNReal.ofReal loR ≤ expectedValue mx Y)
    (h2 : expectedValue mx (fun x => Y x ^ 2) ≤ ENNReal.ofReal m2R) :
    expectedValue mx (fun x => max (ENNReal.ofReal cR) (Y x)) ≤
      ENNReal.ofReal (cR + (m2R - loR ^ 2) / (4 * (cR - loR))) := by
  have hc : 0 ≤ cR := by linarith
  have hd : 0 < cR - loR := by linarith
  have hm20 : 0 ≤ m2R := (sq_nonneg _).trans hm2
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 1 / (4 * (cR - loR + 0)) := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk, add_zero]; positivity
  have h := ev_shift mx hlo hloc le_rfl hk Y
  simp only [mul_zero, zero_mul, ENNReal.ofReal_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at h
  have h3 : expectedValue mx (fun x => max (ENNReal.ofReal cR) (Y x)) +
      ENNReal.ofReal (2 * k * loR) * ENNReal.ofReal loR ≤
      ENNReal.ofReal (cR + k * loR ^ 2) + ENNReal.ofReal k * ENNReal.ofReal m2R :=
    (by gcongr : _ ≤ _).trans (h.trans (by gcongr))
  have hdiff : 0 ≤ m2R - loR ^ 2 := by linarith
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hk0.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    show cR + k * loR ^ 2 + k * m2R = (cR + k * (m2R - loR ^ 2)) + 2 * k * loR * loR by ring,
    ENNReal.ofReal_add (p := cR + k * (m2R - loR ^ 2)) (by positivity) (by positivity)] at h3
  refine ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h3).trans (le_of_eq ?_)
  rw [hk, add_zero]; congr 1; ring

/-- The second-moment form with an *upper* bound on the mean is false: `Y = 2` with probability
    `1/8` and `0` otherwise, `c = 1`, `E[Y] = 1/4 ≤ μ = 7/10`, `E[Y²] = M = 1/2 ≥ μ²`. -/
theorem centred_secondMoment_upper_false :
    ¬ ∀ (Y : Fin 8 → ℝ) (c mu M : ℝ), (∀ i, 0 ≤ Y i) → mu < c → mu ^ 2 ≤ M →
      (∑ i, Y i) / 8 ≤ mu → (∑ i, Y i ^ 2) / 8 ≤ M →
      (∑ i, max c (Y i)) / 8 ≤ c + (M - mu ^ 2) / (4 * (c - mu)) := by
  intro h
  have := h ![2, 0, 0, 0, 0, 0, 0, 0] 1 (7 / 10) (1 / 2)
    (fun i => by fin_cases i <;> simp) (by norm_num) (by norm_num)
    (by simp [Fin.sum_univ_succ]; norm_num) (by simp [Fin.sum_univ_succ]; norm_num)
  simp [Fin.sum_univ_succ] at this
  norm_num at this

/-! ### 3. Replacement for `TruncMaxForm.ev_max_le_quad_ofReal` -/

/-- Turns `E[f²] ≤ κ E[f]² + w` (the shape of `secondMoment_covDen_trunc_le`) and `E[f] ≤ μ`
    into the variance hypothesis with `v = (κ - 1) μ² + w`. -/
theorem variance_of_kappa {α : Type} (mx : ProbComp α) {kap muR w : ℝ} (hkap : 1 ≤ kap)
    (hmu : 0 ≤ muR) (hw : 0 ≤ w) (f : α → ℝ≥0∞)
    (h1 : expectedValue mx f ≤ ENNReal.ofReal muR)
    (h2 : expectedValue mx (fun x => f x ^ 2) ≤
      ENNReal.ofReal kap * expectedValue mx f ^ 2 + ENNReal.ofReal w) :
    expectedValue mx (fun x => f x ^ 2) ≤
      expectedValue mx f ^ 2 + ENNReal.ofReal ((kap - 1) * muR ^ 2 + w) := by
  have hk : 0 ≤ kap - 1 := by linarith
  refine h2.trans ?_
  rw [ENNReal.ofReal_add (by positivity) hw, ← add_assoc, ENNReal.ofReal_mul hk,
    ENNReal.ofReal_pow hmu]
  gcongr
  calc ENNReal.ofReal kap * expectedValue mx f ^ 2
      = expectedValue mx f ^ 2 + ENNReal.ofReal (kap - 1) * expectedValue mx f ^ 2 := by
        rw [show kap = 1 + (kap - 1) by ring, ENNReal.ofReal_add one_pos.le hk, ENNReal.ofReal_one,
          add_mul, one_mul, show 1 + (kap - 1) - 1 = kap - 1 by ring]
    _ ≤ _ := by gcongr

/-- Same shape as `TruncMaxForm.ev_max_le_quad_ofReal`, with mean and variance bounds on `fLo`
    in place of its second moment. -/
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

end ShrincsGolfCandidate.M167_2832.CentredBound
