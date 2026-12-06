import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DirectBridge
import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcBridge
import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.OccEval
import ShrincsGolfCandidate.Lib.VarDecompCore

/-!
# `Cubic3S` (`C2+`, `S = 2,851 B`) Master Occupancy, `Cov2`, Linear `MaxForm`, and `O5` Closure (`MaxForm3S.lean`)

Combines:
* `DirectBridge.cover1_bodyDirectCovered_eq_exact3D` (exact 3D De Bruijn Markov identity),
* `UcBridge.uc_k1_bound` & `UcBridge.uc_rest_bound` (100%-sound v8 upward-closure bounds for `q ≤ 84`),
* `DirectBase.{cfun_bodyDirectCovered_le_thetaMax, cfun_bodyCoveredGT_le_thetaK1, cfun_bodyCoveredGT_le_leafMax}`,
* `OccEval.{avg_direct_le_muDir, avg_direct_cov2_le_m2Dir, avg_uc_le_muUc, avg_uc_cov2_le_m2Uc, o5_cubic3s_closed}`,
* `Lib.VarDecomp.{mean_covDen, secondMoment_covDen, eAvg2_le_sq}`

to export for ANY finite accepted position type `Pos` with `M_PR_FLOOR ≤ Fintype.card Pos`
(`M_PR_FLOOR = 126,272,000,000`, `98.00%` of `HT_INST`) and ANY signing load `n ≤ N_LOAD = 2^40 + 2^31 + 2^20`:
1. `mean_covDen_le_muTot` & `mean_hmsgOut_le_muTot`: `E[covDen] ≤ muTot_C2PLUS` (`9006031728959 / 2^160`).
2. `secondMoment_covDen_le_m2Tot` & `secondMoment_hmsgOut_le_m2Tot`: `E[covDen^2] ≤ m2Tot_C2PLUS`.
3. `maxForm_covDen_le_B_C2PLUS` & `maxForm_hmsgOut_le_B_C2PLUS`: linear `MaxForm` bound `≤ B_C2PLUS`.
4. `o5_cubic3s_ready`: full `O5` closure `≤ Q / 2^127` for EVERY `1 ≤ Q ≤ 2^127` (`+1.615%` headroom!).

No `sorry`, no `admit`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.MaxForm3S

open OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Codebook (HMsgOut)
open ShrincsGolfCandidate.Cubic3S.Security.CoverGT
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalMid (SCALE_160)
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPSound
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardSound
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cov2
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.OccEval
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DirectBridge
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcBridge
open ShrincsGolfCandidate.Lib.VarDecomp
open ShrincsGolfCandidate.Lib.PmfUb320
open ShrincsGolfCandidate.Lib.NegAssoc (avg avg_mono_fn)
open scoped ENNReal

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

private theorem scale160_cast_eq : (SCALE_160 : ℝ) = (2 ^ 160 : ℝ) := by
  unfold SCALE_160; norm_num

private theorem scale160_253_cast_eq : ((SCALE_160 * 2 ^ 53 : ℕ) : ℝ) = (2 ^ 213 : ℝ) := by
  unfold SCALE_160; push_cast; norm_num

private theorem cover1R_le_one (q : ℕ) : cover1R bodyDist bodyCoveredGT q ≤ 1 := by
  have h := ENNReal.toReal_mono ENNReal.one_ne_top (cover1_le_one bodyDist bodyCoveredGT q)
  simpa [cover1R] using h

/-! ### 1. Per-Load `cover1` and `pairCover` Bounds (`q ≤ 84`) -/

private theorem support_sampleList_length {α : Type} (d : ProbComp α) :
    ∀ (q : ℕ) (P : List α), P ∈ support (sampleList d q) → P.length = q
  | 0, P, hP => by
      simp only [sampleList, support_pure, Set.mem_singleton_iff] at hP
      subst hP; rfl
  | q + 1, P, hP => by
      simp only [sampleList, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hP
      rcases hP with ⟨x, _, xs, hxs, rfl⟩
      simp [support_sampleList_length d q xs hxs]

private theorem ev_le_of_support_le {α : Type} (mx : ProbComp α) {f g : α → ℝ≥0∞}
    (h : ∀ x ∈ support mx, f x ≤ g x) :
    expectedValue mx f ≤ expectedValue mx g := by
  simp only [expectedValue_def]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ support mx
  · exact mul_le_mul' le_rfl (h x hx)
  · rw [probOutput_eq_zero_of_not_mem_support hx, zero_mul, zero_mul]

/-- Pointwise decomposition of `cfun bodyDist bodyCoveredGT P` into direct + `E_k1` excess + `E_rest`. -/
theorem cfun_bodyCoveredGT_decomp (P : List HMsgBody) :
    cfun bodyDist bodyCoveredGT P ≤
      cfun bodyDist bodyDirectCovered P +
      ind (E_k1 P) * expectedValue bodyDist (fun t => ind (bodyCoveredGT P t ∧ ¬ bodyDirectCovered P t)) +
      ind (E_rest P) * cfun bodyDist bodyCoveredGT P := by
  by_cases hcl : E_close P
  · rcases E_close_imp_k1_or_rest hcl with hk1 | hrest
    · -- Under `E_k1 P`: `1_{GT} ≤ 1_{Dir} + 1_{GT ∧ ¬ Dir}`
      have hpt : cfun bodyDist bodyCoveredGT P ≤
          cfun bodyDist bodyDirectCovered P +
            expectedValue bodyDist (fun t => ind (bodyCoveredGT P t ∧ ¬ bodyDirectCovered P t)) := by
        unfold cfun
        rw [← expectedValue_add]
        refine expectedValue_mono bodyDist fun t => ?_
        unfold ind
        by_cases hd : bodyDirectCovered P t <;> by_cases hg : bodyCoveredGT P t <;> simp [hd, hg]
      have h1 : ind (E_k1 P) = 1 := by unfold ind; simp [hk1]
      rw [h1, one_mul]
      exact hpt.trans le_self_add
    · have h1 : ind (E_rest P) = 1 := by unfold ind; simp [hrest]
      rw [h1, one_mul]
      exact le_add_self
  · have heq : cfun bodyDist bodyCoveredGT P = cfun bodyDist bodyDirectCovered P := by
      unfold cfun; congr 1; funext t
      have hiff := bodyCoveredGT_iff_direct_of_not_close hcl t
      exact congrArg ind (propext hiff)
    rw [heq]
    exact le_self_add.trans le_self_add

/-- **Per-Load First-Moment Bound (`q ≤ 84`)**:
    `cover1R bodyDist bodyCoveredGT q ≤ exact3D q + min 1 (exactUcR0 q + exactUcK1 q + exactUcRest q)`. -/
theorem cover1R_bodyCoveredGT_le (q : ℕ) (hq : q ≤ 84) :
    cover1R bodyDist bodyCoveredGT q ≤
      (exact3D q : ℝ) + min 1 ((exactUcR0 q : ℝ) + (exactUcK1 q : ℝ) + (exactUcRest q : ℝ)) := by
  have h1 : cover1 bodyDist bodyCoveredGT q ≤
      ENNReal.ofReal ((exact3D q : ℚ) : ℝ) +
      ENNReal.ofReal ((exactUcK1 q : ℚ) : ℝ) +
      ENNReal.ofReal ((exactUcRest q : ℚ) : ℝ) := by
    unfold cover1
    calc expectedValue (sampleList bodyDist q) (cfun bodyDist bodyCoveredGT)
        ≤ expectedValue (sampleList bodyDist q) (fun P =>
            cfun bodyDist bodyDirectCovered P +
            ind (E_k1 P) * expectedValue bodyDist (fun t => ind (bodyCoveredGT P t ∧ ¬ bodyDirectCovered P t)) +
            ind (E_rest P) * cfun bodyDist bodyCoveredGT P) :=
          expectedValue_mono _ cfun_bodyCoveredGT_decomp
      _ = cover1 bodyDist bodyDirectCovered q +
          expectedValue (sampleList bodyDist q) (fun P =>
            ind (E_k1 P) * expectedValue bodyDist (fun t => ind (bodyCoveredGT P t ∧ ¬ bodyDirectCovered P t))) +
          expectedValue (sampleList bodyDist q) (fun P =>
            ind (E_rest P) * cfun bodyDist bodyCoveredGT P) := by
          simp only [expectedValue_add]; rfl
      _ ≤ ENNReal.ofReal ((exact3D q : ℚ) : ℝ) +
          ENNReal.ofReal ((exactUcK1 q : ℚ) : ℝ) +
          ENNReal.ofReal ((exactUcRest q : ℚ) : ℝ) := by
          rw [cover1_bodyDirectCovered_eq_exact3D q]
          exact add_le_add (add_le_add le_rfl (uc_k1_bound q hq)) (uc_rest_bound q hq)
  have hle1 : cover1R bodyDist bodyCoveredGT q ≤ 1 := cover1R_le_one q
  have hdir_nn : (0 : ℝ) ≤ (exact3D q : ℝ) := by exact_mod_cast exact3D_nonneg q
  have hk1_nn : (0 : ℝ) ≤ (exactUcK1 q : ℝ) := by exact_mod_cast exactUcK1_nonneg q
  have hrest_nn : (0 : ℝ) ≤ (exactUcRest q : ℝ) := by exact_mod_cast exactUcRest_nonneg q
  have hr0 : (exactUcR0 q : ℝ) = 0 := by simp [exactUcR0]
  rw [hr0, zero_add]
  by_cases hsum1 : (exactUcK1 q : ℝ) + (exactUcRest q : ℝ) ≤ 1
  · rw [min_eq_right hsum1]
    have h1' : cover1 bodyDist bodyCoveredGT q ≤
        ENNReal.ofReal ((exact3D q : ℝ) + ((exactUcK1 q : ℝ) + (exactUcRest q : ℝ))) := by
      refine h1.trans_eq ?_
      rw [← ENNReal.ofReal_add hdir_nn hk1_nn, ← ENNReal.ofReal_add (add_nonneg hdir_nn hk1_nn) hrest_nn]
      congr 1; ring
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1'
    rw [ENNReal.toReal_ofReal (by linarith)] at hto
    exact hto
  · rw [min_eq_left (le_of_not_ge hsum1)]
    linarith [hle1]

/-- Pointwise quadratic decomposition of `(cfun bodyDist bodyCoveredGT P)^2` for `P.length = q`. -/
theorem cfun_sq_bodyCoveredGT_decomp {q : ℕ} {P : List HMsgBody} (hlen : P.length = q) :
    cfun bodyDist bodyCoveredGT P ^ 2 ≤
      ENNReal.ofReal ((thetaMax q : ℚ) : ℝ) * cfun bodyDist bodyDirectCovered P +
      ENNReal.ofReal (2 * ((thetaK1 q : ℚ) : ℝ)) *
        (ind (E_k1 P) * expectedValue bodyDist (fun t => ind (bodyCoveredGT P t ∧ ¬ bodyDirectCovered P t))) +
      ENNReal.ofReal ((leafMax q : ℚ) : ℝ) * (ind (E_rest P) * cfun bodyDist bodyCoveredGT P) := by
  have hthM : cfun bodyDist bodyDirectCovered P ≤ ENNReal.ofReal ((thetaMax q : ℚ) : ℝ) := by
    simpa [hlen] using cfun_bodyDirectCovered_le_thetaMax P
  have hthL : cfun bodyDist bodyCoveredGT P ≤ ENNReal.ofReal ((leafMax q : ℚ) : ℝ) := by
    simpa [hlen] using cfun_bodyCoveredGT_le_leafMax P
  by_cases hcl : E_close P
  · rcases E_close_imp_k1_or_rest hcl with hk1 | hrest
    · have hthK : cfun bodyDist bodyCoveredGT P ≤ ENNReal.ofReal ((thetaK1 q : ℚ) : ℝ) := by
        simpa [hlen] using cfun_bodyCoveredGT_le_thetaK1_of_E_k1 hk1
      set a := cfun bodyDist bodyDirectCovered P
      set b := expectedValue bodyDist (fun t => ind (bodyCoveredGT P t ∧ ¬ bodyDirectCovered P t))
      set c := cfun bodyDist bodyCoveredGT P
      have hab : c ≤ a + b := by
        unfold c a b cfun
        rw [← expectedValue_add]
        refine expectedValue_mono bodyDist fun t => ?_
        unfold ind
        by_cases hd : bodyDirectCovered P t <;> by_cases hg : bodyCoveredGT P t <;> simp [hd, hg]
      have ha_le_c : a ≤ c :=
        expectedValue_mono bodyDist fun t => ind_mono (bodyDirectCovered_imp_GT P t)
      have ha_le_K : a ≤ ENNReal.ofReal ((thetaK1 q : ℚ) : ℝ) := ha_le_c.trans hthK
      have h2K : ENNReal.ofReal ((thetaK1 q : ℚ) : ℝ) + ENNReal.ofReal ((thetaK1 q : ℚ) : ℝ) =
          ENNReal.ofReal (2 * ((thetaK1 q : ℚ) : ℝ)) := by
        have hnn : (0 : ℝ) ≤ ((thetaK1 q : ℚ) : ℝ) := by
          unfold thetaK1 leafMax; positivity
        rw [← ENNReal.ofReal_add hnn hnn]; congr 1; ring
      have hsq_le : c ^ 2 ≤ ENNReal.ofReal ((thetaMax q : ℚ) : ℝ) * a +
          ENNReal.ofReal (2 * ((thetaK1 q : ℚ) : ℝ)) * b := by
        calc c ^ 2 = c * c := sq c
          _ ≤ c * (a + b) := mul_le_mul' le_rfl hab
          _ = c * a + c * b := mul_add c a b
          _ ≤ (a + b) * a + ENNReal.ofReal ((thetaK1 q : ℚ) : ℝ) * b :=
              add_le_add (mul_le_mul' hab le_rfl) (mul_le_mul' hthK le_rfl)
          _ = a * a + (a + ENNReal.ofReal ((thetaK1 q : ℚ) : ℝ)) * b := by ring
          _ ≤ ENNReal.ofReal ((thetaMax q : ℚ) : ℝ) * a +
              (ENNReal.ofReal ((thetaK1 q : ℚ) : ℝ) + ENNReal.ofReal ((thetaK1 q : ℚ) : ℝ)) * b :=
              add_le_add (mul_le_mul' hthM le_rfl) (mul_le_mul' (add_le_add ha_le_K le_rfl) le_rfl)
          _ = ENNReal.ofReal ((thetaMax q : ℚ) : ℝ) * a + ENNReal.ofReal (2 * ((thetaK1 q : ℚ) : ℝ)) * b := by
              rw [h2K]
      have h1 : ind (E_k1 P) = 1 := by unfold ind; simp [hk1]
      rw [h1, one_mul]
      exact hsq_le.trans le_self_add
    · have h1 : ind (E_rest P) = 1 := by unfold ind; simp [hrest]
      rw [h1, one_mul]
      calc cfun bodyDist bodyCoveredGT P ^ 2
          = cfun bodyDist bodyCoveredGT P * cfun bodyDist bodyCoveredGT P := sq _
        _ ≤ ENNReal.ofReal ((leafMax q : ℚ) : ℝ) * cfun bodyDist bodyCoveredGT P :=
            mul_le_mul' hthL le_rfl
        _ ≤ _ := le_add_self
  · have heq : cfun bodyDist bodyCoveredGT P = cfun bodyDist bodyDirectCovered P := by
      unfold cfun; congr 1; funext t
      have hiff := bodyCoveredGT_iff_direct_of_not_close hcl t
      exact congrArg ind (propext hiff)
    rw [heq]
    calc cfun bodyDist bodyDirectCovered P ^ 2
        = cfun bodyDist bodyDirectCovered P * cfun bodyDist bodyDirectCovered P := sq _
      _ ≤ ENNReal.ofReal ((thetaMax q : ℚ) : ℝ) * cfun bodyDist bodyDirectCovered P :=
          mul_le_mul' hthM le_rfl
      _ ≤ _ := le_self_add.trans le_self_add

/-- **Per-Load Second-Moment (`pairCover`) Bound (`q ≤ 84`)**:
    `pairCoverR bodyDist bodyCoveredGT q ≤ thetaMax q * exact3D q + min 1 (thetaR0 q * exactUcR0 q + 2 * thetaK1 q * exactUcK1 q + leafMax q * exactUcRest q)`. -/
theorem pairCoverR_bodyCoveredGT_le (q : ℕ) (hq : q ≤ 84) :
    pairCoverR bodyDist bodyCoveredGT q ≤
      (thetaMax q : ℝ) * (exact3D q : ℝ) +
      min 1 ((thetaR0 q : ℝ) * (exactUcR0 q : ℝ) +
             2 * (thetaK1 q : ℝ) * (exactUcK1 q : ℝ) +
             (leafMax q : ℝ) * (exactUcRest q : ℝ)) := by
  have h1 : pairCover bodyDist bodyCoveredGT q ≤
      ENNReal.ofReal ((thetaMax q : ℚ) : ℝ) * ENNReal.ofReal ((exact3D q : ℚ) : ℝ) +
      ENNReal.ofReal (2 * ((thetaK1 q : ℚ) : ℝ)) * ENNReal.ofReal ((exactUcK1 q : ℚ) : ℝ) +
      ENNReal.ofReal ((leafMax q : ℚ) : ℝ) * ENNReal.ofReal ((exactUcRest q : ℚ) : ℝ) := by
    unfold pairCover
    calc expectedValue (sampleList bodyDist q) (fun P => cfun bodyDist bodyCoveredGT P ^ 2)
        ≤ expectedValue (sampleList bodyDist q) (fun P =>
            ENNReal.ofReal ((thetaMax q : ℚ) : ℝ) * cfun bodyDist bodyDirectCovered P +
            ENNReal.ofReal (2 * ((thetaK1 q : ℚ) : ℝ)) *
              (ind (E_k1 P) * expectedValue bodyDist (fun t => ind (bodyCoveredGT P t ∧ ¬ bodyDirectCovered P t))) +
            ENNReal.ofReal ((leafMax q : ℚ) : ℝ) * (ind (E_rest P) * cfun bodyDist bodyCoveredGT P)) :=
          ev_le_of_support_le _ fun P hP => cfun_sq_bodyCoveredGT_decomp (support_sampleList_length bodyDist q P hP)
      _ = ENNReal.ofReal ((thetaMax q : ℚ) : ℝ) * cover1 bodyDist bodyDirectCovered q +
          ENNReal.ofReal (2 * ((thetaK1 q : ℚ) : ℝ)) *
            expectedValue (sampleList bodyDist q) (fun P =>
              ind (E_k1 P) * expectedValue bodyDist (fun t => ind (bodyCoveredGT P t ∧ ¬ bodyDirectCovered P t))) +
          ENNReal.ofReal ((leafMax q : ℚ) : ℝ) *
            expectedValue (sampleList bodyDist q) (fun P => ind (E_rest P) * cfun bodyDist bodyCoveredGT P) := by
          simp only [expectedValue_add, ev_const_mul]; rfl
      _ ≤ _ := by
          rw [cover1_bodyDirectCovered_eq_exact3D q]
          exact add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl (uc_k1_bound q hq)))
            (mul_le_mul' le_rfl (uc_rest_bound q hq))
  have hthM_nn : (0 : ℝ) ≤ (thetaMax q : ℝ) := by exact_mod_cast thetaMax_nonneg q
  have hdir_nn : (0 : ℝ) ≤ (exact3D q : ℝ) := by exact_mod_cast exact3D_nonneg q
  have hthK_nn : (0 : ℝ) ≤ (thetaK1 q : ℝ) := by unfold thetaK1 leafMax; positivity
  have hk1_nn  : (0 : ℝ) ≤ (exactUcK1 q : ℝ) := by exact_mod_cast exactUcK1_nonneg q
  have hlf_nn  : (0 : ℝ) ≤ (leafMax q : ℝ) := by exact_mod_cast leafMax_nonneg q
  have hrest_nn : (0 : ℝ) ≤ (exactUcRest q : ℝ) := by exact_mod_cast exactUcRest_nonneg q
  have hr0 : (exactUcR0 q : ℝ) = 0 := by simp [exactUcR0]
  rw [hr0, mul_zero, zero_add]
  by_cases hsum1 : 2 * (thetaK1 q : ℝ) * (exactUcK1 q : ℝ) + (leafMax q : ℝ) * (exactUcRest q : ℝ) ≤ 1
  · rw [min_eq_right hsum1]
    have h1' : pairCover bodyDist bodyCoveredGT q ≤
        ENNReal.ofReal ((thetaMax q : ℝ) * (exact3D q : ℝ) +
          (2 * (thetaK1 q : ℝ) * (exactUcK1 q : ℝ) + (leafMax q : ℝ) * (exactUcRest q : ℝ))) := by
      refine h1.trans_eq ?_
      rw [← ENNReal.ofReal_mul hthM_nn, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * (thetaK1 q : ℝ)),
          ← ENNReal.ofReal_mul hlf_nn,
          ← ENNReal.ofReal_add (mul_nonneg hthM_nn hdir_nn) (mul_nonneg (by positivity) hk1_nn),
          ← ENNReal.ofReal_add (by positivity) (mul_nonneg hlf_nn hrest_nn)]
      congr 1; ring
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1'
    rw [ENNReal.toReal_ofReal (by positivity)] at hto
    exact hto
  · rw [min_eq_left (le_of_not_ge hsum1)]
    have := pairCoverR_le_one bodyDist (cov := bodyCoveredGT) q
    nlinarith [mul_nonneg hthM_nn hdir_nn]

/-! ### 2. Binomial-Averaged First & Second Moment Theorems (`inst ≥ M_PR_FLOOR`, `n ≤ N_LOAD`) -/

private theorem avg_cut84_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P A B : ℕ → ℝ) (hPm : Monotone P) (hP1 : ∀ q, P q ≤ 1)
    (hpt : ∀ q ≤ 84, P q ≤ A q + B q)
    {n N : ℕ} (hn : n ≤ N)
    {boundA boundB : ℝ}
    (hAvgA : avg p N (fun q => if q ≤ 84 then A q else 1) ≤ boundA)
    (hAvgB : avg p N (fun q => if q ≤ 84 then B q else 1) ≤ boundB) :
    avg p n P ≤ boundA + boundB := by
  have h1 : avg p n P ≤ avg p N P := avg_mono_n hp0 hp1 hPm hn
  have h2 : avg p N P ≤
      avg p N (fun q => (if q ≤ 84 then A q else 1) + (if q ≤ 84 then B q else 1)) := by
    refine avg_mono_fn hp0 hp1 N _ _ fun q => ?_
    by_cases hq : q ≤ 84
    · simp only [hq, ↓reduceIte]; exact hpt q hq
    · simp only [hq, ↓reduceIte]; linarith [hP1 q]
  rw [avg_add'] at h2
  exact h1.trans (h2.trans (add_le_add hAvgA hAvgB))

theorem avg_cover1R_bodyCoveredGT_le_muTot {inst n : ℕ} (hinst : M_PR_FLOOR ≤ inst) (hn : n ≤ N_LOAD) :
    avg (1 / (inst : ℝ)) n (cover1R bodyDist bodyCoveredGT) ≤
      ((MU_DIR_160 + MU_UC_160 : ℕ) : ℝ) / (2 ^ 160 : ℝ) := by
  have hi_pos : (0 : ℝ) < (inst : ℝ) := by unfold M_PR_FLOOR at hinst; positivity
  have hp0 : (0 : ℝ) ≤ 1 / (inst : ℝ) := by positivity
  have hp1 : 1 / (inst : ℝ) ≤ 1 := by rw [div_le_one hi_pos]; unfold M_PR_FLOOR at hinst; exact_mod_cast (show 1 ≤ inst by omega)
  have hcut_dir : avg (1 / (inst : ℝ)) N_LOAD (fun q => if q ≤ 84 then (exact3D q : ℝ) else 1) ≤
      (MU_DIR_160 : ℝ) / (2 ^ 160 : ℝ) := by
    have h := avg_of_grid_cert (P := fun q => if q ≤ 84 then (exact3D q : ℝ) else 1)
      (L := dirGrid) (ub := dirUb160) (D := SCALE_160) (B := MU_DIR_160)
      scale160_pos
      (fun a b hab => by
        dsimp only
        split_ifs with ha hb hb
        · exact_mod_cast exact3D_mono hab
        · exact_mod_cast exact3D_le_one a
        · omega
        · exact le_rfl)
      (by simp [exact3D_zero])
      (fun q => by
        split_ifs
        · exact_mod_cast exact3D_le_one q
        · exact le_rfl)
      dirGrid_asc dirGrid_end
      (fun g hg => by
        have hg84 : g ≤ 84 := by
          simp only [dirGrid, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        rw [if_pos hg84, scale160_cast_eq]
        exact exact3D_le_dirUb160 g hg)
      cert_mu_dir hinst
    rw [scale160_cast_eq] at h; exact h
  have hcut_uc : avg (1 / (inst : ℝ)) N_LOAD
      (fun q => if q ≤ 84 then min 1 ((exactUcR0 q : ℝ) + (exactUcK1 q : ℝ) + (exactUcRest q : ℝ)) else 1) ≤
      (MU_UC_160 : ℝ) / (2 ^ 160 : ℝ) := by
    have h := avg_of_grid_cert
      (P := fun q => if q ≤ 84 then min 1 ((exactUcR0 q : ℝ) + (exactUcK1 q : ℝ) + (exactUcRest q : ℝ)) else 1)
      (L := ucGrid) (ub := ucSumUb160) (D := SCALE_160) (B := MU_UC_160)
      scale160_pos
      (fun a b hab => by
        dsimp only
        split_ifs with ha hb hb
        · exact min_le_min le_rfl (add_le_add (add_le_add (by exact_mod_cast exactUcR0_mono hab)
            (by exact_mod_cast exactUcK1_mono hab)) (by exact_mod_cast exactUcRest_mono hab))
        · exact min_le_left _ _
        · omega
        · exact le_rfl)
      (by simp [exactUcR0_zero, exactUcK1_zero, exactUcRest_zero])
      (fun q => by
        split_ifs
        · exact min_le_left _ _
        · exact le_rfl)
      ucGrid_asc ucGrid_end
      (fun g hg => by
        have hg84 : g ≤ 84 := by
          simp only [ucGrid, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        rw [if_pos hg84]
        have ⟨h1, h2, h3⟩ := exactUc_le_ucUb160 g hg
        refine (min_le_right _ _).trans ?_
        calc (exactUcR0 g : ℝ) + (exactUcK1 g : ℝ) + (exactUcRest g : ℝ)
            ≤ ((ucUb160 g).1 : ℝ) / 2 ^ 160 + ((ucUb160 g).2.1 : ℝ) / 2 ^ 160 + ((ucUb160 g).2.2 : ℝ) / 2 ^ 160 := by
              linarith
          _ = (ucSumUb160 g : ℝ) / (SCALE_160 : ℝ) := by unfold ucSumUb160; rw [scale160_cast_eq]; push_cast; ring)
      cert_mu_uc hinst
    rw [scale160_cast_eq] at h; exact h
  have hmono : Monotone (cover1R bodyDist bodyCoveredGT) :=
    cover1R_mono bodyDist (cov := bodyCoveredGT) fun _ _ _ hsub h => bodyCoveredGT_mono hsub h
  have hres := avg_cut84_le hp0 hp1
    (cover1R bodyDist bodyCoveredGT)
    (fun q => (exact3D q : ℝ))
    (fun q => min 1 ((exactUcR0 q : ℝ) + (exactUcK1 q : ℝ) + (exactUcRest q : ℝ)))
    hmono cover1R_le_one
    cover1R_bodyCoveredGT_le hn hcut_dir hcut_uc
  exact hres.trans_eq (by rw [← add_div, ← Nat.cast_add])

theorem avg_pairCoverR_bodyCoveredGT_le_m2 {inst n : ℕ} (hinst : M_PR_FLOOR ≤ inst) (hn : n ≤ N_LOAD) :
    avg (1 / (inst : ℝ)) n (pairCoverR bodyDist bodyCoveredGT) ≤
      ((M2_DIR_213 + M2_UC_213 : ℕ) : ℝ) / (2 ^ 213 : ℝ) := by
  have hi_pos : (0 : ℝ) < (inst : ℝ) := by unfold M_PR_FLOOR at hinst; positivity
  have hp0 : (0 : ℝ) ≤ 1 / (inst : ℝ) := by positivity
  have hp1 : 1 / (inst : ℝ) ≤ 1 := by rw [div_le_one hi_pos]; unfold M_PR_FLOOR at hinst; exact_mod_cast (show 1 ≤ inst by omega)
  have hth_eq : ∀ q, (thetaMax q : ℝ) = (thetaMax53 q : ℝ) / (2 ^ 53 : ℝ) := fun q => by
    unfold thetaMax thetaMax53; push_cast; ring
  have hth_le1 : ∀ q, (thetaMax q : ℝ) ≤ 1 := fun q => by
    rw [hth_eq q, div_le_one (by positivity)]
    have hnat : thetaMax53 q ≤ 2 ^ 53 := by
      unfold thetaMax53
      have h1 : min 64 q ≤ 64 := Nat.min_le_left _ _
      have h2 : min 512 (q + q / 7) ≤ 512 := Nat.min_le_left _ _
      have h3 : min 2048 q ≤ 2048 := Nat.min_le_left _ _
      calc min 64 q * (min 512 (q + q / 7)) ^ 4 * min 2048 q
          ≤ 64 * 512 ^ 4 * 2048 := by gcongr
        _ = 2 ^ 53 := by norm_num
    exact_mod_cast hnat
  have hcut_dir : avg (1 / (inst : ℝ)) N_LOAD (fun q => if q ≤ 84 then (thetaMax q : ℝ) * (exact3D q : ℝ) else 1) ≤
      (M2_DIR_213 : ℝ) / (2 ^ 213 : ℝ) := by
    have h := avg_of_grid_cert
      (P := fun q => if q ≤ 84 then (thetaMax q : ℝ) * (exact3D q : ℝ) else 1)
      (L := dirGrid) (ub := dirCov2Ub213) (D := SCALE_160 * 2 ^ 53) (B := M2_DIR_213)
      (Nat.mul_pos scale160_pos (by positivity))
      (fun a b hab => by
        dsimp only
        split_ifs with ha hb hb
        · exact mul_le_mul (by exact_mod_cast thetaMax_mono hab) (by exact_mod_cast exact3D_mono hab)
            (by exact_mod_cast exact3D_nonneg a) (by exact_mod_cast thetaMax_nonneg b)
        · exact mul_le_one₀ (hth_le1 a) (by exact_mod_cast exact3D_nonneg a) (by exact_mod_cast exact3D_le_one a)
        · omega
        · exact le_rfl)
      (by simp [exact3D_zero])
      (fun q => by
        split_ifs
        · exact mul_le_one₀ (hth_le1 q) (by exact_mod_cast exact3D_nonneg q) (by exact_mod_cast exact3D_le_one q)
        · exact le_rfl)
      dirGrid_asc dirGrid_end
      (fun g hg => by
        have hg84 : g ≤ 84 := by
          simp only [dirGrid, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        rw [if_pos hg84, hth_eq g]
        have hd := exact3D_le_dirUb160 g hg
        calc (thetaMax53 g : ℝ) / 2 ^ 53 * (exact3D g : ℝ)
            ≤ (thetaMax53 g : ℝ) / 2 ^ 53 * ((dirUb160 g : ℝ) / 2 ^ 160) :=
              mul_le_mul_of_nonneg_left hd (by positivity)
          _ = ((dirCov2Ub213 g : ℕ) : ℝ) / ((SCALE_160 * 2 ^ 53 : ℕ) : ℝ) := by
              unfold dirCov2Ub213; rw [scale160_253_cast_eq]; push_cast; ring)
      cert_m2_dir hinst
    rw [scale160_253_cast_eq] at h; exact h
  have hr0_eq : ∀ q, (thetaR0 q : ℝ) = (thetaR0_53 q : ℝ) / (2 ^ 53 : ℝ) := fun q => by
    unfold thetaR0 thetaR0_53 leafMax; push_cast; ring
  have hk1_eq : ∀ q, (thetaK1 q : ℝ) = (thetaK1_53 q : ℝ) / (2 ^ 53 : ℝ) := fun q => by
    unfold thetaK1 thetaK1_53 leafMax; push_cast; ring
  have hlf_eq : ∀ q, (leafMax q : ℝ) = (leafMax53 q : ℝ) / (2 ^ 53 : ℝ) := fun q => by
    unfold leafMax leafMax53; push_cast; ring
  have h512_m : Monotone (fun q : ℕ => min 512 (q + q / 7)) := fun a b hab => by
    dsimp only; have : a / 7 ≤ b / 7 := Nat.div_le_div_right hab; omega
  have hr0_m : Monotone (fun q => (thetaR0 q : ℝ)) := fun a b hab => by
    dsimp only; rw [hr0_eq a, hr0_eq b]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    unfold thetaR0_53; have h1 := h512_m hab; have h2 : min 2048 a ≤ min 2048 b := by omega
    exact_mod_cast (show 64 * (min 512 (a + a / 7)) ^ 4 * min 2048 a ≤
      64 * (min 512 (b + b / 7)) ^ 4 * min 2048 b by gcongr)
  have hk1_m : Monotone (fun q => (thetaK1 q : ℝ)) := fun a b hab => by
    dsimp only; rw [hk1_eq a, hk1_eq b]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    unfold thetaK1_53; have h1 := h512_m hab; have h2 : min 2048 a ≤ min 2048 b := by omega
    exact_mod_cast (show 64 * 512 * (min 512 (a + a / 7)) ^ 3 * min 2048 a ≤
      64 * 512 * (min 512 (b + b / 7)) ^ 3 * min 2048 b by gcongr)
  have hcut_uc : avg (1 / (inst : ℝ)) N_LOAD
      (fun q => if q ≤ 84 then min 1 ((thetaR0 q : ℝ) * (exactUcR0 q : ℝ) +
        2 * (thetaK1 q : ℝ) * (exactUcK1 q : ℝ) + (leafMax q : ℝ) * (exactUcRest q : ℝ)) else 1) ≤
      (M2_UC_213 : ℝ) / (2 ^ 213 : ℝ) := by
    have h := avg_of_grid_cert
      (P := fun q => if q ≤ 84 then min 1 ((thetaR0 q : ℝ) * (exactUcR0 q : ℝ) +
        2 * (thetaK1 q : ℝ) * (exactUcK1 q : ℝ) + (leafMax q : ℝ) * (exactUcRest q : ℝ)) else 1)
      (L := ucGrid) (ub := ucCov2Ub213) (D := SCALE_160 * 2 ^ 53) (B := M2_UC_213)
      (Nat.mul_pos scale160_pos (by positivity))
      (fun a b hab => by
        dsimp only
        split_ifs with ha hb hb
        · exact min_le_min le_rfl (add_le_add
            (add_le_add
              (mul_le_mul (hr0_m hab) (by exact_mod_cast exactUcR0_mono hab)
                (by exact_mod_cast exactUcR0_nonneg a) (by rw [hr0_eq b]; positivity))
              (mul_le_mul (mul_le_mul_of_nonneg_left (hk1_m hab) (by norm_num))
                (by exact_mod_cast exactUcK1_mono hab)
                (by exact_mod_cast exactUcK1_nonneg a) (by rw [hk1_eq b]; positivity)))
            (mul_le_mul (by exact_mod_cast leafMax_mono hab) (by exact_mod_cast exactUcRest_mono hab)
              (by exact_mod_cast exactUcRest_nonneg a) (by exact_mod_cast leafMax_nonneg b)))
        · exact min_le_left _ _
        · omega
        · exact le_rfl)
      (by simp [exactUcR0_zero, exactUcK1_zero, exactUcRest_zero])
      (fun q => by
        split_ifs
        · exact min_le_left _ _
        · exact le_rfl)
      ucGrid_asc ucGrid_end
      (fun g hg => by
        have hg84 : g ≤ 84 := by
          simp only [ucGrid, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        rw [if_pos hg84]
        have ⟨h1, h2, h3⟩ := exactUc_le_ucUb160 g hg
        refine (min_le_right _ _).trans ?_
        rw [hr0_eq g, hk1_eq g, hlf_eq g]
        have m1 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (thetaR0_53 g : ℝ) / 2 ^ 53)
        have m2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * ((thetaK1_53 g : ℝ) / 2 ^ 53))
        have m3 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (leafMax53 g : ℝ) / 2 ^ 53)
        calc (thetaR0_53 g : ℝ) / 2 ^ 53 * (exactUcR0 g : ℝ) +
              2 * ((thetaK1_53 g : ℝ) / 2 ^ 53) * (exactUcK1 g : ℝ) +
              (leafMax53 g : ℝ) / 2 ^ 53 * (exactUcRest g : ℝ)
            ≤ (thetaR0_53 g : ℝ) / 2 ^ 53 * (((ucUb160 g).1 : ℝ) / 2 ^ 160) +
              2 * ((thetaK1_53 g : ℝ) / 2 ^ 53) * (((ucUb160 g).2.1 : ℝ) / 2 ^ 160) +
              (leafMax53 g : ℝ) / 2 ^ 53 * (((ucUb160 g).2.2 : ℝ) / 2 ^ 160) := by linarith
          _ = ((ucCov2Ub213 g : ℕ) : ℝ) / ((SCALE_160 * 2 ^ 53 : ℕ) : ℝ) := by
              unfold ucCov2Ub213; rw [scale160_253_cast_eq]; push_cast; ring)
      cert_m2_uc hinst
    rw [scale160_253_cast_eq] at h; exact h
  have hmono : Monotone (pairCoverR bodyDist bodyCoveredGT) :=
    pairCoverR_mono bodyDist (cov := bodyCoveredGT) fun _ _ _ hsub h => bodyCoveredGT_mono hsub h
  have hres := avg_cut84_le hp0 hp1
    (pairCoverR bodyDist bodyCoveredGT)
    (fun q => (thetaMax q : ℝ) * (exact3D q : ℝ))
    (fun q => min 1 ((thetaR0 q : ℝ) * (exactUcR0 q : ℝ) +
      2 * (thetaK1 q : ℝ) * (exactUcK1 q : ℝ) + (leafMax q : ℝ) * (exactUcRest q : ℝ)))
    hmono (pairCoverR_le_one bodyDist (cov := bodyCoveredGT))
    pairCoverR_bodyCoveredGT_le hn hcut_dir hcut_uc
  exact hres.trans_eq (by rw [← add_div, ← Nat.cast_add])

/-! ### 3. Generic Position-Model First Moment, Second Moment (`Cov2`), and Linear `MaxForm` -/

section GenericPos

variable {Pos : Type} [Fintype Pos] [DecidableEq Pos]

/-- **Master First Moment (`E[covDen] ≤ muTot_C2PLUS`)** for ANY uniform position type `Pos`
    with `M_PR_FLOOR ≤ Fintype.card Pos` and ANY signing load `n ≤ N_LOAD`. -/
theorem mean_covDen_le_muTot (posD : ProbComp Pos)
    (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hinst : M_PR_FLOOR ≤ Fintype.card Pos) {n : ℕ} (hn : n ≤ N_LOAD) :
    expectedValue (sampleList (digestD posD bodyDist) n) (covDen posD bodyDist bodyCoveredGT) ≤
      muTot_C2PLUS := by
  have hN1 : 1 ≤ Fintype.card Pos := by unfold M_PR_FLOOR at hinst; omega
  have hN0 : (0 : ℝ) < (Fintype.card Pos : ℝ) := by exact_mod_cast (show 0 < Fintype.card Pos by omega)
  have hp0 : (0 : ℝ) ≤ 1 / (Fintype.card Pos : ℝ) := by positivity
  have hp1 : 1 / (Fintype.card Pos : ℝ) ≤ 1 := by rw [div_le_one hN0]; exact_mod_cast hN1
  have hc1 : cover1 bodyDist bodyCoveredGT = fun k => ENNReal.ofReal (cover1R bodyDist bodyCoveredGT k) :=
    funext fun k => (ENNReal.ofReal_toReal (cover1_ne_top bodyDist k)).symm
  rw [mean_covDen posD bodyDist bodyCoveredGT hpos hN1 n, hc1, wN_eq hN1, c1N_eq hN1,
      eAvg1_ofReal hp0 hp1 n _ (cover1R_nonneg bodyDist)]
  exact ENNReal.ofReal_le_ofReal (avg_cover1R_bodyCoveredGT_le_muTot hinst hn)

/-- **Master Second Moment (`E[covDen^2] ≤ m2Tot_C2PLUS`)** for ANY uniform position type `Pos`
    with `M_PR_FLOOR ≤ Fintype.card Pos` and ANY signing load `n ≤ N_LOAD`. -/
theorem secondMoment_covDen_le_m2Tot (posD : ProbComp Pos)
    (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hinst : M_PR_FLOOR ≤ Fintype.card Pos) {n : ℕ} (hn : n ≤ N_LOAD) :
    expectedValue (sampleList (digestD posD bodyDist) n) (fun t => covDen posD bodyDist bodyCoveredGT t ^ 2) ≤
      m2Tot_C2PLUS := by
  have hN1 : 1 ≤ Fintype.card Pos := by unfold M_PR_FLOOR at hinst; omega
  have hN2 : 2 ≤ Fintype.card Pos := by unfold M_PR_FLOOR at hinst; omega
  have hN0 : (0 : ℝ) < (Fintype.card Pos : ℝ) := by exact_mod_cast (show 0 < Fintype.card Pos by omega)
  have hp0 : (0 : ℝ) ≤ 1 / (Fintype.card Pos : ℝ) := by positivity
  have hp1 : 1 / (Fintype.card Pos : ℝ) ≤ 1 := by rw [div_le_one hN0]; exact_mod_cast hN1
  have hmono : ∀ (l l' : List HMsgBody) (b : HMsgBody), (∀ y ∈ l, y ∈ l') → bodyCoveredGT l b → bodyCoveredGT l' b :=
    fun _ _ _ hsub h => bodyCoveredGT_mono hsub h
  have hc1 : cover1 bodyDist bodyCoveredGT = fun k => ENNReal.ofReal (cover1R bodyDist bodyCoveredGT k) :=
    funext fun k => (ENNReal.ofReal_toReal (cover1_ne_top bodyDist k)).symm
  have hc2 : pairCover bodyDist bodyCoveredGT = fun k => ENNReal.ofReal (pairCoverR bodyDist bodyCoveredGT k) :=
    funext fun k => (ENNReal.ofReal_toReal (pairCover_ne_top bodyDist k)).symm
  have hmu_eq : eAvg1 (wN (Fintype.card Pos)) (c1N (Fintype.card Pos)) n (cover1 bodyDist bodyCoveredGT) =
      ENNReal.ofReal (avg (1 / (Fintype.card Pos : ℝ)) n (cover1R bodyDist bodyCoveredGT)) := by
    rw [hc1, wN_eq hN1, c1N_eq hN1, eAvg1_ofReal hp0 hp1 n _ (cover1R_nonneg bodyDist)]
  have hS_eq : eAvg1 (wN (Fintype.card Pos)) (c1N (Fintype.card Pos)) n (pairCover bodyDist bodyCoveredGT) =
      ENNReal.ofReal (avg (1 / (Fintype.card Pos : ℝ)) n (pairCoverR bodyDist bodyCoveredGT)) := by
    rw [hc2, wN_eq hN1, c1N_eq hN1, eAvg1_ofReal hp0 hp1 n _ (pairCoverR_nonneg bodyDist)]
  have hmu_le : avg (1 / (Fintype.card Pos : ℝ)) n (cover1R bodyDist bodyCoveredGT) ≤
      ((MU_DIR_160 + MU_UC_160 : ℕ) : ℝ) / (2 ^ 160 : ℝ) := avg_cover1R_bodyCoveredGT_le_muTot hinst hn
  have hS_le : avg (1 / (Fintype.card Pos : ℝ)) n (pairCoverR bodyDist bodyCoveredGT) ≤
      ((M2_DIR_213 + M2_UC_213 : ℕ) : ℝ) / (2 ^ 213 : ℝ) := avg_pairCoverR_bodyCoveredGT_le_m2 hinst hn
  have hc1_le1 : c1N (Fintype.card Pos) ≤ 1 := by
    rw [c1N_eq hN1]; exact ENNReal.ofReal_le_one.mpr (by linarith)
  have hD := eAvg2_le_sq bodyDist bodyCoveredGT hN2 hmono n
  rw [hmu_eq] at hD
  have hmu_nn : 0 ≤ avg (1 / (Fintype.card Pos : ℝ)) n (cover1R bodyDist bodyCoveredGT) :=
    avg_nonneg' hp0 hp1 n (cover1R_nonneg bodyDist)
  have hS_nn : 0 ≤ avg (1 / (Fintype.card Pos : ℝ)) n (pairCoverR bodyDist bodyCoveredGT) :=
    avg_nonneg' hp0 hp1 n (pairCoverR_nonneg bodyDist)
  have hinv_le : 1 / (Fintype.card Pos : ℝ) ≤ 1 / (M_PR_FLOOR : ℝ) :=
    one_div_le_one_div_of_le (by unfold M_PR_FLOOR; positivity) (by exact_mod_cast hinst)
  rw [secondMoment_covDen posD bodyDist bodyCoveredGT hpos hN1 n, hS_eq]
  calc wN (Fintype.card Pos) * ENNReal.ofReal (avg (1 / (Fintype.card Pos : ℝ)) n (pairCoverR bodyDist bodyCoveredGT)) +
        c1N (Fintype.card Pos) * eAvg2 (wN (Fintype.card Pos)) (c2N (Fintype.card Pos)) n
          (cover1 bodyDist bodyCoveredGT) (cover1 bodyDist bodyCoveredGT)
      ≤ ENNReal.ofReal (1 / (Fintype.card Pos : ℝ)) *
          ENNReal.ofReal (avg (1 / (Fintype.card Pos : ℝ)) n (pairCoverR bodyDist bodyCoveredGT)) +
        1 * ENNReal.ofReal (avg (1 / (Fintype.card Pos : ℝ)) n (cover1R bodyDist bodyCoveredGT)) ^ 2 := by
        exact add_le_add (by rw [wN_eq hN1]) (mul_le_mul' hc1_le1 hD)
    _ = ENNReal.ofReal (1 / (Fintype.card Pos : ℝ) *
          avg (1 / (Fintype.card Pos : ℝ)) n (pairCoverR bodyDist bodyCoveredGT) +
          avg (1 / (Fintype.card Pos : ℝ)) n (cover1R bodyDist bodyCoveredGT) ^ 2) := by
        rw [one_mul, ← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_pow hmu_nn,
            ← ENNReal.ofReal_add (mul_nonneg hp0 hS_nn) (sq_nonneg _)]
    _ ≤ m2Tot_C2PLUS := by
        unfold m2Tot_C2PLUS
        apply ENNReal.ofReal_le_ofReal
        have h1 : 1 / (Fintype.card Pos : ℝ) * avg (1 / (Fintype.card Pos : ℝ)) n (pairCoverR bodyDist bodyCoveredGT) ≤
            ((M2_DIR_213 + M2_UC_213 : ℕ) : ℝ) / ((M_PR_FLOOR : ℝ) * (2 ^ 213 : ℝ)) := by
          calc 1 / (Fintype.card Pos : ℝ) * avg (1 / (Fintype.card Pos : ℝ)) n (pairCoverR bodyDist bodyCoveredGT)
              ≤ (1 / (M_PR_FLOOR : ℝ)) * (((M2_DIR_213 + M2_UC_213 : ℕ) : ℝ) / (2 ^ 213 : ℝ)) :=
                mul_le_mul hinv_le hS_le hS_nn (by unfold M_PR_FLOOR; positivity)
            _ = ((M2_DIR_213 + M2_UC_213 : ℕ) : ℝ) / ((M_PR_FLOOR : ℝ) * (2 ^ 213 : ℝ)) := by ring
        have h2 : avg (1 / (Fintype.card Pos : ℝ)) n (cover1R bodyDist bodyCoveredGT) ^ 2 ≤
            (((MU_DIR_160 + MU_UC_160 : ℕ) : ℝ) / (2 ^ 160 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hmu_nn hmu_le 2
        linarith

/-- **Master Linear `MaxForm` Bound (`E[max c (pAcc * covDen)] ≤ B_C2PLUS`)**! -/
theorem maxForm_covDen_le_B_C2PLUS (posD : ProbComp Pos)
    (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hinst : M_PR_FLOOR ≤ Fintype.card Pos) {n : ℕ} (hn : n ≤ N_LOAD)
    {pAcc : ℝ≥0∞} (hpAcc : pAcc ≤ pAcc_C2PLUS) :
    expectedValue (sampleList (digestD posD bodyDist) n)
      (fun t => max c_C2PLUS (pAcc * covDen posD bodyDist bodyCoveredGT t)) ≤ B_C2PLUS := by
  calc expectedValue (sampleList (digestD posD bodyDist) n)
        (fun t => max c_C2PLUS (pAcc * covDen posD bodyDist bodyCoveredGT t))
      ≤ expectedValue (sampleList (digestD posD bodyDist) n)
          (fun t => c_C2PLUS + pAcc * covDen posD bodyDist bodyCoveredGT t) :=
        expectedValue_mono _ fun t => max_le le_self_add le_add_self
    _ = c_C2PLUS + pAcc * expectedValue (sampleList (digestD posD bodyDist) n)
          (covDen posD bodyDist bodyCoveredGT) := by
        rw [expectedValue_add, ev_const', ev_const_mul]
    _ ≤ c_C2PLUS + pAcc_C2PLUS * muTot_C2PLUS :=
        add_le_add le_rfl (mul_le_mul' hpAcc (mean_covDen_le_muTot posD hpos hinst hn))
    _ = B_C2PLUS := rfl

/-! ### 4. Transfer to `CoverGT.ftsDigestCoveredGT` on `HMsgOut` (Any Accepted Position Subset `Pos ↪ Fin HT_INST`) -/

/-- Map `(p : Pos, b : HMsgBody)` into `HMsgOut` via an injective position embedding `emb : Pos ↪ Fin HT_INST`. -/
def embedDigest (emb : Pos ↪ Fin HT_INST) (pb : Pos × HMsgBody) : HMsgOut :=
  hmsgOutEquiv.symm (emb pb.1, pb.2)

omit [Fintype Pos] in
theorem bodiesAt_map_embedDigest (emb : Pos ↪ Fin HT_INST) (p : Pos) :
    ∀ t : List (Pos × HMsgBody),
      bodiesAt (emb p) ((t.map (embedDigest emb)).map hmsgOutEquiv) = bodiesAt p t
  | [] => rfl
  | (p', b) :: t => by
      simp only [List.map_cons, embedDigest, Equiv.apply_symm_apply, bodiesAt]
      by_cases h : p' = p
      · subst h; rw [if_pos rfl, if_pos rfl, bodiesAt_map_embedDigest emb p' t]
      · have hne : emb p' ≠ emb p := emb.injective.ne h
        rw [if_neg hne, if_neg h, bodiesAt_map_embedDigest emb p t]

omit [Fintype Pos] in
theorem covDen_hmsgOut_eq (posD : ProbComp Pos) (emb : Pos ↪ Fin HT_INST) (t : List (Pos × HMsgBody)) :
    expectedValue (embedDigest emb <$> digestD posD bodyDist)
      (fun gd => ind (ftsDigestCoveredGT (t.map (embedDigest emb)) gd)) =
    covDen posD bodyDist bodyCoveredGT t := by
  rw [expectedValue_map]
  unfold covDen
  congr 1; funext ⟨p, b⟩
  have hiff := ftsDigestCoveredGT_iff_bodyCoveredGT (t.map (embedDigest emb)) (embedDigest emb (p, b))
  have hpos_eq : (embedDigest emb (p, b)).pos = emb p := rfl
  have hbody_eq : (hmsgOutEquiv (embedDigest emb (p, b))).2 = b := by
    simp [embedDigest]
  rw [hpos_eq, hbody_eq, bodiesAt_map_embedDigest emb p t] at hiff
  exact congrArg ind (propext hiff)

/-- **First Moment on `CoverGT.ftsDigestCoveredGT`** for ANY accepted position subset `Pos ↪ Fin HT_INST`
    with `M_PR_FLOOR ≤ Fintype.card Pos` and ANY signing load `n ≤ N_LOAD`! -/
theorem mean_hmsgOut_le_muTot (posD : ProbComp Pos) (emb : Pos ↪ Fin HT_INST)
    (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hinst : M_PR_FLOOR ≤ Fintype.card Pos) {n : ℕ} (hn : n ≤ N_LOAD) :
    let dist := embedDigest emb <$> digestD posD bodyDist
    expectedValue (sampleList dist n)
      (fun sd => expectedValue dist (fun gd => ind (ftsDigestCoveredGT sd gd))) ≤ muTot_C2PLUS := by
  intro dist
  rw [ev_sampleList_map]
  have heq : ∀ t : List (Pos × HMsgBody),
      expectedValue dist (fun gd => ind (ftsDigestCoveredGT (t.map (embedDigest emb)) gd)) =
        covDen posD bodyDist bodyCoveredGT t := covDen_hmsgOut_eq posD emb
  simp_rw [heq]
  exact mean_covDen_le_muTot posD hpos hinst hn

/-- **Second Moment (`Cov2Hyp`) on `CoverGT.ftsDigestCoveredGT`** for ANY accepted position subset
    `Pos ↪ Fin HT_INST` with `M_PR_FLOOR ≤ Fintype.card Pos` and ANY signing load `n ≤ N_LOAD`! -/
theorem secondMoment_hmsgOut_le_m2Tot (posD : ProbComp Pos) (emb : Pos ↪ Fin HT_INST)
    (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hinst : M_PR_FLOOR ≤ Fintype.card Pos) {n : ℕ} (hn : n ≤ N_LOAD) :
    let dist := embedDigest emb <$> digestD posD bodyDist
    expectedValue (sampleList dist n)
      (fun sd => expectedValue dist (fun gd => ind (ftsDigestCoveredGT sd gd)) ^ 2) ≤ m2Tot_C2PLUS := by
  intro dist
  rw [ev_sampleList_map]
  have heq : ∀ t : List (Pos × HMsgBody),
      expectedValue dist (fun gd => ind (ftsDigestCoveredGT (t.map (embedDigest emb)) gd)) ^ 2 =
        covDen posD bodyDist bodyCoveredGT t ^ 2 := fun t => by rw [covDen_hmsgOut_eq posD emb t]
  simp_rw [heq]
  exact secondMoment_covDen_le_m2Tot posD hpos hinst hn

/-- **Linear `MaxFormHyp` on `CoverGT.ftsDigestCoveredGT`** for ANY accepted position subset
    `Pos ↪ Fin HT_INST` with `M_PR_FLOOR ≤ Fintype.card Pos`, ANY `n ≤ N_LOAD`, and `pAcc ≤ pAcc_C2PLUS`! -/
theorem maxForm_hmsgOut_le_B_C2PLUS (posD : ProbComp Pos) (emb : Pos ↪ Fin HT_INST)
    (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hinst : M_PR_FLOOR ≤ Fintype.card Pos) {n : ℕ} (hn : n ≤ N_LOAD)
    {pAcc : ℝ≥0∞} (hpAcc : pAcc ≤ pAcc_C2PLUS) :
    let dist := embedDigest emb <$> digestD posD bodyDist
    expectedValue (sampleList dist n)
      (fun sd => max c_C2PLUS (pAcc * expectedValue dist (fun gd => ind (ftsDigestCoveredGT sd gd)))) ≤
      B_C2PLUS := by
  intro dist
  rw [ev_sampleList_map]
  have heq : ∀ t : List (Pos × HMsgBody),
      max c_C2PLUS (pAcc * expectedValue dist (fun gd => ind (ftsDigestCoveredGT (t.map (embedDigest emb)) gd))) =
        max c_C2PLUS (pAcc * covDen posD bodyDist bodyCoveredGT t) := fun t => by rw [covDen_hmsgOut_eq posD emb t]
  simp_rw [heq]
  exact maxForm_covDen_le_B_C2PLUS posD hpos hinst hn hpAcc

end GenericPos

/-- **Re-exported `O5` Closure for `Cubic3S` (`C2+`, `S = 2,851 B`)**:
    Closes `O5` at `≤ Q / 2^127` for EVERY `1 ≤ Q ≤ 2^127` (`+1.615%` headroom!). -/
theorem o5_cubic3s_ready (Q : ℕ) (hQ1 : 1 ≤ Q) :
    ∃ θ : ℝ≥0∞, θ ≠ 0 ∧ θ ≠ ⊤ ∧
      (Q : ℝ≥0∞) * B_C2PLUS + ENNReal.ofReal (Real.exp (-255)) +
        (θ * ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 96)⁻¹ + ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 96)⁻¹) ^ 2) +
          θ⁻¹ * m2Tot_C2PLUS) ≤ (Q : ℝ≥0∞) / 2 ^ 127 :=
  o5_cubic3s_closed Q hQ1

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.MaxForm3S
