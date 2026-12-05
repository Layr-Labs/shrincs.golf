import ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTailBridge2899
import ShrincsGolfCandidate.Fable.T1.MaxFormBound

/-!
# EXT-10 · O4: Fable T1's sharper max-form bound over `ProbComp` / `ℝ≥0∞` (`MaxFormProbComp.lean`)

`Fable.T1.MaxFormBound.expect_max_le` holds on a finite weighted space in `ℝ`: `E[Y] ≤ μ` and
`Var(Y) ≤ V` give `E[max(c, Y)] ≤ (c + μ + √(V + (c − μ)²))/2`. Here it is lifted to any `ProbComp`
by restricting to the finite support (`finSupport`). It is stated three ways:

* `ev_max_le_real`: real-valued `Y ≥ 0`, with `E[Y²] ≤ M₂` in place of the variance (`Var ≤ E[Y²]`).
* `ev_max_le_ennreal`: `Y : α → ℝ≥0∞`, finite everywhere.
* `maxFormHyp_of_moments`: EXT-3's `R97.MaxFormHyp` from the first two moments of `Ycov`. This is the
  sharper `(c + μ + √(M₂ + (c − μ)²))/2` closure that EXT-3 §6 O4 lists as missing. EXT-3 only had the
  quadratic `c + E[Y²]/(4c)` (`maxFormHyp_of_rho`).
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.MaxFormPC

open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Fable.T1.MaxFormBound (expect expect_max_le)
open scoped ENNReal

/-- An expectation over a `ProbComp` is a finite sum over its support. -/
theorem ev_eq_sum_finSupport {α : Type} [DecidableEq α] (mx : ProbComp α) (f : α → ℝ≥0∞) :
    expectedValue mx f = ∑ x ∈ finSupport mx, Pr[= x | mx] * f x := by
  rw [expectedValue_def, tsum_eq_sum]
  intro x hx
  rw [probOutput_eq_zero_of_not_mem_support ((mem_finSupport_iff_mem_support mx x).not.mp hx), zero_mul]

/-- The real weights of a `ProbComp` on its support. -/
noncomputable def wt {α : Type} [DecidableEq α] (mx : ProbComp α) : finSupport mx → ℝ :=
  fun x => (Pr[= x.1 | mx]).toReal

theorem wt_nonneg {α : Type} [DecidableEq α] (mx : ProbComp α) (x : finSupport mx) : 0 ≤ wt mx x :=
  ENNReal.toReal_nonneg

theorem wt_sum {α : Type} [DecidableEq α] (mx : ProbComp α) : ∑ x, wt mx x = 1 := by
  unfold wt
  rw [Finset.sum_coe_sort (finSupport mx) (fun x => (Pr[= x | mx]).toReal),
    ← ENNReal.toReal_sum (fun x _ => probOutput_ne_top), sum_finSupport_probOutput_eq_one (by simp)]
  rfl

theorem ev_ofReal_eq {α : Type} [DecidableEq α] (mx : ProbComp α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    expectedValue mx (fun x => ENNReal.ofReal (f x)) = ENNReal.ofReal (expect (wt mx) (fun x => f x.1)) := by
  rw [ev_eq_sum_finSupport]
  unfold expect wt
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg ENNReal.toReal_nonneg (hf _))]
  rw [← Finset.sum_coe_sort (finSupport mx) (fun x => Pr[= x | mx] * ENNReal.ofReal (f x))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal probOutput_ne_top]

/-- **Max form over `ProbComp`, real values.** `E[Y] ≤ μ` and `E[Y²] ≤ M₂` give
    `E[max(c, Y)] ≤ (c + μ + √(M₂ + (c − μ)²))/2`. -/
theorem ev_max_le_real {α : Type} (mx : ProbComp α) (Y : α → ℝ) (hY : ∀ x, 0 ≤ Y x)
    {c μ M₂ : ℝ} (hc : 0 ≤ c) (hμ0 : 0 ≤ μ) (hM0 : 0 ≤ M₂)
    (hμ : expectedValue mx (fun x => ENNReal.ofReal (Y x)) ≤ ENNReal.ofReal μ)
    (h2 : expectedValue mx (fun x => ENNReal.ofReal (Y x ^ 2)) ≤ ENNReal.ofReal M₂) :
    expectedValue mx (fun x => ENNReal.ofReal (max c (Y x))) ≤
      ENNReal.ofReal ((c + μ + √(M₂ + (c - μ) ^ 2)) / 2) := by
  letI : DecidableEq α := Classical.decEq α
  rw [ev_ofReal_eq mx Y hY, ENNReal.ofReal_le_ofReal_iff hμ0] at hμ
  rw [ev_ofReal_eq mx (fun x => Y x ^ 2) (fun x => sq_nonneg _), ENNReal.ofReal_le_ofReal_iff hM0] at h2
  rw [ev_ofReal_eq mx (fun x => max c (Y x)) (fun x => le_max_of_le_left hc)]
  apply ENNReal.ofReal_le_ofReal
  refine expect_max_le (wt mx) (wt_nonneg mx) (wt_sum mx) (fun x => Y x.1) hμ ?_
  have : 0 ≤ expect (wt mx) (fun x => Y x.1) ^ 2 := sq_nonneg _
  linarith

/-- **Max form over `ProbComp`, `ℝ≥0∞` values** (finite everywhere). -/
theorem ev_max_le_ennreal {α : Type} (mx : ProbComp α) (Y : α → ℝ≥0∞) (hY : ∀ x, Y x ≠ ⊤)
    (c : ℝ≥0∞) (hc : c ≠ ⊤) {μ M₂ : ℝ} (hμ0 : 0 ≤ μ) (hM0 : 0 ≤ M₂)
    (hμ : expectedValue mx Y ≤ ENNReal.ofReal μ)
    (h2 : expectedValue mx (fun x => Y x ^ 2) ≤ ENNReal.ofReal M₂) :
    expectedValue mx (fun x => max c (Y x)) ≤
      ENNReal.ofReal ((c.toReal + μ + √(M₂ + (c.toReal - μ) ^ 2)) / 2) := by
  have hYe : ∀ x, Y x = ENNReal.ofReal (Y x).toReal := fun x => (ENNReal.ofReal_toReal (hY x)).symm
  have hce : c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc).symm
  have e1 : (fun x => max c (Y x)) = (fun x => ENNReal.ofReal (max c.toReal (Y x).toReal)) := by
    funext x; rw [ENNReal.ofReal_max, ← hce, ← hYe]
  have e2 : (fun x => Y x ^ 2) = (fun x => ENNReal.ofReal ((Y x).toReal ^ 2)) := by
    funext x; rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← hYe]
  have e0 : Y = (fun x => ENNReal.ofReal (Y x).toReal) := funext hYe
  rw [e1]
  rw [e2] at h2
  rw [e0] at hμ
  exact ev_max_le_real mx (fun x => (Y x).toReal) (fun x => ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    hμ0 hM0 hμ h2

end ShrincsGolfCandidate.Bgs4.Ext2899.MaxFormPC

namespace ShrincsGolfCandidate.Bgs4.Ext2899.R97

open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

variable {G D : Type}

theorem Ycov_le_one (P : Prm G D) (covered : List D → D → Prop) (t : List D) : Ycov P covered t ≤ 1 := by
  unfold Ycov
  refine expectedValue_le_of_le _ fun b => ?_
  split_ifs
  · exact expectedValue_le_of_le _ fun g => ind_le_one _
  · exact zero_le_one

/-- **O4.** EXT-3's `MaxFormHyp` from the first two moments of the per-query coverage `Ycov` at the
    capped load: `E[Ycov] ≤ μ`, `E[Ycov²] ≤ M₂` give
    `MaxFormHyp … (c + μ + √(M₂ + (c − μ)²))/2` (Fable T1's sharper form). -/
theorem maxFormHyp_of_moments (P : Prm G D) (covered : List D → D → Prop) (L N : Nat)
    {cc : ℝ≥0∞} (hcc : cc ≠ ⊤) {μ M₂ : ℝ} (hμ0 : 0 ≤ μ) (hM0 : 0 ≤ M₂)
    (hμ : expectedValue (sampleList P.dist (L + N)) (fun t => Ycov P covered t) ≤ ENNReal.ofReal μ)
    (h2 : expectedValue (sampleList P.dist (L + N)) (fun t => Ycov P covered t ^ 2) ≤ ENNReal.ofReal M₂) :
    MaxFormHyp P covered L N cc
      (ENNReal.ofReal ((cc.toReal + μ + √(M₂ + (cc.toReal - μ) ^ 2)) / 2)) :=
  MaxFormPC.ev_max_le_ennreal _ _ (fun t => ne_top_of_le_ne_top ENNReal.one_ne_top (Ycov_le_one P covered t))
    cc hcc hμ0 hM0 hμ h2

end ShrincsGolfCandidate.Bgs4.Ext2899.R97
