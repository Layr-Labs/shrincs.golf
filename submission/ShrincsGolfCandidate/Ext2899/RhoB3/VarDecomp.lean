import ShrincsGolfCandidate.Ext2899.RhoB3.VarDecompCore
import ShrincsGolfCandidate.Ext2899.RhoB3.BgsRhoCert_r97

/-!
# RHO-B3 · `ProbComp` variance decomposition `Var(C) ≤ ρ · μ̂²` for `2,899 B` (r97) and `2,904 B` (base)

The generic model, thinning, negative association (different positions only), the exact second-moment
identity, `var_covDen_le` and the `ProbComp` max form are in `VarDecompCore.lean`; this file instantiates
them with the kernel certificates of `BgsRhoCert_r97.lean`.

Remaining hypotheses of every theorem below (nothing else is assumed):
* the model: `hpos` (uniform position on `Pos`, `|Pos| ≥ 111669149280`), `hmono` (coverage monotone in the
  prior list), `hnil` (no prior, no cover);
* `hB2` (RHO-B2, Bridge 2): `pairCoverR bd cov q ≤ pairNum tkD180 q / pairDen tkD180 q` for `1 ≤ q ≤ 104`;
* for the max form only: `hmean` (first moment `E[C] ≤ μ̂`, EXT-2 `evalTotConv` / EXT-4 `evalBgsTot160`).
-/

namespace ShrincsGolfCandidate.Ext2899.RhoB3.VarDecomp

open OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.Ext2899.RhoB3
open ShrincsGolfCandidate.Fable.T1.NegAssoc (avg avg2 avg2_le_mul)
open ShrincsGolfCandidate.Fable.T1.PairDP (tkD180 pairNum pairDen)
open ShrincsGolfCandidate.Fable.T1.MaxFormBound (mean_add_sqrt_mono maxformAllow maxformAllow_sound)
open scoped ENNReal

/-! ### 6. Assembled theorems for `2,899 B` (r97) and `2,904 B` (base) -/

section Final

variable {Pos Body : Type} [Fintype Pos] [DecidableEq Pos]
variable (posD : ProbComp Pos) (bd : ProbComp Body) (cov : List Body → Body → Prop)

/-- **RHO-B3 main theorem, `2,899 B` (r97)**: `Var(C) ≤ 5/6 · μ̂²`, `μ̂ = 184530145793364 / 2^160`,
at every tape length `n ≤ 2^40 + 2^31` and every instance count `≥ 111669149280`.
Hypothesis `hB2` is RHO-B2's pair-chain soundness (Bridge 2) on the grid loads `1 ≤ q ≤ 104`. -/
theorem var_covDen_le_r97_2899 (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : 111669149280 ≤ Fintype.card Pos)
    (hmono : ∀ (l l' : List Body) (b : Body), (∀ y ∈ l, y ∈ l') → cov l b → cov l' b)
    (hnil : ∀ b, ¬ cov [] b)
    (hB2 : ∀ q, 1 ≤ q → q ≤ 104 → pairCoverR bd cov q ≤ (pairNum tkD180 q : ℝ) / pairDen tkD180 q)
    {n : ℕ} (hn : n ≤ 2 ^ 40 + 2 ^ 31) :
    (expectedValue (sampleList (digestD posD bd) n) (fun t => covDen posD bd cov t ^ 2)).toReal -
        (expectedValue (sampleList (digestD posD bd) n) (covDen posD bd cov)).toReal ^ 2 ≤
      (5 / 6) * ((184530145793364 : ℝ) / 2 ^ 160) ^ 2 :=
  (var_covDen_le posD bd cov hpos (by omega) hmono n).trans
    (rho_D180_r97_2899 (pairCoverR bd cov) (pairCoverR_zero bd hnil) (pairCoverR_le_one bd)
      (pairCoverR_mono bd hmono) hB2 hN hn)

/-- `2,899 B`, robustness variant: tape length `n ≤ 2^40 + 2^32`, `ρ = 17/20`. -/
theorem var_covDen_le_r97_2899_e32 (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : 111669149280 ≤ Fintype.card Pos)
    (hmono : ∀ (l l' : List Body) (b : Body), (∀ y ∈ l, y ∈ l') → cov l b → cov l' b)
    (hnil : ∀ b, ¬ cov [] b)
    (hB2 : ∀ q, 1 ≤ q → q ≤ 104 → pairCoverR bd cov q ≤ (pairNum tkD180 q : ℝ) / pairDen tkD180 q)
    {n : ℕ} (hn : n ≤ 2 ^ 40 + 2 ^ 32) :
    (expectedValue (sampleList (digestD posD bd) n) (fun t => covDen posD bd cov t ^ 2)).toReal -
        (expectedValue (sampleList (digestD posD bd) n) (covDen posD bd cov)).toReal ^ 2 ≤
      (17 / 20) * ((184530145793364 : ℝ) / 2 ^ 160) ^ 2 :=
  (var_covDen_le posD bd cov hpos (by omega) hmono n).trans
    (rho_D180_r97_2899_e32 (pairCoverR bd cov) (pairCoverR_zero bd hnil) (pairCoverR_le_one bd)
      (pairCoverR_mono bd hmono) hB2 hN hn)

/-- **`2,904 B` (wide `R`, base load)**: `Var(C) ≤ 7/8 · μ̂²`, `μ̂ = 178242296707329 / 2^160`, `n ≤ 2^40`. -/
theorem var_covDen_le_base_2904 (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : 111669149280 ≤ Fintype.card Pos)
    (hmono : ∀ (l l' : List Body) (b : Body), (∀ y ∈ l, y ∈ l') → cov l b → cov l' b)
    (hnil : ∀ b, ¬ cov [] b)
    (hB2 : ∀ q, 1 ≤ q → q ≤ 104 → pairCoverR bd cov q ≤ (pairNum tkD180 q : ℝ) / pairDen tkD180 q)
    {n : ℕ} (hn : n ≤ 2 ^ 40) :
    (expectedValue (sampleList (digestD posD bd) n) (fun t => covDen posD bd cov t ^ 2)).toReal -
        (expectedValue (sampleList (digestD posD bd) n) (covDen posD bd cov)).toReal ^ 2 ≤
      (7 / 8) * ((178242296707329 : ℝ) / 2 ^ 160) ^ 2 :=
  (var_covDen_le posD bd cov hpos (by omega) hmono n).trans
    (rho_D180_base_2904 (pairCoverR bd cov) (pairCoverR_zero bd hnil) (pairCoverR_le_one bd)
      (pairCoverR_mono bd hmono) hB2 hN hn)

/-- Scaling: `Var(a·C) = a² Var(C)` and `E[a·C] = a E[C]` (`a = p_acc`, EXT-3's `Ycov = Pr[acc]·C`). -/
theorem var_scale {α : Type} (mx : ProbComp α) (C : α → ℝ≥0∞) (a : ℝ≥0∞) (ha : a ≠ ⊤) :
    (expectedValue mx (fun x => (a * C x) ^ 2)).toReal - (expectedValue mx (fun x => a * C x)).toReal ^ 2 =
      a.toReal ^ 2 * ((expectedValue mx (fun x => C x ^ 2)).toReal - (expectedValue mx C).toReal ^ 2) := by
  simp only [mul_pow, ev_const_mul, ENNReal.toReal_mul, ENNReal.toReal_pow]
  ring

/-- **Max form, `2,899 B`**: with the first-moment bound `E[C] ≤ μ̂` (EXT-2 `evalTotConv`) and
`a · μ̂ ≤ μ`: `E[max(c, a·C)] ≤ (c + μ + √(5/6 · μ² + (c − μ)²)) / 2`. -/
theorem maxForm_covDen_r97_2899 (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : 111669149280 ≤ Fintype.card Pos)
    (hmono : ∀ (l l' : List Body) (b : Body), (∀ y ∈ l, y ∈ l') → cov l b → cov l' b)
    (hnil : ∀ b, ¬ cov [] b)
    (hB2 : ∀ q, 1 ≤ q → q ≤ 104 → pairCoverR bd cov q ≤ (pairNum tkD180 q : ℝ) / pairDen tkD180 q)
    {n : ℕ} (hn : n ≤ 2 ^ 40 + 2 ^ 31)
    (hmean : (expectedValue (sampleList (digestD posD bd) n) (covDen posD bd cov)).toReal ≤
      (184530145793364 : ℝ) / 2 ^ 160)
    (a : ℝ≥0∞) (ha : a ≤ 1) {c μ : ℝ} (hc : 0 ≤ c) (hμ0 : 0 < μ)
    (hμ : a.toReal * ((184530145793364 : ℝ) / 2 ^ 160) ≤ μ) :
    (expectedValue (sampleList (digestD posD bd) n)
        (fun t => max (ENNReal.ofReal c) (a * covDen posD bd cov t))).toReal ≤
      (c + μ + √((5 / 6) * μ ^ 2 + (c - μ) ^ 2)) / 2 := by
  have hat : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha
  have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
  set mx := sampleList (digestD posD bd) n
  set μh : ℝ := (184530145793364 : ℝ) / 2 ^ 160
  have hμh0 : 0 ≤ μh := by positivity
  have hvarC := var_covDen_le_r97_2899 posD bd cov hpos hN hmono hnil hB2 hn
  refine ev_max_le mx (fun t => a * covDen posD bd cov t)
    (fun t => mul_le_one' ha (covDen_le_one posD bd cov t)) hc (by positivity) ?_ ?_
  · rw [ev_const_mul, ENNReal.toReal_mul]
    calc a.toReal * (expectedValue mx (covDen posD bd cov)).toReal ≤ a.toReal * μh :=
          mul_le_mul_of_nonneg_left hmean ha0
      _ ≤ μ := hμ
  · rw [var_scale mx (covDen posD bd cov) a hat]
    calc a.toReal ^ 2 * ((expectedValue mx (fun t => covDen posD bd cov t ^ 2)).toReal -
            (expectedValue mx (covDen posD bd cov)).toReal ^ 2)
        ≤ a.toReal ^ 2 * ((5 / 6) * μh ^ 2) := mul_le_mul_of_nonneg_left hvarC (by positivity)
      _ = (5 / 6) * (a.toReal * μh) ^ 2 := by ring
      _ ≤ (5 / 6) * μ ^ 2 := by
          have h1 : 0 ≤ a.toReal * μh := mul_nonneg ha0 hμh0
          have h2 : (a.toReal * μh) ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ h1 hμ 2
          exact mul_le_mul_of_nonneg_left h2 (by norm_num)

/-- **Forge clause, `2,899 B`**: if moreover `μ ≤ maxformAllow U c h (5/6)` (the exact `wel_mf.py` check),
then `h + E[max(c, a·C)] ≤ 4U`. -/
theorem forge_covDen_r97_2899 (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : 111669149280 ≤ Fintype.card Pos)
    (hmono : ∀ (l l' : List Body) (b : Body), (∀ y ∈ l, y ∈ l') → cov l b → cov l' b)
    (hnil : ∀ b, ¬ cov [] b)
    (hB2 : ∀ q, 1 ≤ q → q ≤ 104 → pairCoverR bd cov q ≤ (pairNum tkD180 q : ℝ) / pairDen tkD180 q)
    {n : ℕ} (hn : n ≤ 2 ^ 40 + 2 ^ 31)
    (hmean : (expectedValue (sampleList (digestD posD bd) n) (covDen posD bd cov)).toReal ≤
      (184530145793364 : ℝ) / 2 ^ 160)
    (a : ℝ≥0∞) (ha : a ≤ 1) {U c h μ : ℚ} (hU : 0 < U) (hc : 0 ≤ c) (hs : c + h ≤ 4 * U) (hμ0 : 0 < μ)
    (hμ : a.toReal * ((184530145793364 : ℝ) / 2 ^ 160) ≤ μ)
    (hallow : μ ≤ maxformAllow U c h (5 / 6)) :
    (h : ℝ) + (expectedValue (sampleList (digestD posD bd) n)
        (fun t => max (ENNReal.ofReal c) (a * covDen posD bd cov t))).toReal ≤ 4 * U := by
  have h1 := maxForm_covDen_r97_2899 posD bd cov hpos hN hmono hnil hB2 hn hmean a ha
    (c := (c : ℝ)) (μ := (μ : ℝ)) (by exact_mod_cast hc) (by exact_mod_cast hμ0) hμ
  have h2 := maxformAllow_sound hU hc (by norm_num : (0 : ℚ) < 5 / 6) hs hμ0.le hallow
  push_cast at h2
  linarith

/-- **EXT-3 glue**: for any digest type `D` with `mk : Pos × Body → D`, `P.dist = mk <$> digestD`, and a
`covered` predicate that is local (`hloc`), every tape functional of EXT-3's coverage density
`E_{g ← P.dist}[ind (covered t g)]` equals the same functional of `covDen`. -/
theorem covered_transfer {D : Type} (mk : Pos × Body → D) (covered : List D → D → Prop)
    (hloc : ∀ (t : List (Pos × Body)) (x : Pos × Body), covered (t.map mk) (mk x) ↔ cov (bodiesAt x.1 t) x.2)
    (F : ℝ≥0∞ → ℝ≥0∞) (n : ℕ) :
    expectedValue (sampleList (mk <$> digestD posD bd) n)
        (fun t => F (expectedValue (mk <$> digestD posD bd) (fun g => ind (covered t g)))) =
      expectedValue (sampleList (digestD posD bd) n) (fun t => F (covDen posD bd cov t)) := by
  rw [ev_sampleList_map]
  congr 1; funext t
  rw [expectedValue_map]
  congr 1
  unfold covDen
  congr 1; funext x
  rw [show covered (t.map mk) (mk x) = cov (bodiesAt x.1 t) x.2 from propext (hloc t x)]

end Final

end ShrincsGolfCandidate.Ext2899.RhoB3.VarDecomp
