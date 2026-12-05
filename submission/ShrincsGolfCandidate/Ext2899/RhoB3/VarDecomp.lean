import ShrincsGolfCandidate.Ext2899.RhoB3.VarDecompCore
import ShrincsGolfCandidate.Ext2899.RhoB3.BgsRhoCert_r97

/-!
# RHO-B3 · `ProbComp` variance decomposition `Var(C) ≤ ρ · μ̂²` for `9L5` (`S = 2,883 B`)

Instantiates `VarDecompCore.lean` with the `9L5` certificates of `BgsRhoCert_r97.lean`
(`M_PR = 110580000000`, `INST_COV = 112206020190`, `μ̂ = 235578246655532 / 2^160`).
-/

namespace ShrincsGolfCandidate.Ext2899.RhoB3.VarDecomp

open OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.Ext2899.RhoB3
open ShrincsGolfCandidate.Fable.T1.NegAssoc (avg avg2 avg2_le_mul)
open ShrincsGolfCandidate.Fable.T1.PairDP (pairNum pairDen)
open ShrincsGolfCandidate.Fable.T1.MaxFormBound (mean_add_sqrt_mono maxformAllow maxformAllow_sound)
open scoped ENNReal

section Final

variable {Pos Body : Type} [Fintype Pos] [DecidableEq Pos]
variable (posD : ProbComp Pos) (bd : ProbComp Body) (cov : List Body → Body → Prop)

/-- `Var(C) ≤ (1259407 / 1000000) · μ̂²` (`μ̂ = 235578246655532 / 2^160`), `n ≤ N_CAP`, `M_PR ≤ |Pos|`. -/
theorem var_covDen_le_r97_2883_cap_pr (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : M_PR ≤ Fintype.card Pos)
    (hmono : ∀ (l l' : List Body) (b : Body), (∀ y ∈ l, y ∈ l') → cov l b → cov l' b)
    (hnil : ∀ b, ¬ cov [] b)
    (hB2 : ∀ q, 1 ≤ q → q ≤ 104 → pairCoverR bd cov q ≤ (pairNum q : ℝ) / pairDen q)
    {n : ℕ} (hn : n ≤ N_CAP) :
    (expectedValue (sampleList (digestD posD bd) n) (fun t => covDen posD bd cov t ^ 2)).toReal -
        (expectedValue (sampleList (digestD posD bd) n) (covDen posD bd cov)).toReal ^ 2 ≤
      (1259407 / 1000000) * ((235578246655532 : ℝ) / 2 ^ 160) ^ 2 :=
  (var_covDen_le posD bd cov hpos (by unfold M_PR at hN; omega) hmono n).trans
    (rho_D180_r97_2883_cap_pr (pairCoverR bd cov) (pairCoverR_zero bd hnil) (pairCoverR_le_one bd)
      (pairCoverR_mono bd hmono) hB2 hN hn)

/-- `Var(C) ≤ (1282064 / 1000000) · μ̂²`, `n ≤ N_E32`, `M_PR ≤ |Pos|`. -/
theorem var_covDen_le_r97_2883_e32_pr (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : M_PR ≤ Fintype.card Pos)
    (hmono : ∀ (l l' : List Body) (b : Body), (∀ y ∈ l, y ∈ l') → cov l b → cov l' b)
    (hnil : ∀ b, ¬ cov [] b)
    (hB2 : ∀ q, 1 ≤ q → q ≤ 104 → pairCoverR bd cov q ≤ (pairNum q : ℝ) / pairDen q)
    {n : ℕ} (hn : n ≤ N_E32) :
    (expectedValue (sampleList (digestD posD bd) n) (fun t => covDen posD bd cov t ^ 2)).toReal -
        (expectedValue (sampleList (digestD posD bd) n) (covDen posD bd cov)).toReal ^ 2 ≤
      (1282064 / 1000000) * ((235578246655532 : ℝ) / 2 ^ 160) ^ 2 :=
  (var_covDen_le posD bd cov hpos (by unfold M_PR at hN; omega) hmono n).trans
    (rho_D180_r97_2883_e32_pr (pairCoverR bd cov) (pairCoverR_zero bd hnil) (pairCoverR_le_one bd)
      (pairCoverR_mono bd hmono) hB2 hN hn)

/-- `Var(C) ≤ (1086235 / 1000000) · μ̂²`, `n ≤ N_CAP`, `INST_COV ≤ |Pos|`. -/
theorem var_covDen_le_r97_2883_cap_cov (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : INST_COV ≤ Fintype.card Pos)
    (hmono : ∀ (l l' : List Body) (b : Body), (∀ y ∈ l, y ∈ l') → cov l b → cov l' b)
    (hnil : ∀ b, ¬ cov [] b)
    (hB2 : ∀ q, 1 ≤ q → q ≤ 104 → pairCoverR bd cov q ≤ (pairNum q : ℝ) / pairDen q)
    {n : ℕ} (hn : n ≤ N_CAP) :
    (expectedValue (sampleList (digestD posD bd) n) (fun t => covDen posD bd cov t ^ 2)).toReal -
        (expectedValue (sampleList (digestD posD bd) n) (covDen posD bd cov)).toReal ^ 2 ≤
      (1086235 / 1000000) * ((235578246655532 : ℝ) / 2 ^ 160) ^ 2 :=
  (var_covDen_le posD bd cov hpos (by unfold INST_COV at hN; omega) hmono n).trans
    (rho_D180_r97_2883_cap_cov (pairCoverR bd cov) (pairCoverR_zero bd hnil) (pairCoverR_le_one bd)
      (pairCoverR_mono bd hmono) hB2 hN hn)

/-- Scaling: `Var(a·C) = a² Var(C)` and `E[a·C] = a E[C]`. -/
theorem var_scale {α : Type} (mx : ProbComp α) (C : α → ℝ≥0∞) (a : ℝ≥0∞) (ha : a ≠ ⊤) :
    (expectedValue mx (fun x => (a * C x) ^ 2)).toReal - (expectedValue mx (fun x => a * C x)).toReal ^ 2 =
      a.toReal ^ 2 * ((expectedValue mx (fun x => C x ^ 2)).toReal - (expectedValue mx C).toReal ^ 2) := by
  simp only [mul_pow, ev_const_mul, ENNReal.toReal_mul, ENNReal.toReal_pow]
  ring

private theorem maxForm_of_var {m_load : ℕ} {μh ρ : ℝ} (hμh0 : 0 ≤ μh)
    (hvar : (expectedValue (sampleList (digestD posD bd) m_load) (fun t => covDen posD bd cov t ^ 2)).toReal -
      (expectedValue (sampleList (digestD posD bd) m_load) (covDen posD bd cov)).toReal ^ 2 ≤ ρ * μh ^ 2)
    (hmean : (expectedValue (sampleList (digestD posD bd) m_load) (covDen posD bd cov)).toReal ≤ μh)
    (hρ : 0 < ρ) (a : ℝ≥0∞) (ha : a ≤ 1) {c μ : ℝ} (hc : 0 ≤ c) (hμ0 : 0 < μ)
    (hμ : a.toReal * μh ≤ μ) :
    (expectedValue (sampleList (digestD posD bd) m_load)
        (fun t => max (ENNReal.ofReal c) (a * covDen posD bd cov t))).toReal ≤
      (c + μ + √(ρ * μ ^ 2 + (c - μ) ^ 2)) / 2 := by
  have hat : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha
  have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
  set mx := sampleList (digestD posD bd) m_load
  refine ev_max_le mx (fun t => a * covDen posD bd cov t)
    (fun t => mul_le_one' ha (covDen_le_one posD bd cov t)) hc (mul_pos hρ (sq_pos_of_pos hμ0)) ?_ ?_
  · rw [ev_const_mul, ENNReal.toReal_mul]
    calc a.toReal * (expectedValue mx (covDen posD bd cov)).toReal ≤ a.toReal * μh :=
          mul_le_mul_of_nonneg_left hmean ha0
      _ ≤ μ := hμ
  · rw [var_scale mx (covDen posD bd cov) a hat]
    calc a.toReal ^ 2 * ((expectedValue mx (fun t => covDen posD bd cov t ^ 2)).toReal -
            (expectedValue mx (covDen posD bd cov)).toReal ^ 2)
        ≤ a.toReal ^ 2 * (ρ * μh ^ 2) := mul_le_mul_of_nonneg_left hvar (by positivity)
      _ = ρ * (a.toReal * μh) ^ 2 := by ring
      _ ≤ ρ * μ ^ 2 := by
          have h1 : 0 ≤ a.toReal * μh := mul_nonneg ha0 hμh0
          have h2 : (a.toReal * μh) ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ h1 hμ 2
          exact mul_le_mul_of_nonneg_left h2 hρ.le

theorem maxForm_covDen_r97_2883_cap_pr (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : M_PR ≤ Fintype.card Pos)
    (hmono : ∀ (l l' : List Body) (b : Body), (∀ y ∈ l, y ∈ l') → cov l b → cov l' b)
    (hnil : ∀ b, ¬ cov [] b)
    (hB2 : ∀ q, 1 ≤ q → q ≤ 104 → pairCoverR bd cov q ≤ (pairNum q : ℝ) / pairDen q)
    {n : ℕ} (hn : n ≤ N_CAP)
    (hmean : (expectedValue (sampleList (digestD posD bd) n) (covDen posD bd cov)).toReal ≤
      (235578246655532 : ℝ) / 2 ^ 160)
    (a : ℝ≥0∞) (ha : a ≤ 1) {c μ : ℝ} (hc : 0 ≤ c) (hμ0 : 0 < μ)
    (hμ : a.toReal * ((235578246655532 : ℝ) / 2 ^ 160) ≤ μ) :
    (expectedValue (sampleList (digestD posD bd) n)
        (fun t => max (ENNReal.ofReal c) (a * covDen posD bd cov t))).toReal ≤
      (c + μ + √((1259407 / 1000000) * μ ^ 2 + (c - μ) ^ 2)) / 2 :=
  maxForm_of_var posD bd cov (by positivity)
    (var_covDen_le_r97_2883_cap_pr posD bd cov hpos hN hmono hnil hB2 hn)
    hmean (by norm_num) a ha hc hμ0 hμ

theorem maxForm_covDen_r97_2883_e32_pr (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : M_PR ≤ Fintype.card Pos)
    (hmono : ∀ (l l' : List Body) (b : Body), (∀ y ∈ l, y ∈ l') → cov l b → cov l' b)
    (hnil : ∀ b, ¬ cov [] b)
    (hB2 : ∀ q, 1 ≤ q → q ≤ 104 → pairCoverR bd cov q ≤ (pairNum q : ℝ) / pairDen q)
    {n : ℕ} (hn : n ≤ N_E32)
    (hmean : (expectedValue (sampleList (digestD posD bd) n) (covDen posD bd cov)).toReal ≤
      (235578246655532 : ℝ) / 2 ^ 160)
    (a : ℝ≥0∞) (ha : a ≤ 1) {c μ : ℝ} (hc : 0 ≤ c) (hμ0 : 0 < μ)
    (hμ : a.toReal * ((235578246655532 : ℝ) / 2 ^ 160) ≤ μ) :
    (expectedValue (sampleList (digestD posD bd) n)
        (fun t => max (ENNReal.ofReal c) (a * covDen posD bd cov t))).toReal ≤
      (c + μ + √((1282064 / 1000000) * μ ^ 2 + (c - μ) ^ 2)) / 2 :=
  maxForm_of_var posD bd cov (by positivity)
    (var_covDen_le_r97_2883_e32_pr posD bd cov hpos hN hmono hnil hB2 hn)
    hmean (by norm_num) a ha hc hμ0 hμ

theorem maxForm_covDen_r97_2883_cap_cov (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : INST_COV ≤ Fintype.card Pos)
    (hmono : ∀ (l l' : List Body) (b : Body), (∀ y ∈ l, y ∈ l') → cov l b → cov l' b)
    (hnil : ∀ b, ¬ cov [] b)
    (hB2 : ∀ q, 1 ≤ q → q ≤ 104 → pairCoverR bd cov q ≤ (pairNum q : ℝ) / pairDen q)
    {n : ℕ} (hn : n ≤ N_CAP)
    (hmean : (expectedValue (sampleList (digestD posD bd) n) (covDen posD bd cov)).toReal ≤
      (235578246655532 : ℝ) / 2 ^ 160)
    (a : ℝ≥0∞) (ha : a ≤ 1) {c μ : ℝ} (hc : 0 ≤ c) (hμ0 : 0 < μ)
    (hμ : a.toReal * ((235578246655532 : ℝ) / 2 ^ 160) ≤ μ) :
    (expectedValue (sampleList (digestD posD bd) n)
        (fun t => max (ENNReal.ofReal c) (a * covDen posD bd cov t))).toReal ≤
      (c + μ + √((1086235 / 1000000) * μ ^ 2 + (c - μ) ^ 2)) / 2 :=
  maxForm_of_var posD bd cov (by positivity)
    (var_covDen_le_r97_2883_cap_cov posD bd cov hpos hN hmono hnil hB2 hn)
    hmean (by norm_num) a ha hc hμ0 hμ

theorem forge_covDen_r97_2883_cap_pr (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : M_PR ≤ Fintype.card Pos)
    (hmono : ∀ (l l' : List Body) (b : Body), (∀ y ∈ l, y ∈ l') → cov l b → cov l' b)
    (hnil : ∀ b, ¬ cov [] b)
    (hB2 : ∀ q, 1 ≤ q → q ≤ 104 → pairCoverR bd cov q ≤ (pairNum q : ℝ) / pairDen q)
    {n : ℕ} (hn : n ≤ N_CAP)
    (hmean : (expectedValue (sampleList (digestD posD bd) n) (covDen posD bd cov)).toReal ≤
      (235578246655532 : ℝ) / 2 ^ 160)
    (a : ℝ≥0∞) (ha : a ≤ 1) {U c h μ : ℚ} (hU : 0 < U) (hc : 0 ≤ c) (hs : c + h ≤ 4 * U) (hμ0 : 0 < μ)
    (hμ : a.toReal * ((235578246655532 : ℝ) / 2 ^ 160) ≤ μ)
    (hallow : μ ≤ maxformAllow U c h (1259407 / 1000000)) :
    (h : ℝ) + (expectedValue (sampleList (digestD posD bd) n)
        (fun t => max (ENNReal.ofReal c) (a * covDen posD bd cov t))).toReal ≤ 4 * U := by
  have h1 := maxForm_covDen_r97_2883_cap_pr posD bd cov hpos hN hmono hnil hB2 hn hmean a ha
    (c := (c : ℝ)) (μ := (μ : ℝ)) (by exact_mod_cast hc) (by exact_mod_cast hμ0) hμ
  have h2 := maxformAllow_sound hU hc (by norm_num : (0 : ℚ) < 1259407 / 1000000) hs hμ0.le hallow
  push_cast at h2
  linarith

theorem forge_covDen_r97_2883_e32_pr (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : M_PR ≤ Fintype.card Pos)
    (hmono : ∀ (l l' : List Body) (b : Body), (∀ y ∈ l, y ∈ l') → cov l b → cov l' b)
    (hnil : ∀ b, ¬ cov [] b)
    (hB2 : ∀ q, 1 ≤ q → q ≤ 104 → pairCoverR bd cov q ≤ (pairNum q : ℝ) / pairDen q)
    {n : ℕ} (hn : n ≤ N_E32)
    (hmean : (expectedValue (sampleList (digestD posD bd) n) (covDen posD bd cov)).toReal ≤
      (235578246655532 : ℝ) / 2 ^ 160)
    (a : ℝ≥0∞) (ha : a ≤ 1) {U c h μ : ℚ} (hU : 0 < U) (hc : 0 ≤ c) (hs : c + h ≤ 4 * U) (hμ0 : 0 < μ)
    (hμ : a.toReal * ((235578246655532 : ℝ) / 2 ^ 160) ≤ μ)
    (hallow : μ ≤ maxformAllow U c h (1282064 / 1000000)) :
    (h : ℝ) + (expectedValue (sampleList (digestD posD bd) n)
        (fun t => max (ENNReal.ofReal c) (a * covDen posD bd cov t))).toReal ≤ 4 * U := by
  have h1 := maxForm_covDen_r97_2883_e32_pr posD bd cov hpos hN hmono hnil hB2 hn hmean a ha
    (c := (c : ℝ)) (μ := (μ : ℝ)) (by exact_mod_cast hc) (by exact_mod_cast hμ0) hμ
  have h2 := maxformAllow_sound hU hc (by norm_num : (0 : ℚ) < 1282064 / 1000000) hs hμ0.le hallow
  push_cast at h2
  linarith

theorem forge_covDen_r97_2883_cap_cov (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : INST_COV ≤ Fintype.card Pos)
    (hmono : ∀ (l l' : List Body) (b : Body), (∀ y ∈ l, y ∈ l') → cov l b → cov l' b)
    (hnil : ∀ b, ¬ cov [] b)
    (hB2 : ∀ q, 1 ≤ q → q ≤ 104 → pairCoverR bd cov q ≤ (pairNum q : ℝ) / pairDen q)
    {n : ℕ} (hn : n ≤ N_CAP)
    (hmean : (expectedValue (sampleList (digestD posD bd) n) (covDen posD bd cov)).toReal ≤
      (235578246655532 : ℝ) / 2 ^ 160)
    (a : ℝ≥0∞) (ha : a ≤ 1) {U c h μ : ℚ} (hU : 0 < U) (hc : 0 ≤ c) (hs : c + h ≤ 4 * U) (hμ0 : 0 < μ)
    (hμ : a.toReal * ((235578246655532 : ℝ) / 2 ^ 160) ≤ μ)
    (hallow : μ ≤ maxformAllow U c h (1086235 / 1000000)) :
    (h : ℝ) + (expectedValue (sampleList (digestD posD bd) n)
        (fun t => max (ENNReal.ofReal c) (a * covDen posD bd cov t))).toReal ≤ 4 * U := by
  have h1 := maxForm_covDen_r97_2883_cap_cov posD bd cov hpos hN hmono hnil hB2 hn hmean a ha
    (c := (c : ℝ)) (μ := (μ : ℝ)) (by exact_mod_cast hc) (by exact_mod_cast hμ0) hμ
  have h2 := maxformAllow_sound hU hc (by norm_num : (0 : ℚ) < 1086235 / 1000000) hs hμ0.le hallow
  push_cast at h2
  linarith

omit [Fintype Pos] in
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
