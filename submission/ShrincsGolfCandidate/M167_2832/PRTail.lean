import ShrincsGolfCandidate.M167_2832.BudgetsCompleteness
import ShrincsGolfCandidate.M167_2832.VarDecomp

/-!
# `M167_2832` Path-Rejection Tail Constants and Numeric Tail Lemmas (`PRTail.lean`)

PIS-2 port (skip rule B): this file keeps the per-layer thresholds `prT = [1199442, 1318, 26, 6]`,
the key-failure budget `epsPR = 2^-160`, and the numeric tail lemmas `tail_stirling_ratio` /
`tail_num` (factorial-free Stirling ratio and direct count). The key-failure tail itself is proved
on the planted secrets in `SecProjHBound.prob_bad_key_sampleEnv_le`, including the skip-cap term
(`2^-B_l + q_l^7` per leaf). The former real-oracle survivor tail had no consumer and is removed.
-/

namespace ShrincsGolfCandidate.M167_2832.PRTail

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Budgets
open ShrincsGolfCandidate.M167_2832.BudgetWitnesses
open scoped BigOperators ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1000
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

section ClassicalPR
open Classical

private theorem probEvent_eq_ev_ind' {α : Type} (mx : ProbComp α) (P : α → Prop) :
    Pr[P | mx] = expectedValue mx (fun x => VarDecomp.ind (P x)) := by
  rw [probEvent_eq_tsum_ite, expectedValue_def]
  refine tsum_congr fun x => by unfold VarDecomp.ind; split_ifs <;> simp

/-! ### 1. Per-Layer Thresholds & Deterministic Loss Bound -/

/-- Per-layer failure thresholds certifying `HT_INST - ∑ bwL l * (prT l - 1) ≥ M_PR`. -/
def prT : Fin 4 → Nat
  | 0 => 1199442
  | 1 => 1318
  | 2 => 26
  | 3 => 6

/-- Path-rejection key-failure budget `2^-160`. -/
noncomputable def epsPR : ℝ := ((2 : ℝ) ^ 160)⁻¹

/-! ### 2. Stirling-Ratio & Direct Numeric Layer Tails -/

private theorem pow_le_e_pow_mul_factorial : ∀ k : Nat, (k : ℝ) ^ k ≤ ((272 : ℝ) / 100) ^ k * (k.factorial : ℝ)
  | 0 => by simp
  | k + 1 => by
    have ih := pow_le_e_pow_mul_factorial k
    have hstep : ((k + 1 : Nat) : ℝ) ^ (k + 1) ≤ ((272 : ℝ) / 100) * ((k + 1 : Nat) : ℝ) * (k : ℝ) ^ k := by
      cases k with
      | zero => norm_num
      | succ m =>
        have hm : (0 : ℝ) < (m + 1 : Nat) := by positivity
        have h1 : ((m + 1 + 1 : Nat) : ℝ) / ((m + 1 : Nat) : ℝ) = 1 + 1 / ((m + 1 : Nat) : ℝ) := by
          push_cast; field_simp
        have hexp : (1 + 1 / ((m + 1 : Nat) : ℝ)) ^ (m + 1) ≤ Real.exp 1 := by
          calc (1 + 1 / ((m + 1 : Nat) : ℝ)) ^ (m + 1)
              ≤ (Real.exp (1 / ((m + 1 : Nat) : ℝ))) ^ (m + 1) :=
                pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / ((m + 1 : Nat) : ℝ))]) _
            _ = Real.exp (((m + 1 : Nat) : ℝ) * (1 / ((m + 1 : Nat) : ℝ))) := by rw [← Real.exp_nat_mul]
            _ = Real.exp 1 := by congr 1; field_simp
        have he3 : Real.exp 1 ≤ (272 : ℝ) / 100 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
        have hrat : (((m + 1 + 1 : Nat) : ℝ) / ((m + 1 : Nat) : ℝ)) ^ (m + 1) ≤ (272 : ℝ) / 100 := by
          rw [h1]; exact hexp.trans he3
        rw [div_pow, div_le_iff₀ (pow_pos hm _)] at hrat
        rw [pow_succ']
        have := mul_le_mul_of_nonneg_left hrat (show (0 : ℝ) ≤ ((m + 1 + 1 : Nat) : ℝ) by positivity)
        linarith
    calc ((k + 1 : Nat) : ℝ) ^ (k + 1)
        ≤ ((272 : ℝ) / 100) * ((k + 1 : Nat) : ℝ) * (k : ℝ) ^ k := hstep
      _ ≤ ((272 : ℝ) / 100) * ((k + 1 : Nat) : ℝ) * (((272 : ℝ) / 100) ^ k * (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((272 : ℝ) / 100) ^ (k + 1) * ((k + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']; ring

/-- Factorial-free Stirling ratio bound matching `BudgetWitnesses.prTailRatio_{0,1}`:
    if `272 * n * d ≤ 100 * a * k * 2^b`, `a^m * 2 ≤ d^m`, and `E ≤ k / m`, then
    `C(n, k) · (2^-b)^k ≤ 2^-E`. -/
theorem tail_stirling_ratio {n k b a d m E : Nat} (hk0 : 0 < k) (hd0 : 0 < d) (hm0 : 0 < m)
    (h1 : 272 * n * d ≤ 100 * a * k * 2 ^ b) (h2 : a ^ m * 2 ≤ d ^ m) (h3 : E ≤ k / m) :
    (n.choose k : ℝ) * (((2 : ℝ) ^ b)⁻¹) ^ k ≤ ((2 : ℝ) ^ E)⁻¹ := by
  have hc : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k n
  have hst := pow_le_e_pow_mul_factorial k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hkr : (k : ℝ) ^ k / k.factorial ≤ ((272 : ℝ) / 100) ^ k := (div_le_iff₀ hf).mpr hst
  have hch : (n.choose k : ℝ) ≤ (((272 : ℝ) / 100) * (n : ℝ) / (k : ℝ)) ^ k := by
    rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hkpos k)]
    calc (n.choose k : ℝ) * (k : ℝ) ^ k
        ≤ ((n : ℝ) ^ k / k.factorial) * (k : ℝ) ^ k := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (n : ℝ) ^ k * ((k : ℝ) ^ k / k.factorial) := by ring
      _ ≤ (n : ℝ) ^ k * ((272 : ℝ) / 100) ^ k := mul_le_mul_of_nonneg_left hkr (by positivity)
      _ = ((272 : ℝ) / 100) ^ k * (n : ℝ) ^ k := mul_comm _ _
  have hratio : ((272 : ℝ) / 100) * (n : ℝ) / (k : ℝ) * ((2 : ℝ) ^ b)⁻¹ ≤ (a : ℝ) / (d : ℝ) := by
    have hR : (272 * n * d : ℝ) ≤ (100 * a * k * 2 ^ b : ℝ) := by exact_mod_cast h1
    have hden : (0 : ℝ) < (100 : ℝ) * (k : ℝ) * (2 : ℝ) ^ b := by positivity
    rw [show ((272 : ℝ) / 100) * (n : ℝ) / (k : ℝ) * ((2 : ℝ) ^ b)⁻¹ =
      (272 * (n : ℝ)) / (100 * (k : ℝ) * (2 : ℝ) ^ b) by
        field_simp [hkpos.ne'],
      div_le_div_iff₀ hden hdpos]
    calc 272 * (n : ℝ) * (d : ℝ) ≤ 100 * (a : ℝ) * (k : ℝ) * (2 : ℝ) ^ b := hR
      _ = (a : ℝ) * (100 * (k : ℝ) * (2 : ℝ) ^ b) := by ring
  have had_pow : ((a : ℝ) / (d : ℝ)) ^ m ≤ (2 : ℝ)⁻¹ := by
    rw [div_pow, div_le_iff₀ (pow_pos hdpos m)]
    have hR : ((a ^ m * 2 : Nat) : ℝ) ≤ ((d ^ m : Nat) : ℝ) := by exact_mod_cast h2
    push_cast at hR
    linarith
  have had_le1 : (a : ℝ) / (d : ℝ) ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hpow1 : (1 : ℝ) < ((a : ℝ) / (d : ℝ)) ^ m := one_lt_pow₀ hgt hm0.ne'
    linarith
  have hmE : m * E ≤ k := by
    have := Nat.mul_div_le k m
    exact (Nat.mul_le_mul_left m h3).trans this
  calc (n.choose k : ℝ) * (((2 : ℝ) ^ b)⁻¹) ^ k
      ≤ (((272 : ℝ) / 100) * (n : ℝ) / (k : ℝ)) ^ k * (((2 : ℝ) ^ b)⁻¹) ^ k := mul_le_mul_of_nonneg_right hch (by positivity)
    _ = (((272 : ℝ) / 100) * (n : ℝ) / (k : ℝ) * ((2 : ℝ) ^ b)⁻¹) ^ k := (mul_pow _ _ _).symm
    _ ≤ ((a : ℝ) / (d : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) hratio k
    _ ≤ ((a : ℝ) / (d : ℝ)) ^ (m * E) := pow_le_pow_of_le_one (by positivity) had_le1 hmE
    _ = (((a : ℝ) / (d : ℝ)) ^ m) ^ E := pow_mul _ m E
    _ ≤ ((2 : ℝ)⁻¹) ^ E := pow_le_pow_left₀ (by positivity) had_pow E
    _ = ((2 : ℝ) ^ E)⁻¹ := by rw [inv_pow]

theorem tail_num {n k b E : Nat} (h : n ^ k * 2 ^ E ≤ k.factorial * 2 ^ (b * k)) :
    (n.choose k : ℝ) * (((2 : ℝ) ^ b)⁻¹) ^ k ≤ ((2 : ℝ) ^ E)⁻¹ := by
  have hc : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k n
  have hh : ((n ^ k * 2 ^ E : Nat) : ℝ) ≤ ((k.factorial * 2 ^ (b * k) : Nat) : ℝ) := by exact_mod_cast h
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hD : (0 : ℝ) < ((k.factorial * 2 ^ (b * k) : Nat) : ℝ) := by positivity
  calc (n.choose k : ℝ) * (((2 : ℝ) ^ b)⁻¹) ^ k ≤ (n : ℝ) ^ k / k.factorial * (((2 : ℝ) ^ b)⁻¹) ^ k :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ((n ^ k * 2 ^ E : Nat) : ℝ) / ((k.factorial * 2 ^ (b * k) : Nat) : ℝ) * ((2 : ℝ) ^ E)⁻¹ := by
        push_cast; rw [pow_mul]; field_simp
        rw [one_div, inv_pow, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    _ ≤ 1 * ((2 : ℝ) ^ E)⁻¹ := mul_le_mul_of_nonneg_right ((div_le_one hD).mpr hh) (by positivity)
    _ = ((2 : ℝ) ^ E)⁻¹ := one_mul _

/-- Generic key-averaging helper: `f ≤ β` on good keys, `f ≤ 1` always, `Pr[¬ good] ≤ ε` ⇒ `E[f] ≤ β + ε`. -/
theorem keyAvg_le {Ω : Type} (σ : ProbComp Ω) (f : Ω → ℝ≥0∞) (good : Ω → Prop) {β ε : ℝ≥0∞}
    (hf1 : ∀ ω, f ω ≤ 1) (hgood : ∀ ω, good ω → f ω ≤ β) (hbad : Pr[fun ω => ¬ good ω | σ] ≤ ε) :
    expectedValue σ f ≤ β + ε := by
  have hpt : ∀ ω, f ω ≤ β + VarDecomp.ind (¬ good ω) := fun ω => by
    by_cases hg : good ω
    · exact (hgood ω hg).trans le_self_add
    · unfold VarDecomp.ind; rw [if_pos hg]; exact (hf1 ω).trans le_add_self
  calc expectedValue σ f ≤ expectedValue σ (fun ω => β + VarDecomp.ind (¬ good ω)) := expectedValue_mono σ hpt
    _ = β + Pr[fun ω => ¬ good ω | σ] := by
        rw [expectedValue_add, expectedValue_const (VarDecomp.probFailure_probComp σ), probEvent_eq_ev_ind']
    _ ≤ β + ε := add_le_add le_rfl hbad

end ClassicalPR

end ShrincsGolfCandidate.M167_2832.PRTail
