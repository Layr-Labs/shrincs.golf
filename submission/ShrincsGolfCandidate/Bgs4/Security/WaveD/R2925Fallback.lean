-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Bgs4.Security.WaveD.ShortRAdaptive
import ShrincsGolfCandidate.Bgs4.Security.WaveD.WaveDKernel
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.Basic
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.Bgs4.Security.WaveD.R2925
open Finset
open ShrincsGolfCandidate.Bgs4.Security.WaveD.ShortR (bern)
open ShrincsGolfCandidate.Bgs4.Security.WaveD.ShortRAdaptive
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
def cNum : ℕ := 2 ^ 59 + 151
def cDen : ℕ := 151 * 2 ^ 179
theorem c_eq : (cNum : ℝ) / cDen = (512 / 151 + 1 / 2 ^ 50) * (1 / 2 ^ 129) := by
  unfold cNum cDen; push_cast; norm_num
def MR : ℕ := 151 * 2 ^ 121
theorem two_div_MR_le_c : (2 : ℝ) / MR ≤ (cNum : ℝ) / cDen := by
  unfold MR cNum cDen; push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num
theorem r2925_hmsg_row_le_c : 2 * ((1 : ℝ) / MR + 1 / 2 ^ 185) ≤ (cNum : ℝ) / cDen := by
  unfold MR cNum cDen; push_cast
  norm_num
theorem r97_hit_exceeds_c : (cNum : ℝ) / cDen < 2 / 2 ^ 97 := by
  unfold cNum cDen; push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_num
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
theorem r2925_adaptive_hit_le (hG : Fintype.card G = MR) (d : G) (T : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) (t : DTree G) (Q : ℕ) (hQ : ∀ A, (qset t A).card ≤ Q) :
    ∑ A, bern p A * ((hits d T (qset t A) A : ℝ) / Fintype.card G) ≤ Q * ((cNum : ℝ) / cDen) := by
  refine (adaptive_hit_prob_le d T hp0 hp1 t Q hQ).trans ?_
  rw [hG, mul_comm (2 : ℝ), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left two_div_MR_le_c (Nat.cast_nonneg Q)
theorem r2925_adaptive_hit_le_biased (d : G) (T : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (t : DTree G) (Q : ℕ) (hQ : ∀ A, (qset t A).card ≤ Q) (ν : G → ℝ) (hν0 : ∀ R₀, 0 ≤ ν R₀)
    (hνm : ∀ R₀, ν R₀ ≤ 1 / MR + 1 / 2 ^ 185) :
    ∑ A, bern p A * ∑ R₀, ν R₀ * (if hitB d T (qset t A) A R₀ = true then 1 else 0) ≤
      Q * ((cNum : ℝ) / cDen) := by
  refine (adaptive_hit_prob_le_mass d T hp0 hp1 t Q hQ ν hν0 hνm).trans ?_
  rw [mul_comm (Q : ℝ)]
  exact mul_le_mul_of_nonneg_right r2925_hmsg_row_le_c (Nat.cast_nonneg Q)
instance : NeZero MR := ⟨by unfold MR; norm_num⟩
theorem r2925_zmod_hit_le (T : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (t : DTree (ZMod MR)) (Q : ℕ)
    (hQ : ∀ A, (qset t A).card ≤ Q) :
    ∑ A, bern p A * ((hits (1 : ZMod MR) T (qset t A) A : ℝ) / Fintype.card (ZMod MR)) ≤
      Q * ((cNum : ℝ) / cDen) :=
  r2925_adaptive_hit_le (ZMod.card MR) 1 T hp0 hp1 t Q hQ
theorem L1b2925_table :
    tableCheck (wavedWidths (151 * 2 ^ 121) (151 * 2 ^ 120) 27 4) (2 ^ 62 + 1057) (151 * 2 ^ 182) = true := by
  decide
theorem slack_eq : fr (2 ^ 62 + 1057) (151 * 2 ^ 182) + fr 1 (2 ^ 182) = fr cNum cDen := by
  rw [fr_add (by norm_num) (by norm_num)]
  unfold fr cNum cDen
  rw [ENNReal.div_eq_div_iff (by norm_num) (by simp) (by norm_num) (by simp)]
  norm_num
theorem L1b2925_stepCost_biased (t : Tag) :
    tagCost (wavedWidths (151 * 2 ^ 121) (151 * 2 ^ 120) 27 4) t + fr 1 (2 ^ 182) ≤ fr cNum cDen := by
  rw [← slack_eq]
  exact add_le_add (tagCost_le (wavedWidths_pos (by norm_num) (by norm_num)) (by norm_num)
    L1b2925_table t) le_rfl
theorem merkle_bias_eq :
    (1 / 2 ^ 120 : ℝ) * (1 / 151 + 1 / 2 ^ 64) = 1 / (151 * 2 ^ 120) + 1 / 2 ^ 184 := by norm_num
theorem chain_bias_eq :
    (1 / 2 ^ 121 : ℝ) * (1 / 151 + 1 / 2 ^ 64) = 1 / (151 * 2 ^ 121) + 1 / 2 ^ 185 := by norm_num
theorem pair_bias_le {a b ε : ℝ} (ha1 : a ≤ 1 / 4) (hb1 : b ≤ 1 / 4)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2 ^ 184) : (a + ε) * (b + ε) ≤ a * b + ε := by
  have h4 : ε ≤ 1 / 4 := hε1.trans (by norm_num)
  have h := mul_le_mul_of_nonneg_left (show a + b + ε ≤ 1 by linarith) hε
  nlinarith
theorem row_bias_lt : 3 * (1 / 2 ^ 184 : ℝ) < 1 / 2 ^ 182 := by norm_num
end ShrincsGolfCandidate.Bgs4.Security.WaveD.R2925
