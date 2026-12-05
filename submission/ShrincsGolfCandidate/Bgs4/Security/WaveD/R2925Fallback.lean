import ShrincsGolfCandidate.Bgs4.Security.WaveD.ShortRAdaptive
import ShrincsGolfCandidate.Bgs4.Security.WaveD.WaveDKernel
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.Basic

/-!
# Wave D `S = 2,925 B` fallback: folded `R ∈ ZMod (151·2¹²¹)` (`R2925Fallback.lean`)

The `2,921 B` point (97-bit `R`) cannot charge early `H_msg` hits as a per-query bad event:
`2/2⁹⁷ = 2⁻⁹⁶` is far above the cap `c` (`r97_hit_exceeds_c`), so it needs an adaptive
tape-extension + convolved-load dominance hop. At `|G| = 151·2¹²¹` the adaptive bound of
`ShortRAdaptive` charges exactly `2/|G| = 1/(151·2¹²⁰) = (512/151)·u` per `H_msg` query
(`u = 2⁻¹²⁹`), which fits under `c = (512/151 + 2⁻⁵⁰)·u` together with the `w2 % 151` FRAC bias of
`R₀` (`r2925_hmsg_row_le_c`). That is the existing `BlindGame` bad-event architecture with no tape
extension and no convolved load.

* `cNum / cDen = (2⁵⁹ + 151) / (151·2¹⁷⁹)` is exactly `(512/151 + 2⁻⁵⁰)·2⁻¹²⁹` (`c_eq`).
* `r2925_adaptive_hit_le`: on any group of order `151·2¹²¹` (concretely `ZMod (151·2¹²¹)`, counter
  mode `d = 1`, `r2925_zmod_hit_le`), an adaptive adversary with at most `Q` distinct `H_msg`
  queries on one message hits the honest `R` with probability at most `Q·c`.
* `r2925_adaptive_hit_le_biased`: the same with `R₀` of point mass at most `1/|G| + 2⁻¹⁸⁵` (the
  `w2 % 151` reduction, `Kernel.prob_bitVec_mod_le`), still `≤ Q·c`.
* `L1b2925_table` (one kernel `decide`): every non-`H_msg` tag of the `L1b` widths costs at most
  `c − 2⁻¹⁸²`, and `L1b2925_stepCost_biased` gives `tagCost + 2⁻¹⁸² ≤ c`. A row has at most two
  FRAC/Merkle-reduced values, each biased by at most `2⁻¹⁸⁴` (`merkle_bias_eq`, `chain_bias_eq`),
  so the biased cost of a row is at most `tagCost + 3·2⁻¹⁸⁴ < tagCost + 2⁻¹⁸²`.
-/

namespace ShrincsGolfCandidate.Bgs4.Security.WaveD.R2925

open Finset
open ShrincsGolfCandidate.Bgs4.Security.WaveD.ShortR (bern)
open ShrincsGolfCandidate.Bgs4.Security.WaveD.ShortRAdaptive
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel

/-- `c = cNum / cDen`. -/
def cNum : ℕ := 2 ^ 59 + 151
def cDen : ℕ := 151 * 2 ^ 179

/-- `cNum / cDen = (512/151 + 2⁻⁵⁰)·2⁻¹²⁹` exactly. -/
theorem c_eq : (cNum : ℝ) / cDen = (512 / 151 + 1 / 2 ^ 50) * (1 / 2 ^ 129) := by
  unfold cNum cDen; push_cast; norm_num

/-- The order of the folded randomizer group. -/
def MR : ℕ := 151 * 2 ^ 121

/-- One adaptive `H_msg` query costs `2/|G| ≤ c`. -/
theorem two_div_MR_le_c : (2 : ℝ) / MR ≤ (cNum : ℝ) / cDen := by
  unfold MR cNum cDen; push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num

/-- With the FRAC bias of `R₀` (point mass `≤ 1/|G| + 2⁻¹⁸⁵`), one query still costs `≤ c`. -/
theorem r2925_hmsg_row_le_c : 2 * ((1 : ℝ) / MR + 1 / 2 ^ 185) ≤ (cNum : ℝ) / cDen := by
  unfold MR cNum cDen; push_cast
  norm_num

/-- `2,921 B` contrast: at a 97-bit `R` the adaptive per-query charge `2/2⁹⁷` exceeds `c` by about
    `2³¹`, so early `H_msg` hits cannot be a bad event there. -/
theorem r97_hit_exceeds_c : (cNum : ℝ) / cDen < 2 / 2 ^ 97 := by
  unfold cNum cDen; push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_num

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **The 2,925 B bad-event bound**: on a group of order `151·2¹²¹`, an adaptive adversary with at
    most `Q` distinct `H_msg` queries on one message hits the honest `R` w.p. `≤ Q·c`. -/
theorem r2925_adaptive_hit_le (hG : Fintype.card G = MR) (d : G) (T : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) (t : DTree G) (Q : ℕ) (hQ : ∀ A, (qset t A).card ≤ Q) :
    ∑ A, bern p A * ((hits d T (qset t A) A : ℝ) / Fintype.card G) ≤ Q * ((cNum : ℝ) / cDen) := by
  refine (adaptive_hit_prob_le d T hp0 hp1 t Q hQ).trans ?_
  rw [hG, mul_comm (2 : ℝ), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left two_div_MR_le_c (Nat.cast_nonneg Q)

/-- The same with a biased `R₀` law (point mass `≤ 1/|G| + 2⁻¹⁸⁵`). -/
theorem r2925_adaptive_hit_le_biased (d : G) (T : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (t : DTree G) (Q : ℕ) (hQ : ∀ A, (qset t A).card ≤ Q) (ν : G → ℝ) (hν0 : ∀ R₀, 0 ≤ ν R₀)
    (hνm : ∀ R₀, ν R₀ ≤ 1 / MR + 1 / 2 ^ 185) :
    ∑ A, bern p A * ∑ R₀, ν R₀ * (if hitB d T (qset t A) A R₀ = true then 1 else 0) ≤
      Q * ((cNum : ℝ) / cDen) := by
  refine (adaptive_hit_prob_le_mass d T hp0 hp1 t Q hQ ν hν0 hνm).trans ?_
  rw [mul_comm (Q : ℝ)]
  exact mul_le_mul_of_nonneg_right r2925_hmsg_row_le_c (Nat.cast_nonneg Q)

instance : NeZero MR := ⟨by unfold MR; norm_num⟩

/-- Concrete counter mode: `R_i = R₀ + i` in `ZMod (151·2¹²¹)`. -/
theorem r2925_zmod_hit_le (T : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (t : DTree (ZMod MR)) (Q : ℕ)
    (hQ : ∀ A, (qset t A).card ≤ Q) :
    ∑ A, bern p A * ((hits (1 : ZMod MR) T (qset t A) A : ℝ) / Fintype.card (ZMod MR)) ≤
      Q * ((cNum : ℝ) / cDen) :=
  r2925_adaptive_hit_le (ZMod.card MR) 1 T hp0 hp1 t Q hQ

/-! ## Per-tag table at `c − 2⁻¹⁸²` and bias absorption -/

/-- Every non-`H_msg` tag of the `L1b` widths costs at most `c − 2⁻¹⁸² = (2⁶² + 1057)/(151·2¹⁸²)`. -/
theorem L1b2925_table :
    tableCheck (wavedWidths (151 * 2 ^ 121) (151 * 2 ^ 120) 27 4) (2 ^ 62 + 1057) (151 * 2 ^ 182) = true := by
  decide

theorem slack_eq : fr (2 ^ 62 + 1057) (151 * 2 ^ 182) + fr 1 (2 ^ 182) = fr cNum cDen := by
  rw [fr_add (by norm_num) (by norm_num)]
  unfold fr cNum cDen
  rw [ENNReal.div_eq_div_iff (by norm_num) (by simp) (by norm_num) (by simp)]
  norm_num

/-- **Per-tag cost with the FRAC bias slack**: `tagCost t + 2⁻¹⁸² ≤ c`. -/
theorem L1b2925_stepCost_biased (t : Tag) :
    tagCost (wavedWidths (151 * 2 ^ 121) (151 * 2 ^ 120) 27 4) t + fr 1 (2 ^ 182) ≤ fr cNum cDen := by
  rw [← slack_eq]
  exact add_le_add (tagCost_le (wavedWidths_pos (by norm_num) (by norm_num)) (by norm_num)
    L1b2925_table t) le_rfl

/-- Merkle-type node `lo + hi·2¹²⁰` with `hi = w2 % 151`: point mass `2⁻¹²⁰·(1/151 + 2⁻⁶⁴)`
    `= 1/M_a + 2⁻¹⁸⁴`. -/
theorem merkle_bias_eq :
    (1 / 2 ^ 120 : ℝ) * (1 / 151 + 1 / 2 ^ 64) = 1 / (151 * 2 ^ 120) + 1 / 2 ^ 184 := by norm_num

/-- Chain node `lo + hi·2¹²¹`: point mass `1/M_c + 2⁻¹⁸⁵`. -/
theorem chain_bias_eq :
    (1 / 2 ^ 121 : ℝ) * (1 / 151 + 1 / 2 ^ 64) = 1 / (151 * 2 ^ 121) + 1 / 2 ^ 185 := by norm_num

/-- A pair guess of two biased values (`a, b ≤ 1/4`, bias `ε ≤ 2⁻¹⁸⁴`) gains at most `ε`, so a row
    (at most two reduced values) gains at most `3·2⁻¹⁸⁴ < 2⁻¹⁸²`. -/
theorem pair_bias_le {a b ε : ℝ} (ha1 : a ≤ 1 / 4) (hb1 : b ≤ 1 / 4)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2 ^ 184) : (a + ε) * (b + ε) ≤ a * b + ε := by
  have h4 : ε ≤ 1 / 4 := hε1.trans (by norm_num)
  have h := mul_le_mul_of_nonneg_left (show a + b + ε ≤ 1 by linarith) hε
  nlinarith

theorem row_bias_lt : 3 * (1 / 2 ^ 184 : ℝ) < 1 / 2 ^ 182 := by norm_num

/-! ## `bgs9l5-2883` (`S = 2,883 B`) comparison (`97`-bit `R`, `M_c = 138·2¹²¹`, `M_1 = 150·2¹²¹`) -/

def cNum2883 : ℕ := 2 ^ 58 + 69
def cDen2883 : ℕ := 69 * 2 ^ 179

/-- `c_2883 = 2/(138·2¹²¹) + 2⁻¹⁷⁹` exactly. -/
theorem c2883_eq : (cNum2883 : ℝ) / cDen2883 = 2 / (138 * 2 ^ 121) + 1 / 2 ^ 179 := by
  unfold cNum2883 cDen2883; push_cast; norm_num

/-- At a 97-bit `R`, the adaptive per-query charge `2/2⁹⁷` exceeds `c_2883`, so `bgs9l5-2883` uses
    the variable-tape max-form hop (`BlindBoundMaxForm`). -/
theorem r97_hit_exceeds_c2883 : (cNum2883 : ℝ) / cDen2883 < 2 / 2 ^ 97 := by
  unfold cNum2883 cDen2883; push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_num

/-- Merkle-type node `lo + hi·2¹²⁰` with `hi = w2 % 138`: point mass `1/M_a + 2⁻¹⁸⁴`. -/
theorem merkle_bias_eq_2883 :
    (1 / 2 ^ 120 : ℝ) * (1 / 138 + 1 / 2 ^ 64) = 1 / (138 * 2 ^ 120) + 1 / 2 ^ 184 := by norm_num

/-- Chain node `lo + hi·2¹²¹` with `hi = w2 % 138`: point mass `1/M_c + 2⁻¹⁸⁵`. -/
theorem chain_bias_eq_2883 :
    (1 / 2 ^ 121 : ℝ) * (1 / 138 + 1 / 2 ^ 64) = 1 / (138 * 2 ^ 121) + 1 / 2 ^ 185 := by norm_num

/-- Step-1 node `lo + hi·2¹²¹` with `hi = w2 % 150`: point mass `1/M_1 + 2⁻¹⁸⁵`. -/
theorem step1_bias_eq_2883 :
    (1 / 2 ^ 121 : ℝ) * (1 / 150 + 1 / 2 ^ 64) = 1 / (150 * 2 ^ 121) + 1 / 2 ^ 185 := by norm_num

/-- Every non-`H_msg` tag of `bgs9l5-2883` plus the `2⁻¹⁸²` FRAC bias slack is `≤ c_2883`. -/
theorem w2883_stepCost_biased (t : Tag) :
    tagCost widths2883 t + fr 1 (2 ^ 182) ≤ fr cNum2883 cDen2883 :=
  bgs9l5_stepCost_biased t

end ShrincsGolfCandidate.Bgs4.Security.WaveD.R2925
