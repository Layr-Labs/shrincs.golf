import ShrincsGolfCandidate.Bgs4.Ext2899.Ext12.PairBridge2899
import ShrincsGolfCandidate.Bgs4.Ext2899.OccLayer2899

/-! Single-target and unit bounds at the upper end of the pair load grid. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.Ext12

open OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.Ext2899.RhoB3.VarDecomp
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ2899 (exactBgsCover exactBgsCover_le_one exactBgsCover_le_ub
  sampleBgsBody ratToENNReal)
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ
open ShrincsGolfCandidate.Fable.T1.PairDP.V5 (scale)

theorem pairCover_le_exactBgsCover (q : ℕ) : pairCover sampleBgsBody cov9 q ≤ exactBgsCover q := by
  rw [← cover1_eq_exactBgsCover]
  unfold pairCover cover1
  apply expectedValue_mono
  intro l
  rw [sq]
  calc
    _ ≤ 1 * cfun sampleBgsBody cov9 l := by gcongr; exact cfun_le_one sampleBgsBody cov9 l
    _ = _ := one_mul _

theorem pairCoverR_tail97 : pairCoverR sampleBgsBody cov9 97 ≤ (V5PairGrid.numerator 97 : ℝ) / scale := by
  have hOcc := exactBgsCover_le_ub 97
  unfold bgsCoverUb at hOcc
  rw [if_neg (by decide : (97 : ℕ) ≠ 0), if_pos (by decide : 97 ≤ Q_MAX), clampedC160_97] at hOcc
  have hRat : (0 : ℚ) ≤ (5737984457643123003906531 : ℚ) / SCALE_160 := by positivity
  have hF : ratToENNReal ((5737984457643123003906531 : ℚ) / SCALE_160) ≠ ⊤ := by
    simp [ratToENNReal]
  unfold pairCoverR
  have h := ENNReal.toReal_mono hF ((pairCover_le_exactBgsCover 97).trans hOcc)
  rw [ratToENNReal, ENNReal.toReal_ofReal (by exact_mod_cast hRat)] at h
  have hExact : (((5737984457643123003906531 : ℚ) / SCALE_160 : ℚ) : ℝ) =
      (V5PairGrid.numerator 97 : ℝ) / scale := by
    have hn : V5PairGrid.numerator 97 = 454609965114472263771324467095532270527584169850044416 := by decide
    rw [hn, Rat.cast_div, Rat.cast_natCast]
    norm_num [SCALE_160, ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal.SCALE_160, scale]
  exact h.trans_eq hExact

theorem pairCoverR_tail104 : pairCoverR sampleBgsBody cov9 104 ≤ (V5PairGrid.numerator 104 : ℝ) / scale := by
  have he : V5PairGrid.numerator 104 = scale := by decide
  rw [he, div_self (by unfold scale; positivity)]
  exact pairCoverR_le_one sampleBgsBody 104

end ShrincsGolfCandidate.Bgs4.Ext2899.Ext12
