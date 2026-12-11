import ShrincsGolfCandidate.Match.RedBillLaw1
import ShrincsGolfCandidate.Bgs4.Security.WaveD.WaveDKernel

/-! # Room for the guesses (`UnsentLeak4.lean`): `merkle_sq`, `wots_sq` and `dead_sq` of `RedBillLaw3.lean`, with `TIMES = 2 ^ 21` -/

namespace ShrincsGolfCandidate.S2769.Red.Leak

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2769.Security (cE ofQ)
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
open scoped ENNReal

theorem cE_eq : cE = fr (2 ^ 59 + 135) (135 * 2 ^ 179) := by
  have e : Match2769.c = ((2 ^ 59 + 135 : Nat) : ℚ) / ((135 * 2 ^ 179 : Nat) : ℚ) := rfl
  unfold cE ofQ fr
  change ENNReal.ofReal ((Match2769.c : ℚ) : ℝ) = _
  rw [e, Rat.cast_div, ENNReal.ofReal_div_of_pos (by norm_num)]
  congr 1 <;> · rw [← ENNReal.ofReal_natCast]; congr 1
theorem mM_eq : mM = fr (2 ^ 72 * (2 ^ 64 / HI_A + 1)) (2 ^ 256) := by unfold mM fr; rw [Nat.cast_pow 2 256, Nat.cast_ofNat]
theorem mW_eq : mW = fr (K_HIT_144 * 2 ^ 112) (2 ^ 256) := by unfold mW fr; rw [Nat.cast_pow 2 256, Nat.cast_ofNat]
theorem mG_le : mG ≤ fr 1 (2 ^ 212) := by
  have h : (TIMES : ℝ≥0∞) * mM ≤ fr 1 (2 ^ 106) := by
    have e : (TIMES : ℝ≥0∞) * mM = fr (TIMES * (2 ^ 72 * (2 ^ 64 / HI_A + 1))) (2 ^ 256) := by rw [mM_eq]; unfold fr; rw [Nat.cast_mul TIMES, mul_div_assoc]
    rw [e]; exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)
  refine (mul_le_mul' h h).trans (le_of_eq ?_)
  unfold fr
  rw [← ENNReal.mul_div_mul_comm (.inl (by positivity)) (.inl (by finiteness))]
  norm_num
theorem two_mG : 2 * mG ≤ fr 1 (2 ^ 211) := by
  refine (mul_le_mul_right mG_le 2).trans (le_of_eq_of_le ?_ (fr_le_fr (a := 2) (b := 2 ^ 212) (by norm_num) (by norm_num) (by norm_num)))
  unfold fr; rw [← mul_div_assoc]; norm_num

theorem merkle_sq : mM + 2 * mG ≤ cE := by
  refine (add_le_add le_rfl two_mG).trans ?_
  rw [cE_eq, mM_eq, fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)
theorem wots_sq : mW + 2 * mG ≤ cE := by
  refine (add_le_add le_rfl two_mG).trans ?_
  rw [cE_eq, mW_eq, fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)
theorem dead_sq : 2 ^ 60 * mG ≤ cE := by
  refine (mul_le_mul_right mG_le _).trans ?_
  have e : (2 : ℝ≥0∞) ^ 60 * fr 1 (2 ^ 212) = fr (2 ^ 60) (2 ^ 212) := by unfold fr; rw [← mul_div_assoc]; norm_num
  rw [e, cE_eq]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

end ShrincsGolfCandidate.S2769.Red.Leak
