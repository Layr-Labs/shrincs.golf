import ShrincsGolfCandidate.Bgs4.Compact.Path
namespace ShrincsGolfCandidate.Bgs4.CompactNumeric
open ShrincsGolf Budgets Scheme Codebook CompactPath
open scoped ENNReal BigOperators
open private pow_one_sub_le_half_pow hmsg_pass_le from ShrincsGolfCandidate.Bgs4.Budgets
theorem fts_fail_bound :
    ((2 : ENNReal) ^ 256) * failMass decodeHMsg ^ (2^25) ≤ (1 : ENNReal) / 2 ^ 129 := by
  have hr : ((2 : ℝ) ^ 256) * ((((2 ^ 155 - HMSG_PASS : Nat) : ℝ) / 2 ^ 155) ^ (2^25)) ≤
      (1 : ℝ) / 2 ^ 129 := by
    have hcast : (((2 ^ 155 - HMSG_PASS : Nat) : ℝ)) = (2 : ℝ) ^ 155 - (HMSG_PASS : ℝ) := by
      rw [Nat.cast_sub hmsg_pass_le]
      norm_num
    rw [hcast]
    have hpow : (((2 : ℝ) ^ 155 - (HMSG_PASS : ℝ)) / (2 : ℝ) ^ 155) ^ (2^25) ≤ ((1 : ℝ) / 2) ^ 385 :=
      pow_one_sub_le_half_pow (A := (2 : ℝ) ^ 155) (B := (HMSG_PASS : ℝ))
        (m := 866) (K := 385) (N := (2^25))
        (by unfold HMSG_PASS T_GATE BGS_Q4 BGS_N; norm_num)
        (by unfold HMSG_PASS T_GATE BGS_Q4 BGS_N; norm_num)
        (by unfold HMSG_PASS T_GATE BGS_Q4 BGS_N; norm_num)
        (by norm_num)
    have h2 : ((2 : ℝ) ^ 256) * ((1 : ℝ) / 2) ^ 385 = (1 : ℝ) / 2 ^ 129 := by
      rw [one_div, inv_pow, show (385 : Nat) = 256 + 129 by norm_num, pow_add]
      field_simp
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := h2
  have hof := ENNReal.ofReal_le_ofReal hr
  rw [failMass_decodeHMsg]
  have hlhs : ENNReal.ofReal (((2 : ℝ) ^ 256) * ((((2 ^ 155 - HMSG_PASS : Nat) : ℝ) / 2 ^ 155) ^ (2^25))) =
      ((2 : ENNReal) ^ 256) * (((2 ^ 155 - HMSG_PASS : Nat) : ENNReal) / 2 ^ 155) ^ (2^25) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hrhs : ENNReal.ofReal ((1 : ℝ) / 2 ^ 129) = (1 : ENNReal) / 2 ^ 129 := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rwa [hlhs, hrhs] at hof


theorem reject_box (l : Fin 4) : failMass (decodeWots l.val) ^ width l ≤ 1 / (2:ENNReal)^14 := by
  have box (n m w : Nat) (hn : n ≤ 2^128) (hp : (0:ℝ)<n) (hlt : (n:ℝ)<2^128)
      (hm : (2:ℝ)^128-n ≤ 112*m*n) (hw : 78*m*14 ≤ w) :
      (((2^128-n : Nat):ENNReal)/2^128)^w ≤ 1/(2:ENNReal)^14 := by
    have hr := pow_one_sub_le_half_pow hp hlt hm hw
    have eq : ((2^128-n : Nat):ℝ) = (2:ℝ)^128 - n := by rw [Nat.cast_sub hn]; norm_num
    rw [←eq,one_div,inv_pow,←one_div] at hr
    have e := ENNReal.ofReal_le_ofReal hr
    simpa only [ENNReal.ofReal_pow (by positivity : 0 ≤ ((2^128-n : Nat):ℝ)/2^128),
      ENNReal.ofReal_div_of_pos (by positivity : 0 < (2:ℝ)^128),ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_div_of_pos (by positivity : 0 < (2:ℝ)^14), ENNReal.ofReal_one] using e
  rw [failMass_decodeWots]
  fin_cases l
  · change (((2^128-N_HT_0 : Nat):ENNReal)/2^128)^(2^19) ≤ _
    apply box N_HT_0 358 (2^19) <;> norm_num [N_HT_0]
  · change (((2^128-N_HT_0 : Nat):ENNReal)/2^128)^(2^19) ≤ _
    apply box N_HT_0 358 (2^19) <;> norm_num [N_HT_0]
  · change (((2^128-N_HT_2 : Nat):ENNReal)/2^128)^(2^19) ≤ _
    apply box N_HT_2 344 (2^19) <;> norm_num [N_HT_2]
  · change (((2^128-N_HT_3 : Nat):ENNReal)/2^128)^(2^19) ≤ _
    apply box N_HT_3 261 (2^19) <;> norm_num [N_HT_3]
end ShrincsGolfCandidate.Bgs4.CompactNumeric
