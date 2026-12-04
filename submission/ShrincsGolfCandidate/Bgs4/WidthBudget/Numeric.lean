import ShrincsGolfCandidate.Bgs4.Compact.Numeric
namespace ShrincsGolfCandidate.Bgs4.WidthBudget
open ShrincsGolf Budgets Scheme Codebook
open scoped ENNReal BigOperators
open private pow_one_sub_le_half_pow mgf_step_gen ofReal_frac zSign zSign_fixed_le from ShrincsGolfCandidate.Bgs4.Budgets

def count (l : Nat) : Nat :=
  if l < 2 then 6148592147399602729213832305720896 else if l = 2 then
    9490263233171198332386497881133520 else 4026338457490047749005464441380530

def width (l : Fin 4) : Nat := ![2^19,2^19,2^19,2^20] l

noncomputable def miss (l : Nat) := ((2^128-count l : Nat):ENNReal) / 2^128

noncomputable def htFac (l : Nat) : ENNReal :=
  if l < 2 then 120 / 100 else if l = 2 then 113 / 100 else 134 / 100

/-- Product of the HT search factors over the top `rem` layers. -/
noncomputable def htFacProd : Nat → ENNReal
  | 0 => 1
  | rem + 1 => htFac (D_LAYERS - (rem + 1)) * htFacProd rem

theorem one_le_htFac (l : Nat) : (1 : ENNReal) ≤ htFac l := by
  unfold htFac
  split_ifs <;>
    exact (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr (by norm_num)

theorem one_le_htFacProd : ∀ rem, (1 : ENNReal) ≤ htFacProd rem
  | 0 => le_rfl
  | rem + 1 => one_le_mul_of_one_le_of_one_le (one_le_htFac _) (one_le_htFacProd rem)

theorem htFacProd_4 : htFacProd D_LAYERS =
    (120 / 100 : ENNReal) * ((120 / 100 : ENNReal) * ((113 / 100 : ENNReal) *
      ((134 / 100 : ENNReal) * 1))) := by
  have h : htFacProd D_LAYERS = htFac 0 * (htFac 1 * (htFac 2 * (htFac 3 * 1))) := rfl
  rw [h]
  simp [htFac]

theorem ht_mgf_step (l : Nat) :
    zSign ^ 1 * (miss l * htFac l + (1 - miss l)) ≤ htFac l := by
  unfold miss
  unfold htFac
  by_cases hl : l < 2
  · rw [if_pos hl, show count l = count 0 by simp [count,hl]]
    have hle : count 0 ≤ 2 ^ 128 := by unfold count; norm_num
    exact mgf_step_gen 128 _ hle _ ((120 : ℝ) / 100) (ofReal_frac 120 100 (by norm_num)) (by norm_num)
      (by rw [Nat.cast_sub hle]; unfold count; norm_num)
  · by_cases h2 : l = 2
    · subst h2
      rw [if_neg hl, if_pos rfl]
      have hle : count 2 ≤ 2 ^ 128 := by unfold count; norm_num
      exact mgf_step_gen 128 _ hle _ ((113 : ℝ) / 100) (ofReal_frac 113 100 (by norm_num)) (by norm_num)
        (by rw [Nat.cast_sub hle]; unfold count; norm_num)
    · rw [if_neg hl, if_neg h2, show count l = count 3 by simp [count,hl,h2]]
      have hle : count 3 ≤ 2 ^ 128 := by unfold count; norm_num
      exact mgf_step_gen 128 _ hle _ ((134 : ℝ) / 100) (ofReal_frac 134 100 (by norm_num)) (by norm_num)
        (by rw [Nat.cast_sub hle]; unfold count; norm_num)

theorem mgf_factors_le :
    (9 / 8 : ENNReal) * ((71 / 50 : ENNReal) * htFacProd D_LAYERS) ≤ (2 : ENNReal) ^ 2 := by
  rw [htFacProd_4]
  have hr : ((9 : ℝ) / 8) * (((71 : ℝ) / 50) * (((120 : ℝ) / 100) * (((120 : ℝ) / 100) *
      (((113 : ℝ) / 100) * (((134 : ℝ) / 100) * 1))))) ≤ (2 : ℝ) ^ 2 := by
    norm_num
  have hof := ENNReal.ofReal_le_ofReal hr
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat] at hof
  repeat rw [ENNReal.ofReal_mul (by positivity)] at hof
  rw [ENNReal.ofReal_one, ← ofReal_frac 9 8 (by norm_num), ← ofReal_frac 71 50 (by norm_num),
    ← ofReal_frac 120 100 (by norm_num), ← ofReal_frac 113 100 (by norm_num),
    ← ofReal_frac 134 100 (by norm_num)] at hof
  exact hof

theorem reject_box (l : Fin 4) : (miss l.val)^width l ≤ 1/(11500:ENNReal) := by
  have box (n m w : Nat) (hn : n ≤ 2^128) (hp : (0:ℝ)<n) (hlt : (n:ℝ)<2^128)
      (hm : (2:ℝ)^128-n ≤ 112*m*n) (hw : 78*m*27 ≤ w*2) :
      (((2^128-n : Nat):ENNReal)/2^128)^w ≤ 1/(11500:ENNReal) := by
    have hr := pow_one_sub_le_half_pow hp hlt hm hw
    have eq : ((2^128-n : Nat):ℝ) = (2:ℝ)^128 - n := by rw [Nat.cast_sub hn]; norm_num
    rw [←eq,pow_mul] at hr
    have ht : ((((2^128-n : Nat):ℝ) / 2^128)^w) ≤ 1/11500 :=
      le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num) (hr.trans (by norm_num))
    have e := ENNReal.ofReal_le_ofReal ht
    simpa only [ENNReal.ofReal_pow (by positivity : 0 ≤ ((2^128-n : Nat):ℝ)/2^128),
      ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ)<2^128), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<11500), ENNReal.ofReal_one] using e
  fin_cases l
  · apply box (count 0) 495 (2^19) <;> norm_num [count]
  · apply box (count 1) 495 (2^19) <;> norm_num [count]
  · apply box (count 2) 321 (2^19) <;> norm_num [count]
  · apply box (count 3) 755 (2^20) <;> norm_num [count]

end ShrincsGolfCandidate.Bgs4.WidthBudget
#print axioms ShrincsGolfCandidate.Bgs4.WidthBudget.reject_box
#print axioms ShrincsGolfCandidate.Bgs4.WidthBudget.ht_mgf_step
#print axioms ShrincsGolfCandidate.Bgs4.WidthBudget.mgf_factors_le
