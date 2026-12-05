import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccMono_D180
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccEval_D180

/-!
# EXT-4 `D180` occupancy certificate: `bgs9l5-2883` (`9L5` Butterfly, `S = 2883 B`)

`r = 9`, `L = 5`, `T = 32`, `u = 4`, `O0 = 16`, `Omid = 128`, `m_cut = 10` (`Vec12`), `Q_MAX = 100`,
`c = [5,6,7,6,5,8]`, `E = 14`, `BGS_N = 6804`, `BGS_NK = 2300` (unranked), path rejection `2^-30`.
* `evalBgsTotLit_val`: `evalBgsTotLit = 227900240042730` (`= 2^-109.9693`), kernel-checked from the
  100 per-load certificates in `OccCert1..5_D180`.
* `average_bgsCoverUb_le`: `E_{Q ~ Bin(2^40, 1/INST)}[bgsCoverUb Q] ≤ 227900240042730 / 2^160`.
* `occ_nat_cert` / `occ_rat_le`: the `9L5-2883` base occupancy clause, exactly
  `T_GATE · (Q5·N'^5) · (Q4·N'^4) · INST_FULL / 2^205 · 2^30/(2^30 - 4) · evalTot / 2^160 ≤ ALLOW_NUM / ALLOW_DEN`
  with `T_GATE = 15460000`, `Q5 = 286`, `Q4 = 659186`, `N' = 2300`, `INST_FULL = 112206020608`,
  `ALLOW_NUM = 121567082`, `ALLOW_DEN = 10^8 · 2^129` (`≈ 1.21567082 · 2^-129 ≤ 2^-128`).
* `bgsCoverUb_mono` + `average_bgsCoverUb_le_pr`: the bound holds for every surviving instance count
  `m ≥ INST = 112206020190` (path-rejection soundness, `PathRejection.binAvg_inst_mono`).
No `sorry`, no `admit`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ

open ShrincsGolfCandidate.Bgs4.Ext2899.D180

def T_GATE : Nat := 15460000
def Q5 : Nat := 286
def Q4 : Nat := 659186
def ALLOW_NUM : Nat := 121567082
def ALLOW_DEN : Nat := 10 ^ 8 * 2 ^ 129

theorem average_bgsCoverUb_le :
    average (1 / (INST : ℚ)) LIFETIME bgsCoverUb ≤ (227900240042730 : ℚ) / (SCALE_160 : ℚ) := by
  have h := average_bgsCoverUb_le_sum
  rwa [evalBgsTotLit_val] at h

theorem occ_nat_cert :
    T_GATE * (Q5 * BGS_NK ^ 5) * (Q4 * BGS_NK ^ 4) * INST_FULL * evalBgsTotLit * 1073741824 * ALLOW_DEN ≤
      ALLOW_NUM * SCALE_160 * 2 ^ 205 * 1073741820 := by
  rw [evalBgsTotLit_val]; decide +kernel

/-- **Occupancy clause** (`9L5-2883` base bound):
    `p_acc · 2^30/(2^30-4) · E_{Bin(2^40, 1/INST)}[bgsCoverUb] ≤ ALLOW_NUM / ALLOW_DEN`. -/
theorem occ_rat_le :
    ((T_GATE * (Q5 * BGS_NK ^ 5) * (Q4 * BGS_NK ^ 4) * INST_FULL : Nat) : ℚ) / 2 ^ 205 *
        (1073741824 / 1073741820) *
      average (1 / (INST : ℚ)) LIFETIME bgsCoverUb ≤ (ALLOW_NUM : ℚ) / (ALLOW_DEN : ℚ) := by
  have hS : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160 BgsLocal.SCALE_160; positivity
  have hD : (0 : ℚ) < (ALLOW_DEN : ℚ) := by unfold ALLOW_DEN; positivity
  have hP : (0 : ℚ) ≤ ((T_GATE * (Q5 * BGS_NK ^ 5) * (Q4 * BGS_NK ^ 4) * INST_FULL : Nat) : ℚ) /
      2 ^ 205 * (1073741824 / 1073741820) := by positivity
  refine (mul_le_mul_of_nonneg_left average_bgsCoverUb_le_sum hP).trans ?_
  apply occ_frac _ _ _ _ _ hS hD
  exact_mod_cast occ_nat_cert

theorem occ_allow_le_2pow128 : (ALLOW_NUM : ℚ) / (ALLOW_DEN : ℚ) ≤ 1 / 2 ^ 128 := by
  unfold ALLOW_NUM ALLOW_DEN
  norm_num

/-- The coverage upper bound is monotone in the load. -/
theorem bgsCoverUb_mono : Monotone bgsCoverUb := by
  apply monotone_nat_of_le_succ
  intro q
  have hS : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160 BgsLocal.SCALE_160; positivity
  by_cases h0 : q = 0
  · subst h0; rw [show bgsCoverUb 0 = 0 by simp [bgsCoverUb]]; exact bgsCoverUb_nonneg _
  by_cases hq : q < Q_MAX
  · unfold bgsCoverUb
    rw [if_neg h0, if_pos (le_of_lt hq), if_neg (Nat.succ_ne_zero q), if_pos (by omega)]
    apply div_le_div_of_nonneg_right _ (le_of_lt hS)
    exact_mod_cast clampedC160_le_succ q (by omega) hq
  by_cases hq' : q = Q_MAX
  · subst hq'
    unfold bgsCoverUb
    rw [if_neg h0, if_pos le_rfl, if_neg (Nat.succ_ne_zero _), if_neg (by omega)]
    rw [div_le_one hS]; exact_mod_cast clampedC160_top_le
  · unfold bgsCoverUb
    rw [if_neg h0, if_neg (by omega), if_neg (Nat.succ_ne_zero _), if_neg (by omega)]

/-- **PR soundness**: the occupancy bound holds for every surviving instance count `m ≥ INST`. -/
theorem average_bgsCoverUb_le_pr (m : Nat) (hm : INST ≤ m) :
    average (1 / (m : ℚ)) LIFETIME bgsCoverUb ≤ (227900240042730 : ℚ) / (SCALE_160 : ℚ) := by
  rw [average_eq_binAvg]
  refine (PathRejection.binAvg_inst_mono INST_pos hm LIFETIME bgsCoverUb bgsCoverUb_mono).trans ?_
  rw [← average_eq_binAvg]
  exact average_bgsCoverUb_le

theorem occ_rat_le_pr (m : Nat) (hm : INST ≤ m) :
    ((T_GATE * (Q5 * BGS_NK ^ 5) * (Q4 * BGS_NK ^ 4) * INST_FULL : Nat) : ℚ) / 2 ^ 205 *
        (1073741824 / 1073741820) *
      average (1 / (m : ℚ)) LIFETIME bgsCoverUb ≤ (ALLOW_NUM : ℚ) / (ALLOW_DEN : ℚ) := by
  have hS : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160 BgsLocal.SCALE_160; positivity
  have hD : (0 : ℚ) < (ALLOW_DEN : ℚ) := by unfold ALLOW_DEN; positivity
  have hP : (0 : ℚ) ≤ ((T_GATE * (Q5 * BGS_NK ^ 5) * (Q4 * BGS_NK ^ 4) * INST_FULL : Nat) : ℚ) /
      2 ^ 205 * (1073741824 / 1073741820) := by positivity
  have h : average (1 / (m : ℚ)) LIFETIME bgsCoverUb ≤ (evalBgsTotLit : ℚ) / (SCALE_160 : ℚ) := by
    rw [evalBgsTotLit_val]; exact_mod_cast average_bgsCoverUb_le_pr m hm
  refine (mul_le_mul_of_nonneg_left h hP).trans ?_
  apply occ_frac _ _ _ _ _ hS hD
  exact_mod_cast occ_nat_cert

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ

#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ.evalBgsTotLit_val
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ.average_bgsCoverUb_le
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ.occ_nat_cert
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ.occ_rat_le
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ.occ_rat_le_pr
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ.average_clamped_le32
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ.average_clamped_le128
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ.average_clamped_le16
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ.wfEntry_ge
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ.clampedC160_le_succ
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ.clampedC160_top_le
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ.bgsCoverUb_mono
