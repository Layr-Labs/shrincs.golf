import ShrincsGolfCandidate.Ext2899.RhoB3.PmfUb320

/-! The load and instance thresholds shared by the coverage bounds. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.Ext12

open ShrincsGolfCandidate.Ext2899.RhoB3

/-- Number of entries in the capped tape. -/
def N_CAP : ℕ := 2 ^ 40 + 2 ^ 31 + 2 ^ 20
/-- RHO-B3's robustness load `2^40 + 2^32`. -/
def N_E32 : ℕ := 2 ^ 40 + 2 ^ 32
/-- Lower bound for the full position count. -/
def INST_COV : ℕ := 111669149280
/-- Minimum number of positions used after path rejection. -/
def M_PR : ℕ := 110000000000

theorem N_CAP_le_N_E32 : N_CAP ≤ N_E32 := by unfold N_CAP N_E32; norm_num

/-- Upper-rounded `(1 - 1/inst)^(2^40 + 2^31 + 2^20)` at scale `2^320`. -/
def yCap320 (inst : ℕ) : ℕ := dcl (dcl (yPow320 inst 40 * yPow320 inst 31) S320 * yPow320 inst 20) S320

theorem yCap320_spec {inst : ℕ} (hinst : 1 ≤ inst) :
    (1 - 1 / (inst : ℝ)) ^ N_CAP ≤ (yCap320 inst : ℝ) / S320 := by
  have h0 := one_sub_inv_nonneg hinst
  have h1 := mul_le_dcl_scaled (pow_nonneg h0 (2 ^ 40)) (pow_nonneg h0 (2 ^ 31))
    (yPow320_spec hinst 40) (yPow320_spec hinst 31)
  have h2 := mul_le_dcl_scaled (mul_nonneg (pow_nonneg h0 (2 ^ 40)) (pow_nonneg h0 (2 ^ 31)))
    (pow_nonneg h0 (2 ^ 20)) h1 (yPow320_spec hinst 20)
  unfold N_CAP
  rw [pow_add, pow_add]
  exact h2

/-- `2^320`-scaled pmf literal at the capped load. -/
def pmfCapUb320 (inst q : ℕ) : ℕ := pmfUbN inst N_CAP (yCap320 inst) q

theorem pmfCapUb320_le {inst : ℕ} (hinst : 2 ≤ inst) (q : ℕ) :
    pmfR (1 / (inst : ℝ)) N_CAP q ≤ (pmfCapUb320 inst q : ℝ) / S320 :=
  pmfR_le_pmfUbN hinst (yCap320_spec (by omega)) q

theorem pmfE32Ub320_le {inst : ℕ} (hinst : 2 ≤ inst) (q : ℕ) :
    pmfR (1 / (inst : ℝ)) N_E32 q ≤ (pmfConvUb320 inst 32 q : ℝ) / S320 :=
  pmfConvUb320_le hinst 32 q

end ShrincsGolfCandidate.Bgs4.Ext2899.Ext12
