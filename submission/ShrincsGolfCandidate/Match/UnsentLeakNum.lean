import ShrincsGolfCandidate.Match.SignerCaps

/-! # Failure of the lists below a leaf of layers 1 to 3 (`UnsentLeakNum.lean`)
`errG_up`: the lazy phase meets a short list or a twin with chance at most `wHt l + 2 ^ -85`; `wHt` is `2 ^ -33`, `2 ^ -38`, `2 ^ -44`. `eU l` has room for the refused words too.
`eU_room`: less than a thousandth of the `2 ^ -htB` that layer `l + 1` allows. -/

namespace ShrincsGolfCandidate.S2769.Signer

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.Match (errF errG Shp pE pr_nonneg)

/-- Failure of the full lists of tree `l`. -/
theorem err_up {l : Nat} (hl : l < 3) : errF (1 / 2 ^ 126) (shp (htShape l)) ≤ wHt l := by
  interval_cases l
  exacts [err_ht0, err_ht1, err_ht2]

/-- Short lists, twins and refused words of tree `l`. -/
noncomputable def eU (l : Nat) : ℝ := wHt l + 1 / 2 ^ 55
theorem eU_nonneg (l : Nat) : 0 ≤ eU l := by unfold eU wHt; split <;> positivity
theorem eU_room {l : Nat} (hl : l < 3) : eU l ≤ 1 / 2 ^ htB (l + 1) * (1 / 1000) := by
  interval_cases l <;> norm_num [eU, wHt, htB]
theorem eU_le {l : Nat} (hl : l < 3) : eU l ≤ 1 / 2 ^ 32 := by
  interval_cases l <;> norm_num [eU, wHt]

/-- Factor of the twin term (as in `CostSearch.lean`, which needs the cost tables). -/
def sqU : Shp → Nat
  | .tip _ => 0
  | .join _ _ l r => sqU l + sqU r + (2 * l.cap) ^ 2

theorem errG_sq {κ : ℝ} (κ0 : 0 ≤ κ) : ∀ s : Shp, errG κ s ≤ errF κ s + sqU s * κ
  | .tip _ => by simp [errG, errF, sqU]
  | .join b n l r => by
    have h1 := errG_sq κ0 l
    have h2 := errG_sq κ0 r
    have h3 : 0 ≤ pE b l.cap n := (pr_nonneg _).trans (le_max_left _ _)
    have h4 : 0 ≤ ((4 * l.cap : ℕ) : ℝ) ^ 2 * (κ * pE b l.cap n) + ((4 * l.cap : ℕ) : ℝ) ^ 4 * κ ^ 2 := by positivity
    simp only [errG, errF, sqU]
    push_cast at h4 ⊢
    nlinarith

/-- Failure of the lazy phase of tree `l`. -/
theorem errG_up {l : Nat} (hl : l < 3) : errG (1 / 2 ^ 126) (shp (htShape l)) ≤ wHt l + 1 / 2 ^ 85 := by
  have hs : ∀ l < 3, sqU (shp (htShape l)) ≤ 2 ^ 40 := by decide +kernel
  have h1 : (sqU (shp (htShape l)) : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hs l hl
  have h2 : (sqU (shp (htShape l)) : ℝ) * (1 / 2 ^ 126) ≤ 2 ^ 40 * (1 / 2 ^ 126) := mul_le_mul_of_nonneg_right h1 (by positivity)
  have e : (2 : ℝ) ^ 40 * (1 / 2 ^ 126) ≤ 1 / 2 ^ 85 := by norm_num
  linarith [errG_sq (κ := 1 / 2 ^ 126) (by positivity) (shp (htShape l)), err_up hl]

/-- What the cost of a joint search needs (`UnsentTab2.lean`). -/
theorem errG_31 {l : Nat} (hl : l < 3) : errG (1 / 2 ^ 126) (shp (htShape l)) ≤ 1 / 2 ^ 31 := by
  have h := eU_le hl
  have e : (1 : ℝ) / 2 ^ 32 + 1 / 2 ^ 85 ≤ 1 / 2 ^ 31 := by norm_num
  have h0 : (0 : ℝ) ≤ 1 / 2 ^ 55 := by positivity
  unfold eU at h
  linarith [errG_up hl]

/-- Failure of the full lists of the few-time top with `2 ^ u` owners. -/
theorem err_fts {u : Nat} (h4 : 4 ≤ u) (h7 : u < 7) : errF (1 / 2 ^ 126) (shp (ftsShape u)) ≤ wFts := by
  interval_cases u
  exacts [err_fts4, err_fts5, err_fts6]

/-- Failure of the lazy phase of a few-time top. -/
theorem errG_fts {u : Nat} (h4 : 4 ≤ u) (h7 : u < 7) : errG (1 / 2 ^ 126) (shp (ftsShape u)) ≤ wFts + 1 / 2 ^ 85 := by
  have hs : ∀ u < 7, 4 ≤ u → sqU (shp (ftsShape u)) ≤ 2 ^ 40 := by decide +kernel
  have h1 : (sqU (shp (ftsShape u)) : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hs u h7 h4
  have h2 : (sqU (shp (ftsShape u)) : ℝ) * (1 / 2 ^ 126) ≤ 2 ^ 40 * (1 / 2 ^ 126) := mul_le_mul_of_nonneg_right h1 (by positivity)
  have e : (2 : ℝ) ^ 40 * (1 / 2 ^ 126) ≤ 1 / 2 ^ 85 := by norm_num
  linarith [errG_sq (κ := 1 / 2 ^ 126) (by positivity) (shp (ftsShape u)), err_fts h4 h7]

/-- What the cost of a few-time joint search needs. -/
theorem errG_fts_28 {u : Nat} (h4 : 4 ≤ u) (h7 : u < 7) : errG (1 / 2 ^ 126) (shp (ftsShape u)) ≤ 1 / 2 ^ 28 := by
  have e : wFts + 1 / 2 ^ 85 ≤ 1 / 2 ^ 28 := by norm_num [wFts]
  linarith [errG_fts h4 h7]

/-- Short lists, twins and refused words of a few-time top. -/
noncomputable def eF : ℝ := wFts + 1 / 2 ^ 55
theorem eF_nonneg : 0 ≤ eF := by unfold eF wFts; positivity
theorem eF_room : eF ≤ 1 / 2 ^ htB 0 * (1 / 1000) := by norm_num [eF, wFts, htB]
theorem eF_le : eF ≤ 1 / 2 ^ 28 := by norm_num [eF, wFts]

/-! Layer 0: one word in about 49,768 is taken, and the few-time joint search tries `mTop 4` words. -/
theorem acc_count0 : K_HIT_144 * N_SKIP 0 * 2 ^ 112 * 49000 ≤ 2 ^ 256 ∧ 2 ^ 256 ≤ K_HIT_144 * N_SKIP 0 * 2 ^ 112 * 50000 := by decide +kernel
theorem tops0 : mTop 4 ≤ 49000 * 14 ∧ 50000 * 13 ≤ mTop 4 := by decide
theorem pow_lo0 : 49000 ^ 49000 ≤ 4 * 48999 ^ 49000 := by decide +kernel
theorem pow_hi0 : 8 * 49999 ^ 50000 ≤ 3 * 50000 ^ 50000 := by decide +kernel
theorem real_lo0 : (1 : ℝ) / 4 ≤ (48999 / 49000) ^ 49000 := by
  rw [div_pow, div_le_div_iff₀ (by norm_num) (by positivity), one_mul, mul_comm]
  exact_mod_cast pow_lo0
theorem real_hi0 : ((49999 : ℝ) / 50000) ^ 50000 ≤ 3 / 8 := by
  rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num), mul_comm]
  exact_mod_cast pow_hi0
theorem rho0_lo : (1 : ℝ) / 2 ^ 28 ≤ (48999 / 49000) ^ mTop 4 := by
  have h : ((1 : ℝ) / 4) ^ 14 ≤ (48999 / 49000) ^ mTop 4 :=
    (pow_le_pow_left₀ (by norm_num) real_lo0 14).trans (by rw [← pow_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) tops0.1)
  exact le_trans (by norm_num) h
theorem rho0_hi : ((49999 : ℝ) / 50000) ^ mTop 4 ≤ 1 / 2 ^ 18 := by
  have h : ((49999 : ℝ) / 50000) ^ mTop 4 ≤ (3 / 8) ^ 13 :=
    le_trans (by rw [← pow_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) tops0.2) (pow_le_pow_left₀ (by positivity) real_hi0 13)
  exact h.trans (by norm_num)

end ShrincsGolfCandidate.S2769.Signer
