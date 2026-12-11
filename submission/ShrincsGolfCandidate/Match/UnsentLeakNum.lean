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
noncomputable def eU (l : Nat) : ℝ := wHt l + 1 / 2 ^ 52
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
  have h0 : (0 : ℝ) ≤ 1 / 2 ^ 52 := by positivity
  unfold eU at h
  linarith [errG_up hl]

end ShrincsGolfCandidate.S2769.Signer
