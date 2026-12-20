-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.CenSplit
import ShrincsGolfCandidate.S2795.CenBound

/-!
# Value of the digest game, strong tier (`CenValue.lean`)

Direct coverage at loads up to 28 splits into light and heavy paths. The light part is centred at its mean. Heavy paths, loads above 28 and
coverage that is not direct are added to the mean.
-/

namespace ShrincsGolfCandidate.S2795.Cen

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Security
open scoped BigOperators ENNReal

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

/-! ### Numbers -/

theorem sm_eq (n : Nat) (g : Nat → Nat) : Sheet.sm n g = ∑ i ∈ Finset.range n, g i := by
  unfold Sheet.sm
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; rfl

/-- Table sum over loads 1 to 28. -/
def lo (y : Nat) (T : List (List Nat)) (k : Nat) : Nat := Sheet.sm 28 fun i => wy y k (i + 1) * Sheet.at2 T k (i + 1)

/-- Factor per signature for `Law.two`. -/
noncomputable def gam : ℝ≥0∞ := ofQ (1 + 1 / 10 ^ 9)
theorem qpow {a : ℚ} (ha : 0 ≤ a) (n : Nat) : ofQ a ^ n = ofQ (a ^ n) := by
  unfold ofQ; rw [Rat.cast_pow, ENNReal.ofReal_pow (by exact_mod_cast ha)]

/-- The same-path part of the variance costs at most its price in the mean. -/
theorem pay (a D s x κ L H P : ℚ) (ha : 0 ≤ a) (hD : 0 < D) (hs : 0 ≤ s) (hL : 0 ≤ L) (h : a * x ≤ κ / 2 ^ 8 * (4 * D)) :
    a ^ 2 * (s * (x * (L / 2 ^ 285 + P / 2 ^ 440))) / (4 * D) + a * (s * (H / 2 ^ 260)) ≤
      a ^ 2 * (s * x * P / 2 ^ 440) / (4 * D) + a * (s * (H * 2 ^ 33 + κ * L) / 2 ^ 293) := by
  have h1 : a * x / (4 * D) ≤ κ / 2 ^ 8 := by rw [div_le_iff₀ (by positivity)]; exact h
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ a * s * L / 2 ^ 285 by positivity)
  have e1 : a ^ 2 * (s * (x * (L / 2 ^ 285 + P / 2 ^ 440))) / (4 * D) =
      a * x / (4 * D) * (a * s * L / 2 ^ 285) + a ^ 2 * (s * x * P / 2 ^ 440) / (4 * D) := by ring
  have e2 : a * (s * (H * 2 ^ 33 + κ * L) / 2 ^ 293) = κ / 2 ^ 8 * (a * s * L / 2 ^ 285) + a * (s * (H / 2 ^ 260)) := by ring
  rw [e1, e2]; linarith

def heavy : ℚ := Sheet.s3 fun k => Sheet.sh 1 k * (lo 1 Sheet.Hc k / 2 ^ 260)

end ShrincsGolfCandidate.S2795.Cen
