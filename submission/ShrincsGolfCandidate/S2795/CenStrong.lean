-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.CenValue

namespace ShrincsGolfCandidate.S2795.Cen

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Security
open scoped BigOperators ENNReal

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

variable {S : Finset HTPos} {P : Prm Salt GoodDigest} {y : Nat}

noncomputable def covR (a k : Nat) (l : List Choice) : ℚ := if a < l.length ∧ l.length ≤ 128 then covDir (Sheet.own k) (lst l) else 0

theorem covR_nonneg (a k : Nat) (l : List Choice) : 0 ≤ covR a k l := by
  unfold covR; split_ifs; exacts [covDir_nonneg _ _, le_rfl]
theorem covR_le (a k : Nat) (l : List Choice) : covR a k l ≤ covDir (Sheet.own k) (lst l) := by
  unfold covR; split_ifs; exacts [le_rfl, covDir_nonneg _ _]
theorem covR_nil (a k : Nat) : covR a k [] = 0 := by unfold covR; rw [if_neg (by simp)]
theorem covR_far (a k : Nat) (l : List Choice) (h : 128 < l.length) : covR a k l = 0 := by unfold covR; rw [if_neg (by omega)]

noncomputable def top (S : Finset HTPos) (t : List GoodDigest) : ℝ≥0∞ := ∑ p, rr S p * if 129 ≤ (chs p t).length then 1 else 0

end ShrincsGolfCandidate.S2795.Cen
