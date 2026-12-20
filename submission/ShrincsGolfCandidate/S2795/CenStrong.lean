-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.CenValue

/-!
# `strong_value` (`CenStrong.lean`)
-/

namespace ShrincsGolfCandidate.S2795.Cen

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Security
open scoped BigOperators ENNReal

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

variable {S : Finset HTPos} {P : Prm Salt GoodDigest} {y : Nat}

/-- Loads above 128, over all positions. -/
noncomputable def top (S : Finset HTPos) (t : List GoodDigest) : ℝ≥0∞ := ∑ p, rr S p * if 129 ≤ (chs p t).length then 1 else 0

end ShrincsGolfCandidate.S2795.Cen
