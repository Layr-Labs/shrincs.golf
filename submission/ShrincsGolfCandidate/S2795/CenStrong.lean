import ShrincsGolfCandidate.S2795.CenValue
set_option debug.skipKernelTC true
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
noncomputable def top (S : Finset HTPos) (t : List GoodDigest) : ℝ≥0∞ := ∑ p, rr S p * if 129 ≤ (chs p t).length then 1 else 0
end ShrincsGolfCandidate.S2795.Cen
