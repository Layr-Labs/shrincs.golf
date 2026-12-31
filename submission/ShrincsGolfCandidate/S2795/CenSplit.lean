import ShrincsGolfCandidate.S2795.CenGame
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Cen
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Security
open scoped BigOperators ENNReal
set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000
def mB (k i : Nat) : ℚ := (if i ≤ 64 then Sheet.at2 Sheet.Mt k i else if i ≤ 80 then Sheet.at2 Sheet.Mf k 0 else if i ≤ 96 then Sheet.at2 Sheet.Mf k 1 else
  Sheet.at2 Sheet.Mf k 2 : Nat) / 2 ^ 200
def wy (y k i : Nat) : Nat := max (Sheet.pe 0 k i) (Sheet.pe y k i)
variable {S : Finset HTPos} {P : Prm Salt GoodDigest} {y : Nat}
noncomputable def nd (P : Prm Salt GoodDigest) (t : List GoodDigest) : ℝ≥0∞ := Pr[fun g => covL t g ∧ ¬ covDL t g | P.dist]
end ShrincsGolfCandidate.S2795.Cen
