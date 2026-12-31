import ShrincsGolfCandidate.S2795.CenSplit
import ShrincsGolfCandidate.S2795.FireNum
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Fire
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Security
open ShrincsGolfCandidate.S2795.Cen
open scoped BigOperators ENNReal
set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000
def wE (y k j : Nat) : ℚ := (((Sheet.LD * Sheet.slot k) ^ j * (Sheet.ex.getD (3 * k + y) (0, 0)).2 : Nat) : ℚ) / ((Nat.factorial j * Sheet.Y y ^ j * 2 ^ 160 : Nat) : ℚ)
def wF (k j : Nat) : ℚ := max (wE 0 k j) (wE 2 k j)
variable {S : Finset HTPos} {P : Prm Salt GoodDigest}
noncomputable def gapL (k : Nat) (l : List Choice) : ℚ := if l.length ≤ 128 then gap (Sheet.own k) (lst l) else 0
def fireK (k : Nat) : ℚ := (List.range 128).foldl (fun s i => s + wF k (i + 1) * gB k (i + 1)) 0
end ShrincsGolfCandidate.S2795.Fire
