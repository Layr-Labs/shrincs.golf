import ShrincsGolfCandidate.S2795.CenSplit
import ShrincsGolfCandidate.S2795.CenBound
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Cen
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Security
open scoped BigOperators ENNReal
set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000
def lo (y : Nat) (T : List (List Nat)) (k : Nat) : Nat := Sheet.sm 28 fun i => wy y k (i + 1) * Sheet.at2 T k (i + 1)
def hiB (k i : Nat) : ℚ := if i ≤ 28 then 0 else mB k i
noncomputable def gam : ℝ≥0∞ := ofQ (1 + 1 / 10 ^ 9)
def muLo' : ℚ := Sheet.s3 fun k => Sheet.sh 1 k * (lo 1 Sheet.Mt k / 2 ^ 120 * (1 / 2 ^ 200))
def varD : ℚ := Sheet.s3 fun k => Sheet.sh 1 k * (Sheet.slot k / Sheet.Y 1 *
  ((lo 1 Sheet.Lc k / 2 ^ 285 + lo 1 Sheet.Pu k / 2 ^ 440) / (Sheet.own k * 2 ^ 44 : Nat)))
def heavy : ℚ := Sheet.s3 fun k => Sheet.sh 1 k * (lo 1 Sheet.Hc k / 2 ^ 260)
end ShrincsGolfCandidate.S2795.Cen
