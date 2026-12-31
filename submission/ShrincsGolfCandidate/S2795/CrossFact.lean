import ShrincsGolfCandidate.S2795.CenSecond
import ShrincsGolfCandidate.S2795.FireLoad
import ShrincsGolfCandidate.S2795.CrossCount
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Cross
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Security
open ShrincsGolfCandidate.S2795.Cen
open scoped BigOperators ENNReal
set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000
def xB (k q : Nat) : ℚ := Fire.gB k q * (2 * cT q) + Fire.f4b q * ((q : ℚ) / 512) ^ 2
def xK (k : Nat) : ℚ := (List.range 128).foldl (fun s i => s + Fire.wF k (i + 1) * xB k (i + 1)) 0
end ShrincsGolfCandidate.S2795.Cross
