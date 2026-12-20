-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.CenSecond
import ShrincsGolfCandidate.S2795.FireLoad
import ShrincsGolfCandidate.S2795.CrossCount

/-!
# `CrossFact` (`CrossFact.lean`)

Coverage that is not direct enters the second moment at one position times at most twice the true coverage. That is small unless some round has four
full groups, and then `f4_le` pays.
-/

namespace ShrincsGolfCandidate.S2795.Cross

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Security
open ShrincsGolfCandidate.S2795.Cen
open scoped BigOperators ENNReal

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

/-- Mean per load. -/
def xB (k q : Nat) : ℚ := Fire.gB k q * (2 * cT q) + Fire.f4b q * ((q : ℚ) / 512) ^ 2
end ShrincsGolfCandidate.S2795.Cross
