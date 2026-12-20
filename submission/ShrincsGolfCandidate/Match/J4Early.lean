-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.J3Bill

/-! Early exceptions for an arbitrary distribution satisfying the key and failure laws. -/
namespace ShrincsGolfCandidate.J4

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 Bgs4.Ext2899.EarlyTail S2795.Cost
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2795.Budgets (extend tableDraw)
open J3 (EarlyException)
open scoped BigOperators ENNReal

section GenericEarly

variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]

end GenericEarly
end ShrincsGolfCandidate.J4
