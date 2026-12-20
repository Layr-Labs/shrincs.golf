-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.FireR1s
import Mathlib.Data.Finset.Sort

/-! # Firewall: round 0 (`FireR0.lean`)

A sibling of round 0 has 16 children. At most three of them can rely on a full group, so 12 signatures with harmless owners remain.
With 64 round-0 owners the twin owner can open children of the target's owner; the two large levels are handled first. -/

namespace ShrincsGolfCandidate.S2795.Fire

open ShrincsGolfCandidate.S2795
open Finset
open scoped Classical

variable {ι : Type*} {j : Nat} {t : Choice}

/-! ### The two large levels, from the twin owner -/

/-- Price of one large level of round 0: only with 64 owners. -/
def priceT (j q b : Nat) : ℚ := if j = 6 then q.descFactorial b / (64 ^ (b / 4) * 1024 ^ (b - b / 4)) * (64 * (16 / b : Nat)) else 0

/-! ### Siblings of round 0 -/

end ShrincsGolfCandidate.S2795.Fire
