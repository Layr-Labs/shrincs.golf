import ShrincsGolfCandidate.Match.Machine.KeygenTop
import ShrincsGolfCandidate.Match.Machine.TreeAll
import ShrincsGolfCandidate.Match.Machine.TreeAllAt
import ShrincsGolfCandidate.Match.Machine.SrAll

/-! # `ProgOkP` for keygen -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2769.Top ShrincsGolfCandidate.S2769.Bud

/-- **The key generator is correct.** -/
theorem keygen_ok : ProgOkP layout69 images69 .keygen := keygen_ok_of (htTree_specCK treeAt_KG treePK_KG treeXK_KG (cl := msKG) (by decide) (by decide) Sr.TopE.ms_spec_keygen)

end ShrincsGolfCandidate.S2769.Machine
