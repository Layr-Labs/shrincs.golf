import ShrincsGolfCandidate.Match.Machine.SignTop
import ShrincsGolfCandidate.Match.Machine.HtSign
import ShrincsGolfCandidate.Match.Machine.FtsSign
import ShrincsGolfCandidate.Match.Machine.FtsOwner2
import ShrincsGolfCandidate.Match.Machine.SignPre0
import ShrincsGolfCandidate.Match.Machine.UFts
import ShrincsGolfCandidate.Match.Machine.Pack
import ShrincsGolfCandidate.Match.Machine.SparseTree
import ShrincsGolfCandidate.Match.Machine.HtTreeU
import ShrincsGolfCandidate.Match.Machine.HtSignAgain
import ShrincsGolfCandidate.Match.Machine.HtOpenProof
import ShrincsGolfCandidate.Match.Machine.USearch

namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.S2769.Top

/-- The signer constructs the sparse cache once and reuses it on each attempt. -/
theorem sign_all : ProgOkP layout69 images69 .sign :=
  sign_ok sparseTree_spec (Pre0P.pre0_spec (FtsSignP.bgsSign_spec Sr.UO.msUF FtsOwn.buildOwner_spec))
    (htSign_spec (HtS.TR.tree_round (htTreeU_spec Sr.UO.msU)) Open3.open_run) PackP.packSig

end ShrincsGolfCandidate.S2769.Machine
