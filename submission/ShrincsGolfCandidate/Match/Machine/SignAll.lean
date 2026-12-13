import ShrincsGolfCandidate.Match.Machine.SignTop
import ShrincsGolfCandidate.Match.Machine.HtSign
import ShrincsGolfCandidate.Match.Machine.FtsSign
import ShrincsGolfCandidate.Match.Machine.FtsOwner2
import ShrincsGolfCandidate.Match.Machine.SignPre0
import ShrincsGolfCandidate.Match.Machine.Pack
import ShrincsGolfCandidate.Match.Machine.SparseTree
import ShrincsGolfCandidate.Match.Machine.HtTreeU
import ShrincsGolfCandidate.Match.Machine.HtSignAgain
import ShrincsGolfCandidate.Match.Machine.HtOpenProof

namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolfCandidate.S2769.Top

/-- The Hybrid-VM signer constructs the sparse cache once and reuses it on each attempt. -/
theorem emu_sign_all {img : Program → Riscv.Image} (hsg : img .sign = SgVm.emuSignImage) :
    ProgOkP layout69 img .sign :=
  emu_sign_ok hsg sparseTree_spec
    (Pre0P.pre0_spec_hyb (FtsSignP.bgsSign_spec_hyb FtsOwn.buildOwner_spec))
    (htSign_spec (HtS.TR.tree_round htTreeU_spec_hyb) Open3.open_run)
    PackP.packSig_cold

end ShrincsGolfCandidate.S2769.Machine
