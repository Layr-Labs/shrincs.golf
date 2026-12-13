import ShrincsGolfCandidate.Match.Machine.SignTop
import ShrincsGolfCandidate.Match.Machine.HtSign
import ShrincsGolfCandidate.Match.Machine.SignPre0
import ShrincsGolfCandidate.Match.Machine.HtSignAgain

namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.S2769.Top

/-- The Hybrid-VM signer (`emuSignImage`, `13,549 B`) constructs the sparse cache once and reuses it on each attempt. -/
theorem sign_all : ProgOkP layout69 emuImages69 .sign :=
  emu_sign_ok Pre0P.pre0_spec_hyb (htSign_spec_hyb HtS.TR.tree_round_hyb)

end ShrincsGolfCandidate.S2769.Machine
