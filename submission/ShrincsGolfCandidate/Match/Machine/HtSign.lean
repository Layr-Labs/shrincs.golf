import ShrincsGolfCandidate.Match.Machine.HtSignRest
import ShrincsGolfCandidate.Match.Machine.HtSignGate
import ShrincsGolfCandidate.Match.Machine.HtSignSib
import ShrincsGolfCandidate.Match.Machine.HtSignKeep
import ShrincsGolfCandidate.Match.Machine.HtSignTop3

/-! # `ht_sign`, with the round of a tree as the only hypothesis -/

namespace ShrincsGolfCandidate.S2769.Machine

theorem htSign_spec (hT : HtS.TreeRSpec) : HtSignSpec := HtS.sign_of HtS.entrySpec HtS.exitSpec HtS.skip0_spec HtS.sib_spec hT HtS.keep_run HtS.top_spec

end ShrincsGolfCandidate.S2769.Machine
