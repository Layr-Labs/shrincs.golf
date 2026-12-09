import ShrincsGolfCandidate.Match.Machine.SignTop
import ShrincsGolfCandidate.Match.Machine.HtSign
import ShrincsGolfCandidate.Match.Machine.FtsSign
import ShrincsGolfCandidate.Match.Machine.FtsOwner2
import ShrincsGolfCandidate.Match.Machine.Pack

/-! # The sign program from the top tree, the search routine and the round of a tree (`SignAll.lean`) -/
namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.S2769.Top

theorem sign_all (hT3 : HtTreeSpec3 signImage SG_PC_ht_tree) (hMs : MsSpec3 signImage SG_PC_ms_search) (hT : HtS.TreeRSpec) : ProgOkP layout69 images69 .sign :=
  sign_ok hT3 (FtsSignP.bgsSign_spec hMs FtsOwn.buildOwner_spec) (htSign_spec hT) PackP.packSig

end ShrincsGolfCandidate.S2769.Machine
