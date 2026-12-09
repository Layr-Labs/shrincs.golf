import ShrincsGolfCandidate.Match.Machine.SignTop
import ShrincsGolfCandidate.Match.Machine.HtSign
import ShrincsGolfCandidate.Match.Machine.FtsSign
import ShrincsGolfCandidate.Match.Machine.FtsOwner2
import ShrincsGolfCandidate.Match.Machine.SignPre0
import ShrincsGolfCandidate.Match.Machine.UFts
import ShrincsGolfCandidate.Match.Machine.Pack

/-! # The sign program from the top tree, the search routine and the round of a tree (`SignAll.lean`)

2,760: `hs_pre0` (`Pre0P.pre0_spec`) runs `bgs_sign` (`FtsSignP.bgsSign_spec`, from `MsUFSpec`, `Sr.UO.msUF`). `hMs` is the statement of the search routine of
the earlier entries; the joint search of 2,760 is `msUF`, so `hMs` is not used. -/
namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.S2769.Top

theorem sign_all (hT3 : HtTreeSpec3 signImage SG_PC_ht_tree) (_hMs : MsSpec3 signImage SG_PC_ms_search) (hT : HtS.TreeRSpec) : ProgOkP layout69 images69 .sign :=
  sign_ok hT3 (Pre0P.pre0_spec (FtsSignP.bgsSign_spec Sr.UO.msUF FtsOwn.buildOwner_spec)) (htSign_spec hT) PackP.packSig

end ShrincsGolfCandidate.S2769.Machine
