import ShrincsGolfCandidate.Match.Machine.SignTop
import ShrincsGolfCandidate.Match.Machine.HtSign
import ShrincsGolfCandidate.Match.Machine.FtsSign
import ShrincsGolfCandidate.Match.Machine.FtsOwner2
import ShrincsGolfCandidate.Match.Machine.Pack
import ShrincsGolfCandidate.Match.Machine.USearch

/-! # The sign program from the top tree and the round of a tree (`SignAll.lean`) -/
namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf OracleComp ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Top
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)

theorem sign_all_u (hT3 : HtTreeSpec3 signImage SG_PC_ht_tree) (hT : HtS.TreeRSpec) :
    ∀ (h : Hash) (input : Input S2769.Red.Sizes69 .sign),
      let r := evalWithAnswerFn h ((sub69 layout69 images69).run .sign input)
      r.output = evalWithAnswerFn h (signIdealU searchP fullUP (againU fullUP) input.1 input.2) ∧
      r.compressions = compBlocks h (signIdealU searchP fullUP (againU fullUP) input.1 input.2) ∧
      S2795.Transfer.calls h ((sub69 layout69 images69).run .sign input) = S2795.Transfer.calls h (signIdealU searchP fullUP (againU fullUP) input.1 input.2) ∧
      r.cycles < CYCLE_LIMIT :=
  sign_ok_u hT3 (FtsSignP.bgsSign_spec Sr.UO.msFtsU FtsOwn.buildOwner_spec) (htSign_spec hT) PackP.packSig

end ShrincsGolfCandidate.S2769.Machine
