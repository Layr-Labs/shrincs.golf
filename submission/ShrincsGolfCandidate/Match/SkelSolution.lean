import ShrincsGolf
import ShrincsGolfCandidate.Match.SearchP6
import ShrincsGolfCandidate.Match.Machine.VerifyOk
import ShrincsGolfCandidate.Match.Machine.KeygenTopOk
import ShrincsGolfCandidate.Match.Machine.TreeAllAt
import ShrincsGolfCandidate.Match.Machine.TreeAll
import ShrincsGolfCandidate.Match.Machine.HtTreeU
import ShrincsGolfCandidate.Match.Machine.HtSignAgain
import ShrincsGolfCandidate.Match.Machine.SignAll
import ShrincsGolfCandidate.Match.Machine.SrAll
import ShrincsGolfCandidate.Match.Machine.SignBridge

/-!
# The certificate at 2,761 bytes from the proofs of the programs (`SkelSolution.lean`)

`Solution.lean` applies `certificate_of_open` to the proof of `MsUSpec` (`Machine/USearch.lean`).
-/

namespace ShrincsGolfCandidate.S2769.Draft

open ShrincsGolf
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Top ShrincsGolfCandidate.S2769.SearchP ShrincsGolfCandidate.S2769.Machine

/-- The sign program computes `signIdealS searchP (againU fullUP) fullUP`: `sign_all_u` (FTS before the
tree-0 siblings, as the program runs) and the reordering of `signIdealU_eq_signIdealS`. -/
theorem sign_ok_P (hT3 : HtTreeSpec3 signImage SG_PC_ht_tree) (hT : HtS.TreeRSpec) : ProgOkP layout69 images69 .sign := by
  rintro h ⟨sk, msg⟩
  obtain ⟨o, c, k, cy⟩ := sign_all_u hT3 hT h (sk, msg)
  obtain ⟨e1, e2, e3⟩ := signIdealU_eq_signIdealS h searchP fullUP (Bud.againU fullUP) sk msg
  exact ⟨o.trans e1, c.trans e2, k.trans e3, cy⟩

/-- The certificate, given `MsUSpec` (the joint search of the trees below the top). -/
theorem certificate_of_open (hU : MsUSpec) : ShrincsGolf.Certificate submission69 552200 :=
  certificateP admission69
    (fun
      | .keygen => keygen_ok
      | .sign => sign_ok_P (htTree_spec treeAt_SG Sr.TopE.ms_spec_sign) (HtS.TR.tree_round (htTreeU_spec hU))
      | .verify => verify_ok rfl)
    (verify_cycles rfl) (by decide)

theorem signature_bytes : submission69.sizes.signature = 2761 := rfl

end ShrincsGolfCandidate.S2769.Draft
