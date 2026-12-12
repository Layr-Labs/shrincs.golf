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
import ShrincsGolfCandidate.Match.WinTable

/-!
# The certificate at 2,760 bytes from the proofs of the programs (`SkelSolution.lean`)

`Solution.lean` applies `certificate_of_open` to the proof of `MsUSpec` (`Machine/USearch.lean`).
-/

namespace ShrincsGolfCandidate.S2769.Draft

open ShrincsGolf
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Top ShrincsGolfCandidate.S2769.SearchP ShrincsGolfCandidate.S2769.Machine

/-- The certificate, given `MsUSpec` (the joint search of the trees below the top); the window bill `WinBill94` is
`KeyW.Security.winBill94` (`Win/WinBill94Proof.lean`). -/
theorem certificate_of_open (hU : MsUSpec) : ShrincsGolf.Certificate submission69 551400 :=
  certificateP ShrincsGolfCandidate.KeyW.Security.winBill94 admission69
    (fun
      | .keygen => keygen_ok
      | .sign => sign_all (htTree_spec treeAt_SG Sr.TopE.ms_spec_sign) Sr.TopE.ms_spec_sign (HtS.TR.tree_round (htTreeU_spec hU))
      | .verify => verify_ok rfl)
    (verify_cycles rfl) (by decide)

theorem signature_bytes : submission69.sizes.signature = 2757 := rfl

end ShrincsGolfCandidate.S2769.Draft
