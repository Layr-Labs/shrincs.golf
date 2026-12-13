import ShrincsGolf
import ShrincsGolfCandidate.Match.SearchP6
import ShrincsGolfCandidate.Match.Machine.VerifyOk
import ShrincsGolfCandidate.Match.Machine.KeygenTopOk
import ShrincsGolfCandidate.Match.Machine.TreeAllAt
import ShrincsGolfCandidate.Match.Machine.TreeAll
import ShrincsGolfCandidate.Match.Machine.HtTreeU
import ShrincsGolfCandidate.Match.Machine.HtSignAgain
import ShrincsGolfCandidate.Match.Machine.SignAll
import ShrincsGolfCandidate.Match.Machine.HtOpenProof
import ShrincsGolfCandidate.Match.Machine.SrAll
import ShrincsGolfCandidate.Match.J9Sec

/-!
# The certificate at 2,756 bytes from the proofs of the programs (`SkelSolution.lean`)

`Solution.lean` applies `certificate_of_open` to the proof of `MsUSpec` (`Machine/USearch.lean`).
-/

namespace ShrincsGolfCandidate.S2769.Draft

open ShrincsGolf
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Top ShrincsGolfCandidate.S2769.SearchP ShrincsGolfCandidate.S2769.Machine

/-- The certificate, given `MsUSpec` (the joint search of the trees below the top); the salt-92 security proof is `J9.ideal_secure_j9`. -/
theorem certificate_of_open (hU : MsUSpec) : ShrincsGolf.Certificate Vm.emuSubmission69 551200 :=
  certificateP ShrincsGolfCandidate.J9.ideal_secure_j9 Vm.emuAdmission69
    (fun
      | .keygen => Vm.emu_keygen_ok
      | .sign => sign_all
      | .verify => verify_ok rfl)
    (verify_cycles_shared rfl) (by decide)

theorem signature_bytes : Vm.emuSubmission69.sizes.signature = 2756 := rfl

end ShrincsGolfCandidate.S2769.Draft
