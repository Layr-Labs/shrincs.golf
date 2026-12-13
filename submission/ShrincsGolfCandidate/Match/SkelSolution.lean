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

`Solution.lean` applies `certificate_of_open` to the proof of `MsUSpecNat` (`Machine/USearch.lean`).
-/

namespace ShrincsGolfCandidate.S2769.Draft

open ShrincsGolf
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Top ShrincsGolfCandidate.S2769.SearchP ShrincsGolfCandidate.S2769.Machine

def emuImages69Full : Program → Riscv.Image
  | .keygen => Vm.emuKeygenImage
  | .sign => SgVm.emuSignImage
  | .verify => verifyImage

def emuSubmission69Full : Submission := sub69 layout69 emuImages69Full

set_option maxRecDepth 16000 in
theorem emuAdmission69Full : emuSubmission69Full.Admission := by decide +kernel

/-- The certificate, given `MsUSpecNat` (the joint search of the trees below the top); the salt-92 security proof is `J9.ideal_secure_j9`. -/
theorem certificate_of_open (_hU : SgNat.MsUSpecNat) : ShrincsGolf.Certificate emuSubmission69Full 551200 :=
  certificateP ShrincsGolfCandidate.J9.ideal_secure_j9 emuAdmission69Full
    (fun
      | .keygen => Vm.emu_keygen_ok
      | .sign => emu_sign_all rfl
      | .verify => verify_ok rfl)
    (verify_cycles_shared rfl) (by decide)

theorem signature_bytes : emuSubmission69Full.sizes.signature = 2756 := rfl

end ShrincsGolfCandidate.S2769.Draft
