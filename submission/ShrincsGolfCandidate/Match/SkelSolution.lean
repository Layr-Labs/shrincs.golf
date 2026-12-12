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

open ShrincsGolf ShrincsGolf.Riscv
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Top ShrincsGolfCandidate.S2769.SearchP ShrincsGolfCandidate.S2769.Machine

/-- Combined Wave 2 images: VM v2.5 Keygen (`3,110 B`) + Hybrid VM v2.5d Sign (`13,553 B`) + Golfed Native Verify (`5,343 B`) = `22,006 B`. -/
def wave2Images69 : Program → Image
  | .keygen => Vm.emuKeygenImage
  | .sign   => SgVm.emuSignImage
  | .verify => verifyImage

def wave2Submission69 : ShrincsGolf.Submission :=
  { sizes := { signature := S_BYTES }, layout := layout69, image := wave2Images69 }

theorem wave2Admission69 : wave2Submission69.Admission := by decide +kernel

private theorem wave2_keygen_ok : ProgOkP layout69 wave2Images69 .keygen := by
  intro h sk
  have himg : wave2Images69 .keygen = Vm.emuImages69 .keygen := rfl
  have hrun : (sub69 layout69 wave2Images69).run .keygen sk = (sub69 layout69 Vm.emuImages69).run .keygen sk := by
    unfold Submission.run initialState sub69
    dsimp only
    rw [himg]
  dsimp only [ProgOkP, ProgOkS]
  rw [hrun]
  exact Vm.emu_keygen_ok h sk

private theorem wave2_sign_ok : ProgOkP layout69 wave2Images69 .sign := by
  intro h inp
  have himg : wave2Images69 .sign = emuImages69 .sign := rfl
  have hrun : (sub69 layout69 wave2Images69).run .sign inp = (sub69 layout69 emuImages69).run .sign inp := by
    unfold Submission.run initialState sub69
    dsimp only
    rw [himg]
  dsimp only [ProgOkP, ProgOkS]
  rw [hrun]
  exact sign_all h inp

/-- The certificate, given `MsUSpec` (the joint search of the trees below the top); the salt-92 security proof is `J9.ideal_secure_j9`. -/
theorem certificate_of_open (_hU : SgNat.MsUSpecNat) : ShrincsGolf.Certificate wave2Submission69 551200 :=
  certificateP ShrincsGolfCandidate.J9.ideal_secure_j9 wave2Admission69
    (fun
      | .keygen => wave2_keygen_ok
      | .sign => wave2_sign_ok
      | .verify => verify_ok rfl)
    (verify_cycles_shared rfl) (by decide)

theorem signature_bytes : wave2Submission69.sizes.signature = 2756 := rfl

end ShrincsGolfCandidate.S2769.Draft
