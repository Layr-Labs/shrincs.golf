import ShrincsGolfCandidate.Match.Machine.KeygenTopOk
import ShrincsGolfCandidate.Match.Machine.SgMsUFts
import ShrincsGolfCandidate.Match.Machine.VerifyOk
import ShrincsGolfCandidate.Match.UnsentAgain

namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Top
open ShrincsGolfCandidate.S2769.Machine.KgVm ShrincsGolfCandidate.S2769.Machine.SgVm

def images69Emu : Program → Image
  | .keygen => emuKeygenImage
  | .sign => emuSignImage
  | .verify => verifyImage

def submission69Emu : Submission :=
  { sizes := { signature := S_BYTES }, layout := layout69, image := images69Emu }

set_option maxRecDepth 16000 in
theorem admission69Emu : submission69Emu.Admission := by decide +kernel

theorem programs_ok_emu : ∀ p, ProgOkP layout69 images69Emu p
  | .keygen => emu_keygen_ok rfl
  | .sign => emu_sign_all rfl
  | .verify => verify_ok rfl

end ShrincsGolfCandidate.S2769.Machine
