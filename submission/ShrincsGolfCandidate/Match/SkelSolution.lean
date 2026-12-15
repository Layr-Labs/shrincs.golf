import ShrincsGolf
import ShrincsGolfCandidate.Match.SearchP6
import ShrincsGolfCandidate.Match.Machine.VerifyOk
import ShrincsGolfCandidate.Match.Machine.KeygenTopOk
import ShrincsGolfCandidate.Match.Machine.HtSignAgain
import ShrincsGolfCandidate.Match.Machine.SignAllLim
import ShrincsGolfCandidate.Match.Machine.HtOpenProof
import ShrincsGolfCandidate.Match.Machine.SrAll
import ShrincsGolfCandidate.Match.RedMain
import ShrincsGolfCandidate.Match.J9Table92

/-! Inlined from `ShrincsGolfCandidate.Match.J9Sec` (entry-count cut, TOP-C). -/
section
namespace ShrincsGolfCandidate.J9

open S2769.Red S2795.Transfer
export Salt92 (winBillJ8_of_windows)

section
variable (sim : J7.Simulation)
include sim

/-- The window bounds and a simulation imply security for the new programs. -/
theorem ideal_secure_j9_of_sim : IdealSecure (sizes := Sizes69) idealProgram :=
  J8.ideal_secure_j8 sim (capOf Salt92.windows) winBillJ9

end

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2769.Security (Q_KEYGEN Q_MIN ofQ)
open ShrincsGolfCandidate.S2795.Transfer

section
variable
  (smallPairs : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_KEYGEN ≤ Q → Q < Q_MIN →
    PairReplay (J6.noSignAdv adv) Q)
  (largePairs : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_MIN ≤ Q → Q ≤ 2^127 →
    PairReplay adv Q)

include smallPairs largePairs

theorem ideal_secure_j9_of_replay : IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure_j9_of_sim (simulation_of_replay smallPairs largePairs)

end

section
open Gate38.Joint (Coupled)
variable
  (small : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_KEYGEN ≤ Q → Q < Q_MIN →
    Coupled (J6.noSignAdv adv) Q)
  (large : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_MIN ≤ Q → Q ≤ 2^127 →
    Coupled adv Q)

include small large

theorem ideal_secure_j9_of_coupling : IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure_j9_of_sim (simulation_of_coupling small large)

end

/-- Security for the quarter-nonce programs at every positive budget. -/
theorem ideal_secure_j9 : IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure_j9_of_sim S2769.Red.sim

end ShrincsGolfCandidate.J9
end


/-! The 2,755-byte certificate for the three installed images. -/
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
theorem certificate_of_open (_hU : SgNat.MsUSpecNat) : ShrincsGolf.Certificate wave2Submission69 551000 :=
  certificateP ShrincsGolfCandidate.J9.ideal_secure_j9 wave2Admission69
    (fun
      | .keygen => wave2_keygen_ok
      | .sign => wave2_sign_ok
      | .verify => verify_ok rfl)
    (verify_cycles_shared rfl) (by decide)

theorem signature_bytes : wave2Submission69.sizes.signature = 2755 := rfl

end ShrincsGolfCandidate.S2769.Draft
