import ShrincsGolfCandidate.Wct5.Machine.BipVerifyOuterCore
import ShrincsGolfCandidate.Wct5.Machine.BipVerifyAdapter
import ShrincsGolfCandidate.Wct5.Machine.BipVerifyCore
import ShrincsGolfCandidate.Wct5.BipIdealPrograms

namespace ShrincsGolfCandidate.Wct5.Machine.BipVerifyOuter

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open Machine.Images Security.FiniteTable Scheme
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

private theorem entry : BipVerifyOuterCore.Entry BipWire.expand := BipVerifyAdapter.run
private theorem inner : BipVerifyOuterCore.Inner := BipVerifyCore.verify_simRun_aux

private theorem program_eq (msg : Message) (pk : PublicKey) (sig : BipWire.Short) :
    BipIdeal.programs .verify (msg,pk,sig) = BipVerifyOuterCore.shortVerify BipWire.expand (msg,pk,sig) := by
  rw [BipIdeal.verify_def]
  rfl

theorem verify_output (h : Hash) (input : Input bipSubmission.sizes .verify) :
    (evalWithAnswerFn h (bipSubmission.run .verify input)).output =
      evalWithAnswerFn h (BipIdeal.programs .verify input) := by
  rcases input with ⟨msg,pk,sig⟩
  rw [program_eq]
  exact BipVerifyOuterCore.verify_output BipWire.expand entry inner h (msg,pk,sig)

theorem verify_compressions (h : Hash) (input : Input bipSubmission.sizes .verify) :
    (evalWithAnswerFn h (bipSubmission.run .verify input)).compressions =
      compBlocks h (BipIdeal.programs .verify input) := by
  rcases input with ⟨msg,pk,sig⟩
  rw [program_eq]
  exact BipVerifyOuterCore.verify_compressions BipWire.expand entry inner h (msg,pk,sig)

theorem verify_calls (h : Hash) (input : Input bipSubmission.sizes .verify) :
    calls h (BipIdeal.programs .verify input) ≤ calls h (bipSubmission.run .verify input) := by
  rcases input with ⟨msg,pk,sig⟩
  rw [program_eq]
  exact BipVerifyOuterCore.verify_calls BipWire.expand entry inner h (msg,pk,sig)

theorem verify_cycles : bipSubmission.VerificationCycles 684600 :=
  BipVerifyOuterCore.verify_cycles _ entry inner

theorem verify_compressionLimit : bipSubmission.VerificationCompressionLimit :=
  BipVerifyOuterCore.verify_compressionLimit _ entry inner

theorem verify_termination (h : Hash) (input : Input bipSubmission.sizes .verify) :
    (evalWithAnswerFn h (bipSubmission.run .verify input)).cycles < CYCLE_LIMIT :=
  BipVerifyOuterCore.verify_termination _ entry inner h input

end ShrincsGolfCandidate.Wct5.Machine.BipVerifyOuter
