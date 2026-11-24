import ShrincsGolfCandidate.ShrincsSignMachineRunOutput
import ShrincsGolfCandidate.ShrincsSignForsRawSignature
import ShrincsGolfCandidate.ShrincsContract
/-! The successful signing buffer is the encoded reference signature. -/
namespace ShrincsGolfCandidate.ShrincsSignRunOutput
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsSignLoadedInputs (loaded)
open ShrincsSignForsRawSignature (signature)

private theorem reference (hash : Hash) (sk : SecretKey) (msg : Message) :
    evalWithAnswerFn hash (ShrincsContract.program ShrincsMachine.publicSeed .sign (sk,msg)) =
      some (ShrincsCompact.signatureWire (signature hash sk msg)) := by
  have decoded : ShrincsCompact.signatureWire (signature hash sk msg) = evalWithAnswerFn hash (ShrincsRawOracle.sign ShrincsMachine.publicSeed sk msg) :=
    ShrincsCompact.signatureWire.apply_symm_apply _
  exact (ShrincsContract.sign_output hash ShrincsMachine.publicSeed sk msg).trans (congrArg some decoded.symm)

attribute [local irreducible] execute evalWithAnswerFn readBuffer initialState ShrincsMachine.signImage Submission.run ShrincsCompact.signatureWire signature ShrincsContract.program

theorem output (hash : Hash) (sk : SecretKey) (msg : Message)
    (h : readBuffer (evalWithAnswerFn hash (execute ShrincsMachine.signImage CYCLE_LIMIT (loaded sk msg))).state 224 5776 =
      ShrincsCompact.signatureWire (signature hash sk msg)) :
    (evalWithAnswerFn hash (ShrincsMachine.submission.run .sign (sk,msg))).output =
      evalWithAnswerFn hash (ShrincsContract.program ShrincsMachine.publicSeed .sign (sk,msg)) :=
  (ShrincsSignMachineRunOutput.buffer hash sk msg (ShrincsCompact.signatureWire (signature hash sk msg)) h).trans (reference hash sk msg).symm
end ShrincsGolfCandidate.ShrincsSignRunOutput
#print axioms ShrincsGolfCandidate.ShrincsSignRunOutput.output
