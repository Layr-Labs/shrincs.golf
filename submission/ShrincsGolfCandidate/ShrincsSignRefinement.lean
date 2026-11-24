import ShrincsGolfCandidate.ShrincsSignRunOutput
import ShrincsGolfCandidate.ShrincsSignLayerSemanticFinish
/-! Unconditional refinement of the concrete signing binary against its raw-oracle contract. -/
namespace ShrincsGolfCandidate.ShrincsSignRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

theorem sign_output (hash : Hash) (input : Input ShrincsMachine.submission.sizes .sign) :
    (evalWithAnswerFn hash (ShrincsMachine.submission.run .sign input)).output =
      evalWithAnswerFn hash (ShrincsContract.program ShrincsMachine.publicSeed .sign input) := by
  obtain ⟨sk,msg⟩ := input
  exact ShrincsSignRunOutput.output hash sk msg (ShrincsSignLayerSemanticFinish.output hash sk msg)
end ShrincsGolfCandidate.ShrincsSignRefinement
#print axioms ShrincsGolfCandidate.ShrincsSignRefinement.sign_output
