import ShrincsGolfCandidate.ShrincsVerifyReferenceFormula

/-! End-to-end output refinement for the compiled verification program. -/
namespace ShrincsGolfCandidate.ShrincsVerifyRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsVerifyReferenceFormula (root)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

theorem computed_root (hash : Hash) (message : Message) (pk : PublicKey) (bits : Bytes 5776) :
    ShrincsBytes.unpack (ShrincsVerifyOutput.computedRoot
      (ShrincsVerifyOutput.recovered hash message pk bits)) = root hash message pk bits := by
  have hp := ShrincsForsLoaded.result_position hash message pk bits
  have h := ShrincsHypertreeLoaded.loaded_root hash
    (ShrincsForsExecution.result hash (ShrincsForsLoopSetup.loopStart hash message pk bits))
    message pk bits (ShrincsForsRefinement.digestParts (ShrincsForsLoopSetup.digestAnswer hash message pk bits))
    hp.1 hp.2 (ShrincsForsInputMemory.result_loaded_input hash message pk bits)
  rw [ShrincsForsLoaded.loaded_root, ShrincsVerifyReferenceFormula.address_eq] at h
  exact h

theorem roots_equal_iff (hash : Hash) (message : Message) (pk : PublicKey) (bits : Bytes 5776) :
    ShrincsVerifyOutput.computedRoot (ShrincsVerifyOutput.recovered hash message pk bits) = pk ↔
      root hash message pk bits = ShrincsBytes.unpack pk := by
  constructor
  · intro h
    exact (computed_root hash message pk bits).symm.trans (congrArg ShrincsBytes.unpack h)
  · intro h
    have hb := congrArg ShrincsBytes.pack ((computed_root hash message pk bits).trans h)
    simpa only [ShrincsBytes.pack_unpack] using hb

/-- Verification returns exactly the functional result for every signature,
message, public key, and fixed raw hash function. -/
theorem verify_output (hash : Hash) (input : Input ShrincsMachine.submission.sizes .verify) :
    (evalWithAnswerFn hash (ShrincsMachine.submission.run .verify input)).output =
      evalWithAnswerFn hash (ShrincsContract.program ShrincsMachine.publicSeed .verify input) := by
  rcases input with ⟨message, pk, bits⟩
  change Bytes 5776 at bits
  have href : evalWithAnswerFn hash
      (ShrincsContract.program ShrincsMachine.publicSeed .verify (message, pk, bits)) =
      if evalWithAnswerFn hash (ShrincsRawOracle.verify ShrincsMachine.publicSeed message pk bits)
      then some () else none :=
    ShrincsContract.verify_output hash ShrincsMachine.publicSeed message pk bits
  rw [ShrincsHypertreeInputMemory.verify_output, href,
    ShrincsVerifyReferenceFormula.raw_formula]
  simp only [roots_equal_iff, decide_eq_true_eq]

end ShrincsGolfCandidate.ShrincsVerifyRefinement
#print axioms ShrincsGolfCandidate.ShrincsVerifyRefinement.verify_output
