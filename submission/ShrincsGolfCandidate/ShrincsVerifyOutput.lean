import ShrincsGolfCandidate.ShrincsVerificationCycles
namespace ShrincsGolfCandidate.ShrincsVerifyOutput
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def recovered (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5776) : MachineState :=
  (ShrincsHypertreeEntry.trace hash (ShrincsForsExecution.result hash
    (ShrincsVerifyBody.forsStart hash message pk sig))).state

def computedRoot (s : MachineState) : Bytes 16 := s.getReg .x11 ++ s.getReg .x10
def storedRoot (s : MachineState) : Bytes 16 := s.getMem 168 ++ s.getMem 160

theorem roots_eq (s : MachineState) :
    (s.getReg .x10 = s.getMem 160 ∧ s.getReg .x11 = s.getMem 168) ↔ computedRoot s = storedRoot s := by
  constructor
  · rintro ⟨hl, hh⟩
    exact congrArg₂ BitVec.append hh hl
  · intro h
    have hl := congrArg (BitVec.extractLsb' 0 64) h
    have hh := congrArg (BitVec.extractLsb' 64 64) h
    simp (disch := decide) only [computedRoot, storedRoot, BitVec.extractLsb'_append_eq_of_add_le,
      BitVec.extractLsb'_eq_self] at hl
    simp (disch := decide) only [computedRoot, storedRoot, BitVec.extractLsb'_append_eq_of_le,
      Nat.reduceSub, BitVec.extractLsb'_eq_self] at hh
    exact ⟨hl, hh⟩

theorem terminal_exit (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5776) :
    (ShrincsVerifyTerminal.result hash message pk sig).exit =
      if computedRoot (recovered hash message pk sig) = storedRoot (recovered hash message pk sig)
      then .success else .failure := by
  change (if (recovered hash message pk sig).getReg .x10 = (recovered hash message pk sig).getMem 160 ∧
    (recovered hash message pk sig).getReg .x11 = (recovered hash message pk sig).getMem 168
    then Exit.success else Exit.failure) = _
  simp only [roots_eq]

/-- The compiled verifier accepts exactly when its recovered and stored roots match. -/
theorem verify_output (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5776) :
    (evalWithAnswerFn hash (ShrincsMachine.submission.run .verify (message, pk, sig))).output =
      if computedRoot (recovered hash message pk sig) = storedRoot (recovered hash message pk sig)
      then some () else none := by
  simp only [Submission.run, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  change (if (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage CYCLE_LIMIT
    (initialState ShrincsMachine.submission .verify (message, pk, sig)))).exit = .success
    then some () else none) = _
  rw [ShrincsVerificationCycles.execution, terminal_exit]
  by_cases h : computedRoot (recovered hash message pk sig) = storedRoot (recovered hash message pk sig) <;>
    simp [h]
end ShrincsGolfCandidate.ShrincsVerifyOutput
#print axioms ShrincsGolfCandidate.ShrincsVerifyOutput.verify_output
