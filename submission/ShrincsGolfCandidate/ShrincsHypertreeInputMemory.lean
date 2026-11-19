import ShrincsGolfCandidate.ShrincsWotsInputMemory
import ShrincsGolfCandidate.ShrincsForsInputMemory
import ShrincsGolfCandidate.ShrincsVerifyOutput

/-! Loaded verifier inputs survive all five hypertree layers. -/
namespace ShrincsGolfCandidate.ShrincsHypertreeInputMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsAuthInputMemory
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem auth_call_writes : stackWrites (ShrincsXmssAuthCall.callAuth.res).st.mem = true := by
  shrincs_eval

theorem auth_call_input (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsXmssAuthCall.callAuth.res).toState s).getMem addr = s.getMem addr :=
  preserves_input _ (auth_call_writes) s addr ha

private theorem auth_setup_writes : stackWrites (ShrincsXmssAuthSetup.setup.res).st.mem = true := by
  shrincs_eval

theorem auth_setup_input (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsXmssAuthSetup.setup.res).toState s).getMem addr = s.getMem addr :=
  preserves_input _ (auth_setup_writes) s addr ha

private theorem advance_writes (i : Fin 5) : stackWrites (ShrincsLayerAdvance.result i).st.mem = true := by
  fin_cases i <;> shrincs_eval

theorem advance_input (s : MachineState) (i : Fin 5) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsLayerAdvance.result i).toState s).getMem addr = s.getMem addr :=
  preserves_input _ (advance_writes i) s addr ha

private theorem setup_writes : stackWrites (ShrincsHypertreeEntry.setup.res).st.mem = true := by
  shrincs_eval

theorem setup_input (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsHypertreeEntry.setup.res).toState s).getMem addr = s.getMem addr :=
  preserves_input _ (setup_writes) s addr ha

theorem auth_input (hash : Hash) (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsXmssAuthExecution.returned hash s).getMem addr = s.getMem addr :=
  (ShrincsForsInputMemory.epilogue_input _ addr ha).trans
    ((walk_input hash 9 _ addr ha).trans
    ((auth_setup_input _ addr ha).trans (auth_call_input s addr ha)))

theorem layer_input (hash : Hash) (s : MachineState) (i : Fin 5)
    (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsLayerExecution.returned hash s i).getMem addr = s.getMem addr :=
  (auth_input hash _ addr ha).trans (ShrincsWotsInputMemory.layer_compressed_input hash s i addr ha)

theorem iteration_input (hash : Hash) (s : MachineState) (i : Fin 5)
    (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsLayerIteration.trace hash s i).state.getMem addr = s.getMem addr :=
  (advance_input _ i addr ha).trans (layer_input hash s i addr ha)

theorem run_input (hash : Hash) (n i : Nat) (s : MachineState)
    (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsHypertreeLoop.run hash n i s).state.getMem addr = s.getMem addr := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    by_cases hi : i < 5
    · simp only [ShrincsHypertreeLoop.run, dif_pos hi]
      exact (ih (i+1) _).trans (iteration_input hash s ⟨i, hi⟩ addr ha)
    · simp only [ShrincsHypertreeLoop.run, dif_neg hi]

theorem trace_input (hash : Hash) (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsHypertreeEntry.trace hash s).state.getMem addr = s.getMem addr :=
  (run_input hash 5 0 _ addr ha).trans (setup_input s addr ha)

theorem recovered_input (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5776)
    (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsVerifyOutput.recovered hash message pk sig).getMem addr =
      (ShrincsLoadedInputs.loaded message pk sig).getMem addr :=
  (trace_input hash _ addr ha).trans
    (ShrincsForsInputMemory.result_loaded_input hash message pk sig addr ha)

theorem stored_root (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5776) :
    ShrincsVerifyOutput.storedRoot (ShrincsVerifyOutput.recovered hash message pk sig) = pk := by
  unfold ShrincsVerifyOutput.storedRoot
  rw [recovered_input hash message pk sig 168 (by decide),
    recovered_input hash message pk sig 160 (by decide)]
  have h0 := ShrincsLoadedInputs.root_word message pk sig (⟨0, by decide⟩ : Fin 2)
  have h1 := ShrincsLoadedInputs.root_word message pk sig (⟨1, by decide⟩ : Fin 2)
  norm_num only [Fin.val_mk, Nat.reduceMul, Nat.reduceAdd] at h0 h1
  change (ShrincsLoadedInputs.loaded message pk sig).getMem 168#64 ++
    (ShrincsLoadedInputs.loaded message pk sig).getMem 160#64 = pk
  rw [h0, h1]
  simp (disch := decide) only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb',
    BitVec.extractLsb'_eq_self]

/-- The compiled verifier compares its recovered root to the supplied public key. -/
theorem verify_output (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5776) :
    (evalWithAnswerFn hash (ShrincsMachine.submission.run .verify (message, pk, sig))).output =
      if ShrincsVerifyOutput.computedRoot (ShrincsVerifyOutput.recovered hash message pk sig) = pk
      then some () else none := by
  rw [ShrincsVerifyOutput.verify_output, stored_root]

end ShrincsGolfCandidate.ShrincsHypertreeInputMemory
#print axioms ShrincsGolfCandidate.ShrincsHypertreeInputMemory.verify_output
