import ShrincsGolfCandidate.ShrincsVerifyEntryFrame

/-!
# Initial verifier digest execution

The kernel-checked frame proof composes with the interpreter's HASH step.
The result applies directly to every contract-loaded verification input.
-/

namespace ShrincsGolfCandidate.ShrincsVerifyEntry
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp OracleSpec

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem prepare_query (s : MachineState) (hz : ZeroFrame s) : hashInput (prepare.res.toState s) = digestQuery s := by
  have words : (prepare.res.toState s).readWords 16776424 16 =
      List.ofFn (fun i : Fin 16 => (digestQuery s).2.extractLsb' (64 * i.val) 64) := by
    change [
      (prepare.res.toState s).getMem 16776424#64,
      (prepare.res.toState s).getMem 16776432#64,
      (prepare.res.toState s).getMem 16776440#64,
      (prepare.res.toState s).getMem 16776448#64,
      (prepare.res.toState s).getMem 16776456#64,
      (prepare.res.toState s).getMem 16776464#64,
      (prepare.res.toState s).getMem 16776472#64,
      (prepare.res.toState s).getMem 16776480#64,
      (prepare.res.toState s).getMem 16776488#64,
      (prepare.res.toState s).getMem 16776496#64,
      (prepare.res.toState s).getMem 16776504#64,
      (prepare.res.toState s).getMem 16776512#64,
      (prepare.res.toState s).getMem 16776520#64,
      (prepare.res.toState s).getMem 16776528#64,
      (prepare.res.toState s).getMem 16776536#64,
      (prepare.res.toState s).getMem 16776544#64
    ] = [
      (digestQuery s).2.extractLsb' 0 64,
      (digestQuery s).2.extractLsb' 64 64,
      (digestQuery s).2.extractLsb' 128 64,
      (digestQuery s).2.extractLsb' 192 64,
      (digestQuery s).2.extractLsb' 256 64,
      (digestQuery s).2.extractLsb' 320 64,
      (digestQuery s).2.extractLsb' 384 64,
      (digestQuery s).2.extractLsb' 448 64,
      (digestQuery s).2.extractLsb' 512 64,
      (digestQuery s).2.extractLsb' 576 64,
      (digestQuery s).2.extractLsb' 640 64,
      (digestQuery s).2.extractLsb' 704 64,
      (digestQuery s).2.extractLsb' 768 64,
      (digestQuery s).2.extractLsb' 832 64,
      (digestQuery s).2.extractLsb' 896 64,
      (digestQuery s).2.extractLsb' 960 64
    ]
    simp only [List.cons.injEq, and_true]
    exact ⟨prepare_word s hz ⟨0, by decide⟩, prepare_word s hz ⟨1, by decide⟩,
      prepare_word s hz ⟨2, by decide⟩, prepare_word s hz ⟨3, by decide⟩,
      prepare_word s hz ⟨4, by decide⟩, prepare_word s hz ⟨5, by decide⟩,
      prepare_word s hz ⟨6, by decide⟩, prepare_word s hz ⟨7, by decide⟩,
      prepare_word s hz ⟨8, by decide⟩, prepare_word s hz ⟨9, by decide⟩,
      prepare_word s hz ⟨10, by decide⟩, prepare_word s hz ⟨11, by decide⟩,
      prepare_word s hz ⟨12, by decide⟩, prepare_word s hz ⟨13, by decide⟩,
      prepare_word s hz ⟨14, by decide⟩, prepare_word s hz ⟨15, by decide⟩⟩
  rw [hashInput_eq_words (prepare.res.toState s) 1 rfl (by decide)
    (by change 16776424 % 8 = 0; decide)]
  change queryOfWords 1 ((prepare.res.toState s).readWords 16776424 16) = digestQuery s
  rw [words]
  change (⟨1, BitVec.ofNat 1024 (wordsToNat _)⟩ : Query) = digestQuery s
  rw [word_slices]
  rfl

/-- The first query costs two compression blocks and 600 interpreter cycles. -/
theorem execute_digest (s : MachineState) (hz : ZeroFrame s) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel + 596) (entry.toState s 4096) = (do
      let answer ← HashSpec.query (digestQuery s)
      (fun r : Execution => r.charge 1195 2) <$>
        execute ShrincsMachine.verifyImage fuel (writeHash (prepare.res.toState s) answer)) := by
  have hf := (pathRun_sound {} ShrincsMachine.verifyImage 0 s _ _ _ _
    prepare (by simp [prepare.res, Oblig.holds])).2.2 rfl
  have h0 : (prepare.res.toState s).getReg .x5 = 0 := rfl
  have hv : hashArgumentsValid (prepare.res.toState s) = true := by
    have h10 : (prepare.res.toState s).getReg .x10 = 16776424#64 := rfl
    have h11 : (prepare.res.toState s).getReg .x11 = 128#64 := rfl
    have h12 : (prepare.res.toState s).getReg .x12 = 16777064#64 := rfl
    simp [hashArgumentsValid, h10, h11, h12, rangeValid, MEMORY_BYTES]
  rw [show fuel + 596 = (fuel + 1) + 595 by omega, (prepare_steps s).execute,
    execute_hash _ hf h0 hv, prepare_query s hz]
  have hb : (digestQuery s).blocks = 2 := rfl
  simp [hb, map_bind, Functor.map_map, charge_charge, ORACLE_QUERY_RISCV_CYCLES]

theorem entry_eq (s : MachineState) (hpc : s.pc = 4096)
    (hsp : s.getReg .x2 = 16777216) : entry.toState s 4096 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> simp_all [entry, SymState.toState, SymState.init,
      RegFile.init, RegFile.get, RegFile.set, E.eval, MachineState.getReg]
  · exact hpc.symm

/-- The symbolic entry conditions hold for every input loaded by the contract. -/
theorem initial_entry (input : Input ShrincsMachine.submission.sizes .verify) :
    entry.toState (initialState ShrincsMachine.submission .verify input) 4096 =
      initialState ShrincsMachine.submission .verify input := by
  apply entry_eq
  · rcases input with ⟨message, pk, signature⟩
    simp only [initialState, inputBuffers, List.foldl_cons, List.foldl_nil,
      MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]
    rfl
  · simp only [initialState, MachineState.getReg_setReg_eq (by decide : Reg.x2 ≠ Reg.x0)]
    rfl

/-- Actual contract-loaded verification reaches the specified first digest
request for every input, with no assumptions about the hash answers. -/
theorem initial_execute_digest (input : Input ShrincsMachine.submission.sizes .verify)
    (hz : ZeroFrame (initialState ShrincsMachine.submission .verify input)) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel + 596)
        (initialState ShrincsMachine.submission .verify input) = (do
      let answer ← HashSpec.query
        (digestQuery (initialState ShrincsMachine.submission .verify input))
      (fun r : Execution => r.charge 1195 2) <$>
        execute ShrincsMachine.verifyImage fuel
          (writeHash (prepare.res.toState (initialState ShrincsMachine.submission .verify input))
            answer)) := by
  have h := execute_digest (initialState ShrincsMachine.submission .verify input) hz fuel
  rw [initial_entry] at h
  exact h

end ShrincsGolfCandidate.ShrincsVerifyEntry

#print axioms ShrincsGolfCandidate.ShrincsVerifyEntry.execute_digest

#print axioms ShrincsGolfCandidate.ShrincsVerifyEntry.initial_execute_digest
