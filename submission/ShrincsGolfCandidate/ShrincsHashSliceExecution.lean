import ShrincsGolfCandidate.ShrincsHashSlice

/-!
# End-to-end execution of the selected raw-HASH slice

This proves the exact current-image slice from PC 0x14f0 to PC 0x1598,
including zero-fill, payload copying, one HASH, and answer copying. The
42 payload bytes, domain byte, and full 256-bit oracle answer are symbolic.
The entry uses SP 0x10000 and value length 16. These are local preconditions;
whole-program reachability and other helper instances remain separate work.
-/

namespace ShrincsGolfCandidate.ShrincsHashSlice
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp OracleSpec
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem writeHash_buffer (s : MachineState) (answer : BitVec 256)
    (hd : s.getReg .x12 = 0x10278) :
    readBuffer (writeHash s answer) 0x10278 32 = answer := by
  change readBuffer (writeHash s answer) (0x10278 : Word).toNat (8 * 4) = answer
  rw [readBuffer_eq_words _ (0x10278 : Word) 4 (by decide) (by decide)]
  simp [writeHash, hd, MachineState.readWords, MachineState.writeWords,
    MachineState.getMem, MachineState.setMem, MachineState.setPC, wordsToNat]
  apply BitVec.eq_of_toNat_eq
  have ha := answer.isLt
  simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  norm_num at ha ⊢
  omega

theorem returnEntry_eq (s : MachineState) (hp : s.pc = 0x1578) (hsp : s.getReg .x2 = 0x10000) :
    returnEntry.toState s 0x1578 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> simp_all [returnEntry, SymState.toState, SymState.init,
      RegFile.init, RegFile.set, RegFile.get, E.eval, MachineState.getReg]
  · exact hp.symm

theorem prepare_valid (s : MachineState) : hashArgumentsValid (prepare.res.toState s) = true := by
  have h10 : (prepare.res.toState s).getReg .x10 = 0x10298 := rfl
  have h11 : (prepare.res.toState s).getReg .x11 = 64 := rfl
  have h12 : (prepare.res.toState s).getReg .x12 = 0x10278 := rfl
  simp [hashArgumentsValid, h10, h11, h12, rangeValid, MEMORY_BYTES]

theorem returnEntry_hash (s : MachineState) (answer : BitVec 256) :
    returnEntry.toState (writeHash (prepare.res.toState s) answer) 0x1578 =
      writeHash (prepare.res.toState s) answer := by
  apply returnEntry_eq
  · rfl
  · simp only [writeHash, MachineState.getReg_setPC, MachineState.getReg_writeWords]
    rfl

theorem prepare_ecall (s : MachineState) :
    fetch ShrincsMachine.keygenImage (prepare.res.toState s) = some (.base .ECALL) :=
  (pathRun_sound {} ShrincsMachine.keygenImage 0x1598 s _ _ _ _
    prepare (by simp [prepare.res, Oblig.holds])).2.2 rfl

theorem raw_execute (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.keygenImage (fuel + 588) (entry.toState s 0x14f0) = (do
      let answer ← HashSpec.query (hashInput (prepare.res.toState s))
      (fun r : Execution => r.charge 887 1) <$>
        execute ShrincsMachine.keygenImage fuel
          (copyAnswer.res.toState (writeHash (prepare.res.toState s) answer))) := by
  have before := (prepare_steps s).execute (fuel + 164)
  change execute _ (fuel + 164 + 424) _ = (fun r : Execution => r.charge 424 0) <$> _ at before
  rw [show fuel + 588 = fuel + 164 + 424 by omega, before]
  have h0 : (prepare.res.toState s).getReg .x5 = 0 := rfl
  have hb : (hashInput (prepare.res.toState s)).blocks = 1 := by
    have h11 : (prepare.res.toState s).getReg .x11 = 64 := rfl
    simp [hashInput, Query.blocks, h11]
  rw [show fuel + 164 = (fuel + 163) + 1 by omega,
    execute_hash _ (prepare_ecall s) h0 (prepare_valid s)]
  simp only [hb]
  have after : ∀ answer : BitVec 256,
      execute ShrincsMachine.keygenImage (fuel + 163)
          (writeHash (prepare.res.toState s) answer) =
        (fun r : Execution => r.charge 163 0) <$> execute ShrincsMachine.keygenImage fuel
          (copyAnswer.res.toState (writeHash (prepare.res.toState s) answer)) := by
    intro answer
    have h := (copyAnswer_steps (writeHash (prepare.res.toState s) answer)).execute fuel
    rw [returnEntry_hash] at h
    exact h
  simp_rw [after]
  simp [Functor.map_map, map_bind, charge_charge, ORACLE_QUERY_RISCV_CYCLES]

/-- Exact complete machine state at the continuation PC after the slice. -/
def resultState (s : MachineState) (answer : BitVec 256) : MachineState :=
  copyAnswer.res.toState (writeHash (prepare.res.toState s) answer)

/-- The image places every answer byte in the caller's output buffer. -/
theorem result_buffer (s : MachineState) (answer : BitVec 256) :
    readBuffer (resultState s answer) 0x1000e 32 = answer := by
  rw [resultState, copyAnswer_buffer]
  exact writeHash_buffer _ answer rfl

theorem result_pc (s : MachineState) (answer : BitVec 256) :
    (resultState s answer).pc = 0x1598 := rfl

theorem result_sp (s : MachineState) (answer : BitVec 256) :
    (resultState s answer).getReg .x2 = 0x10000 := rfl

/-- Oracle-computation equality for arbitrary continuation fuel. It preserves
all 256 answer bits and charges exactly 887 cycles and one input block. -/
theorem execute_slice (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.keygenImage (fuel + 588) (entry.toState s 0x14f0) = (do
      let answer ← HashSpec.query (framedQuery s)
      (fun r : Execution => r.charge 887 1) <$>
        execute ShrincsMachine.keygenImage fuel (resultState s answer)) := by
  unfold resultState
  rw [← prepare_query s]
  exact raw_execute s fuel

/-- A finite prefix reaches the continuation without a fault. `unfinished`
means the caller has not yet executed; this slice contains no HALT. -/
theorem execute_prefix (s : MachineState) :
    execute ShrincsMachine.keygenImage 588 (entry.toState s 0x14f0) = (do
      let answer ← HashSpec.query (framedQuery s)
      pure ({ exit := .unfinished
              state := resultState s answer
              cycles := 887
              compressions := 1 } : Execution)) := by
  rw [show 588 = 0 + 588 from rfl, execute_slice]
  simp [execute, Execution.charge]

theorem entry_eq (s : MachineState) (hp : s.pc = 0x14f0)
    (hsp : s.getReg .x2 = 0x10000) (hlen : s.getReg .x12 = 16) :
    entry.toState s 0x14f0 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> simp_all [entry, SymState.toState, SymState.init,
      RegFile.init, RegFile.set, RegFile.get, E.eval, MachineState.getReg]
  · exact hp.symm

/-- The same result for an arbitrary actual entry state satisfying the stated
PC, stack and length preconditions. No premise restricts the payload or oracle. -/
theorem execute_from_state (s : MachineState) (fuel : Nat)
    (hp : s.pc = 0x14f0) (hsp : s.getReg .x2 = 0x10000) (hlen : s.getReg .x12 = 16) :
    execute ShrincsMachine.keygenImage (fuel + 588) s = (do
      let answer ← HashSpec.query (framedQuery s)
      (fun r : Execution => r.charge 887 1) <$>
        execute ShrincsMachine.keygenImage fuel (resultState s answer)) := by
  simpa only [entry_eq s hp hsp hlen] using execute_slice s fuel

end ShrincsGolfCandidate.ShrincsHashSlice

#print axioms ShrincsGolfCandidate.ShrincsHashSlice.result_buffer
#print axioms ShrincsGolfCandidate.ShrincsHashSlice.execute_slice
#print axioms ShrincsGolfCandidate.ShrincsHashSlice.execute_prefix
#print axioms ShrincsGolfCandidate.ShrincsHashSlice.execute_from_state
