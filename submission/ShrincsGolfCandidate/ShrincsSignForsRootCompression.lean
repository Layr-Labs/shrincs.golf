import ShrincsGolfCandidate.ShrincsSignEntry

/-! Compress the recovered FORS roots and enter the hypertree signing loop. -/
namespace ShrincsGolfCandidate.ShrincsSignForsRootCompression
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def entry : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c 16776128) }

shrincs_block frame := pathRun {} ShrincsMachine.signImage 0 4952 4988 entry

def returnEntry : SymState :=
  let regs := RegFile.init.set .x2 (.c 16776128)
  { SymState.init with regs := regs.set .x1 (.c 5036) }

shrincs_block returnFrame := pathRun {} ShrincsMachine.signImage 6392 300 6380 returnEntry

theorem frame_steps (s : MachineState) :
    Steps ShrincsMachine.signImage (entry.toState s 4988) 777 777 (frame.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ frame
    (by simp [frame.res, Oblig.holds])).1

theorem frame_fetch (s : MachineState) :
    fetch ShrincsMachine.signImage (frame.res.toState s) = some (.base .ECALL) := by
  apply (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ frame
    (by simp [frame.res, Oblig.holds])).2.2
  rfl

theorem return_steps (s : MachineState) :
    Steps ShrincsMachine.signImage (returnEntry.toState s 6380) 24 24 (returnFrame.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.signImage 6392 s _ _ _ _ returnFrame
    (by simp [returnFrame.res, Oblig.holds])).1

theorem execute_hash (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel+778) (entry.toState s 4988) = (do
      let answer ← OracleSpec.query (spec := HashSpec) (hashInput (frame.res.toState s))
      (fun r : Execution => r.charge 1677 3) <$>
        execute ShrincsMachine.signImage fuel (writeHash (frame.res.toState s) answer)) := by
  have h0 : (frame.res.toState s).getReg .x5 = 0 := rfl
  have h10 : (frame.res.toState s).getReg .x10 = 16775480 := rfl
  have h11 : (frame.res.toState s).getReg .x11 = 192 := rfl
  have h12 : (frame.res.toState s).getReg .x12 = 16775448 := rfl
  have hv : hashArgumentsValid (frame.res.toState s) = true := by
    simp only [hashArgumentsValid, h10, h11, h12]
    decide
  have hb : (hashInput (frame.res.toState s)).blocks = 3 := by
    simp only [hashInput, Query.blocks, h11]
    decide
  rw [show fuel+778 = (fuel+1)+777 by omega, (frame_steps s).execute,
    ShrincsRv.execute_hash _ (frame_fetch s) h0 hv]
  simp only [hb, map_bind, Functor.map_map, charge_charge, ORACLE_QUERY_RISCV_CYCLES]

def returned (s : MachineState) (answer : BitVec 256) : MachineState :=
  returnFrame.res.toState (writeHash (frame.res.toState s) answer)

private theorem return_entry_eq (s : MachineState) (hp : s.pc = 6380)
    (hsp : s.getReg .x2 = 16776128) (hr : s.getReg .x1 = 5036) :
    returnEntry.toState s 6380 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | exact hr.symm | rfl
  · exact hp.symm

theorem hash_return_entry (s : MachineState) (answer : BitVec 256) :
    returnEntry.toState (writeHash (frame.res.toState s) answer) 6380 =
      writeHash (frame.res.toState s) answer := by
  apply return_entry_eq <;> rfl

theorem returned_steps (s : MachineState) (answer : BitVec 256) :
    Steps ShrincsMachine.signImage (writeHash (frame.res.toState s) answer)
      24 24 (returned s answer) := by
  have h := return_steps (writeHash (frame.res.toState s) answer)
  rw [hash_return_entry] at h
  exact h

theorem execute_compression (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel+802) (entry.toState s 4988) = (do
      let answer ← OracleSpec.query (spec := HashSpec) (hashInput (frame.res.toState s))
      (fun r : Execution => r.charge 1701 3) <$>
        execute ShrincsMachine.signImage fuel (returned s answer)) := by
  rw [show fuel+802 = (fuel+24)+778 by omega, execute_hash]
  congr 1
  funext answer
  rw [(returned_steps s answer).execute, Functor.map_map]
  simp only [charge_charge]

theorem returned_pc (s : MachineState) (answer : BitVec 256) :
    (returned s answer).pc = 6392 := rfl

theorem returned_stack (s : MachineState) (answer : BitVec 256) :
    (returned s answer).getReg .x2 = 16776128 := rfl

end ShrincsGolfCandidate.ShrincsSignForsRootCompression
#print axioms ShrincsGolfCandidate.ShrincsSignForsRootCompression.execute_compression
