import ShrincsGolfCandidate.ShrincsWotsCompressExecution

/-! Stack setup and loop initialization for the nine-level XMSS path. -/
namespace ShrincsGolfCandidate.ShrincsXmssAuthSetup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384

def entry : SymState :=
  { SymState.init with regs := (RegFile.init.set .x2 (.c 16776288)).set .x13 (.c 9) }

shrincs_block setup := pathRun {} ShrincsMachine.verifyImage 6352 40 6000 entry

theorem setup_steps (s : MachineState) :
    Steps ShrincsMachine.verifyImage (entry.toState s 6000) 27 27 (setup.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.verifyImage 6352 s _ _ _ _
    setup (by simp [setup.res, Oblig.holds])).1

/-- The loop starts at height one, with all nine levels remaining. -/
theorem loop_registers (s : MachineState) :
    let t := setup.res.toState s
    t.pc = 6352 ∧ t.getReg .x2 = 16776000 ∧
    t.getReg .x22 = 9 ∧ t.getReg .x23 = 1 ∧ t.getReg .x24 = 4294967296 ∧
    t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x11 = s.getReg .x11 ∧
    t.getReg .x14 = s.getReg .x14 := by
  repeat' constructor

/-- The stack retains the authentication pointer and address fields. -/
theorem saved_arguments (s : MachineState) :
    (setup.res.toState s).getMem 16776008#64 = s.getReg .x12 ∧
    (setup.res.toState s).getMem 16776016#64 = s.getReg .x15 ∧
    (setup.res.toState s).getMem 16776024#64 = s.getReg .x16 ∧
    (setup.res.toState s).getMem 16776032#64 = s.getReg .x17 ∧
    (setup.res.toState s).getMem 16776040#64 = s.getReg .x7 := by
  repeat' constructor

theorem entry_eq (s : MachineState) (hp : s.pc = 6000)
    (hsp : s.getReg .x2 = 16776288) (hl : s.getReg .x13 = 9) :
    entry.toState s 6000 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> simp_all [entry, SymState.toState, SymState.init,
      RegFile.init, RegFile.get, RegFile.set, E.eval, MachineState.getReg]
  · exact hp.symm

theorem execute_setup (s : MachineState) (hp : s.pc = 6000)
    (hsp : s.getReg .x2 = 16776288) (hl : s.getReg .x13 = 9) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel + 27) s =
      (fun r : Execution => r.charge 27 0) <$>
        execute ShrincsMachine.verifyImage fuel (setup.res.toState s) := by
  have h := (setup_steps s).execute fuel
  rw [entry_eq s hp hsp hl] at h
  exact h

end ShrincsGolfCandidate.ShrincsXmssAuthSetup
#print axioms ShrincsGolfCandidate.ShrincsXmssAuthSetup.execute_setup
