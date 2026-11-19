import ShrincsGolfCandidate.ShrincsSignEntry

/-! Stack setup and loop initialization for the thirteen-level FORS path. -/
namespace ShrincsGolfCandidate.ShrincsSignAuthSetup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384

def entry : SymState :=
  { SymState.init with regs := (RegFile.init.set .x2 (.c 16776128)).set .x13 (.c 13) }

shrincs_block setup := pathRun {} ShrincsMachine.signImage 9652 40 9296 entry

theorem setup_steps (s : MachineState) :
    Steps ShrincsMachine.signImage (entry.toState s 9296) 27 27 (setup.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.signImage 9652 s _ _ _ _
    setup (by simp [setup.res, Oblig.holds])).1

/-- The loop starts at height one, with all thirteen levels remaining. -/
theorem loop_registers (s : MachineState) :
    let t := setup.res.toState s
    t.pc = 9652 ∧ t.getReg .x2 = 16775840 ∧
    t.getReg .x22 = 13 ∧ t.getReg .x23 = 1 ∧ t.getReg .x24 = 4294967296 ∧
    t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x11 = s.getReg .x11 ∧
    t.getReg .x14 = s.getReg .x14 := by
  repeat' constructor

/-- The stack retains the authentication pointer and address fields. -/
theorem saved_arguments (s : MachineState) :
    (setup.res.toState s).getMem 16775848#64 = s.getReg .x12 ∧
    (setup.res.toState s).getMem 16775856#64 = s.getReg .x15 ∧
    (setup.res.toState s).getMem 16775864#64 = s.getReg .x16 ∧
    (setup.res.toState s).getMem 16775872#64 = s.getReg .x17 ∧
    (setup.res.toState s).getMem 16775880#64 = s.getReg .x7 := by
  repeat' constructor

theorem entry_eq (s : MachineState) (hp : s.pc = 9296)
    (hsp : s.getReg .x2 = 16776128) (hl : s.getReg .x13 = 13) :
    entry.toState s 9296 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> simp_all [entry, SymState.toState, SymState.init,
      RegFile.init, RegFile.get, RegFile.set, E.eval, MachineState.getReg]
  · exact hp.symm

theorem execute_setup (s : MachineState) (hp : s.pc = 9296)
    (hsp : s.getReg .x2 = 16776128) (hl : s.getReg .x13 = 13) (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel + 27) s =
      (fun r : Execution => r.charge 27 0) <$>
        execute ShrincsMachine.signImage fuel (setup.res.toState s) := by
  have h := (setup_steps s).execute fuel
  rw [entry_eq s hp hsp hl] at h
  exact h

end ShrincsGolfCandidate.ShrincsSignAuthSetup

#print axioms ShrincsGolfCandidate.ShrincsSignAuthSetup.loop_registers
#print axioms ShrincsGolfCandidate.ShrincsSignAuthSetup.execute_setup

