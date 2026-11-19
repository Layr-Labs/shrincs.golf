import ShrincsGolfCandidate.ShrincsSignEntry

/-! Decode WOTS recovery digits for the next hypertree layer. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsRecoveryDecode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def entry : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c 16776128) }
shrincs_block prepare := pathRun {} ShrincsMachine.signImage 7092 1000 6848 entry

theorem prepare_steps (s : MachineState) :
    Steps ShrincsMachine.signImage (entry.toState s 6848) 193 193 (prepare.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.signImage 7092 s _ _ _ _ prepare
    (by simp [prepare.res, Oblig.holds])).1

theorem entry_eq (s : MachineState) (hp : s.pc = 6848) (hsp : s.getReg .x2 = 16776128) :
    entry.toState s 6848 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

theorem execute_prepare (s : MachineState) (hp : s.pc = 6848) (hsp : s.getReg .x2 = 16776128)
    (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel+193) s =
      (fun r : Execution => r.charge 193 0) <$>
        execute ShrincsMachine.signImage fuel (prepare.res.toState s) := by
  have h := (prepare_steps s).execute fuel
  rw [entry_eq s hp hsp] at h
  exact h

end ShrincsGolfCandidate.ShrincsSignWotsRecoveryDecode
#print axioms ShrincsGolfCandidate.ShrincsSignWotsRecoveryDecode.execute_prepare
