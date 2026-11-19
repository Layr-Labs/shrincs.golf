import ShrincsGolfCandidate.ShrincsSignEntry

/-! Decode the message and checksum digits for WOTS signing. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsDecode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def entry : SymState :=
  { SymState.init with regs := (RegFile.init.set .x2 (.c 16776128)).set .x20 (.c 16776457) }
shrincs_block prepare := pathRun {} ShrincsMachine.signImage 6700 1000 6448 entry

theorem prepare_steps (s : MachineState) :
    Steps ShrincsMachine.signImage (entry.toState s 6448) 194 194 (prepare.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.signImage 6700 s _ _ _ _ prepare
    (by simp [prepare.res, Oblig.holds])).1

theorem entry_eq (s : MachineState) (hp : s.pc = 6448) (hsp : s.getReg .x2 = 16776128)
    (hend : s.getReg .x20 = 16776457) : entry.toState s 6448 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | exact hend.symm | rfl
  · exact hp.symm

theorem execute_prepare (s : MachineState) (hp : s.pc = 6448) (hsp : s.getReg .x2 = 16776128)
    (hend : s.getReg .x20 = 16776457) (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel+194) s =
      (fun r : Execution => r.charge 194 0) <$>
        execute ShrincsMachine.signImage fuel (prepare.res.toState s) := by
  have h := (prepare_steps s).execute fuel
  rw [entry_eq s hp hsp hend] at h
  exact h

end ShrincsGolfCandidate.ShrincsSignWotsDecode
#print axioms ShrincsGolfCandidate.ShrincsSignWotsDecode.execute_prepare
