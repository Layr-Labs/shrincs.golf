import ShrincsGolfCandidate.ShrincsWotsCompressExecution

/-! Call from WOTS endpoint compression to the nine-level authentication path. -/
namespace ShrincsGolfCandidate.ShrincsXmssAuthCall
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def entry : SymState := { SymState.init with regs := RegFile.init.set .x2 (.c 16776288) }
shrincs_block callAuth := pathRun {} ShrincsMachine.verifyImage 5096 20 4768 entry
theorem call_steps (s : MachineState) :
    Steps ShrincsMachine.verifyImage (entry.toState s 4768) 9 9 (callAuth.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.verifyImage 5096 s _ _ _ _ callAuth
    (by simp [callAuth.res, Oblig.holds])).1

theorem arguments (s : MachineState) :
    (callAuth.res.toState s).pc = 5096 ∧
    (callAuth.res.toState s).getReg .x1 = 4804 ∧
    (callAuth.res.toState s).getReg .x13 = 9 ∧
    (callAuth.res.toState s).getReg .x12 = s.getReg .x27+560 ∧
    (callAuth.res.toState s).getReg .x14 = s.getReg .x9 ∧
    (callAuth.res.toState s).getReg .x15 = s.getReg .x18 ∧
    (callAuth.res.toState s).getReg .x16 = s.getReg .x8 ∧
    (callAuth.res.toState s).getReg .x17 = 2 ∧
    (callAuth.res.toState s).getReg .x7 = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem entry_eq (s : MachineState) (hp : s.pc = 4768) (hsp : s.getReg .x2 = 16776288) :
    entry.toState s 4768 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

end ShrincsGolfCandidate.ShrincsXmssAuthCall
#print axioms ShrincsGolfCandidate.ShrincsXmssAuthCall.call_steps
