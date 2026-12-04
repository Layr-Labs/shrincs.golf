import ShrincsGolfCandidate.ShrincsSignXmssDescent

/-! Preserve the left child node and invoke the right recursive signing XMSS child. -/
namespace ShrincsGolfCandidate.ShrincsSignXmssRightCall
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

-- A single `jal` lands on the `nop` placed in front of the callee, so the block is
-- run over the image itself until the callee's first real instruction.
shrincs_block callRight := pathRun {} ShrincsMachine.signImage 6436 8 6528 SymState.init

theorem call_steps (s : MachineState) (hp : s.pc = 6528) :
    Steps ShrincsMachine.signImage s 8 8 (callRight.res.toState s) := by
  have h := (pathRun_sound {} ShrincsMachine.signImage 6436 s _ _ _ _
    callRight (by simp [callRight.res, Oblig.holds])).1
  have hn : callRight.res.steps = 8 ∧ callRight.res.cycles = 8 := ⟨rfl, rfl⟩
  rw [hn.1, hn.2, ← hp, SymState.init_toState] at h
  exact h

theorem child_arguments (s : MachineState) :
    (callRight.res.toState s).pc = 6436 ∧
    (callRight.res.toState s).getReg .x10 = s.getReg .x18 ∧
    (callRight.res.toState s).getReg .x11 = s.getReg .x9 ∧
    (callRight.res.toState s).getReg .x12 = s.getReg .x20 ∧
    (callRight.res.toState s).getReg .x13 = s.getReg .x21+1 ∧
    (callRight.res.toState s).getReg .x1 = 6556 ∧
    (callRight.res.toState s).getReg .x2 = s.getReg .x2 := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem left_child_saved (s : MachineState) :
    (callRight.res.toState s).getReg .x22 = s.getReg .x10 ∧
    (callRight.res.toState s).getReg .x19 = s.getReg .x11 := ⟨rfl,rfl⟩

theorem memory_preserved (s : MachineState) (addr : Word) :
    (callRight.res.toState s).getMem addr = s.getMem addr := rfl

end ShrincsGolfCandidate.ShrincsSignXmssRightCall
#print axioms ShrincsGolfCandidate.ShrincsSignXmssRightCall.call_steps
