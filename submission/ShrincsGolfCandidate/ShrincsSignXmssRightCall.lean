import ShrincsGolfCandidate.ShrincsSignXmssDescent

/-! Preserve the left child node and invoke the right recursive signing XMSS child. -/
namespace ShrincsGolfCandidate.ShrincsSignXmssRightCall
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def code : List (BitVec 32) := ShrincsMachine.signImage.code.drop 588 |>.take 7
shrincs_block callRight := pathRun {} ShrincsMachine.signImage 6356 20 6448 SymState.init

private theorem code_at : CodeAt ShrincsMachine.signImage 6448 code := by
  unfold CodeAt code
  decide

theorem call_steps (s : MachineState) (hp : s.pc = 6448) :
    Steps ShrincsMachine.signImage s 8 8 (callRight.res.toState s) := by
  have h := (pathRun_sound {} ShrincsMachine.signImage 6356 s _ _ _ _ callRight
    (by simp [callRight.res, Oblig.holds])).1
  rw [← hp, SymState.init_toState] at h
  exact h

theorem child_arguments (s : MachineState) :
    (callRight.res.toState s).pc = 6356 ∧
    (callRight.res.toState s).getReg .x10 = s.getReg .x18 ∧
    (callRight.res.toState s).getReg .x11 = s.getReg .x9 ∧
    (callRight.res.toState s).getReg .x12 = s.getReg .x20 ∧
    (callRight.res.toState s).getReg .x13 = s.getReg .x21+1 ∧
    (callRight.res.toState s).getReg .x1 = 6476 ∧
    (callRight.res.toState s).getReg .x2 = s.getReg .x2 := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem left_child_saved (s : MachineState) :
    (callRight.res.toState s).getReg .x22 = s.getReg .x10 ∧
    (callRight.res.toState s).getReg .x19 = s.getReg .x11 := ⟨rfl,rfl⟩

theorem memory_preserved (s : MachineState) (addr : Word) :
    (callRight.res.toState s).getMem addr = s.getMem addr := rfl

end ShrincsGolfCandidate.ShrincsSignXmssRightCall
#print axioms ShrincsGolfCandidate.ShrincsSignXmssRightCall.call_steps
