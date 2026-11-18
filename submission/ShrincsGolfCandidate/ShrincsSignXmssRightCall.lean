import ShrincsGolfCandidate.ShrincsSignXmssDescent

/-! Preserve the left child node and invoke the right recursive signing XMSS child. -/
namespace ShrincsGolfCandidate.ShrincsSignXmssRightCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def code : List (BitVec 32) := ShrincsMachine.signImage.code.drop 1128 |>.take 8
shrincs_block callRight := symRun {} code 8608 8

private theorem code_at : CodeAt ShrincsMachine.signImage 8608 code := by
  unfold CodeAt code
  decide

theorem call_steps (s : MachineState) (hp : s.pc = 8608) :
    Steps ShrincsMachine.signImage s 8 8 (callRight.res.toState s) := by
  apply symRun_sound callRight code_at s hp
  exact True.intro

theorem child_arguments (s : MachineState) :
    (callRight.res.toState s).pc = 8512 ∧
    (callRight.res.toState s).getReg .x10 = s.getReg .x18 ∧
    (callRight.res.toState s).getReg .x11 = s.getReg .x9 ∧
    (callRight.res.toState s).getReg .x12 = s.getReg .x20 ∧
    (callRight.res.toState s).getReg .x13 = s.getReg .x21+1 ∧
    (callRight.res.toState s).getReg .x1 = 8640 ∧
    (callRight.res.toState s).getReg .x2 = s.getReg .x2 := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem left_child_saved (s : MachineState) :
    (callRight.res.toState s).getReg .x22 = s.getReg .x10 ∧
    (callRight.res.toState s).getReg .x19 = s.getReg .x11 := ⟨rfl,rfl⟩

theorem memory_preserved (s : MachineState) (addr : Word) :
    (callRight.res.toState s).getMem addr = s.getMem addr := rfl

end ShrincsGolfCandidate.ShrincsSignXmssRightCall
#print axioms ShrincsGolfCandidate.ShrincsSignXmssRightCall.call_steps
