import ShrincsGolfCandidate.ShrincsForsAuthSetup

/-! Both compiled child-order branches of the authentication loop. -/
namespace ShrincsGolfCandidate.ShrincsForsAuthOrder
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384

shrincs_block choose := symRun {} [0xf6080ce3] 5492 1

theorem choose_steps (s : MachineState) (hp : s.pc = 5492) :
    Steps ShrincsMachine.verifyImage s 1 1 (choose.res.toState s) := by
  apply symRun_sound choose
    (show CodeAt ShrincsMachine.verifyImage 5492 [0xf6080ce3] from by unfold CodeAt; decide) s hp
  simp [Result.obligs, choose.res, Oblig.all]

theorem choose_pc (s : MachineState) :
    (choose.res.toState s).pc = if s.getReg .x16 = 0 then 5356 else 5496 := by
  simp [choose.res, Result.toState, SymState.toState, E.eval, CmpOp.eval]

def entry : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c 16776000) }

shrincs_block evenOrder := pathRun {} ShrincsMachine.verifyImage 5372 50 5356 entry
shrincs_block oddOrder := pathRun {} ShrincsMachine.verifyImage 5372 50 5496 entry

theorem even_steps (s : MachineState) :
    Steps ShrincsMachine.verifyImage (entry.toState s 5356) 4 4 (evenOrder.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.verifyImage 5372 s _ _ _ _
    evenOrder (by simp [evenOrder.res, Oblig.holds])).1

theorem odd_steps (s : MachineState) :
    Steps ShrincsMachine.verifyImage (entry.toState s 5496) 5 5 (oddOrder.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.verifyImage 5372 s _ _ _ _
    oddOrder (by simp [oddOrder.res, Oblig.holds])).1

end ShrincsGolfCandidate.ShrincsForsAuthOrder

#print axioms ShrincsGolfCandidate.ShrincsForsAuthOrder.choose_steps
#print axioms ShrincsGolfCandidate.ShrincsForsAuthOrder.even_steps
#print axioms ShrincsGolfCandidate.ShrincsForsAuthOrder.odd_steps


