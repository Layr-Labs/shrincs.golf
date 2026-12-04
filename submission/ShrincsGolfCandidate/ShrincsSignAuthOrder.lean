import ShrincsGolfCandidate.ShrincsSignAuthSetup

/-! Both compiled child-order branches of the authentication loop. -/
namespace ShrincsGolfCandidate.ShrincsSignAuthOrder
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384

shrincs_block choose := symRun {} [0xf6080ae3] 7344 1

theorem choose_steps (s : MachineState) (hp : s.pc = 7344) :
    Steps ShrincsMachine.signImage s 1 1 (choose.res.toState s) := by
  apply symRun_sound choose
    (show CodeAt ShrincsMachine.signImage 7344 [0xf6080ae3] from by unfold CodeAt; decide) s hp
  simp [Result.obligs, choose.res, Oblig.all]

theorem choose_pc (s : MachineState) :
    (choose.res.toState s).pc = if s.getReg .x16 = 0 then 7204 else 7348 := by
  simp [choose.res, Result.toState, SymState.toState, E.eval, CmpOp.eval]

def entry : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c 16775840) }

shrincs_block evenOrder := pathRun {} ShrincsMachine.signImage 7220 50 7204 entry
shrincs_block oddOrder := pathRun {} ShrincsMachine.signImage 7220 50 7348 entry

theorem even_steps (s : MachineState) :
    Steps ShrincsMachine.signImage (entry.toState s 7204) 4 4 (evenOrder.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.signImage 7220 s _ _ _ _
    evenOrder (by simp [evenOrder.res, Oblig.holds])).1

theorem odd_steps (s : MachineState) :
    Steps ShrincsMachine.signImage (entry.toState s 7348) 5 5 (oddOrder.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.signImage 7220 s _ _ _ _
    oddOrder (by simp [oddOrder.res, Oblig.holds])).1

end ShrincsGolfCandidate.ShrincsSignAuthOrder

#print axioms ShrincsGolfCandidate.ShrincsSignAuthOrder.choose_steps
#print axioms ShrincsGolfCandidate.ShrincsSignAuthOrder.even_steps
#print axioms ShrincsGolfCandidate.ShrincsSignAuthOrder.odd_steps


