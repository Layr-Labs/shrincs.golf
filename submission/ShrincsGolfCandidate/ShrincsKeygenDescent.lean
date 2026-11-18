import ShrincsGolfCandidate.ShrincsKeygenEntry

/-! The left recursive call decreases the XMSS height and reserves one stack frame. -/
namespace ShrincsGolfCandidate.ShrincsKeygenDescent
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv ShrincsKeygenEntry
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

shrincs_block left1 := pathRun {} ShrincsMachine.keygenImage 4272 20 4316 node1.res.st
shrincs_block left2 := pathRun {} ShrincsMachine.keygenImage 4272 20 4316 node2.res.st
shrincs_block left3 := pathRun {} ShrincsMachine.keygenImage 4272 20 4316 node3.res.st
shrincs_block left4 := pathRun {} ShrincsMachine.keygenImage 4272 20 4316 node4.res.st
shrincs_block left5 := pathRun {} ShrincsMachine.keygenImage 4272 20 4316 node5.res.st
shrincs_block left6 := pathRun {} ShrincsMachine.keygenImage 4272 20 4316 node6.res.st
shrincs_block left7 := pathRun {} ShrincsMachine.keygenImage 4272 20 4316 node7.res.st
shrincs_block left8 := pathRun {} ShrincsMachine.keygenImage 4272 20 4316 node8.res.st
shrincs_block left9 := pathRun {} ShrincsMachine.keygenImage 4272 20 4316 node9.res.st

def left (height : Fin 9) : Result :=
  match height.val with
  | 0 => left1.res
  | 1 => left2.res
  | 2 => left3.res
  | 3 => left4.res
  | 4 => left5.res
  | 5 => left6.res
  | 6 => left7.res
  | 7 => left8.res
  | _ => left9.res

theorem call_steps (s : MachineState) (height : Fin 9) :
    Steps ShrincsMachine.keygenImage ((prologue ⟨height.val+1, by omega⟩).toState s) 8 8
      ((left height).toState s) := by
  fin_cases height
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 4272 s _ _ _ _ left1
      (by simp [left1.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 4272 s _ _ _ _ left2
      (by simp [left2.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 4272 s _ _ _ _ left3
      (by simp [left3.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 4272 s _ _ _ _ left4
      (by simp [left4.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 4272 s _ _ _ _ left5
      (by simp [left5.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 4272 s _ _ _ _ left6
      (by simp [left6.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 4272 s _ _ _ _ left7
      (by simp [left7.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 4272 s _ _ _ _ left8
      (by simp [left8.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 4272 s _ _ _ _ left9
      (by simp [left9.res, Oblig.holds])).1

theorem descent_steps (s : MachineState) (height : Fin 9) :
    Steps ShrincsMachine.keygenImage ((nodeEntry ⟨height.val+1, by omega⟩).toState s 4272) 19 19
      ((left height).toState s) :=
  (prologue_steps s ⟨height.val+1, by omega⟩).trans (call_steps s height)

theorem child_height (s : MachineState) (height : Fin 9) :
    ((left height).toState s).getReg .x10 = BitVec.ofNat 64 height.val := by
  fin_cases height <;> rfl

theorem child_index (s : MachineState) (height : Fin 9) :
    ((left height).toState s).getReg .x11 = ((s.getReg .x11).setWidth 32 <<< 1).signExtend 64 := by
  fin_cases height <;> rfl

theorem child_stack (s : MachineState) (height : Fin 9) :
    ((left height).toState s).getReg .x2 = BitVec.ofNat 64 (16777200-720*(9-height.val)) := by
  fin_cases height <;> rfl

theorem child_return (s : MachineState) (height : Fin 9) :
    ((left height).toState s).getReg .x1 = 4348 := by
  fin_cases height <;> rfl

shrincs_block leaf := pathRun {} ShrincsMachine.keygenImage 4656 2 4316 node0.res.st

theorem leaf_steps (s : MachineState) :
    Steps ShrincsMachine.keygenImage ((nodeEntry ⟨0, by decide⟩).toState s 4272) 12 12
      (leaf.res.toState s) := by
  have h : Steps ShrincsMachine.keygenImage ((prologue ⟨0, by decide⟩).toState s) 1 1
      (leaf.res.toState s) :=
    (pathRun_sound {} ShrincsMachine.keygenImage 4656 s _ _ _ _ leaf
      (by simp [leaf.res, Oblig.holds])).1
  exact (prologue_steps s ⟨0, by decide⟩).trans h

end ShrincsGolfCandidate.ShrincsKeygenDescent
#print axioms ShrincsGolfCandidate.ShrincsKeygenDescent.descent_steps
#print axioms ShrincsGolfCandidate.ShrincsKeygenDescent.leaf_steps
