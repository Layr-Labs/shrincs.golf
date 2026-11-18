import ShrincsGolfCandidate.ShrincsMachine
import ShrincsGolfCandidate.ShrincsRvTactic

/-! Entry and recursive node dispatch for the compiled key generator. -/
namespace ShrincsGolfCandidate.ShrincsKeygenEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def entry : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c 16777216) }
shrincs_block setup := pathRun {} ShrincsMachine.keygenImage 4272 20 4096 entry

theorem setup_steps (s : MachineState) :
    Steps ShrincsMachine.keygenImage (entry.toState s 4096) 8 8 (setup.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.keygenImage 4272 s _ _ _ _ setup
    (by simp [setup.res, Oblig.holds])).1

theorem setup_arguments (s : MachineState) :
    (setup.res.toState s).getReg .x10 = 9 ∧
    (setup.res.toState s).getReg .x11 = 0 ∧
    (setup.res.toState s).getReg .x2 = 16777200 ∧
    (setup.res.toState s).getReg .x1 = 4136 := ⟨rfl, rfl, rfl, rfl⟩

def nodeEntry (height : Fin 10) : SymState :=
  { SymState.init with regs := (RegFile.init.set .x2
    (.c (BitVec.ofNat 64 (16777200-720*(9-height.val))))).set .x10 (.c (BitVec.ofNat 64 height.val)) }

shrincs_block node0 := pathRun {} ShrincsMachine.keygenImage 4316 20 4272 (nodeEntry ⟨0, by decide⟩)
shrincs_block node1 := pathRun {} ShrincsMachine.keygenImage 4316 20 4272 (nodeEntry ⟨1, by decide⟩)
shrincs_block node2 := pathRun {} ShrincsMachine.keygenImage 4316 20 4272 (nodeEntry ⟨2, by decide⟩)
shrincs_block node3 := pathRun {} ShrincsMachine.keygenImage 4316 20 4272 (nodeEntry ⟨3, by decide⟩)
shrincs_block node4 := pathRun {} ShrincsMachine.keygenImage 4316 20 4272 (nodeEntry ⟨4, by decide⟩)
shrincs_block node5 := pathRun {} ShrincsMachine.keygenImage 4316 20 4272 (nodeEntry ⟨5, by decide⟩)
shrincs_block node6 := pathRun {} ShrincsMachine.keygenImage 4316 20 4272 (nodeEntry ⟨6, by decide⟩)
shrincs_block node7 := pathRun {} ShrincsMachine.keygenImage 4316 20 4272 (nodeEntry ⟨7, by decide⟩)
shrincs_block node8 := pathRun {} ShrincsMachine.keygenImage 4316 20 4272 (nodeEntry ⟨8, by decide⟩)
shrincs_block node9 := pathRun {} ShrincsMachine.keygenImage 4316 20 4272 (nodeEntry ⟨9, by decide⟩)

def prologue (height : Fin 10) : Result :=
  match height.val with
  | 0 => node0.res
  | 1 => node1.res
  | 2 => node2.res
  | 3 => node3.res
  | 4 => node4.res
  | 5 => node5.res
  | 6 => node6.res
  | 7 => node7.res
  | 8 => node8.res
  | _ => node9.res

theorem prologue_steps (s : MachineState) (height : Fin 10) :
    Steps ShrincsMachine.keygenImage ((nodeEntry height).toState s 4272) 11 11
      ((prologue height).toState s) := by
  fin_cases height
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 4316 s _ _ _ _ node0
      (by simp [node0.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 4316 s _ _ _ _ node1
      (by simp [node1.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 4316 s _ _ _ _ node2
      (by simp [node2.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 4316 s _ _ _ _ node3
      (by simp [node3.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 4316 s _ _ _ _ node4
      (by simp [node4.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 4316 s _ _ _ _ node5
      (by simp [node5.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 4316 s _ _ _ _ node6
      (by simp [node6.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 4316 s _ _ _ _ node7
      (by simp [node7.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 4316 s _ _ _ _ node8
      (by simp [node8.res, Oblig.holds])).1
  · exact (pathRun_sound {} ShrincsMachine.keygenImage 4316 s _ _ _ _ node9
      (by simp [node9.res, Oblig.holds])).1

theorem prologue_stack (s : MachineState) (height : Fin 10) :
    ((prologue height).toState s).getReg .x2 =
      BitVec.ofNat 64 (16777200-720*(10-height.val)) := by
  fin_cases height <;> rfl

theorem saved_return (s : MachineState) (height : Fin 10) :
    ((prologue height).toState s).getMem
      (BitVec.ofNat 64 (16777200-720*(9-height.val)-8)) = s.getReg .x1 := by
  fin_cases height <;> rfl

end ShrincsGolfCandidate.ShrincsKeygenEntry
#print axioms ShrincsGolfCandidate.ShrincsKeygenEntry.prologue_steps
#print axioms ShrincsGolfCandidate.ShrincsKeygenEntry.saved_return
