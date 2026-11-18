import ShrincsGolfCandidate.ShrincsWotsChainReturn

/-! Store the returned chain node, increment its digit, and continue or exit. -/
namespace ShrincsGolfCandidate.ShrincsWotsChainAdvance
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def entry (i : Fin 15) : SymState :=
  let regs := (RegFile.init.set .x2 (.c 16776288)).set .x24 (.c 15)
  { SymState.init with regs := regs.set .x20 (.c (BitVec.ofNat 64 i.val)) }
def nextPc (i : Fin 15) : Word := if i.val = 14 then 5456 else 5624
shrincs_block firstAdvance := pathRun {} ShrincsMachine.verifyImage 5624 6 5668 (entry 0)
def result (i : Fin 15) : Result :=
  (pathRun {} ShrincsMachine.verifyImage (nextPc i) 6 5668 (entry i)).getD firstAdvance.res

theorem computed (i : Fin 15) :
    pathRun {} ShrincsMachine.verifyImage (nextPc i) 6 5668 (entry i) = some (result i) := by
  fin_cases i <;> rfl

theorem advance_steps (s : MachineState) (i : Fin 15) :
    Steps ShrincsMachine.verifyImage ((entry i).toState s 5668)
      (if i.val = 14 then 5 else 4) (if i.val = 14 then 5 else 4) ((result i).toState s) := by
  have ho : (result i).obligs s := by fin_cases i <;> exact True.intro
  have h := (pathRun_sound {} ShrincsMachine.verifyImage (nextPc i) s _ _ _ _
    (computed i) ((Oblig.all_iff s _).mp ho)).1
  have hn : (result i).steps = (if i.val = 14 then 5 else 4) ∧
      (result i).cycles = (if i.val = 14 then 5 else 4) := by
    fin_cases i <;> exact ⟨rfl, rfl⟩
  rw [hn.1, hn.2] at h
  exact h

theorem next_digit (s : MachineState) (i : Fin 15) :
    ((result i).toState s).getReg .x20 = BitVec.ofNat 64 (i.val+1) := by
  fin_cases i <;> rfl

theorem next_pc (s : MachineState) (i : Fin 15) :
    ((result i).toState s).pc = nextPc i := by
  fin_cases i <;> rfl

theorem stored_node (s : MachineState) (i : Fin 15) :
    ((result i).toState s).getMem 16777096#64 = s.getReg .x10 ∧
    ((result i).toState s).getMem 16777104#64 = s.getReg .x11 := by
  fin_cases i <;> exact ⟨rfl, rfl⟩

end ShrincsGolfCandidate.ShrincsWotsChainAdvance
#print axioms ShrincsGolfCandidate.ShrincsWotsChainAdvance.advance_steps
