import ShrincsGolfCandidate.ShrincsXmssAuthExecution

/-! Update the hypertree address and move to the next layer or final comparison. -/
namespace ShrincsGolfCandidate.ShrincsLayerAdvance
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def entry (i : Fin 5) : SymState :=
  { SymState.init with regs := (RegFile.init.set .x2 (.c 16776288)).set .x18 (.c (BitVec.ofNat 64 i.val)) }
def nextPc (i : Fin 5) : Word := if i.val = 4 then 5688 else 5348
shrincs_block firstAdvance := pathRun {} ShrincsMachine.verifyImage 5348 10 5316 (entry 0)
def result (i : Fin 5) : Result :=
  (pathRun {} ShrincsMachine.verifyImage (nextPc i) 10 5316 (entry i)).getD firstAdvance.res

theorem computed (i : Fin 5) :
    pathRun {} ShrincsMachine.verifyImage (nextPc i) 10 5316 (entry i) = some (result i) := by
  fin_cases i <;> rfl

theorem advance_steps (s : MachineState) (i : Fin 5) :
    Steps ShrincsMachine.verifyImage ((entry i).toState s 5316) 8 8 ((result i).toState s) := by
  have ho : (result i).obligs s := by fin_cases i <;> exact True.intro
  have h := (pathRun_sound {} ShrincsMachine.verifyImage (nextPc i) s _ _ _ _
    (computed i) ((Oblig.all_iff s _).mp ho)).1
  have hn : (result i).steps = 8 ∧ (result i).cycles = 8 := by
    fin_cases i <;> exact ⟨rfl, rfl⟩
  rw [hn.1, hn.2] at h
  exact h

theorem next_pc (s : MachineState) (i : Fin 5) :
    ((result i).toState s).pc = nextPc i := by fin_cases i <;> rfl

theorem next_layer (s : MachineState) (i : Fin 5) :
    ((result i).toState s).getReg .x18 = BitVec.ofNat 64 (i.val+1) := by fin_cases i <;> rfl

theorem next_address (s : MachineState) (i : Fin 5) :
    ((result i).toState s).getReg .x9 = s.getReg .x8 &&& 511 ∧
    ((result i).toState s).getReg .x8 = s.getReg .x8 >>> 9 ∧
    ((result i).toState s).getReg .x16 = s.getMem 16776296#64+704 ∧
    ((result i).toState s).getReg .x15 = 16776377 := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl, rfl⟩

end ShrincsGolfCandidate.ShrincsLayerAdvance
#print axioms ShrincsGolfCandidate.ShrincsLayerAdvance.advance_steps
