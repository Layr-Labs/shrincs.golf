import ShrincsGolfCandidate.ShrincsKeygenChainPreserved
import ShrincsGolfCandidate.ShrincsWotsEndpoint

/-! Store a WOTS endpoint and advance the outer chain counter. -/
namespace ShrincsGolfCandidate.ShrincsKeygenEndpoint
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

open ShrincsWotsEndpoint (storedExpr storedExpr_eval)

def entry (i : Fin 35) : SymState :=
  let regs := (RegFile.init.set .x21 (.c 16770040)).set .x22 (.c 35)
  { SymState.init with regs := regs.set .x9 (.c (BitVec.ofNat 64 i.val)) }
def nextPc (i : Fin 35) : Word := if i.val = 34 then 4488 else 4340
shrincs_block firstStore := pathRun {} ShrincsMachine.keygenImage 4340 100 4464 (entry 0)
def result (i : Fin 35) : Result :=
  (pathRun {} ShrincsMachine.keygenImage (nextPc i) 100 4464 (entry i)).getD firstStore.res

theorem computed (i : Fin 35) :
    pathRun {} ShrincsMachine.keygenImage (nextPc i) 100 4464 (entry i) = some (result i) := by
  fin_cases i <;> rfl

theorem store_steps (s : MachineState) (i : Fin 35) :
    Steps ShrincsMachine.keygenImage ((entry i).toState s 4464) 6 6 ((result i).toState s) := by
  have ho : (result i).obligs s := by fin_cases i <;> exact True.intro
  have h := (pathRun_sound {} ShrincsMachine.keygenImage (nextPc i) s _ _ _ _
    (computed i) ((Oblig.all_iff s _).mp ho)).1
  have hn : (result i).steps = 6 ∧ (result i).cycles = 6 := by
    fin_cases i <;> exact ⟨rfl, rfl⟩
  rw [hn.1, hn.2] at h
  exact h

theorem next_counter (s : MachineState) (i : Fin 35) :
    ((result i).toState s).getReg .x9 = BitVec.ofNat 64 (i.val+1) := by
  fin_cases i <;> rfl

theorem next_pc (s : MachineState) (i : Fin 35) :
    ((result i).toState s).pc = nextPc i := by fin_cases i <;> rfl

theorem read_low (i : Fin 35) :
    readMem {} ⟨none, BitVec.ofNat 64 (16770040+16*i.val)⟩ (result i).st.mem =
      some (.reg .x10, []) := by fin_cases i <;> rfl

theorem read_high (i : Fin 35) :
    readMem {} ⟨none, BitVec.ofNat 64 (16770048+16*i.val)⟩ (result i).st.mem =
      some (.reg .x11, []) := by fin_cases i <;> rfl

theorem stored_low (s : MachineState) (i : Fin 35) :
    ((result i).toState s).getMem (BitVec.ofNat 64 (16770040+16*i.val)) = s.getReg .x10 := by
  have h := Result.toState_getMem_of_read (result i) s (read_low i) (by simp [Oblig.all])
  exact h

theorem stored_high (s : MachineState) (i : Fin 35) :
    ((result i).toState s).getMem (BitVec.ofNat 64 (16770048+16*i.val)) = s.getReg .x11 := by
  have h := Result.toState_getMem_of_read (result i) s (read_high i) (by simp [Oblig.all])
  exact h

end ShrincsGolfCandidate.ShrincsKeygenEndpoint
#print axioms ShrincsGolfCandidate.ShrincsKeygenEndpoint.store_steps
#print axioms ShrincsGolfCandidate.ShrincsKeygenEndpoint.stored_low
#print axioms ShrincsGolfCandidate.ShrincsKeygenEndpoint.stored_high
