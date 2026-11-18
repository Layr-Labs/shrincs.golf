import ShrincsGolfCandidate.ShrincsForsTreeExecution

/-! Complete FORS tree iteration, including storing its root and loop control. -/
namespace ShrincsGolfCandidate.ShrincsForsTreeAdvance
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp
open ShrincsForsTreeExecution ShrincsForsAuthExit
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

def returned (hash : Hash) (s : MachineState) (i : Fin 10) : MachineState :=
  epilogue.res.toState (trace hash s i).state

def next (hash : Hash) (s : MachineState) (i : Fin 10) : MachineState :=
  ShrincsForsStoreAdvance.advanced (returned hash s i)

theorem returned_pc (hash : Hash) (s : MachineState) (i : Fin 10) :
    (returned hash s i).pc = 5012 :=
  ShrincsForsAuthCaller.caller_pc hash (start hash s i) (256+224*i.val)
    (start_pointer hash s i) rfl

theorem returned_register (hash : Hash) (s : MachineState) (i : Fin 10) (r : Fin 13) :
    (returned hash s i).getReg (savedReg r) = (start hash s i).getReg (savedReg r) :=
  ShrincsForsAuthCaller.caller_registers hash (start hash s i) (256+224*i.val)
    (start_pointer hash s i) r

theorem returned_pointer (hash : Hash) (s : MachineState) (i : Fin 10) :
    (returned hash s i).getReg .x22 = s.getReg .x22 := by
  have h := returned_register hash s i ⟨5, by decide⟩
  change (returned hash s i).getReg .x22 = (start hash s i).getReg .x22 at h
  rw [h]
  fin_cases i <;> rfl

theorem execute_iteration (hash : Hash) (s : MachineState) (i : Fin 10)
    (hp : s.getReg .x22 = BitVec.ofNat 64 (16776431+16*i.val)) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+15139)
      ((ShrincsForsLeafCall.entry i).toState s 4920)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+14248-(trace hash s i).steps) (next hash s i))).charge
        ((trace hash s i).cycles+1190) 14 := by
  rw [show fuel+15139 = (fuel+35)+15104 by omega, execute_tree]
  have ht := (tree_bounds hash s i).1
  have hf : fuel+35+14248-(trace hash s i).steps =
      (fuel+14248-(trace hash s i).steps)+35 := by omega
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
    (fuel+35+14248-(trace hash s i).steps) (returned hash s i))).charge
    ((trace hash s i).cycles+1155) 14 = _
  rw [hf, ShrincsForsStoreAdvance.execute_store_advance (returned hash s i)
    (returned_pc hash s i) i ((returned_pointer hash s i).trans hp), evalWithAnswerFn_map,
    charge_charge]
  rw [show (trace hash s i).cycles+1155+35 = (trace hash s i).cycles+1190 by omega]
  rfl

theorem iteration_bounds (hash : Hash) (s : MachineState) (i : Fin 10) :
    (trace hash s i).steps+891 ≤ 15139 ∧
    (trace hash s i).cycles+1190 ≤ 19325 := by
  have h := tree_bounds hash s i
  exact ⟨by omega, by omega⟩

theorem returned_counter (hash : Hash) (s : MachineState) (i : Fin 10) :
    (returned hash s i).getReg .x21 = BitVec.ofNat 64 (4*i.val) := by
  have h := returned_register hash s i ⟨6, by decide⟩
  change (returned hash s i).getReg .x21 = (start hash s i).getReg .x21 at h
  rw [h]
  fin_cases i <;> rfl

theorem returned_limit (hash : Hash) (s : MachineState) (i : Fin 10) :
    (returned hash s i).getReg .x26 = s.getReg .x26 := by
  have h := returned_register hash s i ⟨1, by decide⟩
  change (returned hash s i).getReg .x26 = (start hash s i).getReg .x26 at h
  rw [h]
  fin_cases i <;> rfl

theorem next_pc (hash : Hash) (s : MachineState) (i : Fin 10)
    (hend : s.getReg .x26 = 40) :
    (next hash s i).pc = if i.val = 9 then 5152 else 4920 :=
  ShrincsForsStoreAdvance.next_pc (returned hash s i) i (returned_counter hash s i)
    ((returned_limit hash s i).trans hend)

private theorem advanced_memory (s : MachineState) (addr : Word) :
    (ShrincsForsStoreAdvance.advanced s).getMem addr =
      (ShrincsForsStoreAdvance.stored s).getMem addr := rfl

theorem next_root (hash : Hash) (s : MachineState) (i : Fin 10)
    (hp : s.getReg .x22 = BitVec.ofNat 64 (16776431+16*i.val)) :
    (next hash s i).getMem (BitVec.ofNat 64 (16776424+16*i.val+8)) ++
      (next hash s i).getMem (BitVec.ofNat 64 (16776424+16*i.val)) =
        ShrincsForsAuthStep.currentNode (returned hash s i) := by
  unfold next
  rw [advanced_memory, advanced_memory]
  exact ShrincsForsStoreAdvance.stored_node (returned hash s i) i
    ((returned_pointer hash s i).trans hp)

end ShrincsGolfCandidate.ShrincsForsTreeAdvance
#print axioms ShrincsGolfCandidate.ShrincsForsTreeAdvance.execute_iteration

#print axioms ShrincsGolfCandidate.ShrincsForsTreeAdvance.next_pc
#print axioms ShrincsGolfCandidate.ShrincsForsTreeAdvance.next_root
