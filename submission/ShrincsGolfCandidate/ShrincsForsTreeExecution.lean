import ShrincsGolfCandidate.ShrincsForsLeafPreserved

/-! Leaf hashing and thirteen authentication levels for one FORS tree. -/
namespace ShrincsGolfCandidate.ShrincsForsTreeExecution
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp
open ShrincsForsLeafPreserved ShrincsForsAuthCost ShrincsForsAuthExit
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

def leafAnswer (hash : Hash) (s : MachineState) (i : Fin 10) : BitVec 256 :=
  evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec)
    (ShrincsForsLeafHelperFrame.leafQuery (ShrincsForsLeafExecution.called s i)))

def start (hash : Hash) (s : MachineState) (i : Fin 10) : MachineState :=
  authStart s i (leafAnswer hash s i)

def trace (hash : Hash) (s : MachineState) (i : Fin 10) : Trace :=
  evalWithAnswerFn hash (walk 13 (ShrincsForsAuthSetup.setup.res.toState (start hash s i)))

theorem start_pointer (hash : Hash) (s : MachineState) (i : Fin 10) :
    (start hash s i).getReg .x12 = BitVec.ofNat 64 (256+224*i.val) := by
  change (ShrincsForsLeafHelperReturn.returned (ShrincsForsLeafExecution.called s i)
    (leafAnswer hash s i)).getReg .x18 + 16 = _
  rw [returned_pointer, called_pointer]
  fin_cases i <;> rfl

theorem execute_tree (hash : Hash) (s : MachineState) (i : Fin 10) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+15104)
      ((ShrincsForsLeafCall.entry i).toState s 4920)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+14248-(trace hash s i).steps)
        (epilogue.res.toState (trace hash s i).state))).charge
        ((trace hash s i).cycles+1155) 14 := by
  rw [show fuel+15104 = (fuel+14290)+814 by omega, execute_to_auth]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map]
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+14290)
    (start hash s i))).charge 1113 1 = _
  have hb : 256+224*i.val+208 ≤ 6000 := by have hi := i.isLt; omega
  have ha : (256+224*i.val) % 8 = 0 := by fin_cases i <;> decide
  rw [ShrincsForsAuthRoutine.execute_routine hash fuel (256+224*i.val)
    (start hash s i) rfl rfl rfl (start_pointer hash s i) hb ha]
  change ((evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
    (fuel+14248-(trace hash s i).steps)
    (epilogue.res.toState (trace hash s i).state))).charge
    ((trace hash s i).cycles+42) 13).charge 1113 1 = _
  rw [charge_charge]
  rw [show 1113 + ((trace hash s i).cycles + 42) =
    (trace hash s i).cycles + 1155 by omega]

theorem tree_bounds (hash : Hash) (s : MachineState) (i : Fin 10) :
    (trace hash s i).steps+856 ≤ 15104 ∧
    (trace hash s i).cycles+1155 ≤ 19290 := by
  have h := thirteen_bounds hash (ShrincsForsAuthSetup.setup.res.toState (start hash s i))
  change (trace hash s i).steps ≤ 14248 ∧ (trace hash s i).cycles ≤ 18135 at h
  exact ⟨by omega, by omega⟩

end ShrincsGolfCandidate.ShrincsForsTreeExecution
#print axioms ShrincsGolfCandidate.ShrincsForsTreeExecution.execute_tree
#print axioms ShrincsGolfCandidate.ShrincsForsTreeExecution.tree_bounds
