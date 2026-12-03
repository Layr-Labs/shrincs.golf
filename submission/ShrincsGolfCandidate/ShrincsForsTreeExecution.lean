import ShrincsGolfCandidate.ShrincsForsLeafPreserved

/-! Leaf hashing and thirteen authentication levels for one FORS tree. -/
namespace ShrincsGolfCandidate.ShrincsForsTreeExecution
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp
open ShrincsForsLeafPreserved ShrincsForsAuthCost ShrincsForsAuthExit
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

def leafAnswer (hash : Hash) (s : MachineState) (i : Fin 8) : BitVec 256 :=
  evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec)
    (ShrincsForsLeafHelperFrame.leafQuery (ShrincsForsLeafExecution.called s i)))

def start (hash : Hash) (s : MachineState) (i : Fin 8) : MachineState :=
  authStart s i (leafAnswer hash s i)

def trace (hash : Hash) (s : MachineState) (i : Fin 8) : Trace :=
  evalWithAnswerFn hash (walk 16 (ShrincsForsAuthSetup.setup.res.toState (start hash s i)))

theorem start_pointer (hash : Hash) (s : MachineState) (i : Fin 8) :
    (start hash s i).getReg .x12 = BitVec.ofNat 64 (256+272*i.val) := by
  change (ShrincsForsLeafHelperReturn.returned (ShrincsForsLeafExecution.called s i)
    (leafAnswer hash s i)).getReg .x18 + 16 = _
  rw [returned_pointer, called_pointer]
  fin_cases i <;> rfl

theorem execute_tree (hash : Hash) (s : MachineState) (i : Fin 8) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+17740)
      ((ShrincsForsLeafCall.entry i).toState s 4500)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+17536-(trace hash s i).steps)
        (epilogue.res.toState (trace hash s i).state))).charge
        ((trace hash s i).cycles+503) 17 := by
  rw [show fuel+17740 = (fuel+17559)+181 by omega, execute_to_auth]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map]
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+17559)
    (start hash s i))).charge 480 1 = _
  have hb : 256+272*i.val+256 ≤ 6000 := by have hi := i.isLt; omega
  have ha : (256+272*i.val) % 8 = 0 := by fin_cases i <;> decide
  rw [ShrincsForsAuthRoutine.execute_routine hash fuel (256+272*i.val)
    (start hash s i) rfl rfl rfl (start_pointer hash s i) hb ha]
  change ((evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
    (fuel+17536-(trace hash s i).steps)
    (epilogue.res.toState (trace hash s i).state))).charge
    ((trace hash s i).cycles+23) 16).charge 480 1 = _
  rw [charge_charge]
  rw [show 480 + ((trace hash s i).cycles + 23) =
    (trace hash s i).cycles + 503 by omega]

theorem tree_bounds (hash : Hash) (s : MachineState) (i : Fin 8) :
    (trace hash s i).steps+225 ≤ 17761 ∧
    (trace hash s i).cycles+524 ≤ 22844 := by
  have h := thirteen_bounds hash (ShrincsForsAuthSetup.setup.res.toState (start hash s i))
  change (trace hash s i).steps ≤ 17536 ∧ (trace hash s i).cycles ≤ 22320 at h
  exact ⟨by omega, by omega⟩

end ShrincsGolfCandidate.ShrincsForsTreeExecution
#print axioms ShrincsGolfCandidate.ShrincsForsTreeExecution.execute_tree
#print axioms ShrincsGolfCandidate.ShrincsForsTreeExecution.tree_bounds
