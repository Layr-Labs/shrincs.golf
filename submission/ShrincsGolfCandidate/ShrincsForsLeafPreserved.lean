import ShrincsGolfCandidate.ShrincsForsLeafExecution

/-! Caller registers retained across the FORS leaf helper. -/
namespace ShrincsGolfCandidate.ShrincsForsLeafPreserved
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsLeafHelperReturn
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem returned_leaf (s : MachineState) (a : BitVec 256) :
    (returned s a).getReg .x9 = s.getReg .x9 := rfl

theorem returned_pointer (s : MachineState) (a : BitVec 256) :
    (returned s a).getReg .x18 = s.getReg .x18 := rfl

theorem returned_index (s : MachineState) (a : BitVec 256) :
    (returned s a).getReg .x19 = s.getReg .x19 := rfl

theorem called_tree (s : MachineState) (i : Fin 10) :
    (ShrincsForsLeafExecution.called s i).getReg .x8 = s.getReg .x8 := by
  fin_cases i <;> rfl

theorem called_leaf (s : MachineState) (i : Fin 10) :
    (ShrincsForsLeafExecution.called s i).getReg .x9 = s.getReg .x9 := by
  fin_cases i <;> rfl

theorem called_pointer (s : MachineState) (i : Fin 10) :
    (ShrincsForsLeafExecution.called s i).getReg .x18 = BitVec.ofNat 64 (240+224*i.val) := by
  fin_cases i <;> rfl

/-- Actual arguments passed from the leaf helper to the authentication routine. -/
theorem auth_arguments (s : MachineState) (i : Fin 10) (a : BitVec 256)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 17)
    (ht : s.getReg .x8 = tree.setWidth 64) (hl : s.getReg .x9 = leaf.setWidth 64)
    (hi : ShrincsForsLeafCall.globalIndex s i = index.setWidth 64) :
    ShrincsForsAuthResult.Arguments
      (ShrincsForsAuthEntry.callAuth.res.toState (returned (ShrincsForsLeafExecution.called s i) a))
      (256+224*i.val) tree leaf index := by
  apply ShrincsForsAuthResult.call_arguments
  · rw [returned_pointer, called_pointer]
    fin_cases i <;> rfl
  · rw [returned_tree, called_tree, ht]
  · rw [returned_leaf, called_leaf, hl]
  · rw [returned_index]
    exact (ShrincsForsLeafCall.loaded_index s i).trans hi

def authStart (s : MachineState) (i : Fin 10) (a : BitVec 256) : MachineState :=
  ShrincsForsAuthEntry.callAuth.res.toState (returned (ShrincsForsLeafExecution.called s i) a)

theorem execute_to_auth (s : MachineState) (i : Fin 10) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel+814)
      ((ShrincsForsLeafCall.entry i).toState s 4920) = (do
        let answer ← OracleSpec.query (spec := HashSpec)
          (ShrincsForsLeafHelperFrame.leafQuery (ShrincsForsLeafExecution.called s i))
        (fun r : Execution => r.charge 1113 1) <$>
          execute ShrincsMachine.verifyImage fuel (authStart s i answer)) := by
  rw [show fuel+814 = (fuel+9)+805 by omega,
    ShrincsForsLeafExecution.execute_leaf s i (fuel+9)]
  have hc (a : BitVec 256) := ShrincsForsAuthEntry.execute_call
    (returned (ShrincsForsLeafExecution.called s i) a) rfl fuel
  simp only [hc, Functor.map_map, charge_charge]
  rfl

theorem auth_node (s : MachineState) (i : Fin 10) (a : BitVec 256) :
    ShrincsForsAuthStep.currentNode (authStart s i a) = a.extractLsb' 0 128 :=
  returned_node (ShrincsForsLeafExecution.called s i) a

end ShrincsGolfCandidate.ShrincsForsLeafPreserved
#print axioms ShrincsGolfCandidate.ShrincsForsLeafPreserved.auth_arguments

#print axioms ShrincsGolfCandidate.ShrincsForsLeafPreserved.execute_to_auth
