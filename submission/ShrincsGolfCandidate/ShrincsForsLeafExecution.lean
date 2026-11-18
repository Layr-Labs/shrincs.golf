import ShrincsGolfCandidate.ShrincsForsLeafHelperReturn

/-! Execution from each FORS loop iteration through the leaf-hash return. -/
namespace ShrincsGolfCandidate.ShrincsForsLeafExecution
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem helper_entry (s : MachineState) (hp : s.pc = 6908)
    (hsp : s.getReg .x2 = 16776288) (hr : s.getReg .x1 = 4976)
    (ha : s.getReg .x10 = 16776344) (hn : s.getReg .x12 = 16) :
    ShrincsForsLeafHelper.entry.toState s 6908 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> simp_all [ShrincsForsLeafHelper.entry, SymState.toState, SymState.init,
      RegFile.init, RegFile.get, RegFile.set, E.eval, MachineState.getReg]
  · exact hp.symm

def called (s : MachineState) (i : Fin 10) : MachineState :=
  (ShrincsForsLeafCall.result i).toState s

theorem call_entry (s : MachineState) (i : Fin 10) :
    ShrincsForsLeafHelper.entry.toState (called s i) 6908 = called s i := by
  have h := ShrincsForsLeafCall.arguments s i
  have hsp : (called s i).getReg .x2 = 16776288 := by fin_cases i <;> rfl
  exact helper_entry _ h.1 hsp h.2.1 h.2.2.1 h.2.2.2.2

theorem call_bounds (s : MachineState) (i : Fin 10) :
    ((called s i).getReg .x11).toNat ≤ 5984 ∧
    ((called s i).getReg .x11).toNat % 8 = 0 := by
  have h := (ShrincsForsLeafCall.arguments s i).2.2.2.1
  change (called s i).getReg .x11 = _ at h
  rw [h]
  fin_cases i <;> decide

/-- Includes call setup, the HASH instruction, and the helper's return. -/
theorem execute_leaf (s : MachineState) (i : Fin 10) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel+805)
      ((ShrincsForsLeafCall.entry i).toState s 4920) = (do
        let answer ← OracleSpec.query (spec := HashSpec)
          (ShrincsForsLeafHelperFrame.leafQuery (called s i))
        (fun r : Execution => r.charge 1104 1) <$>
          execute ShrincsMachine.verifyImage fuel
            (ShrincsForsLeafHelperReturn.returned (called s i) answer)) := by
  have h := ShrincsForsLeafHelperReturn.execute_helper (called s i)
    (call_bounds s i).1 (call_bounds s i).2 fuel
  rw [call_entry] at h
  rw [show fuel+805 = (fuel+791)+14 by omega, (ShrincsForsLeafCall.call_steps s i).execute]
  change (fun r : Execution => r.charge 14 0) <$>
    execute ShrincsMachine.verifyImage (fuel+791) (called s i) = _
  rw [h]
  simp only [map_bind, Functor.map_map, charge_charge]

end ShrincsGolfCandidate.ShrincsForsLeafExecution
#print axioms ShrincsGolfCandidate.ShrincsForsLeafExecution.execute_leaf
