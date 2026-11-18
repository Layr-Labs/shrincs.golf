import ShrincsGolfCandidate.ShrincsForsLeafHelperHash

/-! The generic leaf HASH returns its low 128 answer bits to the FORS loop. -/
namespace ShrincsGolfCandidate.ShrincsForsLeafHelperReturn
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsVerifyHashReturn
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def afterHash (s : MachineState) (a : BitVec 256) : MachineState :=
  writeHash (ShrincsForsLeafHelper.frame.res.toState s) a

def returned (s : MachineState) (a : BitVec 256) : MachineState :=
  returnNode.res.toState (afterHash s a)

theorem after_entry (s : MachineState) (a : BitVec 256) :
    entry.toState (afterHash s a) 7368 = afterHash s a := by
  apply entry_eq <;> rfl

theorem hash_words (s : MachineState) (a : BitVec 256) (i : Fin 2) :
    (afterHash s a).getMem (BitVec.ofNat 64 (16775608 + 8*i.val)) =
      a.extractLsb' (64*i.val) 64 := by
  change ((((ShrincsForsLeafHelper.frame.res.toState s).setMem 16775608#64
    (a.extractLsb' 0 64)).setMem 16775616#64 (a.extractLsb' 64 64)).setMem
    16775624#64 (a.extractLsb' 128 64) |>.setMem
    16775632#64 (a.extractLsb' 192 64)).getMem _ = _
  fin_cases i <;>
    norm_num only [Nat.reduceMul, Nat.reduceAdd] <;>
    simp (disch := decide) only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne]

theorem returned_node (s : MachineState) (a : BitVec 256) :
    (returned s a).getReg .x11 ++ (returned s a).getReg .x10 = a.extractLsb' 0 128 := by
  unfold returned
  rw [high_result, low_result]
  have h0 : (afterHash s a).getMem 16775608#64 = a.extractLsb' 0 64 := hash_words s a ⟨0, by decide⟩
  have h1 : (afterHash s a).getMem 16775616#64 = a.extractLsb' 64 64 := hash_words s a ⟨1, by decide⟩
  rw [h0, h1, BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]

shrincs_expr savedTreeExpr :=
  ((readMem {} ⟨none, 16776280⟩ ShrincsForsLeafHelper.frame.res.st.mem).getD (.c 0, [])).1

theorem returned_tree (s : MachineState) (a : BitVec 256) :
    (returned s a).getReg .x8 = s.getReg .x8 := by
  unfold returned
  rw [saved_tree]
  have hc : readMem {} ⟨none, 16776280⟩ ShrincsForsLeafHelper.frame.res.st.mem =
      some (.reg .x8, []) := congrArg (fun e => some (e, ([] : List Oblig))) savedTreeExpr
  have h := Result.toState_getMem_of_read ShrincsForsLeafHelper.frame.res s hc
    (by simp [Oblig.all])
  change (ShrincsForsLeafHelper.frame.res.toState s).getMem 16776280#64 = s.getReg .x8 at h
  change ((((ShrincsForsLeafHelper.frame.res.toState s).setMem 16775608#64
    (a.extractLsb' 0 64)).setMem 16775616#64 (a.extractLsb' 64 64)).setMem
    16775624#64 (a.extractLsb' 128 64) |>.setMem
    16775632#64 (a.extractLsb' 192 64)).getMem 16776280#64 = _
  simpa (disch := decide) only [MachineState.getMem_setMem_ne] using h

/-- Exact continuation after the leaf HASH, with no constraints on its answer. -/
theorem execute_return (s : MachineState) (a : BitVec 256) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel + 210) (afterHash s a) =
      (fun r : Execution => r.charge 210 0) <$>
        execute ShrincsMachine.verifyImage fuel (returned s a) := by
  have h := (return_steps (afterHash s a)).execute fuel
  rw [after_entry] at h
  exact h


theorem execute_helper (s : MachineState)
    (hbound : (s.getReg .x11).toNat ≤ 5984) (halign : (s.getReg .x11).toNat % 8 = 0)
    (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel+791) (ShrincsForsLeafHelper.entry.toState s 6908) = (do
      let answer ← OracleSpec.query (spec := HashSpec) (ShrincsForsLeafHelperFrame.leafQuery s)
      (fun r : Execution => r.charge 1090 1) <$>
        execute ShrincsMachine.verifyImage fuel (returned s answer)) := by
  rw [show fuel+791 = (fuel+210)+581 by omega,
    ShrincsForsLeafHelperHash.execute_leaf s hbound halign (fuel+210)]
  change (do
    let answer ← OracleSpec.query (spec := HashSpec) (ShrincsForsLeafHelperFrame.leafQuery s)
    (fun r : Execution => r.charge 880 1) <$>
      execute ShrincsMachine.verifyImage (fuel+210) (afterHash s answer) : OracleComp HashSpec Execution) = _
  simp only [execute_return, Functor.map_map, charge_charge]

end ShrincsGolfCandidate.ShrincsForsLeafHelperReturn
#print axioms ShrincsGolfCandidate.ShrincsForsLeafHelperReturn.execute_helper
#print axioms ShrincsGolfCandidate.ShrincsForsLeafHelperReturn.returned_node
