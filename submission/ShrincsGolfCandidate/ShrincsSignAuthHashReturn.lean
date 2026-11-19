import ShrincsGolfCandidate.ShrincsSignAuthHash

/-!
# Return from an authentication-path hash

The signer's hash helper copies the full response and returns its low 128
bits in a0/a1. Its stack pointer and saved tree register are restored before
continuing with the next authentication-path level.
-/
namespace ShrincsGolfCandidate.ShrincsSignAuthHashReturn
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def entry : SymState :=
  { SymState.init with regs := (RegFile.init.set .x2 (.c 16774528)).set .x1 (.c 9632) }

shrincs_block returnNode := pathRun {} ShrincsMachine.signImage 9632 300 8292 entry

theorem return_steps (s : MachineState) :
    Steps ShrincsMachine.signImage (entry.toState s 8292) 210 210 (returnNode.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.signImage 9632 s _ _ _ _
    returnNode (by simp [returnNode.res, Oblig.holds])).1

shrincs_expr lowExpr := returnNode.res.st.regs.get .x10
shrincs_expr highExpr := returnNode.res.st.regs.get .x11

theorem low_result (s : MachineState) :
    (returnNode.res.toState s).getReg .x10 = s.getMem 16775160#64 := by
  change (returnNode.res.st.regs.get .x10).eval s = _
  rw [lowExpr]
  norm_num [lowExpr.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  simp only [extractByte, replaceByte]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases j <;> simp

theorem high_result (s : MachineState) :
    (returnNode.res.toState s).getReg .x11 = s.getMem 16775168#64 := by
  change (returnNode.res.st.regs.get .x11).eval s = _
  rw [highExpr]
  norm_num [highExpr.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  simp only [extractByte, replaceByte]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases j <;> simp

theorem return_pc (s : MachineState) : (returnNode.res.toState s).pc = 9632 := rfl
theorem return_sp (s : MachineState) : (returnNode.res.toState s).getReg .x2 = 16775840 := rfl
theorem saved_tree (s : MachineState) :
    (returnNode.res.toState s).getReg .x8 = s.getMem 16775832#64 := rfl

theorem entry_eq (s : MachineState) (hp : s.pc = 8292)
    (hsp : s.getReg .x2 = 16774528) (hr : s.getReg .x1 = 9632) :
    entry.toState s 8292 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> simp_all [entry, SymState.toState, SymState.init,
      RegFile.init, RegFile.get, RegFile.set, E.eval, MachineState.getReg]
  · exact hp.symm

def afterHash (s : MachineState) (a : BitVec 256) : MachineState :=
  writeHash (ShrincsSignAuthHashFrame.hashFrame.res.toState s) a

def returned (s : MachineState) (a : BitVec 256) : MachineState :=
  returnNode.res.toState (afterHash s a)

theorem after_entry (s : MachineState) (a : BitVec 256) :
    entry.toState (afterHash s a) 8292 = afterHash s a := by
  apply entry_eq <;> rfl

theorem hash_words (s : MachineState) (a : BitVec 256) (i : Fin 2) :
    (afterHash s a).getMem (BitVec.ofNat 64 (16775160 + 8*i.val)) =
      a.extractLsb' (64*i.val) 64 := by
  change ((((ShrincsSignAuthHashFrame.hashFrame.res.toState s).setMem 16775160#64
    (a.extractLsb' 0 64)).setMem 16775168#64 (a.extractLsb' 64 64)).setMem
    16775176#64 (a.extractLsb' 128 64) |>.setMem
    16775184#64 (a.extractLsb' 192 64)).getMem _ = _
  fin_cases i <;>
    norm_num only [Nat.reduceMul, Nat.reduceAdd] <;>
    simp (disch := decide) only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne]

theorem returned_node (s : MachineState) (a : BitVec 256) :
    (returned s a).getReg .x11 ++ (returned s a).getReg .x10 = a.extractLsb' 0 128 := by
  unfold returned
  rw [high_result, low_result]
  have h0 : (afterHash s a).getMem 16775160#64 = a.extractLsb' 0 64 := hash_words s a ⟨0, by decide⟩
  have h1 : (afterHash s a).getMem 16775168#64 = a.extractLsb' 64 64 := hash_words s a ⟨1, by decide⟩
  rw [h0, h1, BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]

shrincs_expr savedTreeExpr :=
  ((readMem {} ⟨none, 16775832⟩ ShrincsSignAuthHashFrame.hashFrame.res.st.mem).getD (.c 0, [])).1

theorem returned_parent (s : MachineState) (a : BitVec 256) :
    (returned s a).getReg .x8 = s.getMem 16775952#64 := by
  unfold returned
  rw [saved_tree]
  have hc : readMem {} ⟨none, 16775832⟩ ShrincsSignAuthHashFrame.hashFrame.res.st.mem =
      some (.ld (.c 16775952), []) := congrArg (fun e => some (e, ([] : List Oblig))) savedTreeExpr
  have h := Result.toState_getMem_of_read ShrincsSignAuthHashFrame.hashFrame.res s hc
    (by simp [Oblig.all])
  change (ShrincsSignAuthHashFrame.hashFrame.res.toState s).getMem 16775832#64 = s.getMem 16775952#64 at h
  change ((((ShrincsSignAuthHashFrame.hashFrame.res.toState s).setMem 16775160#64
    (a.extractLsb' 0 64)).setMem 16775168#64 (a.extractLsb' 64 64)).setMem
    16775176#64 (a.extractLsb' 128 64) |>.setMem
    16775184#64 (a.extractLsb' 192 64)).getMem 16775832#64 = _
  simpa (disch := decide) only [MachineState.getMem_setMem_ne] using h

/-- Exact continuation after the node-pair HASH, with no constraints on its answer. -/
theorem execute_return (s : MachineState) (a : BitVec 256) (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel + 210) (afterHash s a) =
      (fun r : Execution => r.charge 210 0) <$>
        execute ShrincsMachine.signImage fuel (returned s a) := by
  have h := (return_steps (afterHash s a)).execute fuel
  rw [after_entry] at h
  exact h

/-- Complete frame construction, query, and return for an arbitrary hash answer. -/
theorem execute_hash_and_return (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel + 968)
      (ShrincsSignAuthHashFrame.entry.toState s 9564) = (do
      let answer ← OracleSpec.query (spec := HashSpec) (ShrincsSignAuthHashFrame.pairQuery s)
      (fun r : Execution => r.charge 1267 1) <$>
        execute ShrincsMachine.signImage fuel (returned s answer)) := by
  rw [show fuel + 968 = (fuel + 210) + 758 by omega, ShrincsSignAuthHash.execute_pair]
  change (do
    let answer ← OracleSpec.query (spec := HashSpec) _
    (fun r : Execution => r.charge 1057 1) <$>
      execute ShrincsMachine.signImage (fuel + 210) (afterHash s answer) :
      OracleComp HashSpec Execution) = _
  simp only [execute_return, Functor.map_map, charge_charge]

end ShrincsGolfCandidate.ShrincsSignAuthHashReturn

#print axioms ShrincsGolfCandidate.ShrincsSignAuthHashReturn.execute_return
#print axioms ShrincsGolfCandidate.ShrincsSignAuthHashReturn.returned_node
#print axioms ShrincsGolfCandidate.ShrincsSignAuthHashReturn.returned_parent

#print axioms ShrincsGolfCandidate.ShrincsSignAuthHashReturn.execute_hash_and_return
