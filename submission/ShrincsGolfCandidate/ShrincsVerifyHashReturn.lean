import ShrincsGolfCandidate.ShrincsFirstForsQuery

/-!
# Return from the first FORS leaf hash

The verifier's hash helper copies the full response and returns its low 128
bits in a0/a1. Its stack pointer and saved tree register are restored before
continuing with the authentication path.
-/
namespace ShrincsGolfCandidate.ShrincsVerifyHashReturn
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def entry : SymState :=
  { SymState.init with regs := (RegFile.init.set .x2 (.c 16774976)).set .x1 (.c 4976) }

shrincs_block returnNode := pathRun {} ShrincsMachine.verifyImage 4976 300 7368 entry

theorem return_steps (s : MachineState) :
    Steps ShrincsMachine.verifyImage (entry.toState s 7368) 210 210 (returnNode.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.verifyImage 4976 s _ _ _ _
    returnNode (by simp [returnNode.res, Oblig.holds])).1

shrincs_expr lowExpr := returnNode.res.st.regs.get .x10
shrincs_expr highExpr := returnNode.res.st.regs.get .x11

theorem low_result (s : MachineState) :
    (returnNode.res.toState s).getReg .x10 = s.getMem 16775608#64 := by
  change (returnNode.res.st.regs.get .x10).eval s = _
  rw [lowExpr]
  norm_num [lowExpr.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  simp only [extractByte, replaceByte]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases j <;> simp

theorem high_result (s : MachineState) :
    (returnNode.res.toState s).getReg .x11 = s.getMem 16775616#64 := by
  change (returnNode.res.st.regs.get .x11).eval s = _
  rw [highExpr]
  norm_num [highExpr.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  simp only [extractByte, replaceByte]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases j <;> simp

theorem return_pc (s : MachineState) : (returnNode.res.toState s).pc = 4976 := rfl
theorem return_sp (s : MachineState) : (returnNode.res.toState s).getReg .x2 = 16776288 := rfl
theorem saved_tree (s : MachineState) :
    (returnNode.res.toState s).getReg .x8 = s.getMem 16776280#64 := rfl

theorem entry_eq (s : MachineState) (hp : s.pc = 7368)
    (hsp : s.getReg .x2 = 16774976) (hr : s.getReg .x1 = 4976) :
    entry.toState s 7368 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> simp_all [entry, SymState.toState, SymState.init,
      RegFile.init, RegFile.get, RegFile.set, E.eval, MachineState.getReg]
  · exact hp.symm

def afterHash (s : MachineState) (a : BitVec 256) : MachineState :=
  writeHash (ShrincsVerifyForsLeafFrame.firstLeaf.res.toState s) a

def returned (s : MachineState) (a : BitVec 256) : MachineState :=
  returnNode.res.toState (afterHash s a)

theorem after_entry (s : MachineState) (a : BitVec 256) :
    entry.toState (afterHash s a) 7368 = afterHash s a := by
  apply entry_eq <;> rfl

theorem hash_words (s : MachineState) (a : BitVec 256) (i : Fin 2) :
    (afterHash s a).getMem (BitVec.ofNat 64 (16775608 + 8*i.val)) =
      a.extractLsb' (64*i.val) 64 := by
  change ((((ShrincsVerifyForsLeafFrame.firstLeaf.res.toState s).setMem 16775608#64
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
  ((readMem {} ⟨none, 16776280⟩ ShrincsVerifyForsLeafFrame.firstLeaf.res.st.mem).getD (.c 0, [])).1

theorem returned_tree (s : MachineState) (a : BitVec 256) :
    (returned s a).getReg .x8 = s.getReg .x8 := by
  unfold returned
  rw [saved_tree]
  have hc : readMem {} ⟨none, 16776280⟩ ShrincsVerifyForsLeafFrame.firstLeaf.res.st.mem =
      some (.reg .x8, []) := congrArg (fun e => some (e, ([] : List Oblig))) savedTreeExpr
  have h := Result.toState_getMem_of_read ShrincsVerifyForsLeafFrame.firstLeaf.res s hc
    (by simp [Oblig.all])
  change (ShrincsVerifyForsLeafFrame.firstLeaf.res.toState s).getMem 16776280#64 = s.getReg .x8 at h
  change ((((ShrincsVerifyForsLeafFrame.firstLeaf.res.toState s).setMem 16775608#64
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

/-- The complete prefix through the first leaf hash and its return. -/
theorem execute_prefix (message : Message) (pk : PublicKey) (sig : Bytes 5776) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel + 3604)
      (ShrincsLoadedInputs.loaded message pk sig) = (do
      let digest ← OracleSpec.query (spec := HashSpec)
        (ShrincsRawOracle.request (.publicHash (.hmsg
          (ShrincsCompact.signatureWire.symm sig).randomness ShrincsMachine.publicSeed
          (ShrincsBytes.unpack pk) (ShrincsBytes.unpack message).toList)))
      let answer ← OracleSpec.query (spec := HashSpec) (ShrincsFirstForsQuery.firstQuery sig digest)
      (fun r : Execution => r.charge 4532 3) <$>
        execute ShrincsMachine.verifyImage fuel
          (returned (ShrincsForsLeafContext.decoded
            (ShrincsLoadedInputs.loaded message pk sig) digest) answer)) := by
  rw [show fuel + 3604 = (fuel + 210) + 3394 by omega,
    ShrincsFirstForsQuery.execute_prefix]
  change (do
    let digest ← OracleSpec.query (spec := HashSpec) _
    let answer ← OracleSpec.query (spec := HashSpec) _
    (fun r : Execution => r.charge 4322 3) <$>
      execute ShrincsMachine.verifyImage (fuel + 210)
        (afterHash (ShrincsForsLeafContext.decoded
          (ShrincsLoadedInputs.loaded message pk sig) digest) answer) :
      OracleComp HashSpec Execution) = _
  simp only [execute_return, Functor.map_map, charge_charge]

end ShrincsGolfCandidate.ShrincsVerifyHashReturn

#print axioms ShrincsGolfCandidate.ShrincsVerifyHashReturn.execute_return
#print axioms ShrincsGolfCandidate.ShrincsVerifyHashReturn.returned_node
#print axioms ShrincsGolfCandidate.ShrincsVerifyHashReturn.returned_tree

#print axioms ShrincsGolfCandidate.ShrincsVerifyHashReturn.execute_prefix
