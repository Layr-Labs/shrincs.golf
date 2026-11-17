import ShrincsGolfCandidate.ShrincsInputEncoding

/-!
# Compiled digest decoding

This section starts immediately after the first HASH response. It copies the
response and decodes the FORS indices and hypertree position. All response bits
remain symbolic.
-/
namespace ShrincsGolfCandidate.ShrincsVerifyDigest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def entry : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c 16776288) }

shrincs_block decodeDigest :=
  pathRun {} ShrincsMachine.verifyImage 4896 3000 4672 entry

theorem decode_steps (s : MachineState) :
    Steps ShrincsMachine.verifyImage (entry.toState s 4672) 1720 1750
      (decodeDigest.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.verifyImage 4896 s _ _ _ _
    decodeDigest (by simp [decodeDigest.res, Oblig.holds])).1

shrincs_expr treeExpr := decodeDigest.res.st.regs.get .x8
shrincs_expr leafExpr := decodeDigest.res.st.regs.get .x9

/-- Big-endian tree bytes 17--21, reduced to the 36-bit tree address. -/
def treeWord (w : Word) : Word :=
  ((w.extractLsb' 8 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 24 8 ++
    w.extractLsb' 32 8 ++ w.extractLsb' 40 8).setWidth 36).setWidth 64

/-- Big-endian leaf bytes 22--23, reduced to the 9-bit leaf address. -/
def leafWord (w : Word) : Word :=
  ((w.extractLsb' 48 8 ++ w.extractLsb' 56 8).setWidth 9).setWidth 64

theorem tree_result (s : MachineState) :
    (decodeDigest.res.toState s).getReg .x8 = treeWord (s.getMem 16776320#64) := by
  change (decodeDigest.res.st.regs.get .x8).eval s = _
  rw [treeExpr]
  norm_num [treeExpr.res, E.eval, BinOp.eval, UnOp.eval, StoreKind.merge,
    LoadKind.fromWord, alignToDword, byteOffset]
  simp only [extractByte, replaceByte, treeWord]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp

theorem leaf_result (s : MachineState) :
    (decodeDigest.res.toState s).getReg .x9 = leafWord (s.getMem 16776320#64) := by
  change (decodeDigest.res.st.regs.get .x9).eval s = _
  rw [leafExpr]
  norm_num [leafExpr.res, E.eval, BinOp.eval, UnOp.eval, StoreKind.merge,
    LoadKind.fromWord, alignToDword, byteOffset]
  simp only [extractByte, replaceByte, leafWord]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp

theorem entry_eq (s : MachineState) (hpc : s.pc = 4672)
    (hsp : s.getReg .x2 = 16776288) : entry.toState s 4672 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> simp_all [entry, SymState.toState, SymState.init,
      RegFile.init, RegFile.get, RegFile.set, E.eval, MachineState.getReg]
  · exact hpc.symm

def afterDigest (s : MachineState) (answer : BitVec 256) : MachineState :=
  writeHash (ShrincsVerifyEntry.prepare.res.toState s) answer

theorem after_entry (s : MachineState) (answer : BitVec 256) :
    entry.toState (afterDigest s answer) 4672 = afterDigest s answer := by
  apply entry_eq <;> rfl

theorem after_word (s : MachineState) (answer : BitVec 256) :
    (afterDigest s answer).getMem 16776320#64 = answer.extractLsb' 128 64 := by
  change ((((ShrincsVerifyEntry.prepare.res.toState s).setMem 16776304#64
    (answer.extractLsb' 0 64)).setMem 16776312#64 (answer.extractLsb' 64 64)).setMem
    16776320#64 (answer.extractLsb' 128 64) |>.setMem
    16776328#64 (answer.extractLsb' 192 64)).getMem 16776320#64 = _
  simp

/-- Exact continuation after the digest syscall, without inspecting the answer. -/
theorem execute_decode (s : MachineState) (answer : BitVec 256) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel + 1720) (afterDigest s answer) =
      (fun r : Execution => r.charge 1750 0) <$>
        execute ShrincsMachine.verifyImage fuel
          (decodeDigest.res.toState (afterDigest s answer)) := by
  have h := (decode_steps (afterDigest s answer)).execute fuel
  rw [after_entry] at h
  exact h

/-- Startup, the specification's H_msg query, and digest decoding compose for
all loaded inputs and all oracle answers. -/
theorem execute_prefix (message : Message) (pk : PublicKey)
    (sig : Bytes 5776) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel + 2793)
      (ShrincsLoadedInputs.loaded message pk sig) = (do
      let answer ← OracleSpec.query (spec := HashSpec)
        (ShrincsRawOracle.request (.publicHash (.hmsg
          (ShrincsCompact.signatureWire.symm sig).randomness ShrincsMachine.publicSeed
          (ShrincsBytes.unpack pk) (ShrincsBytes.unpack message).toList)))
      (fun r : Execution => r.charge 3422 2) <$>
        execute ShrincsMachine.verifyImage fuel
          (decodeDigest.res.toState (afterDigest
            (ShrincsLoadedInputs.loaded message pk sig) answer))) := by
  rw [show fuel + 2793 = (fuel + 1720) + 1073 by omega,
    ShrincsInputEncoding.execute_first_query]
  change (do
    let answer ← OracleSpec.query (spec := HashSpec) _
    (fun r : Execution => r.charge 1672 2) <$>
      execute ShrincsMachine.verifyImage (fuel + 1720)
        (afterDigest (ShrincsLoadedInputs.loaded message pk sig) answer) :
      OracleComp HashSpec Execution) = _
  simp only [execute_decode, Functor.map_map, charge_charge]

end ShrincsGolfCandidate.ShrincsVerifyDigest

#print axioms ShrincsGolfCandidate.ShrincsVerifyDigest.execute_decode
#print axioms ShrincsGolfCandidate.ShrincsVerifyDigest.tree_result
#print axioms ShrincsGolfCandidate.ShrincsVerifyDigest.leaf_result


#print axioms ShrincsGolfCandidate.ShrincsVerifyDigest.execute_prefix
