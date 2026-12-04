import ShrincsGolfCandidate.ShrincsForsAuthSelect

/-! The compiled authentication-path hash frame. -/
namespace ShrincsGolfCandidate.ShrincsForsAuthHashFrame
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def entry : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c 16776000) }

shrincs_block hashFrame := pathRun {} ShrincsMachine.verifyImage 0 2000 5144 entry

theorem frame_steps (s : MachineState) :
    Steps ShrincsMachine.verifyImage (entry.toState s 5144) 244 244
      (hashFrame.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.verifyImage 0 s _ _ _ _
    hashFrame (by simp [hashFrame.res, Oblig.holds])).1

def word32 (w : Word) : Word := (w.setWidth 32).signExtend 64

def packedAddress (s : MachineState) : Bytes 10 :=
  (word32 (s.getMem 16776112#64) >>> 15).setWidth 8 ++
  (word32 (s.getMem 16776112#64) >>> 7).setWidth 8 ++
  (((s.getMem 16776120#64).setWidth 32).setWidth 64 ||| (s.getMem 16776128#64 <<< 3) |||
    (word32 (((s.getMem 16776136#64).setWidth 32).setWidth 64) <<< 39) |||
    (word32 ((s.getMem 16776136#64 >>> 32)) <<< 42) |||
    (word32 (s.getReg .x23) <<< 51) ||| (word32 (s.getMem 16776112#64) <<< 57))

def pairQuery (s : MachineState) : Query :=
  ShrincsOracleWire.encode (n := 58) 0
    (ShrincsForsAuthSelect.pairBytes s ++ packedAddress s ++
      0x2f2e2d2c2b2a29282726252423222120#128)

shrincs_expr word0 :=
  ((readMem {} ⟨none, 16775352⟩ hashFrame.res.st.mem).getD (.c 0, [])).1

theorem frame_word0 (s : MachineState) :
    (hashFrame.res.toState s).getMem 16775352#64 = (pairQuery s).2.extractLsb' 0 64 := by
  have h := Result.toState_getMem_of_read hashFrame.res s
    (show readMem {} ⟨none, 16775352⟩ hashFrame.res.st.mem = some (word0.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) word0) (by simp [Oblig.all])
  change (hashFrame.res.toState s).getMem 16775352#64 = word0.res.eval s at h
  rw [h]
  dsimp only [pairQuery, packedAddress, word32, ShrincsForsAuthSelect.pairBytes,
    ShrincsOracleWire.encode, ShrincsOracleWire.blocks]
  norm_num [word0.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

shrincs_expr word1 :=
  ((readMem {} ⟨none, 16775360⟩ hashFrame.res.st.mem).getD (.c 0, [])).1

theorem frame_word1 (s : MachineState) :
    (hashFrame.res.toState s).getMem 16775360#64 = (pairQuery s).2.extractLsb' 64 64 := by
  have h := Result.toState_getMem_of_read hashFrame.res s
    (show readMem {} ⟨none, 16775360⟩ hashFrame.res.st.mem = some (word1.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) word1) (by simp [Oblig.all])
  change (hashFrame.res.toState s).getMem 16775360#64 = word1.res.eval s at h
  rw [h]
  dsimp only [pairQuery, packedAddress, word32, ShrincsForsAuthSelect.pairBytes,
    ShrincsOracleWire.encode, ShrincsOracleWire.blocks]
  norm_num [word1.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

shrincs_expr word2 :=
  ((readMem {} ⟨none, 16775368⟩ hashFrame.res.st.mem).getD (.c 0, [])).1

theorem frame_word2 (s : MachineState) :
    (hashFrame.res.toState s).getMem 16775368#64 = (pairQuery s).2.extractLsb' 128 64 := by
  have h := Result.toState_getMem_of_read hashFrame.res s
    (show readMem {} ⟨none, 16775368⟩ hashFrame.res.st.mem = some (word2.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) word2) (by simp [Oblig.all])
  change (hashFrame.res.toState s).getMem 16775368#64 = word2.res.eval s at h
  rw [h]
  dsimp only [pairQuery, packedAddress, word32, ShrincsForsAuthSelect.pairBytes,
    ShrincsOracleWire.encode, ShrincsOracleWire.blocks]
  norm_num [word2.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

shrincs_expr word3 :=
  ((readMem {} ⟨none, 16775376⟩ hashFrame.res.st.mem).getD (.c 0, [])).1

theorem frame_word3 (s : MachineState) :
    (hashFrame.res.toState s).getMem 16775376#64 = (pairQuery s).2.extractLsb' 192 64 := by
  have h := Result.toState_getMem_of_read hashFrame.res s
    (show readMem {} ⟨none, 16775376⟩ hashFrame.res.st.mem = some (word3.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) word3) (by simp [Oblig.all])
  change (hashFrame.res.toState s).getMem 16775376#64 = word3.res.eval s at h
  rw [h]
  dsimp only [pairQuery, packedAddress, word32, ShrincsForsAuthSelect.pairBytes,
    ShrincsOracleWire.encode, ShrincsOracleWire.blocks]
  norm_num [word3.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

shrincs_expr word4 :=
  ((readMem {} ⟨none, 16775384⟩ hashFrame.res.st.mem).getD (.c 0, [])).1

theorem frame_word4 (s : MachineState) :
    (hashFrame.res.toState s).getMem 16775384#64 = (pairQuery s).2.extractLsb' 256 64 := by
  have h := Result.toState_getMem_of_read hashFrame.res s
    (show readMem {} ⟨none, 16775384⟩ hashFrame.res.st.mem = some (word4.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) word4) (by simp [Oblig.all])
  change (hashFrame.res.toState s).getMem 16775384#64 = word4.res.eval s at h
  rw [h]
  dsimp only [pairQuery, packedAddress, word32, ShrincsForsAuthSelect.pairBytes,
    ShrincsOracleWire.encode, ShrincsOracleWire.blocks]
  norm_num [word4.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

shrincs_expr word5 :=
  ((readMem {} ⟨none, 16775392⟩ hashFrame.res.st.mem).getD (.c 0, [])).1

theorem frame_word5 (s : MachineState) :
    (hashFrame.res.toState s).getMem 16775392#64 = (pairQuery s).2.extractLsb' 320 64 := by
  have h := Result.toState_getMem_of_read hashFrame.res s
    (show readMem {} ⟨none, 16775392⟩ hashFrame.res.st.mem = some (word5.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) word5) (by simp [Oblig.all])
  change (hashFrame.res.toState s).getMem 16775392#64 = word5.res.eval s at h
  rw [h]
  dsimp only [pairQuery, packedAddress, word32, ShrincsForsAuthSelect.pairBytes,
    ShrincsOracleWire.encode, ShrincsOracleWire.blocks]
  norm_num [word5.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

shrincs_expr word6 :=
  ((readMem {} ⟨none, 16775400⟩ hashFrame.res.st.mem).getD (.c 0, [])).1

theorem frame_word6 (s : MachineState) :
    (hashFrame.res.toState s).getMem 16775400#64 = (pairQuery s).2.extractLsb' 384 64 := by
  have h := Result.toState_getMem_of_read hashFrame.res s
    (show readMem {} ⟨none, 16775400⟩ hashFrame.res.st.mem = some (word6.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) word6) (by simp [Oblig.all])
  change (hashFrame.res.toState s).getMem 16775400#64 = word6.res.eval s at h
  rw [h]
  dsimp only [pairQuery, packedAddress, word32, ShrincsForsAuthSelect.pairBytes,
    ShrincsOracleWire.encode, ShrincsOracleWire.blocks]
  norm_num [word6.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

shrincs_expr word7 :=
  ((readMem {} ⟨none, 16775408⟩ hashFrame.res.st.mem).getD (.c 0, [])).1

theorem frame_word7 (s : MachineState) :
    (hashFrame.res.toState s).getMem 16775408#64 = (pairQuery s).2.extractLsb' 448 64 := by
  have h := Result.toState_getMem_of_read hashFrame.res s
    (show readMem {} ⟨none, 16775408⟩ hashFrame.res.st.mem = some (word7.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) word7) (by simp [Oblig.all])
  change (hashFrame.res.toState s).getMem 16775408#64 = word7.res.eval s at h
  rw [h]
  dsimp only [pairQuery, packedAddress, word32, ShrincsForsAuthSelect.pairBytes,
    ShrincsOracleWire.encode, ShrincsOracleWire.blocks]
  norm_num [word7.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

end ShrincsGolfCandidate.ShrincsForsAuthHashFrame

#print axioms ShrincsGolfCandidate.ShrincsForsAuthHashFrame.frame_steps
#print axioms ShrincsGolfCandidate.ShrincsForsAuthHashFrame.frame_word7
