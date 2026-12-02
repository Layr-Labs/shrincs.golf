import ShrincsGolfCandidate.ShrincsLegacyKeygenCompressFrame
import ShrincsGolfCandidate.ShrincsLegacyKeygenImage


/-! The first eight words of the key-generation WOTS compression request. -/
namespace ShrincsGolfCandidate.ShrincsLegacyKeygenCompressWords0
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsLegacyKeygenCompressHelper ShrincsLegacyKeygenCompressFrame
open ShrincsKeygenCompressFrame (low32 high32 packedAddress payload compressQuery)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem word0 (s : MachineState) :
    (frame.res.toState s).getMem 16769352#64 =
      (compressQuery s).2.extractLsb' 0 64 := by
  calc
    _ = (frameExpr ⟨0, by decide⟩).eval s := frame_word_expr s ⟨0, by decide⟩
    _ = (compressQuery s).2.extractLsb' 0 64 := by
      dsimp only [compressQuery, payload, ShrincsOracleWire.encode, ShrincsOracleWire.blocks,
        packedAddress, low32, high32]
      norm_num [frameExpr, ShrincsLegacyKeygenCompressFrame.word0.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
        StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
      all_goals
        simp only [extractByte, extractWord32, replaceByte, replaceWord32]
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
        interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem word1 (s : MachineState) :
    (frame.res.toState s).getMem 16769360#64 =
      (compressQuery s).2.extractLsb' 64 64 := by
  calc
    _ = (frameExpr ⟨1, by decide⟩).eval s := frame_word_expr s ⟨1, by decide⟩
    _ = (compressQuery s).2.extractLsb' 64 64 := by
      dsimp only [compressQuery, payload, ShrincsOracleWire.encode, ShrincsOracleWire.blocks,
        packedAddress, low32, high32]
      norm_num [frameExpr, ShrincsLegacyKeygenCompressFrame.word1.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
        StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
      all_goals
        simp only [extractByte, extractWord32, replaceByte, replaceWord32]
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
        interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem word2 (s : MachineState) :
    (frame.res.toState s).getMem 16769368#64 =
      (compressQuery s).2.extractLsb' 128 64 := by
  calc
    _ = (frameExpr ⟨2, by decide⟩).eval s := frame_word_expr s ⟨2, by decide⟩
    _ = (compressQuery s).2.extractLsb' 128 64 := by
      dsimp only [compressQuery, payload, ShrincsOracleWire.encode, ShrincsOracleWire.blocks,
        packedAddress, low32, high32]
      norm_num [frameExpr, ShrincsLegacyKeygenCompressFrame.word2.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
        StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
      all_goals
        simp only [extractByte, extractWord32, replaceByte, replaceWord32]
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
        interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem word3 (s : MachineState) :
    (frame.res.toState s).getMem 16769376#64 =
      (compressQuery s).2.extractLsb' 192 64 := by
  calc
    _ = (frameExpr ⟨3, by decide⟩).eval s := frame_word_expr s ⟨3, by decide⟩
    _ = (compressQuery s).2.extractLsb' 192 64 := by
      dsimp only [compressQuery, payload, ShrincsOracleWire.encode, ShrincsOracleWire.blocks,
        packedAddress, low32, high32]
      norm_num [frameExpr, ShrincsLegacyKeygenCompressFrame.word3.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
        StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
      all_goals
        simp only [extractByte, extractWord32, replaceByte, replaceWord32]
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
        interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem word4 (s : MachineState) :
    (frame.res.toState s).getMem 16769384#64 =
      (compressQuery s).2.extractLsb' 256 64 := by
  calc
    _ = (frameExpr ⟨4, by decide⟩).eval s := frame_word_expr s ⟨4, by decide⟩
    _ = (compressQuery s).2.extractLsb' 256 64 := by
      dsimp only [compressQuery, payload, ShrincsOracleWire.encode, ShrincsOracleWire.blocks,
        packedAddress, low32, high32]
      norm_num [frameExpr, ShrincsLegacyKeygenCompressFrame.word4.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
        StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
      all_goals
        simp only [extractByte, extractWord32, replaceByte, replaceWord32]
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
        interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem word5 (s : MachineState) :
    (frame.res.toState s).getMem 16769392#64 =
      (compressQuery s).2.extractLsb' 320 64 := by
  calc
    _ = (frameExpr ⟨5, by decide⟩).eval s := frame_word_expr s ⟨5, by decide⟩
    _ = (compressQuery s).2.extractLsb' 320 64 := by
      dsimp only [compressQuery, payload, ShrincsOracleWire.encode, ShrincsOracleWire.blocks,
        packedAddress, low32, high32]
      norm_num [frameExpr, ShrincsLegacyKeygenCompressFrame.word5.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
        StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
      all_goals
        simp only [extractByte, extractWord32, replaceByte, replaceWord32]
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
        interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem word6 (s : MachineState) :
    (frame.res.toState s).getMem 16769400#64 =
      (compressQuery s).2.extractLsb' 384 64 := by
  calc
    _ = (frameExpr ⟨6, by decide⟩).eval s := frame_word_expr s ⟨6, by decide⟩
    _ = (compressQuery s).2.extractLsb' 384 64 := by
      dsimp only [compressQuery, payload, ShrincsOracleWire.encode, ShrincsOracleWire.blocks,
        packedAddress, low32, high32]
      norm_num [frameExpr, ShrincsLegacyKeygenCompressFrame.word6.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
        StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
      all_goals
        simp only [extractByte, extractWord32, replaceByte, replaceWord32]
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
        interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem word7 (s : MachineState) :
    (frame.res.toState s).getMem 16769408#64 =
      (compressQuery s).2.extractLsb' 448 64 := by
  calc
    _ = (frameExpr ⟨7, by decide⟩).eval s := frame_word_expr s ⟨7, by decide⟩
    _ = (compressQuery s).2.extractLsb' 448 64 := by
      dsimp only [compressQuery, payload, ShrincsOracleWire.encode, ShrincsOracleWire.blocks,
        packedAddress, low32, high32]
      norm_num [frameExpr, ShrincsLegacyKeygenCompressFrame.word7.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
        StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
      all_goals
        simp only [extractByte, extractWord32, replaceByte, replaceWord32]
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
        interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

end ShrincsGolfCandidate.ShrincsLegacyKeygenCompressWords0
#print axioms ShrincsGolfCandidate.ShrincsLegacyKeygenCompressWords0.word7
