import ShrincsGolfCandidate.ShrincsLegacyKeygenPairFrame
import ShrincsGolfCandidate.ShrincsLegacyKeygenShiftedWord
import ShrincsGolfCandidate.ShrincsLegacyKeygenImage

/-! Byte contents of the compiled key-generation parent-hash buffer. -/
namespace ShrincsGolfCandidate.ShrincsLegacyKeygenPairWords
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsLegacyKeygenPairFrame
open ShrincsKeygenPairFrame (low32 high32 packedAddress payload baseQuery pairQuery)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem word0 (s : MachineState) :
    (baseExpr ⟨0, by decide⟩).eval s = (baseQuery s).2.extractLsb' 0 64 := by
  dsimp only [baseQuery, payload, packedAddress, low32, high32,
    ShrincsOracleWire.encode, ShrincsOracleWire.blocks]
  norm_num [baseExpr, word0_0.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem word1 (s : MachineState) :
    (baseExpr ⟨1, by decide⟩).eval s = (baseQuery s).2.extractLsb' 64 64 := by
  dsimp only [baseQuery, payload, packedAddress, low32, high32,
    ShrincsOracleWire.encode, ShrincsOracleWire.blocks]
  norm_num [baseExpr, word0_1.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem word2 (s : MachineState) :
    (baseExpr ⟨2, by decide⟩).eval s = (baseQuery s).2.extractLsb' 128 64 := by
  dsimp only [baseQuery, payload, packedAddress, low32, high32,
    ShrincsOracleWire.encode, ShrincsOracleWire.blocks]
  norm_num [baseExpr, word0_2.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem word3 (s : MachineState) :
    (baseExpr ⟨3, by decide⟩).eval s = (baseQuery s).2.extractLsb' 192 64 := by
  dsimp only [baseQuery, payload, packedAddress, low32, high32,
    ShrincsOracleWire.encode, ShrincsOracleWire.blocks]
  norm_num [baseExpr, word0_3.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem word4 (s : MachineState) :
    (baseExpr ⟨4, by decide⟩).eval s = (baseQuery s).2.extractLsb' 256 64 := by
  have he : baseExpr ⟨4, by decide⟩ = ShrincsLegacyKeygenShiftedWord.shiftedWord
      16770104#64 16769480#64 16769488#64 16770760#64 16770768#64 := rfl
  rw [he, ShrincsLegacyKeygenShiftedWord.shiftedWord_eval]
  dsimp only [baseQuery, payload, packedAddress, low32, high32,
    ShrincsOracleWire.encode, ShrincsOracleWire.blocks]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem word5 (s : MachineState) :
    (baseExpr ⟨5, by decide⟩).eval s = (baseQuery s).2.extractLsb' 320 64 := by
  have he : baseExpr ⟨5, by decide⟩ = ShrincsLegacyKeygenShiftedWord.shiftedWord
      16770112#64 16769488#64 16769496#64 16770768#64 16770776#64 := rfl
  rw [he, ShrincsLegacyKeygenShiftedWord.shiftedWord_eval]
  dsimp only [baseQuery, payload, packedAddress, low32, high32,
    ShrincsOracleWire.encode, ShrincsOracleWire.blocks]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem word6 (s : MachineState) :
    (baseExpr ⟨6, by decide⟩).eval s = (baseQuery s).2.extractLsb' 384 64 := by
  have he : baseExpr ⟨6, by decide⟩ = ShrincsLegacyKeygenShiftedWord.shiftedWord
      16770120#64 16769496#64 16769504#64 16770776#64 16770784#64 := rfl
  rw [he, ShrincsLegacyKeygenShiftedWord.shiftedWord_eval]
  dsimp only [baseQuery, payload, packedAddress, low32, high32,
    ShrincsOracleWire.encode, ShrincsOracleWire.blocks]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem word7 (s : MachineState) :
    (baseExpr ⟨7, by decide⟩).eval s = (baseQuery s).2.extractLsb' 448 64 := by
  have he : baseExpr ⟨7, by decide⟩ = ShrincsLegacyKeygenShiftedWord.tailWord
      16770128#64 16769504#64 16770784#64 := rfl
  rw [he, ShrincsLegacyKeygenShiftedWord.tailWord_eval]
  dsimp only [baseQuery, payload, packedAddress, low32, high32,
    ShrincsOracleWire.encode, ShrincsOracleWire.blocks]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem base_word (s : MachineState) (i : Fin 8) :
    (baseExpr i).eval s = (baseQuery s).2.extractLsb' (64*i.val) 64 := by
  fin_cases i
  · exact word0 s
  · exact word1 s
  · exact word2 s
  · exact word3 s
  · exact word4 s
  · exact word5 s
  · exact word6 s
  · exact word7 s
end ShrincsGolfCandidate.ShrincsLegacyKeygenPairWords
#print axioms ShrincsGolfCandidate.ShrincsLegacyKeygenPairWords.base_word
