import ShrincsGolfCandidate.ShrincsForsRootsHelper

/-! Exact raw hash request assembled by the FORS roots helper. -/
namespace ShrincsGolfCandidate.ShrincsForsRootsFrame
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsRootsHelper
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def low32 (w : Word) : Word := (w.setWidth 32).signExtend 64
def high32 (w : Word) : Word := ((w >>> 32).setWidth 32).signExtend 64

def packedAddress (s : MachineState) : Bytes 10 :=
  (high32 (s.getMem 16777088#64) >>> 15).setWidth 8 ++
  (high32 (s.getMem 16777088#64) >>> 7).setWidth 8 ++
  (((s.getMem 16777064#64).setWidth 32).setWidth 64 |||
    (s.getMem 16777072#64 <<< 3) |||
    (low32 (s.getMem 16777080#64) <<< 39) |||
    (high32 (s.getMem 16777080#64) <<< 42) |||
    (low32 (s.getMem 16777088#64) <<< 51) |||
    (high32 (s.getMem 16777088#64) <<< 57))

def rootsQuery (s : MachineState) : Query :=
  ShrincsOracleWire.encode (n := 186) 0
    ((s.getMem 16776576#64 ++ s.getMem 16776568#64 ++ s.getMem 16776560#64 ++ s.getMem 16776552#64 ++ s.getMem 16776544#64 ++ s.getMem 16776536#64 ++ s.getMem 16776528#64 ++ s.getMem 16776520#64 ++ s.getMem 16776512#64 ++ s.getMem 16776504#64 ++ s.getMem 16776496#64 ++ s.getMem 16776488#64 ++ s.getMem 16776480#64 ++ s.getMem 16776472#64 ++ s.getMem 16776464#64 ++ s.getMem 16776456#64 ++ s.getMem 16776448#64 ++ s.getMem 16776440#64 ++ s.getMem 16776432#64 ++ s.getMem 16776424#64) ++ packedAddress s ++
      0x2f2e2d2c2b2a29282726252423222120#128)

shrincs_expr word0 :=
  ((readMem {} ⟨none, 16775640⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word1 :=
  ((readMem {} ⟨none, 16775648⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word2 :=
  ((readMem {} ⟨none, 16775656⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word3 :=
  ((readMem {} ⟨none, 16775664⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word4 :=
  ((readMem {} ⟨none, 16775672⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word5 :=
  ((readMem {} ⟨none, 16775680⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word6 :=
  ((readMem {} ⟨none, 16775688⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word7 :=
  ((readMem {} ⟨none, 16775696⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word8 :=
  ((readMem {} ⟨none, 16775704⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word9 :=
  ((readMem {} ⟨none, 16775712⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word10 :=
  ((readMem {} ⟨none, 16775720⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word11 :=
  ((readMem {} ⟨none, 16775728⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word12 :=
  ((readMem {} ⟨none, 16775736⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word13 :=
  ((readMem {} ⟨none, 16775744⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word14 :=
  ((readMem {} ⟨none, 16775752⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word15 :=
  ((readMem {} ⟨none, 16775760⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word16 :=
  ((readMem {} ⟨none, 16775768⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word17 :=
  ((readMem {} ⟨none, 16775776⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word18 :=
  ((readMem {} ⟨none, 16775784⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word19 :=
  ((readMem {} ⟨none, 16775792⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word20 :=
  ((readMem {} ⟨none, 16775800⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word21 :=
  ((readMem {} ⟨none, 16775808⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word22 :=
  ((readMem {} ⟨none, 16775816⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word23 :=
  ((readMem {} ⟨none, 16775824⟩ frame.res.st.mem).getD (.c 0, [])).1

private def frameExpr (i : Fin 24) : E :=
  match i.val with
  | 0 => word0.res
  | 1 => word1.res
  | 2 => word2.res
  | 3 => word3.res
  | 4 => word4.res
  | 5 => word5.res
  | 6 => word6.res
  | 7 => word7.res
  | 8 => word8.res
  | 9 => word9.res
  | 10 => word10.res
  | 11 => word11.res
  | 12 => word12.res
  | 13 => word13.res
  | 14 => word14.res
  | 15 => word15.res
  | 16 => word16.res
  | 17 => word17.res
  | 18 => word18.res
  | 19 => word19.res
  | 20 => word20.res
  | 21 => word21.res
  | 22 => word22.res
  | _ => word23.res

private theorem frame_read (i : Fin 24) :
    readMem {} ⟨none, BitVec.ofNat 64 (16775640+8*i.val)⟩ frame.res.st.mem =
      some (frameExpr i, []) := by
  fin_cases i <;> first
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word0
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word1
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word2
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word3
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word4
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word5
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word6
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word7
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word8
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word9
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word10
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word11
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word12
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word13
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word14
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word15
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word16
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word17
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word18
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word19
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word20
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word21
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word22
  | exact congrArg (fun e => some (e, ([] : List Oblig))) word23
private theorem word_correct_0 (s : MachineState) :
    (frameExpr ⟨0, by decide⟩).eval s = (rootsQuery s).2.extractLsb' 0 64 := by
  dsimp only [rootsQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks, packedAddress, low32, high32]
  norm_num [frameExpr, word0.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_assoc]

private theorem word_correct_1 (s : MachineState) :
    (frameExpr ⟨1, by decide⟩).eval s = (rootsQuery s).2.extractLsb' 64 64 := by
  dsimp only [rootsQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks, packedAddress, low32, high32]
  norm_num [frameExpr, word1.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_assoc]

private theorem word_correct_2 (s : MachineState) :
    (frameExpr ⟨2, by decide⟩).eval s = (rootsQuery s).2.extractLsb' 128 64 := by
  dsimp only [rootsQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks, packedAddress, low32, high32]
  norm_num [frameExpr, word2.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_assoc]

private theorem word_correct_3 (s : MachineState) :
    (frameExpr ⟨3, by decide⟩).eval s = (rootsQuery s).2.extractLsb' 192 64 := by
  dsimp only [rootsQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks, packedAddress, low32, high32]
  norm_num [frameExpr, word3.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_assoc]

private theorem word_correct_4 (s : MachineState) :
    (frameExpr ⟨4, by decide⟩).eval s = (rootsQuery s).2.extractLsb' 256 64 := by
  dsimp only [rootsQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks, packedAddress, low32, high32]
  norm_num [frameExpr, word4.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_assoc]

private theorem word_correct_5 (s : MachineState) :
    (frameExpr ⟨5, by decide⟩).eval s = (rootsQuery s).2.extractLsb' 320 64 := by
  dsimp only [rootsQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks, packedAddress, low32, high32]
  norm_num [frameExpr, word5.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_assoc]

private theorem word_correct_6 (s : MachineState) :
    (frameExpr ⟨6, by decide⟩).eval s = (rootsQuery s).2.extractLsb' 384 64 := by
  dsimp only [rootsQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks, packedAddress, low32, high32]
  norm_num [frameExpr, word6.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_assoc]

private theorem word_correct_7 (s : MachineState) :
    (frameExpr ⟨7, by decide⟩).eval s = (rootsQuery s).2.extractLsb' 448 64 := by
  dsimp only [rootsQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks, packedAddress, low32, high32]
  norm_num [frameExpr, word7.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_assoc]

private theorem word_correct_8 (s : MachineState) :
    (frameExpr ⟨8, by decide⟩).eval s = (rootsQuery s).2.extractLsb' 512 64 := by
  dsimp only [rootsQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks, packedAddress, low32, high32]
  norm_num [frameExpr, word8.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_assoc]

private theorem word_correct_9 (s : MachineState) :
    (frameExpr ⟨9, by decide⟩).eval s = (rootsQuery s).2.extractLsb' 576 64 := by
  dsimp only [rootsQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks, packedAddress, low32, high32]
  norm_num [frameExpr, word9.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_assoc]

private theorem word_correct_10 (s : MachineState) :
    (frameExpr ⟨10, by decide⟩).eval s = (rootsQuery s).2.extractLsb' 640 64 := by
  dsimp only [rootsQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks, packedAddress, low32, high32]
  norm_num [frameExpr, word10.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_assoc]

private theorem word_correct_11 (s : MachineState) :
    (frameExpr ⟨11, by decide⟩).eval s = (rootsQuery s).2.extractLsb' 704 64 := by
  dsimp only [rootsQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks, packedAddress, low32, high32]
  norm_num [frameExpr, word11.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_assoc]

private theorem word_correct_12 (s : MachineState) :
    (frameExpr ⟨12, by decide⟩).eval s = (rootsQuery s).2.extractLsb' 768 64 := by
  dsimp only [rootsQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks, packedAddress, low32, high32]
  norm_num [frameExpr, word12.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_assoc]

private theorem word_correct_13 (s : MachineState) :
    (frameExpr ⟨13, by decide⟩).eval s = (rootsQuery s).2.extractLsb' 832 64 := by
  dsimp only [rootsQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks, packedAddress, low32, high32]
  norm_num [frameExpr, word13.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_assoc]

private theorem word_correct_14 (s : MachineState) :
    (frameExpr ⟨14, by decide⟩).eval s = (rootsQuery s).2.extractLsb' 896 64 := by
  dsimp only [rootsQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks, packedAddress, low32, high32]
  norm_num [frameExpr, word14.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_assoc]

private theorem word_correct_15 (s : MachineState) :
    (frameExpr ⟨15, by decide⟩).eval s = (rootsQuery s).2.extractLsb' 960 64 := by
  dsimp only [rootsQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks, packedAddress, low32, high32]
  norm_num [frameExpr, word15.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_assoc]

private theorem word_correct_16 (s : MachineState) :
    (frameExpr ⟨16, by decide⟩).eval s = (rootsQuery s).2.extractLsb' 1024 64 := by
  dsimp only [rootsQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks, packedAddress, low32, high32]
  norm_num [frameExpr, word16.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_assoc]

private theorem word_correct_17 (s : MachineState) :
    (frameExpr ⟨17, by decide⟩).eval s = (rootsQuery s).2.extractLsb' 1088 64 := by
  dsimp only [rootsQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks, packedAddress, low32, high32]
  norm_num [frameExpr, word17.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_assoc]

private theorem word_correct_18 (s : MachineState) :
    (frameExpr ⟨18, by decide⟩).eval s = (rootsQuery s).2.extractLsb' 1152 64 := by
  dsimp only [rootsQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks, packedAddress, low32, high32]
  norm_num [frameExpr, word18.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_assoc]

private theorem word_correct_19 (s : MachineState) :
    (frameExpr ⟨19, by decide⟩).eval s = (rootsQuery s).2.extractLsb' 1216 64 := by
  dsimp only [rootsQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks, packedAddress, low32, high32]
  norm_num [frameExpr, word19.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_assoc]

private theorem word_correct_20 (s : MachineState) :
    (frameExpr ⟨20, by decide⟩).eval s = (rootsQuery s).2.extractLsb' 1280 64 := by
  dsimp only [rootsQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks, packedAddress, low32, high32]
  norm_num [frameExpr, word20.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_assoc]

private theorem word_correct_21 (s : MachineState) :
    (frameExpr ⟨21, by decide⟩).eval s = (rootsQuery s).2.extractLsb' 1344 64 := by
  dsimp only [rootsQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks, packedAddress, low32, high32]
  norm_num [frameExpr, word21.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_assoc]

private theorem word_correct_22 (s : MachineState) :
    (frameExpr ⟨22, by decide⟩).eval s = (rootsQuery s).2.extractLsb' 1408 64 := by
  dsimp only [rootsQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks, packedAddress, low32, high32]
  norm_num [frameExpr, word22.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_assoc]

private theorem word_correct_23 (s : MachineState) :
    (frameExpr ⟨23, by decide⟩).eval s = (rootsQuery s).2.extractLsb' 1472 64 := by
  dsimp only [rootsQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks, packedAddress, low32, high32]
  norm_num [frameExpr, word23.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals try simp only [extractByte, extractWord32, replaceByte]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_assoc]

theorem frame_word (s : MachineState) (i : Fin 24) :
    (frame.res.toState s).getMem (BitVec.ofNat 64 (16775640+8*i.val)) =
      (rootsQuery s).2.extractLsb' (64*i.val) 64 := by
  have h := Result.toState_getMem_of_read frame.res s (frame_read i) (by simp [Oblig.all])
  change (frame.res.toState s).getMem (BitVec.ofNat 64 (16775640+8*i.val)) = (frameExpr i).eval s at h
  rw [h]
  fin_cases i
  · exact word_correct_0 s
  · exact word_correct_1 s
  · exact word_correct_2 s
  · exact word_correct_3 s
  · exact word_correct_4 s
  · exact word_correct_5 s
  · exact word_correct_6 s
  · exact word_correct_7 s
  · exact word_correct_8 s
  · exact word_correct_9 s
  · exact word_correct_10 s
  · exact word_correct_11 s
  · exact word_correct_12 s
  · exact word_correct_13 s
  · exact word_correct_14 s
  · exact word_correct_15 s
  · exact word_correct_16 s
  · exact word_correct_17 s
  · exact word_correct_18 s
  · exact word_correct_19 s
  · exact word_correct_20 s
  · exact word_correct_21 s
  · exact word_correct_22 s
  · exact word_correct_23 s

end ShrincsGolfCandidate.ShrincsForsRootsFrame
#print axioms ShrincsGolfCandidate.ShrincsForsRootsFrame.frame_word
