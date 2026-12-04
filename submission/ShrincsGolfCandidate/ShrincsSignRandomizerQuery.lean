import ShrincsGolfCandidate.ShrincsSignRandomizerFrame
import ShrincsGolfCandidate.ShrincsInputEncoding

/-! Exact private randomizer query made by the compiled signer. -/
namespace ShrincsGolfCandidate.ShrincsSignRandomizerQuery
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp OracleSpec
open ShrincsSignRandomizerFrame (prepare)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def key (s : MachineState) : Bytes 16 := s.getMem 152 ++ s.getMem 144

def message (s : MachineState) : Bytes 32 :=
  s.getMem 216 ++ s.getMem 208 ++ s.getMem 200 ++ s.getMem 192

def payload (s : MachineState) : Bytes 64 := message s ++ 0#128 ++ key s

def randomizerQuery (s : MachineState) : Query := ShrincsOracleWire.encode 2 (payload s)

shrincs_expr word0 :=
  ((readMem {} ⟨none, 16776424⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word1 :=
  ((readMem {} ⟨none, 16776432⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word2 :=
  ((readMem {} ⟨none, 16776440⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word3 :=
  ((readMem {} ⟨none, 16776448⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word4 :=
  ((readMem {} ⟨none, 16776456⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word5 :=
  ((readMem {} ⟨none, 16776464⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word6 :=
  ((readMem {} ⟨none, 16776472⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word7 :=
  ((readMem {} ⟨none, 16776480⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word8 :=
  ((readMem {} ⟨none, 16776488⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word9 :=
  ((readMem {} ⟨none, 16776496⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word10 :=
  ((readMem {} ⟨none, 16776504⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word11 :=
  ((readMem {} ⟨none, 16776512⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word12 :=
  ((readMem {} ⟨none, 16776520⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word13 :=
  ((readMem {} ⟨none, 16776528⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word14 :=
  ((readMem {} ⟨none, 16776536⟩ prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr word15 :=
  ((readMem {} ⟨none, 16776544⟩ prepare.res.st.mem).getD (.c 0, [])).1

private def frameExpr (i : Fin 16) : E :=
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
  | _ => word15.res

private theorem frame_read (i : Fin 16) :
    readMem {} ⟨none, BitVec.ofNat 64 (16776424 + 8 * i.val)⟩ prepare.res.st.mem =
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

/-- Every aligned word in the prepared frame has the specified input bits. -/
theorem prepare_word (s : MachineState) (i : Fin 16) :
    (prepare.res.toState s).getMem (BitVec.ofNat 64 (16776424 + 8 * i.val)) =
      (randomizerQuery s).2.extractLsb' (64 * i.val) 64 := by
  have h := Result.toState_getMem_of_read prepare.res s (frame_read i) (by simp [Oblig.all])
  change (prepare.res.toState s).getMem (BitVec.ofNat 64 (16776424 + 8 * i.val)) =
    (frameExpr i).eval s at h
  rw [h]
  dsimp only [randomizerQuery, ShrincsOracleWire.encode, ShrincsOracleWire.blocks, payload, key, message]
  fin_cases i <;>
    norm_num [frameExpr, word0.res, word1.res, word2.res, word3.res, word4.res, word5.res, word6.res, word7.res, word8.res, word9.res, word10.res, word11.res, word12.res, word13.res, word14.res, word15.res,
      E.eval, BinOp.eval, UnOp.eval, StoreKind.merge, LoadKind.fromWord,
      alignToDword, byteOffset] <;>
    try simp only [extractByte, replaceByte, replaceWord32]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp

theorem prepare_query (s : MachineState) : hashInput (prepare.res.toState s) = randomizerQuery s := by
  have words : (prepare.res.toState s).readWords 16776424 16 =
      List.ofFn (fun i : Fin 16 => (randomizerQuery s).2.extractLsb' (64 * i.val) 64) := by
    change [
      (prepare.res.toState s).getMem 16776424#64,
      (prepare.res.toState s).getMem 16776432#64,
      (prepare.res.toState s).getMem 16776440#64,
      (prepare.res.toState s).getMem 16776448#64,
      (prepare.res.toState s).getMem 16776456#64,
      (prepare.res.toState s).getMem 16776464#64,
      (prepare.res.toState s).getMem 16776472#64,
      (prepare.res.toState s).getMem 16776480#64,
      (prepare.res.toState s).getMem 16776488#64,
      (prepare.res.toState s).getMem 16776496#64,
      (prepare.res.toState s).getMem 16776504#64,
      (prepare.res.toState s).getMem 16776512#64,
      (prepare.res.toState s).getMem 16776520#64,
      (prepare.res.toState s).getMem 16776528#64,
      (prepare.res.toState s).getMem 16776536#64,
      (prepare.res.toState s).getMem 16776544#64
    ] = [
      (randomizerQuery s).2.extractLsb' 0 64,
      (randomizerQuery s).2.extractLsb' 64 64,
      (randomizerQuery s).2.extractLsb' 128 64,
      (randomizerQuery s).2.extractLsb' 192 64,
      (randomizerQuery s).2.extractLsb' 256 64,
      (randomizerQuery s).2.extractLsb' 320 64,
      (randomizerQuery s).2.extractLsb' 384 64,
      (randomizerQuery s).2.extractLsb' 448 64,
      (randomizerQuery s).2.extractLsb' 512 64,
      (randomizerQuery s).2.extractLsb' 576 64,
      (randomizerQuery s).2.extractLsb' 640 64,
      (randomizerQuery s).2.extractLsb' 704 64,
      (randomizerQuery s).2.extractLsb' 768 64,
      (randomizerQuery s).2.extractLsb' 832 64,
      (randomizerQuery s).2.extractLsb' 896 64,
      (randomizerQuery s).2.extractLsb' 960 64
    ]
    simp only [List.cons.injEq, and_true]
    exact ⟨prepare_word s ⟨0, by decide⟩, prepare_word s ⟨1, by decide⟩,
      prepare_word s ⟨2, by decide⟩, prepare_word s ⟨3, by decide⟩,
      prepare_word s ⟨4, by decide⟩, prepare_word s ⟨5, by decide⟩,
      prepare_word s ⟨6, by decide⟩, prepare_word s ⟨7, by decide⟩,
      prepare_word s ⟨8, by decide⟩, prepare_word s ⟨9, by decide⟩,
      prepare_word s ⟨10, by decide⟩, prepare_word s ⟨11, by decide⟩,
      prepare_word s ⟨12, by decide⟩, prepare_word s ⟨13, by decide⟩,
      prepare_word s ⟨14, by decide⟩, prepare_word s ⟨15, by decide⟩⟩
  rw [hashInput_eq_words (prepare.res.toState s) 1 rfl (by decide)
    (by change 16776424 % 8 = 0; decide)]
  change queryOfWords 1 ((prepare.res.toState s).readWords 16776424 16) = randomizerQuery s
  rw [words]
  change (⟨1, BitVec.ofNat 1024 (wordsToNat _)⟩ : Query) = randomizerQuery s
  rw [ShrincsVerifyEntry.word_slices]
  rfl


theorem encoded_request (sk : Bytes 16) (msg : Message) :
    ShrincsRawOracle.request (.prfmsg (ShrincsBytes.unpack sk) ShrincsCompact.zeroRandomizer
      (ShrincsBytes.unpack msg).toList) =
      ShrincsOracleWire.encode (n := 64) 2 (msg ++ 0#128 ++ sk) := by
  change ShrincsRawOracle.frame 2
    ((ShrincsBytes.unpack sk).toList ++ ShrincsCompact.zeroRandomizer.toList ++
      (ShrincsBytes.unpack msg).toList) = _
  have hv : (ShrincsBytes.unpack sk).toList ++ ShrincsCompact.zeroRandomizer.toList ++
      (ShrincsBytes.unpack msg).toList =
      (ShrincsBytes.unpack sk ++ ShrincsCompact.zeroRandomizer ++ ShrincsBytes.unpack msg).toList := by
    rw [Vector.toList_append (xs := ShrincsBytes.unpack sk ++ ShrincsCompact.zeroRandomizer),
      Vector.toList_append (xs := ShrincsBytes.unpack sk)]
  rw [hv, ShrincsInputEncoding.frame_vector]
  have hz : ShrincsBytes.pack ShrincsCompact.zeroRandomizer = 0#128 := by decide
  simp only [ShrincsInputEncoding.pack_append, ShrincsBytes.pack_unpack, hz, BitVec.cast_eq]
  apply congrArg (ShrincsOracleWire.encode (n := 64) 2)
  rw [BitVec.append_assoc']
  simp only [BitVec.cast_eq]

theorem query (s : MachineState) : hashInput (prepare.res.toState s) =
    ShrincsRawOracle.request (.prfmsg (ShrincsBytes.unpack (key s)) ShrincsCompact.zeroRandomizer
      (ShrincsBytes.unpack (message s)).toList) := by
  rw [prepare_query, encoded_request]
  rfl

end ShrincsGolfCandidate.ShrincsSignRandomizerQuery
#print axioms ShrincsGolfCandidate.ShrincsSignRandomizerQuery.query
