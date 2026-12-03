import ShrincsGolfCandidate.ShrincsForsAuthMemory

/-! The FORS node-pair payload after sibling loading and serialization. -/
namespace ShrincsGolfCandidate.ShrincsForsAuthPayload
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv ShrincsForsAuthLoad ShrincsForsAuthMemory
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

shrincs_block evenPayload := pathRun { noAlias := true } ShrincsMachine.verifyImage
  5220 50 5204 loadSibling.res.st

shrincs_expr payloadWord0 :=
  ((readMem {} ⟨none, 16776152⟩ evenPayload.res.st.mem).getD (.c 0, [])).1

theorem payload_word0 (s : MachineState) :
    (evenPayload.res.toState s).getMem 16776152#64 = s.getReg .x10 := by
  have h := Result.toState_getMem_of_read evenPayload.res s
    (show readMem {} ⟨none, 16776152⟩ evenPayload.res.st.mem = some (payloadWord0.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) payloadWord0) (by simp [Oblig.all])
  change (evenPayload.res.toState s).getMem 16776152#64 = payloadWord0.res.eval s at h
  rw [h]
  all_goals first
    | rfl
    | (norm_num [payloadWord0.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset, siblingAddress] <;> (try simp only [extractByte, replaceByte]) <;>
        (apply BitVec.eq_of_getLsbD_eq; intro k hk; interval_cases k <;> simp))

shrincs_expr payloadWord1 :=
  ((readMem {} ⟨none, 16776160⟩ evenPayload.res.st.mem).getD (.c 0, [])).1

theorem payload_word1 (s : MachineState) :
    (evenPayload.res.toState s).getMem 16776160#64 = s.getReg .x11 := by
  have h := Result.toState_getMem_of_read evenPayload.res s
    (show readMem {} ⟨none, 16776160⟩ evenPayload.res.st.mem = some (payloadWord1.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) payloadWord1) (by simp [Oblig.all])
  change (evenPayload.res.toState s).getMem 16776160#64 = payloadWord1.res.eval s at h
  rw [h]
  all_goals first
    | rfl
    | (norm_num [payloadWord1.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset, siblingAddress] <;> (try simp only [extractByte, replaceByte]) <;>
        (apply BitVec.eq_of_getLsbD_eq; intro k hk; interval_cases k <;> simp))

shrincs_expr payloadWord2 :=
  ((readMem {} ⟨none, 16776168⟩ evenPayload.res.st.mem).getD (.c 0, [])).1

theorem payload_word2 (s : MachineState) :
    (evenPayload.res.toState s).getMem 16776168#64 = s.getMem (siblingAddress s) := by
  have h := Result.toState_getMem_of_read evenPayload.res s
    (show readMem {} ⟨none, 16776168⟩ evenPayload.res.st.mem = some (payloadWord2.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) payloadWord2) (by simp [Oblig.all])
  change (evenPayload.res.toState s).getMem 16776168#64 = payloadWord2.res.eval s at h
  rw [h]
  all_goals first
    | rfl
    | (norm_num [payloadWord2.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset, siblingAddress] <;> (try simp only [extractByte, replaceByte]) <;>
        (apply BitVec.eq_of_getLsbD_eq; intro k hk; interval_cases k <;> simp))

shrincs_expr payloadWord3 :=
  ((readMem {} ⟨none, 16776176⟩ evenPayload.res.st.mem).getD (.c 0, [])).1

theorem payload_word3 (s : MachineState) :
    (evenPayload.res.toState s).getMem 16776176#64 = s.getMem (siblingAddress s + 8) := by
  have h := Result.toState_getMem_of_read evenPayload.res s
    (show readMem {} ⟨none, 16776176⟩ evenPayload.res.st.mem = some (payloadWord3.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) payloadWord3) (by simp [Oblig.all])
  change (evenPayload.res.toState s).getMem 16776176#64 = payloadWord3.res.eval s at h
  rw [h]
  all_goals first
    | rfl
    | (norm_num [payloadWord3.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset, siblingAddress] <;> (try simp only [extractByte, replaceByte]) <;>
        (apply BitVec.eq_of_getLsbD_eq; intro k hk; interval_cases k <;> simp))

shrincs_block oddPayload := pathRun { noAlias := true } ShrincsMachine.verifyImage
  5220 50 5344 loadSibling.res.st

shrincs_expr oddPayloadWord0 :=
  ((readMem {} ⟨none, 16776152⟩ oddPayload.res.st.mem).getD (.c 0, [])).1

theorem odd_payload_word0 (s : MachineState) :
    (oddPayload.res.toState s).getMem 16776152#64 = s.getMem (siblingAddress s) := by
  have h := Result.toState_getMem_of_read oddPayload.res s
    (show readMem {} ⟨none, 16776152⟩ oddPayload.res.st.mem = some (oddPayloadWord0.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) oddPayloadWord0) (by simp [Oblig.all])
  change (oddPayload.res.toState s).getMem 16776152#64 = oddPayloadWord0.res.eval s at h
  rw [h]
  all_goals first
    | rfl
    | (norm_num [oddPayloadWord0.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset, siblingAddress] <;> (try simp only [extractByte, replaceByte]) <;>
        (apply BitVec.eq_of_getLsbD_eq; intro k hk; interval_cases k <;> simp))

shrincs_expr oddPayloadWord1 :=
  ((readMem {} ⟨none, 16776160⟩ oddPayload.res.st.mem).getD (.c 0, [])).1

theorem odd_payload_word1 (s : MachineState) :
    (oddPayload.res.toState s).getMem 16776160#64 = s.getMem (siblingAddress s + 8) := by
  have h := Result.toState_getMem_of_read oddPayload.res s
    (show readMem {} ⟨none, 16776160⟩ oddPayload.res.st.mem = some (oddPayloadWord1.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) oddPayloadWord1) (by simp [Oblig.all])
  change (oddPayload.res.toState s).getMem 16776160#64 = oddPayloadWord1.res.eval s at h
  rw [h]
  all_goals first
    | rfl
    | (norm_num [oddPayloadWord1.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset, siblingAddress] <;> (try simp only [extractByte, replaceByte]) <;>
        (apply BitVec.eq_of_getLsbD_eq; intro k hk; interval_cases k <;> simp))

shrincs_expr oddPayloadWord2 :=
  ((readMem {} ⟨none, 16776168⟩ oddPayload.res.st.mem).getD (.c 0, [])).1

theorem odd_payload_word2 (s : MachineState) :
    (oddPayload.res.toState s).getMem 16776168#64 = s.getReg .x10 := by
  have h := Result.toState_getMem_of_read oddPayload.res s
    (show readMem {} ⟨none, 16776168⟩ oddPayload.res.st.mem = some (oddPayloadWord2.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) oddPayloadWord2) (by simp [Oblig.all])
  change (oddPayload.res.toState s).getMem 16776168#64 = oddPayloadWord2.res.eval s at h
  rw [h]
  all_goals first
    | rfl
    | (norm_num [oddPayloadWord2.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset, siblingAddress] <;> (try simp only [extractByte, replaceByte]) <;>
        (apply BitVec.eq_of_getLsbD_eq; intro k hk; interval_cases k <;> simp))

shrincs_expr oddPayloadWord3 :=
  ((readMem {} ⟨none, 16776176⟩ oddPayload.res.st.mem).getD (.c 0, [])).1

theorem odd_payload_word3 (s : MachineState) :
    (oddPayload.res.toState s).getMem 16776176#64 = s.getReg .x11 := by
  have h := Result.toState_getMem_of_read oddPayload.res s
    (show readMem {} ⟨none, 16776176⟩ oddPayload.res.st.mem = some (oddPayloadWord3.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) oddPayloadWord3) (by simp [Oblig.all])
  change (oddPayload.res.toState s).getMem 16776176#64 = oddPayloadWord3.res.eval s at h
  rw [h]
  all_goals first
    | rfl
    | (norm_num [oddPayloadWord3.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset, siblingAddress] <;> (try simp only [extractByte, replaceByte]) <;>
        (apply BitVec.eq_of_getLsbD_eq; intro k hk; interval_cases k <;> simp))

theorem even_steps (s : MachineState) (hmem : loadSibling.res.obligs s) :
    Steps ShrincsMachine.verifyImage (loadSibling.res.st.toState s 5204) 4 4
      (evenPayload.res.toState s) :=
  (pathRun_sound { noAlias := true } ShrincsMachine.verifyImage 5220 s _ _ _ _
    evenPayload ((Oblig.all_iff s _).mp hmem)).1

theorem odd_steps (s : MachineState) (hmem : loadSibling.res.obligs s) :
    Steps ShrincsMachine.verifyImage (loadSibling.res.st.toState s 5344) 5 5
      (oddPayload.res.toState s) :=
  (pathRun_sound { noAlias := true } ShrincsMachine.verifyImage 5220 s _ _ _ _
    oddPayload ((Oblig.all_iff s _).mp hmem)).1

end ShrincsGolfCandidate.ShrincsForsAuthPayload

#print axioms ShrincsGolfCandidate.ShrincsForsAuthPayload.payload_word0
#print axioms ShrincsGolfCandidate.ShrincsForsAuthPayload.payload_word1
#print axioms ShrincsGolfCandidate.ShrincsForsAuthPayload.payload_word2
#print axioms ShrincsGolfCandidate.ShrincsForsAuthPayload.payload_word3

#print axioms ShrincsGolfCandidate.ShrincsForsAuthPayload.odd_steps
#print axioms ShrincsGolfCandidate.ShrincsForsAuthPayload.odd_payload_word0
