import ShrincsGolfCandidate.ShrincsForsAuthSetup

/-! Both compiled child-order branches of the authentication loop. -/
namespace ShrincsGolfCandidate.ShrincsForsAuthOrder
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384

shrincs_block choose := symRun {} [0xf6080ee3] 5280 1

theorem choose_steps (s : MachineState) (hp : s.pc = 5280) :
    Steps ShrincsMachine.verifyImage s 1 1 (choose.res.toState s) := by
  apply symRun_sound choose
    (show CodeAt ShrincsMachine.verifyImage 5280 [0xf6080ee3] from by unfold CodeAt; decide) s hp
  simp [Result.obligs, choose.res, Oblig.all]

theorem choose_pc (s : MachineState) :
    (choose.res.toState s).pc = if s.getReg .x16 = 0 then 5148 else 5284 := by
  simp [choose.res, Result.toState, SymState.toState, E.eval, CmpOp.eval]

def entry : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c 16776000) }

shrincs_block evenOrder := pathRun {} ShrincsMachine.verifyImage 5164 50 5148 entry
shrincs_block oddOrder := pathRun {} ShrincsMachine.verifyImage 5164 50 5284 entry

theorem even_steps (s : MachineState) :
    Steps ShrincsMachine.verifyImage (entry.toState s 5148) 4 4 (evenOrder.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.verifyImage 5164 s _ _ _ _
    evenOrder (by simp [evenOrder.res, Oblig.holds])).1

theorem odd_steps (s : MachineState) :
    Steps ShrincsMachine.verifyImage (entry.toState s 5284) 5 5 (oddOrder.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.verifyImage 5164 s _ _ _ _
    oddOrder (by simp [oddOrder.res, Oblig.holds])).1

shrincs_expr evenWord0 :=
  ((readMem {} ⟨none, 16776152⟩ evenOrder.res.st.mem).getD (.c 0, [])).1
shrincs_expr oddWord2 :=
  ((readMem {} ⟨none, 16776168⟩ oddOrder.res.st.mem).getD (.c 0, [])).1

theorem swapped_word0 (s : MachineState) :
    (evenOrder.res.toState s).getMem 16776152#64 =
      (oddOrder.res.toState s).getMem 16776168#64 := by
  have he := Result.toState_getMem_of_read evenOrder.res s
    (show readMem {} ⟨none, 16776152⟩ evenOrder.res.st.mem = some (evenWord0.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) evenWord0) (by simp [Oblig.all])
  have ho := Result.toState_getMem_of_read oddOrder.res s
    (show readMem {} ⟨none, 16776168⟩ oddOrder.res.st.mem = some (oddWord2.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) oddWord2) (by simp [Oblig.all])
  change (evenOrder.res.toState s).getMem 16776152#64 = evenWord0.res.eval s at he
  change (oddOrder.res.toState s).getMem 16776168#64 = oddWord2.res.eval s at ho
  rw [he, ho]
  all_goals first
    | rfl
    | (norm_num [evenWord0.res, oddWord2.res, E.eval, BinOp.eval, UnOp.eval,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset] <;> (try simp only [replaceByte]) <;>
        (apply BitVec.eq_of_getLsbD_eq; intro k hk; interval_cases k <;> simp))

shrincs_expr evenWord1 :=
  ((readMem {} ⟨none, 16776160⟩ evenOrder.res.st.mem).getD (.c 0, [])).1
shrincs_expr oddWord3 :=
  ((readMem {} ⟨none, 16776176⟩ oddOrder.res.st.mem).getD (.c 0, [])).1

theorem swapped_word1 (s : MachineState) :
    (evenOrder.res.toState s).getMem 16776160#64 =
      (oddOrder.res.toState s).getMem 16776176#64 := by
  have he := Result.toState_getMem_of_read evenOrder.res s
    (show readMem {} ⟨none, 16776160⟩ evenOrder.res.st.mem = some (evenWord1.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) evenWord1) (by simp [Oblig.all])
  have ho := Result.toState_getMem_of_read oddOrder.res s
    (show readMem {} ⟨none, 16776176⟩ oddOrder.res.st.mem = some (oddWord3.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) oddWord3) (by simp [Oblig.all])
  change (evenOrder.res.toState s).getMem 16776160#64 = evenWord1.res.eval s at he
  change (oddOrder.res.toState s).getMem 16776176#64 = oddWord3.res.eval s at ho
  rw [he, ho]
  all_goals first
    | rfl
    | (norm_num [evenWord1.res, oddWord3.res, E.eval, BinOp.eval, UnOp.eval,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset] <;> (try simp only [replaceByte]) <;>
        (apply BitVec.eq_of_getLsbD_eq; intro k hk; interval_cases k <;> simp))

shrincs_expr evenWord2 :=
  ((readMem {} ⟨none, 16776168⟩ evenOrder.res.st.mem).getD (.c 0, [])).1
shrincs_expr oddWord0 :=
  ((readMem {} ⟨none, 16776152⟩ oddOrder.res.st.mem).getD (.c 0, [])).1

theorem swapped_word2 (s : MachineState) :
    (evenOrder.res.toState s).getMem 16776168#64 =
      (oddOrder.res.toState s).getMem 16776152#64 := by
  have he := Result.toState_getMem_of_read evenOrder.res s
    (show readMem {} ⟨none, 16776168⟩ evenOrder.res.st.mem = some (evenWord2.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) evenWord2) (by simp [Oblig.all])
  have ho := Result.toState_getMem_of_read oddOrder.res s
    (show readMem {} ⟨none, 16776152⟩ oddOrder.res.st.mem = some (oddWord0.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) oddWord0) (by simp [Oblig.all])
  change (evenOrder.res.toState s).getMem 16776168#64 = evenWord2.res.eval s at he
  change (oddOrder.res.toState s).getMem 16776152#64 = oddWord0.res.eval s at ho
  rw [he, ho]
  all_goals first
    | rfl
    | (norm_num [evenWord2.res, oddWord0.res, E.eval, BinOp.eval, UnOp.eval,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset] <;> (try simp only [replaceByte]) <;>
        (apply BitVec.eq_of_getLsbD_eq; intro k hk; interval_cases k <;> simp))

shrincs_expr evenWord3 :=
  ((readMem {} ⟨none, 16776176⟩ evenOrder.res.st.mem).getD (.c 0, [])).1
shrincs_expr oddWord1 :=
  ((readMem {} ⟨none, 16776160⟩ oddOrder.res.st.mem).getD (.c 0, [])).1

theorem swapped_word3 (s : MachineState) :
    (evenOrder.res.toState s).getMem 16776176#64 =
      (oddOrder.res.toState s).getMem 16776160#64 := by
  have he := Result.toState_getMem_of_read evenOrder.res s
    (show readMem {} ⟨none, 16776176⟩ evenOrder.res.st.mem = some (evenWord3.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) evenWord3) (by simp [Oblig.all])
  have ho := Result.toState_getMem_of_read oddOrder.res s
    (show readMem {} ⟨none, 16776160⟩ oddOrder.res.st.mem = some (oddWord1.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) oddWord1) (by simp [Oblig.all])
  change (evenOrder.res.toState s).getMem 16776176#64 = evenWord3.res.eval s at he
  change (oddOrder.res.toState s).getMem 16776160#64 = oddWord1.res.eval s at ho
  rw [he, ho]
  all_goals first
    | rfl
    | (norm_num [evenWord3.res, oddWord1.res, E.eval, BinOp.eval, UnOp.eval,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset] <;> (try simp only [replaceByte]) <;>
        (apply BitVec.eq_of_getLsbD_eq; intro k hk; interval_cases k <;> simp))

/-- The two 128-bit child slots are exchanged, byte for byte. -/
theorem swapped_children (s : MachineState) :
    ((evenOrder.res.toState s).getMem 16776160#64 ++
      (evenOrder.res.toState s).getMem 16776152#64) =
    ((oddOrder.res.toState s).getMem 16776176#64 ++
      (oddOrder.res.toState s).getMem 16776168#64) ∧
    ((evenOrder.res.toState s).getMem 16776176#64 ++
      (evenOrder.res.toState s).getMem 16776168#64) =
    ((oddOrder.res.toState s).getMem 16776160#64 ++
      (oddOrder.res.toState s).getMem 16776152#64) := by
  rw [swapped_word0, swapped_word1, swapped_word2, swapped_word3]
  exact ⟨rfl, rfl⟩

end ShrincsGolfCandidate.ShrincsForsAuthOrder

#print axioms ShrincsGolfCandidate.ShrincsForsAuthOrder.choose_steps
#print axioms ShrincsGolfCandidate.ShrincsForsAuthOrder.even_steps
#print axioms ShrincsGolfCandidate.ShrincsForsAuthOrder.odd_steps

#print axioms ShrincsGolfCandidate.ShrincsForsAuthOrder.swapped_word3

#print axioms ShrincsGolfCandidate.ShrincsForsAuthOrder.swapped_children
