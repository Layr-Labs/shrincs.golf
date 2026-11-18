import ShrincsGolfCandidate.ShrincsForsTreeAdvance

/-! The register invariant linking consecutive compiled FORS iterations. -/
namespace ShrincsGolfCandidate.ShrincsForsLoopInvariant
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsTreeExecution ShrincsForsTreeAdvance ShrincsForsAuthExit
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

structure Invariant (n : Nat) (s : MachineState) : Prop where
  stack : s.getReg .x2 = 16776288
  signature : s.getReg .x18 = BitVec.ofNat 64 (240+224*n)
  indexBase : s.getReg .x20 = BitVec.ofNat 64 (8192*n)
  counter : s.getReg .x21 = BitVec.ofNat 64 (4*n)
  rootPointer : s.getReg .x22 = BitVec.ofNat 64 (16776431+16*n)
  indices : s.getReg .x23 = 16776304
  kind : s.getReg .x24 = 3
  stride : s.getReg .x25 = 8192
  limit : s.getReg .x26 = 40

theorem entry_eq (s : MachineState) (i : Fin 10) (h : Invariant i.val s)
    (hp : s.pc = 4920) : (ShrincsForsLeafCall.entry i).toState s 4920 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first
      | exact h.stack.symm
      | exact h.signature.symm
      | exact h.indexBase.symm
      | exact h.counter.symm
      | exact h.indices.symm
      | exact h.kind.symm
      | rfl
  · exact hp.symm

theorem returned_stack (hash : Hash) (s : MachineState) (i : Fin 10) :
    (returned hash s i).getReg .x2 = 16776288 :=
  restored_stack _ (ShrincsForsAuthCaller.completed_invariant hash (start hash s i)
    (256+224*i.val) (start_pointer hash s i)).stack

theorem returned_signature (hash : Hash) (s : MachineState) (i : Fin 10) :
    (returned hash s i).getReg .x18 = BitVec.ofNat 64 (240+224*i.val) := by
  have h := returned_register hash s i ⟨9, by decide⟩
  change (returned hash s i).getReg .x18 = (start hash s i).getReg .x18 at h
  rw [h]
  fin_cases i <;> rfl

theorem returned_base (hash : Hash) (s : MachineState) (i : Fin 10) :
    (returned hash s i).getReg .x20 = BitVec.ofNat 64 (8192*i.val) := by
  have h := returned_register hash s i ⟨7, by decide⟩
  change (returned hash s i).getReg .x20 = (start hash s i).getReg .x20 at h
  rw [h]
  fin_cases i <;> rfl

theorem returned_indices (hash : Hash) (s : MachineState) (i : Fin 10) :
    (returned hash s i).getReg .x23 = 16776304 := by
  have h := returned_register hash s i ⟨4, by decide⟩
  change (returned hash s i).getReg .x23 = (start hash s i).getReg .x23 at h
  rw [h]
  fin_cases i <;> rfl

theorem returned_kind (hash : Hash) (s : MachineState) (i : Fin 10) :
    (returned hash s i).getReg .x24 = 3 := by
  have h := returned_register hash s i ⟨3, by decide⟩
  change (returned hash s i).getReg .x24 = (start hash s i).getReg .x24 at h
  rw [h]
  fin_cases i <;> rfl

theorem returned_stride (hash : Hash) (s : MachineState) (i : Fin 10) :
    (returned hash s i).getReg .x25 = s.getReg .x25 := by
  have h := returned_register hash s i ⟨2, by decide⟩
  change (returned hash s i).getReg .x25 = (start hash s i).getReg .x25 at h
  rw [h]
  fin_cases i <;> rfl

private theorem advance_fields (s : MachineState) :
    let t := ShrincsForsStoreAdvance.advanced s
    t.getReg .x2 = s.getReg .x2 ∧
    t.getReg .x18 = s.getReg .x18 + 224 ∧
    t.getReg .x20 = s.getReg .x20 + s.getReg .x25 ∧
    t.getReg .x21 = s.getReg .x21 + 4 ∧
    t.getReg .x22 = s.getReg .x22 + 16 ∧
    t.getReg .x23 = s.getReg .x23 ∧
    t.getReg .x24 = s.getReg .x24 ∧
    t.getReg .x25 = s.getReg .x25 ∧
    t.getReg .x26 = s.getReg .x26 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
  change (s.getReg .x22 - 7#64 + 7#64) + 16#64 = _
  rw [BitVec.sub_add_cancel]
  rfl

theorem next_invariant (hash : Hash) (s : MachineState) (i : Fin 10)
    (h : Invariant i.val s) : Invariant (i.val+1) (next hash s i) := by
  have hf := advance_fields (returned hash s i)
  change (next hash s i).getReg .x2 = _ ∧ _ at hf
  refine ⟨hf.1.trans (returned_stack hash s i), ?_, ?_, ?_, ?_,
    hf.2.2.2.2.2.1.trans (returned_indices hash s i),
    hf.2.2.2.2.2.2.1.trans (returned_kind hash s i),
    hf.2.2.2.2.2.2.2.1.trans ((returned_stride hash s i).trans h.stride),
    hf.2.2.2.2.2.2.2.2.trans ((returned_limit hash s i).trans h.limit)⟩
  · unfold next
    rw [hf.2.1, returned_signature]
    fin_cases i <;> rfl
  · unfold next
    rw [hf.2.2.1, returned_base, returned_stride, h.stride]
    fin_cases i <;> rfl
  · unfold next
    rw [hf.2.2.2.1, returned_counter]
    fin_cases i <;> rfl
  · unfold next
    rw [hf.2.2.2.2.1, returned_pointer, h.rootPointer]
    fin_cases i <;> rfl

theorem execute_from_invariant (hash : Hash) (s : MachineState) (i : Fin 10)
    (h : Invariant i.val s) (hp : s.pc = 4920) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+15139) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+14248-(trace hash s i).steps) (next hash s i))).charge
        ((trace hash s i).cycles+1190) 14 := by
  have he := execute_iteration hash s i h.rootPointer fuel
  rw [entry_eq s i h hp] at he
  exact he

end ShrincsGolfCandidate.ShrincsForsLoopInvariant
#print axioms ShrincsGolfCandidate.ShrincsForsLoopInvariant.next_invariant
#print axioms ShrincsGolfCandidate.ShrincsForsLoopInvariant.entry_eq

#print axioms ShrincsGolfCandidate.ShrincsForsLoopInvariant.execute_from_invariant
