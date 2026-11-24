import ShrincsGolfCandidate.ShrincsSignForsEntry
import ShrincsGolfCandidate.ShrincsSignForsSecretStore
import ShrincsGolfCandidate.ShrincsForsDecodedIndices
/-! The signing caller loads each local FORS index and adds its tree's leaf offset. -/
namespace ShrincsGolfCandidate.ShrincsSignForsDecodeSelection
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsEntry (prepare)
open ShrincsForsIndices (indexBits)
open ShrincsForsDecodedIndices (globalBits)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def localIndex (s : MachineState) (i : Fin 10) : BitVec 32 :=
  s.getWord32 (BitVec.ofNat 64 (16776208+4*i.val))

def address (j : Fin 5) : Word := BitVec.ofNat 64 (16776208+8*j.val)

theorem local_word (s : MachineState) (i : Fin 10) :
    localIndex s i = (s.getMem (address ⟨i.val/2,by omega⟩)).extractLsb' (32*(i.val%2)) 32 := by
  fin_cases i <;> rfl

private theorem offset_index (a : BitVec 256) (i : Fin 10) :
    (indexBits a i).signExtend 64 + BitVec.ofNat 64 (8192*i.val) = (globalBits a i).setWidth 64 := by
  have hb := ShrincsForsDecodedIndices.index_bound a i
  have hs := ShrincsForsDecodedIndices.global_val a i
  have hm := BitVec.msb_eq_false_iff_two_mul_lt.mpr (show 2 * (indexBits a i).toNat < 2^32 by omega)
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64),
    BitVec.toNat_ofNat, BitVec.toNat_setWidth_of_le (by decide : 17 ≤ 64), hs]
  have := i.isLt
  omega

shrincs_expr firstWord := ((readMem {} ⟨none, 16776208#64⟩ prepare.res.st.mem).getD (.c 0, [])).1

private theorem first_read : readMem {} ⟨none, 16776208#64⟩ prepare.res.st.mem =
    some (firstWord.res, []) := by shrincs_kernel_rfl

theorem first_local (s : MachineState) :
    (prepare.res.toState s).getReg .x27 = (localIndex (prepare.res.toState s) 0).signExtend 64 := by
  have h := Result.toState_getMem_of_read prepare.res s first_read (by simp [Oblig.all])
  change (prepare.res.toState s).getMem 16776208#64 = firstWord.res.eval s at h
  have e : prepare.res.st.regs.get .x27 = .un (.ld .w 0) firstWord.res := by shrincs_kernel_rfl
  rw [Result.toState_getReg, e]
  change _ = (((prepare.res.toState s).getMem 16776208#64).extractLsb' 0 32).signExtend 64
  rw [h]
  rfl

theorem first_selected (s : MachineState) (a : BitVec 256)
    (h : localIndex (prepare.res.toState s) 0 = indexBits a 0) :
    (prepare.res.toState s).getReg .x27 = (globalBits a 0).setWidth 64 := by
  rw [first_local, h]
  have h0 := offset_index a 0
  change (indexBits a 0).signExtend 64 + 0 = _ at h0
  refine Eq.trans ?_ h0
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add]
  change _ = (((indexBits a 0).signExtend 64).toNat + 0) % 2^64
  rw [Nat.add_zero, Nat.mod_eq_of_lt (BitVec.isLt _)]

theorem first_arguments (s : MachineState) :
    (prepare.res.toState s).getReg .x10 = (prepare.res.toState s).getReg .x8 ∧
    (prepare.res.toState s).getReg .x11 = (prepare.res.toState s).getReg .x9 ∧
    (prepare.res.toState s).getReg .x13 =
      (((prepare.res.toState s).getReg .x27).setWidth 32).signExtend 64 ^^^ 1 := by
  refine ⟨rfl, rfl, ?_⟩
  have he : prepare.res.st.regs.get .x13 = .bin .xor
      (.bin (.w .srl) (prepare.res.st.regs.get .x27) (.c 0)) (.c 1) := by shrincs_kernel_rfl
  rw [Result.toState_getReg, he, Result.toState_getReg]
  change ((wordResult .srl _ 0).signExtend 64 ^^^ 1) = _
  simp [wordResult]

theorem next_local (s : MachineState) (i : Fin 9) :
    ((ShrincsSignForsSecretStore.frame ⟨i.val,by omega⟩).toState s).getReg .x27 =
      (localIndex s ⟨i.val+1,by omega⟩).signExtend 64 + BitVec.ofNat 64 (8192*(i.val+1)) := by
  fin_cases i <;> rfl

theorem next_selected (s : MachineState) (a : BitVec 256) (i : Fin 9)
    (h : localIndex s ⟨i.val+1,by omega⟩ = indexBits a ⟨i.val+1,by omega⟩) :
    ((ShrincsSignForsSecretStore.frame ⟨i.val,by omega⟩).toState s).getReg .x27 =
      (globalBits a ⟨i.val+1,by omega⟩).setWidth 64 := by
  rw [next_local, h]
  exact offset_index a ⟨i.val+1,by omega⟩

theorem next_arguments (s : MachineState) (i : Fin 9) :
    let t := (ShrincsSignForsSecretStore.frame ⟨i.val,by omega⟩).toState s
    t.getReg .x10 = t.getReg .x8 ∧ t.getReg .x11 = t.getReg .x9 ∧
      t.getReg .x13 = ((t.getReg .x27).setWidth 32).signExtend 64 ^^^ 1 := by
  dsimp only
  refine ⟨by fin_cases i <;> rfl, by fin_cases i <;> rfl, ?_⟩
  have he : (ShrincsSignForsSecretStore.frame ⟨i.val,by omega⟩).st.regs.get .x13 = .bin .xor
    (.bin (.w .srl) ((ShrincsSignForsSecretStore.frame ⟨i.val,by omega⟩).st.regs.get .x27) (.c 0)) (.c 1) := by
    fin_cases i <;> shrincs_kernel_rfl
  rw [Result.toState_getReg, he, Result.toState_getReg]
  change ((wordResult .srl _ 0).signExtend 64 ^^^ 1) = _
  simp [wordResult]
end ShrincsGolfCandidate.ShrincsSignForsDecodeSelection
#print axioms ShrincsGolfCandidate.ShrincsSignForsDecodeSelection.first_selected
#print axioms ShrincsGolfCandidate.ShrincsSignForsDecodeSelection.next_selected
