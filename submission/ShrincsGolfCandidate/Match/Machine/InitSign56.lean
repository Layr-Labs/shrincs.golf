import ShrincsGolfCandidate.Match.Machine.RodecNib

namespace ShrincsGolfCandidate.S2769.Machine.InitializeSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def program : List (BitVec 32) := [
  0xffe10113#32, 0x10000293#32, 0x00511023#32, 0xbe5ff06f#32]

shrincs_block fixup := symRun {} program 0x3268#64 5

private theorem frame (s : MachineState) (sp : s.getReg .x2 = 0xfffdd0#64)
    (a : Word) (ha : a.toNat < 0xfffdc8 ∨ 0xfffdd0 ≤ a.toNat) :
    (fixup.res.toState s).getMem a = s.getMem a := by
  apply Result.toState_getMem_frame
  intro p hp
  simp only [fixup.res, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  simp only [Addr.eval, E.eval, sp]; intro eq; rw [eq] at ha; revert ha; decide

private theorem h0 (s : MachineState) (sp : s.getReg .x2 = 0xfffdd0#64) :
    (fixup.res.toState s).getByte 0xfffdce#64 = 0#8 ∧ (fixup.res.toState s).getByte 0xfffdcf#64 = 1#8 := by
  have hm : (fixup.res.toState s).getMem 0xfffdc8#64 = replaceHalfword (s.getMem 0xfffdc8#64) 3 0x0100#16 := by
    rw [Result.toState_getMem]
    simp only [fixup.res, memEval, Addr.eval, E.eval, BinOp.eval]
    simp only [sp]
    rfl
  constructor
  · unfold MachineState.getByte
    change extractByte ((fixup.res.toState s).getMem 0xfffdc8#64) 6 = 0#8
    rw [hm]; unfold replaceHalfword extractByte
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    have h1 : 48 + i < 64 := by omega
    have h2 : ¬ 48 + i < 48 := by omega
    have h4 : 48 + i - 48 = i := by omega
    have hbits : ∀ k < 8, (0xffff#64).getLsbD k = true ∧ (0x0100#16).getLsbD k = false := by decide
    simp [h1, h2, h4, (hbits i hi).1, (hbits i hi).2]
  · unfold MachineState.getByte
    change extractByte ((fixup.res.toState s).getMem 0xfffdc8#64) 7 = 1#8
    rw [hm]; unfold replaceHalfword extractByte
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    have h1 : 56 + i < 64 := by omega
    have h2 : ¬ 56 + i < 48 := by omega
    have h4 : 56 + i - 48 = 8 + i := by omega
    have hbits : ∀ k < 8, (0xffff#64).getLsbD (8 + k) = true ∧ (0x0100#16).getLsbD (8 + k) = (1#8).getLsbD k := by decide
    simp [h1, h2, h4, (hbits i hi).1, (hbits i hi).2]; omega

/-- The two bytes below the data file. -/
theorem run {image : Image} (hc : CodeAt image 0x3268#64 program)
    (s : MachineState) (hp : s.pc = 0x3268#64) (sp : s.getReg .x2 = 0xfffdd0#64) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = 0x2e58#64 ∧ t.getReg .x2 = 0xfffdce#64 ∧
      t.getReg .x8 = s.getReg .x8 ∧
      (∀ a : Word, a.toNat < 0xfffdc8 ∨ 0xfffdd0 ≤ a.toNat → t.getMem a = s.getMem a) ∧
      t.getByte 0xfffdce#64 = 0#8 ∧ t.getByte 0xfffdcf#64 = 1#8 := by
  have hob : fixup.res.obligs s := by
    simp only [Result.obligs, fixup.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp]; decide
  have hb := h0 s sp
  refine ⟨_, symRun_sound fixup hc s hp hob, rfl, ?_, rfl, frame s sp, hb.1, hb.2⟩
  change s.getReg .x2 + 0xfffffffffffffffe#64 = _
  rw [sp]; decide

end ShrincsGolfCandidate.S2769.Machine.InitializeSign
