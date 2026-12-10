import ShrincsGolfCandidate.Match.Machine.RodecNib

namespace ShrincsGolfCandidate.S2769.Machine.InitializeSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def program : List (BitVec 32) := [
  0xfce10113#32, 0x8b0802b7#32, 0x10028293#32, 0x02512723#32, 0x00511023#32, 0x00b302b7#32, 0x62728293#32, 0x00512923#32, 0xf7028293#32, 0x02512523#32,
  0x1f7692b7#32, 0xb0828293#32, 0x00512123#32, 0x66cb02b7#32, 0x00928293#32, 0x00512323#32, 0x1ada32b7#32, 0x1fb28293#32, 0x00512523#32, 0x097812b7#32,
  0xf7928293#32, 0x00512723#32, 0x8b0902b7#32, 0x1f028293#32, 0x00512b23#32, 0x000922b7#32, 0x04928293#32, 0x00512d23#32, 0x332b72b7#32, 0x8fb28293#32,
  0x00512f23#32, 0x101922b7#32, 0xbaa28293#32, 0x02512123#32, 0x060702b7#32, 0x7a728293#32, 0x02512323#32, 0x866442b7#32, 0x06828293#32, 0x22512523#32,
  0x876442b7#32, 0x05828293#32, 0xcd1ff06f#32]

def gapProgram : List (BitVec 32) := [0x22512723#32, 0xe69ff06f#32]

shrincs_block fixup := symRun {} program 0x331c#64 44

private theorem frame (s : MachineState) (sp : s.getReg .x2 = 0xfffe00#64)
    (a : Word) (ha : a.toNat < 0xfffdc8 ∨ 0xfffe00 ≤ a.toNat ∧ a.toNat < 0xfffff8) :
    (fixup.res.toState s).getMem a = s.getMem a := by
  apply Result.toState_getMem_frame
  intro p hp
  simp only [fixup.res, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Addr.eval, E.eval, sp] <;> intro eq <;> rw [eq] at ha <;> revert ha <;> decide

private theorem h0 (s : MachineState) (sp : s.getReg .x2 = 0xfffe00#64) :
    (fixup.res.toState s).getByte 0xfffdce#64 = 0#8 ∧ (fixup.res.toState s).getByte 0xfffdcf#64 = 1#8 := by
  have hm : (fixup.res.toState s).getMem 0xfffdc8#64 = replaceHalfword (s.getMem 0xfffdc8#64) 3 0x0100#16 := by
    simp only [Result.toState_getMem, fixup.res, memEval, Addr.eval, E.eval, BinOp.eval, sp]; rfl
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

private theorem w0 (s : MachineState) (sp : s.getReg .x2 = 0xfffe00#64) :
    (fixup.res.toState s).getMem 0xfffdd0#64 = 0x66cb00091f768b08#64 := by
  simp only [Result.toState_getMem, fixup.res, memEval, Addr.eval, E.eval, BinOp.eval, sp]
  simp only [StoreKind.merge, replaceWord32, BitVec.and_or_distrib_right, BitVec.and_assoc]
  simp [BitVec.and_zero, BitVec.zero_or]

private theorem w8 (s : MachineState) (sp : s.getReg .x2 = 0xfffe00#64) :
    (fixup.res.toState s).getMem 0xfffdd8#64 = 0x09780f791ada31fb#64 := by
  simp only [Result.toState_getMem, fixup.res, memEval, Addr.eval, E.eval, BinOp.eval, sp]
  simp only [StoreKind.merge, replaceWord32, BitVec.and_or_distrib_right, BitVec.and_assoc]
  simp [BitVec.and_zero, BitVec.zero_or]

private theorem w16 (s : MachineState) (sp : s.getReg .x2 = 0xfffe00#64) :
    (fixup.res.toState s).getMem 0xfffde0#64 = 0x8b0901f000b30627#64 := by
  simp only [Result.toState_getMem, fixup.res, memEval, Addr.eval, E.eval, BinOp.eval, sp]
  simp only [StoreKind.merge, replaceWord32, BitVec.and_or_distrib_right, BitVec.and_assoc]
  simp [BitVec.and_zero, BitVec.zero_or]

private theorem w24 (s : MachineState) (sp : s.getReg .x2 = 0xfffe00#64) :
    (fixup.res.toState s).getMem 0xfffde8#64 = 0x332b68fb00092049#64 := by
  simp only [Result.toState_getMem, fixup.res, memEval, Addr.eval, E.eval, BinOp.eval, sp]
  simp only [StoreKind.merge, replaceWord32, BitVec.and_or_distrib_right, BitVec.and_assoc]
  simp [BitVec.and_zero, BitVec.zero_or]

private theorem w32 (s : MachineState) (sp : s.getReg .x2 = 0xfffe00#64) :
    (fixup.res.toState s).getMem 0xfffdf0#64 = 0x060707a710191baa#64 := by
  simp only [Result.toState_getMem, fixup.res, memEval, Addr.eval, E.eval, BinOp.eval, sp]
  simp only [StoreKind.merge, replaceWord32, BitVec.and_or_distrib_right, BitVec.and_assoc]
  simp [BitVec.and_zero, BitVec.zero_or]

private theorem w40 (s : MachineState) (sp : s.getReg .x2 = 0xfffe00#64) :
    (fixup.res.toState s).getMem 0xfffdf8#64 = 0x8b08010000b30597#64 := by
  simp only [Result.toState_getMem, fixup.res, memEval, Addr.eval, E.eval, BinOp.eval, sp]
  simp only [StoreKind.merge, replaceWord32, BitVec.and_or_distrib_right, BitVec.and_assoc]
  simp [BitVec.and_zero, BitVec.zero_or]

private theorem w554_lo (s : MachineState) (sp : s.getReg .x2 = 0xfffe00#64) :
    (fixup.res.toState s).getMem 0xfffff8#64 = replaceWord32 (s.getMem 0xfffff8#64) 0 0x86644068#32 := by
  simp only [Result.toState_getMem, fixup.res, memEval, Addr.eval, E.eval, BinOp.eval, sp]; rfl

private theorem combine_w554 (w : Word) :
    replaceWord32 (replaceWord32 w 0 0x86644068#32) 1 0x87644058#32 = 0x8764405886644068#64 := by
  simp only [replaceWord32, BitVec.and_or_distrib_right, BitVec.and_assoc]
  rw [show (~~~(0xffffffff#64 <<< (0 * 32 : Nat))) &&& (~~~(0xffffffff#64 <<< (1 * 32 : Nat))) = 0#64 by decide,
      BitVec.and_zero, BitVec.zero_or]
  decide

private theorem gap_run {image : Image} (hcg : CodeAt image 0x3094#64 gapProgram)
    (u : MachineState) (hpu : u.pc = 0x3094#64) (hu2 : u.getReg .x2 = 0xfffdce#64)
    (hu5 : u.getReg .x5 = 0xffffffff87644058#64) :
    ∃ t, Steps image u 2 2 t ∧ t.pc = 0x2f00#64 ∧
      (∀ r, t.getReg r = u.getReg r) ∧
      (∀ a : Word, a ≠ 0xfffff8#64 → t.getMem a = u.getMem a) ∧
      t.getMem 0xfffff8#64 = replaceWord32 (u.getMem 0xfffff8#64) 1 0x87644058#32 := by
  have hf0 : fetch image u = some (.base (.SW .x2 .x5 558#12)) := by
    rw [CodeAt.fetch_at hcg 0 0x22512723#32 rfl u hpu]; rfl
  have haddr : u.getReg .x2 + signExtend12 558#12 = 0xfffffc#64 := by rw [hu2]; decide
  have hs0 : ordinaryStep u (.base (.SW .x2 .x5 558#12)) =
      some ((u.setWord32 0xfffffc#64 0x87644058#32).setPC 0x3098#64) := by
    rw [classify_sound (m := .store .w .x2 .x5 (signExtend12 558#12)) rfl u]
    simp only [Micro.exec, StoreKind.width, haddr, show accessValid 0xfffffc#64 4 = true by decide,
      ite_true, StoreKind.write, hu5, hpu]; rfl
  let u1 := (u.setWord32 0xfffffc#64 0x87644058#32).setPC 0x3098#64
  have st0 : Steps image u 1 1 u1 := Steps.step hf0 hs0 (Steps.refl _)
  have hf1 : fetch image u1 = some (.base (.JAL .x0 0x1ffe68#21)) := by
    rw [CodeAt.fetch_at hcg 1 0xe69ff06f#32 rfl u1 rfl]; rfl
  have hs1 : ordinaryStep u1 (.base (.JAL .x0 0x1ffe68#21)) =
      some ((u1.setReg .x0 (0x3098#64 + 4#64)).setPC 0x2f00#64) := by
    have hpu1 : u1.pc = 0x3098#64 := rfl
    rw [classify_sound (m := .jal .x0 (signExtend21 0x1ffe68#21)) rfl u1]
    simp only [Micro.exec, hpu1, show (0x3098#64 : Word) + signExtend21 0x1ffe68#21 = 0x2f00#64 by decide]; rfl
  let t := (u1.setReg .x0 (0x3098#64 + 4#64)).setPC 0x2f00#64
  have st1 : Steps image u1 1 1 t := Steps.step hf1 hs1 (Steps.refl _)
  have hsw : u1.getMem = (u.setMem 0xfffff8#64 (replaceWord32 (u.getMem 0xfffff8#64) 1 0x87644058#32)).getMem := by
    funext a
    change (u.setWord32 0xfffffc#64 0x87644058#32).getMem a = _
    unfold MachineState.setWord32
    rfl
  refine ⟨t, st0.trans st1, rfl, fun r => ?_, fun a ha => ?_, ?_⟩
  · change ((u1.setReg .x0 _).setPC _).getReg r = u.getReg r
    rw [MachineState.getReg_setPC]
    by_cases hr : r = .x0
    · subst hr; rfl
    · rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]; rfl
  · change u1.getMem a = u.getMem a
    rw [hsw]; exact MachineState.getMem_setMem_ne ha
  · change u1.getMem 0xfffff8#64 = _
    rw [hsw]; exact MachineState.getMem_setMem_eq

theorem run {image : Image} (hc : CodeAt image 0x331c#64 program) (hcg : CodeAt image 0x3094#64 gapProgram)
    (s : MachineState) (hp : s.pc = 0x331c#64) (sp : s.getReg .x2 = 0xfffe00#64) :
    ∃ t, Steps image s 45 45 t ∧ t.pc = 0x2f00#64 ∧ t.getReg .x2 = 0xfffdce#64 ∧
      t.getReg .x8 = s.getReg .x8 ∧
      (∀ a : Word, a.toNat < 0xfffdc8 ∨ 0xfffe00 ≤ a.toNat ∧ a.toNat < 0xfffff8 → t.getMem a = s.getMem a) ∧
      t.getByte 0xfffdce#64 = 0#8 ∧ t.getByte 0xfffdcf#64 = 1#8 ∧
      t.getMem 0xfffdd0#64 = 0x66cb00091f768b08#64 ∧
      t.getMem 0xfffdd8#64 = 0x09780f791ada31fb#64 ∧
      t.getMem 0xfffde0#64 = 0x8b0901f000b30627#64 ∧
      t.getMem 0xfffde8#64 = 0x332b68fb00092049#64 ∧
      t.getMem 0xfffdf0#64 = 0x060707a710191baa#64 ∧
      t.getMem 0xfffdf8#64 = 0x8b08010000b30597#64 ∧
      t.getMem 0xfffff8#64 = 0x8764405886644068#64 := by
  have hob : fixup.res.obligs s := by
    simp only [Result.obligs, fixup.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp]; decide
  have st1 := symRun_sound fixup hc s hp hob
  let u := fixup.res.toState s
  have hu2 : u.getReg .x2 = 0xfffdce#64 := by change s.getReg .x2 + 0xffffffffffffffce#64 = _; rw [sp]; decide
  have hu5 : u.getReg .x5 = 0xffffffff87644058#64 := rfl
  obtain ⟨t, st2, tpc, treg, gf, t554⟩ := gap_run hcg u rfl hu2 hu5
  have hb := h0 s sp
  refine ⟨t, st1.trans st2, tpc, (treg .x2).trans hu2, (treg .x8).trans rfl,
    fun a ha => (gf a (by intro e; rw [e] at ha; revert ha; decide)).trans (frame s sp a ha),
    by unfold MachineState.getByte; rw [gf _ (by decide)]; exact hb.1,
    by unfold MachineState.getByte; rw [gf _ (by decide)]; exact hb.2,
    (gf _ (by decide)).trans (w0 s sp), (gf _ (by decide)).trans (w8 s sp),
    (gf _ (by decide)).trans (w16 s sp), (gf _ (by decide)).trans (w24 s sp),
    (gf _ (by decide)).trans (w32 s sp), (gf _ (by decide)).trans (w40 s sp),
    by rw [t554, w554_lo s sp, combine_w554]⟩

end ShrincsGolfCandidate.S2769.Machine.InitializeSign
