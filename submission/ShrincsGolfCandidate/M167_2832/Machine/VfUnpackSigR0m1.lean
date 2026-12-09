import ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigR0c

/-!
# `M167_2832` Unpack Signature Region 0m & Region 1 Loops (`VfUnpackSigR0m1.lean`)
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigR0m1

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafByteSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfDivmodLimbsProof
open ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigLoops
open ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigSmall

set_option maxRecDepth 8000
set_option exponentiation.threshold 2048
set_option linter.unusedSimpArgs false

private abbrev sliceCode (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len
open ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigR2
open ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigR0c

private def usR0mPre    : List (BitVec 32) := sliceCode CODE_unpack_sig 185 1
private def usR0mStore0 : List (BitVec 32) := sliceCode CODE_unpack_sig 187 2
private def usR0mFinish : List (BitVec 32) := sliceCode CODE_unpack_sig 189 12
private def usR1Pre1    : List (BitVec 32) := sliceCode CODE_unpack_sig 205 2
private def usR1Mid     : List (BitVec 32) := sliceCode CODE_unpack_sig 208 3
private def usR1Finish  : List (BitVec 32) := sliceCode CODE_unpack_sig 212 11

shrincs_block usSymR0mPre    := symRun {} usR0mPre    0x1000#64 4
shrincs_block usSymR0mStore0 := symRun {} usR0mStore0 0x1000#64 4
shrincs_block usSymR0mFinish := symRun {} usR0mFinish 0x1000#64 16
shrincs_block usSymR1Pre1    := symRun {} usR1Pre1    0x1000#64 4
shrincs_block usSymR1Mid     := symRun {} usR1Mid     0x1000#64 6
shrincs_block usSymR1Finish  := symRun {} usR1Finish  0x1000#64 14

private theorem usIndepR0mPre    : allPcIndep usR0mPre    = true := rfl
private theorem usIndepR0mStore0 : allPcIndep usR0mStore0 = true := rfl
private theorem usIndepR0mFinish : allPcIndep usR0mFinish = true := rfl
private theorem usIndepR1Pre1    : allPcIndep usR1Pre1    = true := rfl
private theorem usIndepR1Mid     : allPcIndep usR1Mid     = true := rfl
private theorem usIndepR1Finish  : allPcIndep usR1Finish  = true := rfl

private theorem usMemR0mPre : usSymR0mPre.res.st.mem = [] := rfl
private theorem usMemR1Pre1 : usSymR1Pre1.res.st.mem = [] := rfl

private theorem us_jal_186 : CODE_unpack_sig[186]? = some 0x7f5000ef#32 := by decide
private theorem us_jal_207 : CODE_unpack_sig[207]? = some 0xbadff0ef#32 := by decide
private theorem us_jal_211 : CODE_unpack_sig[211]? = some 0xb9dff0ef#32 := by decide

private theorem dec_jal_186 : decodeInstruction 0x7f5000ef#32 = some (.base (.JAL .x1 0x000ff4#21)) := rfl
private theorem dec_jal_207 : decodeInstruction 0xbadff0ef#32 = some (.base (.JAL .x1 0x1ffbac#21)) := rfl
private theorem dec_jal_211 : decodeInstruction 0xb9dff0ef#32 = some (.base (.JAL .x1 0x1ffb9c#21)) := rfl

/-! ### `CODE_vf_load_le_14` (`base + 0x12dc`, 15 insns) -/

private def ll14Pre  : List (BitVec 32) := sliceCode CODE_vf_load_le_14 0  4
private def ll14Mid  : List (BitVec 32) := sliceCode CODE_vf_load_le_14 5  4
private def ll14Post : List (BitVec 32) := sliceCode CODE_vf_load_le_14 10 4

shrincs_block ll14SymPre  := symRun {} ll14Pre  0x1000#64 6
shrincs_block ll14SymMid  := symRun {} ll14Mid  0x1000#64 6
shrincs_block ll14SymPost := symRun {} ll14Post 0x1000#64 6

private theorem ll14IndepPre  : allPcIndep ll14Pre  = true := rfl
private theorem ll14IndepMid  : allPcIndep ll14Mid  = true := rfl
private theorem ll14IndepPost : allPcIndep ll14Post = true := rfl

private theorem ll14MemPost : ll14SymPost.res.st.mem = [] := rfl

private theorem ll14_jal_4  : CODE_vf_load_le_14[4]?  = some 0xbfdfe0ef#32 := by decide
private theorem ll14_jal_9  : CODE_vf_load_le_14[9]?  = some 0xbe9fe0ef#32 := by decide
private theorem ll14_ret_14 : CODE_vf_load_le_14[14]? = some 0x00008067#32 := by decide

private theorem dec_ll14_4  : decodeInstruction 0xbfdfe0ef#32 = some (.base (.JAL .x1 0x1febfc#21)) := rfl
private theorem dec_ll14_9  : decodeInstruction 0xbe9fe0ef#32 = some (.base (.JAL .x1 0x1febe8#21)) := rfl

def loadLe14Clob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x28]

theorem loadLe14_spec {image : Image} {base : Word}
    (hll14 : CodeAt image (base + 0x12dc#64) CODE_vf_load_le_14)
    (hllb : CodeAt image (base - 0x118#64) CODE_load_le_bytes)
    (_hbase4 : base.toNat % 4 = 0)
    (s : MachineState) (hpc : s.pc = base + 0x12dc#64)
    (ptr : Word) (hptr : ptr.toNat + 14 ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = ptr)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (hspLo : 0x40000 ≤ (s.getReg .x2).toNat)
    (hspHi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (hptrDisj : ptr.toNat + 14 ≤ (s.getReg .x2).toNat - 16) :
    let sp := s.getReg .x2
    ∃ t : MachineState,
      Steps image s 109 109 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (readBuffer s ptr.toNat 14).extractLsb' 0 64 ∧
      t.getReg .x11 = ((readBuffer s ptr.toNat 14).extractLsb' 64 48).zeroExtend 64 ∧
      RegsPreserved loadLe14Clob s t ∧
      MemEqOutside [(sp.toNat - 16, sp.toNat)] s t := by
  intro sp
  set lbase := base + 0x12dc#64 with hlbase
  have hlbase4 : lbase.toNat % 4 = 0 := hll14.2.1
  have hpc0 : s.pc = lbase + BitVec.ofNat 64 (4 * 0) := by
    rw [hpc, show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero]
  have hsp_eq : s.getReg .x2 = sp := rfl
  rw [hsp_eq] at hsp8 hspLo hspHi hptrDisj
  unfold MEMORY_BYTES at hptr
  unfold RODATA_LO at hspHi
  have hsp0 : sp + (18446744073709551600#64 : Word) = BitVec.ofNat 64 (sp.toNat - 16) := by
    rw [show (18446744073709551600#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 16) from rfl,
      bv_add_neg_imm (by omega)]
  have hsp8_eq : BitVec.ofNat 64 (sp.toNat - 16) + 8#64 = BitVec.ofNat 64 (sp.toNat - 8) := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hsp8_neg : sp + (18446744073709551608#64 : Word) = BitVec.ofNat 64 (sp.toNat - 8) := by
    rw [show (18446744073709551608#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 8) from rfl,
      bv_add_neg_imm (by omega)]
  have hsp0_toNat : (BitVec.ofNat 64 (sp.toNat - 16)).toNat = sp.toNat - 16 :=
    bv_ofNat_toNat_of_lt (by omega)
  have hsp8_toNat : (BitVec.ofNat 64 (sp.toNat - 8)).toNat = sp.toNat - 8 :=
    bv_ofNat_toNat_of_lt (by omega)
  have hsp_ne : BitVec.ofNat 64 (sp.toNat - 16) ≠ BitVec.ofNat 64 (sp.toNat - 8) := fun h => by
    have h1 := congrArg BitVec.toNat h; rw [hsp0_toNat, hsp8_toNat] at h1; omega
  have hv0 : accessValid (BitVec.ofNat 64 (sp.toNat - 16)) 8 = true :=
    accessValid_of_nat _ 8 (by rw [hsp0_toNat]; unfold MEMORY_BYTES; omega) (by rw [hsp0_toNat]; omega)
  have hv8 : accessValid (BitVec.ofNat 64 (sp.toNat - 8)) 8 = true :=
    accessValid_of_nat _ 8 (by rw [hsp8_toNat]; unfold MEMORY_BYTES; omega) (by rw [hsp8_toNat]; omega)
  -- `[0..3]` save `ra, a0`, set `a1 = 8`
  have hstP := symRun_reloc ll14SymPre ll14IndepPre (CodeAt.sub hll14 0 4 (by decide)) s hpc0
    (by simp only [Result.obligs, ll14SymPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hsp_eq, hsp0, hsp8_neg, BitVec.add_zero, and_true]; exact ⟨hv8, hv0⟩)
  set u1 := ll14SymPre.res.st.toState s _ with hu1
  have hregP : RegsPreserved [.x2, .x11] s u1 := SymState.regsPreserved (by decide) s _
  have hmemP : MemEqOutside [(sp.toNat - 16, sp.toNat)] s u1 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu1, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
      intro kv hkv; simp only [ll14SymPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;> (
        intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hsp_eq, hsp0, hsp8_neg, BitVec.add_zero] at h1
        first | rw [hsp0_toNat] at h1 | rw [hsp8_toNat] at h1
        omega))]
  have hu1pc : u1.pc = lbase + BitVec.ofNat 64 (4 * 4) := by
    simp only [hu1, SymState.toState_pc, ll14SymPre.res, E.eval]; exact bv_reloc_off lbase _ _ _ rfl
  have hu1_sp : u1.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 16) := by
    simp only [hu1, SymState.toState_getReg, ll14SymPre.res, RegFile.get, E.eval, BinOp.eval, hsp_eq, hsp0]
  have hu1_ra : u1.getMem (BitVec.ofNat 64 (sp.toNat - 16)) = s.getReg .x1 := by
    simp only [hu1, SymState.toState_getMem, ll14SymPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hsp_eq, hsp0, hsp8_neg, BitVec.add_zero]
    rw [if_neg hsp_ne, if_pos trivial]
  have hu1_ptr : u1.getMem (BitVec.ofNat 64 (sp.toNat - 8)) = ptr := by
    simp only [hu1, SymState.toState_getMem, ll14SymPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hsp_eq, hsp0, hsp8_neg, ha0, BitVec.add_zero]
    rw [if_pos trivial]
  -- `[4]` `jal ra, load_le_bytes(ptr, 8)`
  have hf4 : fetch image u1 = some (.base (.JAL .x1 0x1febfc#21)) := by
    rw [CodeAt.fetch_at hll14 4 _ ll14_jal_4 u1 hu1pc, dec_ll14_4]
  have hj4 := Steps.of_jal_ra hf4
  set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1febfc#21) with hu2
  have hu2pc : u2.pc = base - 0x118#64 := by
    change u1.pc + signExtend21 0x1febfc#21 = base - 0x118#64
    rw [hu1pc, hlbase, BitVec.add_assoc, BitVec.add_assoc,
      show (0x12dc#64 : Word) + (BitVec.ofNat 64 (4 * 4) + signExtend21 0x1febfc#21) = -0x118#64 by decide,
      ← sub_eq_add_neg]
  obtain ⟨u3, hstL1, hu3pc, hu3_10, hregL1, hmemL1⟩ :=
    loadLeBytes_spec hllb u2 hu2pc ptr 8 (by decide) (by decide) (by omega)
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregP .x10 (by decide), ha0])
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [hu1, ll14SymPre.res, RegFile.get, E.eval])
  have hu3pc' : u3.pc = lbase + BitVec.ofNat 64 (4 * 5) := by
    rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]
    exact jal_ret_pc_eq hlbase4 4 (by decide)
  have hmem3_1 : ∀ a, u3.getMem a = u1.getMem a := fun a => by
    rw [hmemL1, hu2, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hu3_sp : u3.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 16) := by
    rw [hregL1 .x2 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1_sp]
  -- `[5..8]` load saved `ptr`, save `lo64` at `8(sp)`, set `a0 = ptr + 8`, `a1 = 6`
  have hstM := symRun_reloc ll14SymMid ll14IndepMid (CodeAt.sub hll14 5 4 (by decide)) u3 hu3pc'
    (by simp only [Result.obligs, ll14SymMid.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu3_sp, hsp8_eq, and_true]; exact hv8)
  set u4 := ll14SymMid.res.st.toState u3 _ with hu4
  have hregM : RegsPreserved [.x5, .x10, .x11] u3 u4 := SymState.regsPreserved (by decide) u3 _
  have hmemM : MemEqOutside [(sp.toNat - 8, sp.toNat)] u3 u4 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu4, SymState.toState_getMem, memEval_eq_of_ne u3 _ a (by
      intro kv hkv; simp only [ll14SymMid.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, BinOp.eval, hu3_sp, hsp8_eq] at h1
      rw [hsp8_toNat] at h1; omega)]
  have hu4pc : u4.pc = lbase + BitVec.ofNat 64 (4 * 9) := by
    simp only [hu4, SymState.toState_pc, ll14SymMid.res, E.eval]; exact bv_reloc_off lbase _ _ _ rfl
  have hptr8_toNat : (ptr + 8#64).toNat = ptr.toNat + 8 := by
    rw [BitVec.toNat_add, show (8#64 : Word).toNat = 8 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  -- `[9]` `jal ra, load_le_bytes(ptr + 8, 6)`
  have hf9 : fetch image u4 = some (.base (.JAL .x1 0x1febe8#21)) := by
    rw [CodeAt.fetch_at hll14 9 _ ll14_jal_9 u4 hu4pc, dec_ll14_9]
  have hj9 := Steps.of_jal_ra hf9
  set u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 0x1febe8#21) with hu5
  have hu5pc : u5.pc = base - 0x118#64 := by
    change u4.pc + signExtend21 0x1febe8#21 = base - 0x118#64
    rw [hu4pc, hlbase, BitVec.add_assoc, BitVec.add_assoc,
      show (0x12dc#64 : Word) + (BitVec.ofNat 64 (4 * 9) + signExtend21 0x1febe8#21) = -0x118#64 by decide,
      ← sub_eq_add_neg]
  obtain ⟨u6, hstL2, hu6pc, hu6_10, hregL2, hmemL2⟩ :=
    loadLeBytes_spec hllb u5 hu5pc (ptr + 8#64) 6 (by decide) (by decide) (by rw [hptr8_toNat]; omega)
      (by rw [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp only [hu4, SymState.toState_getReg, ll14SymMid.res, RegFile.get, E.eval, BinOp.eval,
            hu3_sp, hsp8_eq, hmem3_1, hu1_ptr])
      (by rw [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [hu4, ll14SymMid.res, RegFile.get, E.eval])
  have hu6pc' : u6.pc = lbase + BitVec.ofNat 64 (4 * 10) := by
    rw [hu6pc, hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu4pc]
    exact jal_ret_pc_eq hlbase4 9 (by decide)
  have hmem6_4 : ∀ a, u6.getMem a = u4.getMem a := fun a => by
    rw [hmemL2, hu5, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hu6_sp : u6.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 16) := by
    rw [hregL2 .x2 (by decide), hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hregM .x2 (by decide), hu3_sp]
  -- `[10..13]` `a1 := a0; a0 := lo64; ra := saved ra; sp += 16`, `[14]` `ret`
  have hstQ := symRun_reloc ll14SymPost ll14IndepPost (CodeAt.sub hll14 10 4 (by decide)) u6 hu6pc'
    (by simp only [Result.obligs, ll14SymPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu6_sp, hsp8_eq, BitVec.add_zero, and_true]; exact ⟨hv0, hv8⟩)
  set u7 := ll14SymPost.res.st.toState u6 _ with hu7
  have hregQ : RegsPreserved [.x1, .x2, .x10, .x11] u6 u7 := SymState.regsPreserved (by decide) u6 _
  have hmemQ : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil ll14MemPost u6 _
  have hu7pc : u7.pc = lbase + BitVec.ofNat 64 (4 * 14) := by
    simp only [hu7, SymState.toState_pc, ll14SymPost.res, E.eval]; exact bv_reloc_off lbase _ _ _ rfl
  have hret := Steps.of_ret hll14 14 ll14_ret_14 u7 hu7pc
  set t := u7.setPC (u7.getReg .x1 &&& ~~~1#64) with ht
  have hsp_back : BitVec.ofNat 64 (sp.toNat - 16) + 16#64 = sp := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hsp0_toNat, show (16#64 : Word).toNat = 16 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hu7_ra : u7.getReg .x1 = s.getReg .x1 := by
    simp only [hu7, SymState.toState_getReg, ll14SymPost.res, RegFile.get, E.eval, BinOp.eval, hu6_sp, BitVec.add_zero]
    rw [hmem6_4, hmemM _ (by intro r hr; simp at hr; subst hr; rw [hsp0_toNat]; omega), hmem3_1, hu1_ra]
  have hu7_sp : u7.getReg .x2 = sp := by
    simp only [hu7, SymState.toState_getReg, ll14SymPost.res, RegFile.get, E.eval, BinOp.eval, hu6_sp, hsp_back]
  have hmem_st : MemEqOutside [(sp.toNat - 16, sp.toNat)] s t := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [ht, MachineState.getMem_setPC, hmemQ, hmem6_4,
        hmemM a (by intro r hr; simp at hr; subst hr; omega), hmem3_1,
        hmemP a (by intro r hr; simp at hr; subst hr; omega)]
  have hbuf_lo : BitVec.ofNat 64 (readBuffer u2 ptr.toNat 8).toNat = (readBuffer s ptr.toNat 14).extractLsb' 0 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [BitVec.getLsbD_ofNat, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb',
      readBuffer_getLsbD u2 ptr.toNat 8 b (by omega), readBuffer_getLsbD s ptr.toNat 14 (0 + b) (by omega)]
    simp only [hb, Nat.zero_add, decide_true, Bool.true_and]
    unfold MachineState.getByte
    rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg,
        hmemP _ (by intro r hr; simp at hr; subst hr; left
                    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)]
  have hbuf_hi : BitVec.ofNat 64 (readBuffer u5 (ptr + 8#64).toNat 6).toNat =
      ((readBuffer s ptr.toNat 14).extractLsb' 64 48).zeroExtend 64 := by
    rw [hptr8_toNat]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [BitVec.getLsbD_ofNat, BitVec.testBit_toNat, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
    by_cases hb48 : b < 48
    · rw [readBuffer_getLsbD u5 (ptr.toNat + 8) 6 b (by omega), readBuffer_getLsbD s ptr.toNat 14 (64 + b) (by omega)]
      simp only [hb, hb48, decide_true, Bool.true_and, show (64 + b) / 8 = 8 + b / 8 by omega,
        show (64 + b) % 8 = b % 8 by omega, show ptr.toNat + (8 + b / 8) = ptr.toNat + 8 + b / 8 by omega]
      unfold MachineState.getByte
      rw [hu5, MachineState.getMem_setPC, MachineState.getMem_setReg,
          hmemM _ (by intro r hr; simp at hr; subst hr; left
                      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega),
          hmem3_1,
          hmemP _ (by intro r hr; simp at hr; subst hr; left
                      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)]
    · have h0 : (readBuffer u5 (ptr.toNat + 8) 6).toNat.testBit b = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (readBuffer u5 (ptr.toNat + 8) 6).isLt
          (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [BitVec.testBit_toNat] at h0
      simp only [hb, hb48, h0, decide_true, decide_false, Bool.false_and, Bool.true_and]
  refine ⟨t, Steps.of_eq (hstP.trans (hj4.trans (hstL1.trans (hstM.trans (hj9.trans (hstL2.trans (hstQ.trans hret)))))))
      (by rw [show ll14SymPre.res.steps = 4 from rfl, show ll14SymMid.res.steps = 4 from rfl,
              show ll14SymPost.res.steps = 4 from rfl])
      (by rw [show ll14SymPre.res.cycles = 4 from rfl, show ll14SymMid.res.cycles = 4 from rfl,
              show ll14SymPost.res.cycles = 4 from rfl]),
    by change u7.getReg .x1 &&& ~~~1#64 = _; rw [hu7_ra],
    by rw [ht, MachineState.getReg_setPC]
       simp only [hu7, SymState.toState_getReg, ll14SymPost.res, RegFile.get, E.eval, BinOp.eval, hu6_sp, hsp8_eq, hmem6_4]
       simp only [hu4, SymState.toState_getMem, ll14SymMid.res, memEval, Addr.eval, E.eval, BinOp.eval, hu3_sp, hsp8_eq, ↓reduceIte, hu3_10, hbuf_lo],
    by rw [ht, MachineState.getReg_setPC]
       simp only [hu7, SymState.toState_getReg, ll14SymPost.res, RegFile.get, E.eval, BinOp.eval, hu6_10, BitVec.add_zero, hbuf_hi],
    fun r hr => by
      rw [ht, MachineState.getReg_setPC]
      by_cases hr1 : r = .x1
      · subst hr1; exact hu7_ra
      · by_cases hr2 : r = .x2
        · subst hr2; exact hu7_sp.trans hsp_eq.symm
        · have hm : ∀ (cl : List Reg), (∀ x ∈ cl, x ∈ (.x1 :: .x2 :: loadLe14Clob)) → ∀ {a b : MachineState},
              RegsPreserved cl a b → b.getReg r = a.getReg r := fun cl hsub _ _ hp => hp r fun hx => by
                have hmem := hsub _ hx; simp only [List.mem_cons] at hmem
                rcases hmem with rfl | rfl | h
                · exact hr1 rfl
                · exact hr2 rfl
                · exact hr h
          rw [hm _ (by decide) hregQ, hm _ (by decide) hregL2, hu5, MachineState.getReg_setPC,
              MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr1), hm _ (by decide) hregM,
              hm _ (by decide) hregL1, hu2, MachineState.getReg_setPC,
              MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr1), hm _ (by decide) hregP],
    hmem_st⟩

/-! ### Region 0m Loop (`[183..200]`): Unpack 37 Merkle Nodes into `ADDR_NARR[133..169]` -/

theorem us_r0m_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unpack_sig)
    (hll14 : CodeAt image (base + 0x12dc#64) CODE_vf_load_le_14)
    (hllb : CodeAt image (base - 0x118#64) CODE_load_le_bytes)
    (hbase4 : base.toNat % 4 = 0)
    (raw : Sig) (digs : List Nat) (hdig_lt : ∀ j < 37, digs.getD (143 + j) 0 < 65536)
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x40000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) :
    let p := mkDecodedSig raw digs
    ∀ (rem j : Nat) (_hjr : j + (rem + 1) = 37) (s : MachineState),
      readBuffer s 80 S_BYTES = raw →
      SmallDigsInMem s digs 180 →
      s.pc = base + BitVec.ofNat 64 (4 * 185) →
      s.getReg .x2 = sp →
      s.getReg .x8 = BitVec.ofNat 64 (80 + 1995 + 14 * j) →
      s.getReg .x9 = BitVec.ofNat 64 j →
      s.getReg .x18 = 37#64 →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      s.getReg .x20 = ADDR_NARR + BitVec.ofNat 64 (32 * (133 + j)) →
      (∀ k (hk : k < j), NodeAt s (ADDR_NARR + BitVec.ofNat 64 (32 * (133 + k))) (p.merkle ⟨k, by unfold N_MERKLE_UNCARRY; omega⟩)) →
      ∃ t : MachineState,
        Steps image s (125 * (rem + 1)) (125 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 201) ∧
        t.getReg .x8 = BitVec.ofNat 64 (80 + 2513) ∧
        (∀ k (hk : k < 37), NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (133 + k))) (p.merkle ⟨k, by unfold N_MERKLE_UNCARRY; omega⟩)) ∧
        RegsPreserved usR0cClob s t ∧
        MemEqOutside [(0x2000 + 32 * (133 + j), 0x3540), (sp.toNat - 16, sp.toNat)] s t := by
  intro p
  have hstep1 : ∀ (j : Nat) (hj : j < 37) (s : MachineState),
      readBuffer s 80 S_BYTES = raw → SmallDigsInMem s digs 180 →
      s.pc = base + BitVec.ofNat 64 (4 * 185) →
      s.getReg .x2 = sp →
      s.getReg .x8 = BitVec.ofNat 64 (80 + 1995 + 14 * j) →
      s.getReg .x9 = BitVec.ofNat 64 j →
      s.getReg .x18 = 37#64 →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      s.getReg .x20 = ADDR_NARR + BitVec.ofNat 64 (32 * (133 + j)) →
      ∃ u : MachineState,
        Steps image s 125 125 u ∧
        u.pc = base + BitVec.ofNat 64 (4 * (if j + 1 < 37 then 185 else 201)) ∧
        u.getReg .x8 = BitVec.ofNat 64 (80 + 1995 + 14 * (j + 1)) ∧
        u.getReg .x9 = BitVec.ofNat 64 (j + 1) ∧
        u.getReg .x20 = ADDR_NARR + BitVec.ofNat 64 (32 * (133 + (j + 1))) ∧
        NodeAt u (ADDR_NARR + BitVec.ofNat 64 (32 * (133 + j))) (p.merkle ⟨j, by unfold N_MERKLE_UNCARRY; omega⟩) ∧
        RegsPreserved usR0cClob s u ∧
        MemEqOutside [(0x2000 + 32 * (133 + j), 0x2000 + 32 * (133 + (j + 1))), (sp.toNat - 16, sp.toNat)] s u := by
    intro j hj s hraw hdigs hpc hx2 hx8 hx9 hx18 hx19 hx20
    have hsubP : CodeAt image (base + BitVec.ofNat 64 (4 * 185)) usR0mPre := by
      simpa [usR0mPre] using CodeAt.sub hcode 185 1 (by decide)
    have hstP := symRun_reloc usSymR0mPre usIndepR0mPre hsubP s hpc
      (by simp [Result.obligs, usSymR0mPre.res, Oblig.all])
    set u1 := usSymR0mPre.res.st.toState s _ with hu1
    have hregP : RegsPreserved [.x10] s u1 := SymState.regsPreserved (by decide) s _
    have hmemP : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil usMemR0mPre s _
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 186) := by
      simp only [hu1, SymState.toState_pc, usSymR0mPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hf186 : fetch image u1 = some (.base (.JAL .x1 0x000ff4#21)) := by
      rw [CodeAt.fetch_at hcode 186 _ us_jal_186 u1 hu1pc, dec_jal_186]
    have hj186 := Steps.of_jal_ra hf186
    set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x000ff4#21) with hu2
    have hu2pc : u2.pc = base + 0x12dc#64 := by
      change u1.pc + signExtend21 0x000ff4#21 = base + 0x12dc#64
      rw [hu1pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 186) + signExtend21 0x000ff4#21 = 0x12dc#64 by decide]
    have hu2_sp : u2.getReg .x2 = sp := by
      rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hregP .x2 (by decide), hx2]
    have hptr_toNat : (BitVec.ofNat 64 (80 + 1995 + 14 * j)).toNat = 80 + 1995 + 14 * j := bv_ofNat_toNat_of_lt (by omega)
    obtain ⟨u3, hstL, hu3pc, hu3_10, hu3_11, hregL, hmemL⟩ :=
      loadLe14_spec hll14 hllb hbase4 u2 hu2pc (BitVec.ofNat 64 (80 + 1995 + 14 * j))
        (by rw [hptr_toNat]; unfold MEMORY_BYTES; omega)
        (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
            simp only [hu1, SymState.toState_getReg, usSymR0mPre.res, RegFile.get, E.eval, BinOp.eval, hx8, BitVec.add_zero])
        (by rw [hu2_sp]; exact hsp8) (by rw [hu2_sp]; exact hspLo) (by rw [hu2_sp]; exact hspHi)
        (by rw [hu2_sp, hptr_toNat]; omega)
    rw [hu2_sp] at hmemL
    have hu3pc' : u3.pc = base + BitVec.ofNat 64 (4 * 187) := by
      rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]
      exact jal_ret_pc_eq hbase4 186 (by decide)
    have hmem3_s : MemEqOutside [(sp.toNat - 16, sp.toNat)] s u3 := fun a ha => by
      rw [hmemL a ha, hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemP]
    have hbuf14 : readBuffer u2 (BitVec.ofNat 64 (80 + 1995 + 14 * j)).toNat 14 =
        raw.extractLsb' (120 * N_CHAIN_LIKE + 112 * j) 112 := by
      rw [hptr_toNat, show (80 + 1995 + 14 * j : Nat) = 80 + (1995 + 14 * j) by omega]
      have hraw2 : readBuffer u2 80 S_BYTES = raw :=
        readBuffer_of_memEq hraw (fun a => by rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemP])
      have hsub := readBuffer_sub_raw hraw2 (1995 + 14 * j) 14 (by unfold S_BYTES; omega)
      simpa only [show 8 * (1995 + 14 * j) = 120 * N_CHAIN_LIKE + 112 * j by unfold N_CHAIN_LIKE; omega] using hsub
    rw [hbuf14] at hu3_10 hu3_11
    have hreg_s3 : ∀ r, r ∉ ([.x1, .x5, .x6, .x7, .x10, .x11, .x28] : List Reg) → u3.getReg r = s.getReg r := fun r hr => by
      rw [hregL r (by intro h; apply hr; simp [loadLe14Clob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
          hu2, MachineState.getReg_setPC,
          MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide),
          hregP r (by intro h; apply hr; simp at h; subst h; decide)]
    have hna_toNat : (ADDR_NARR + BitVec.ofNat 64 (32 * (133 + j))).toNat = 0x2000 + 32 * (133 + j) := by
      rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hna8_toNat : (ADDR_NARR + BitVec.ofNat 64 (32 * (133 + j)) + 8#64).toNat = 0x2000 + 32 * (133 + j) + 8 := by
      rw [BitVec.toNat_add, hna_toNat, show (8#64 : Word).toNat = 8 from rfl]; omega
    have hna16_toNat : (ADDR_NARR + BitVec.ofNat 64 (32 * (133 + j)) + 16#64).toNat = 0x2000 + 32 * (133 + j) + 16 := by
      rw [BitVec.toNat_add, hna_toNat, show (16#64 : Word).toNat = 16 from rfl]; omega
    have hsubS0 : CodeAt image (base + BitVec.ofNat 64 (4 * 187)) usR0mStore0 := by
      simpa [usR0mStore0] using CodeAt.sub hcode 187 2 (by decide)
    have hstS0 := symRun_reloc usSymR0mStore0 usIndepR0mStore0 hsubS0 u3 hu3pc'
      (by simp only [Result.obligs, usSymR0mStore0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hreg_s3 .x20 (by decide), hx20, BitVec.add_zero, and_true]
          exact accessValid_of_nat _ 8 (by rw [hna_toNat]; unfold MEMORY_BYTES; omega) (by rw [hna_toNat]; omega))
    set u4 := usSymR0mStore0.res.st.toState u3 _ with hu4
    have hregS0 : RegsPreserved [.x10] u3 u4 := SymState.regsPreserved (by decide) u3 _
    have hmemS0 : MemEqOutside [(0x2000 + 32 * (133 + j), 0x2000 + 32 * (133 + j) + 8)] u3 u4 := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu4, SymState.toState_getMem, memEval_eq_of_ne u3 _ a (by
        intro kv hkv; simp only [usSymR0mStore0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hreg_s3 .x20 (by decide), hx20, BitVec.add_zero] at h1
        rw [hna_toNat] at h1; omega)]
    have hu4_lo0 : u4.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (133 + j))) =
        (raw.extractLsb' (120 * N_CHAIN_LIKE + 112 * j) 112).extractLsb' 0 64 := by
      simp only [hu4, SymState.toState_getMem, usSymR0mStore0.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hreg_s3 .x20 (by decide), hx20, hu3_10, BitVec.add_zero, ↓reduceIte]
    have hu4_10 : u4.getReg .x10 = ((raw.extractLsb' (120 * N_CHAIN_LIKE + 112 * j) 112).extractLsb' 64 48).zeroExtend 64 := by
      simp only [hu4, SymState.toState_getReg, usSymR0mStore0.res, RegFile.get, E.eval, BinOp.eval, hu3_11, BitVec.add_zero]
    have hreg_s4 : ∀ r, r ∉ ([.x1, .x5, .x6, .x7, .x10, .x11, .x28] : List Reg) → u4.getReg r = s.getReg r := fun r hr => by
      rw [hregS0 r (by intro h; apply hr; simp at h; subst h; decide), hreg_s3 r hr]
    have hdig_addr : ADDR_SMALL_DIGS + ((BitVec.ofNat 64 j + 143#64) <<< 3) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (143 + j)) := by
      rw [show (143#64 : Word) = BitVec.ofNat 64 143 from rfl, bv_ofNat_add,
        bv_shl_ofNat_eq (j + 143) 3 (by decide) (by omega), show (j + 143) * 2 ^ 3 = 8 * (143 + j) by omega]
    have hdig_toNat : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (143 + j))).toNat = 0x1a00 + 8 * (143 + j) := by
      rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hdig_val : u4.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (143 + j))) = BitVec.ofNat 64 (digs.getD (143 + j) 0) := by
      rw [hmemS0 _ (by intro r hr; simp at hr; subst hr; omega),
          hmem3_s _ (by intro r hr; simp at hr; subst hr; omega)]
      exact hdigs (143 + j) (by omega)
    have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 189)) usR0mFinish := by
      simpa [usR0mFinish] using CodeAt.sub hcode 189 12 (by decide)
    have hstF := symRun_reloc usSymR0mFinish usIndepR0mFinish hsubF u4
      (by simp only [hu4, SymState.toState_pc, usSymR0mStore0.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp only [Result.obligs, usSymR0mFinish.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hreg_s4 .x9 (by decide), hreg_s4 .x19 (by decide), hreg_s4 .x20 (by decide), hx9, hx19, hx20,
            show (3#64 : Word).toNat % 64 = 3 from rfl, hdig_addr, BitVec.add_zero, and_true]
          exact ⟨accessValid_of_nat _ 8 (by rw [hna16_toNat]; unfold MEMORY_BYTES; omega) (by rw [hna16_toNat]; omega),
            accessValid_of_nat _ 8 (by rw [hna8_toNat]; unfold MEMORY_BYTES; omega) (by rw [hna8_toNat]; omega),
            accessValid_of_nat _ 8 (by rw [hdig_toNat]; unfold MEMORY_BYTES; omega) (by rw [hdig_toNat]; omega)⟩)
    set u5 := usSymR0mFinish.res.st.toState u4 _ with hu5
    have hregF : RegsPreserved [.x7, .x8, .x9, .x10, .x20, .x28] u4 u5 := SymState.regsPreserved (by decide) u4 _
    have hmemF : MemEqOutside [(0x2000 + 32 * (133 + j) + 8, 0x2000 + 32 * (133 + j) + 24)] u4 u5 := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu5, SymState.toState_getMem, memEval_eq_of_ne u4 _ a (by
        intro kv hkv; simp only [usSymR0mFinish.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl <;> (
          intro heq; have h1 := congrArg BitVec.toNat heq
          simp only [Addr.eval, E.eval, BinOp.eval, hreg_s4 .x20 (by decide), hx20] at h1
          first | rw [hna8_toNat] at h1 | rw [hna16_toNat] at h1
          omega))]
    have hparts := mkMerkleNode_parts (raw.extractLsb' (120 * N_CHAIN_LIKE + 112 * j) 112) (digs.getD (143 + j) 0) (hdig_lt j hj)
    have hadd1 : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    have hult_eq : (BitVec.ofNat 64 (j + 1)).ult 37#64 = decide (j + 1 < 37) := by
      simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : j + 1 < 2 ^ 64), show (37#64 : Word).toNat = 37 from rfl]
    have hne8_16 : ADDR_NARR + BitVec.ofNat 64 (32 * (133 + j)) + 8#64 ≠
        ADDR_NARR + BitVec.ofNat 64 (32 * (133 + j)) + 16#64 := fun h => by
      have h1 := congrArg BitVec.toNat h; rw [hna8_toNat, hna16_toNat] at h1; omega
    refine ⟨u5, Steps.of_eq (hstP.trans (hj186.trans (hstL.trans (hstS0.trans hstF))))
        (by rw [show usSymR0mPre.res.steps = 1 from rfl, show usSymR0mStore0.res.steps = 2 from rfl,
                show usSymR0mFinish.res.steps = 12 from rfl])
        (by rw [show usSymR0mPre.res.cycles = 1 from rfl, show usSymR0mStore0.res.cycles = 2 from rfl,
                show usSymR0mFinish.res.cycles = 12 from rfl]),
      by simp only [hu5, SymState.toState_pc, usSymR0mFinish.res, E.eval, BinOp.eval, CmpOp.eval,
           hreg_s4 .x9 (by decide), hreg_s4 .x18 (by decide), hx9, hx18, hadd1, hult_eq]
         by_cases hn : j + 1 < 37
         · simp only [hn, decide_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
         · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl,
      by simp only [hu5, SymState.toState_getReg, usSymR0mFinish.res, RegFile.get, E.eval, BinOp.eval,
           hreg_s4 .x8 (by decide), hx8, show (14#64 : Word) = BitVec.ofNat 64 14 from rfl, bv_ofNat_add]
         exact congrArg (BitVec.ofNat 64) (by omega),
      by simp only [hu5, SymState.toState_getReg, usSymR0mFinish.res, RegFile.get, E.eval, BinOp.eval,
           hreg_s4 .x9 (by decide), hx9, hadd1],
      by simp only [hu5, SymState.toState_getReg, usSymR0mFinish.res, RegFile.get, E.eval, BinOp.eval,
           hreg_s4 .x20 (by decide), hx20, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, BitVec.add_assoc, bv_ofNat_add]
         exact congrArg (BitVec.ofNat 64) (by omega),
      by refine ⟨?_, ?_, ?_⟩
         · rw [hmemF _ (by intro r hr; simp at hr; subst hr; omega), hu4_lo0]; exact hparts.1
         · simp only [hu5, SymState.toState_getMem, usSymR0mFinish.res, memEval, Addr.eval, E.eval, BinOp.eval,
             hreg_s4 .x9 (by decide), hreg_s4 .x19 (by decide), hreg_s4 .x20 (by decide), hx9, hx19, hx20,
             hu4_10, show (3#64 : Word).toNat % 64 = 3 from rfl, show (48#64 : Word).toNat % 64 = 48 from rfl,
             hdig_addr, BitVec.add_zero, hdig_val]
           rw [if_neg hne8_16, if_pos trivial]; exact hparts.2.1
         · simp only [hu5, SymState.toState_getMem, usSymR0mFinish.res, memEval, Addr.eval, E.eval, BinOp.eval,
             hreg_s4 .x20 (by decide), hx20]
           rw [if_pos trivial]; exact hparts.2.2,
      fun r hr => by
        rw [hregF r (by intro h; apply hr; simp [usR0cClob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
            hreg_s4 r (by intro h; apply hr; simp [usR0cClob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)],
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hmemF a (by intro r hr; simp at hr; subst hr; omega),
            hmemS0 a (by intro r hr; simp at hr; subst hr; omega),
            hmem3_s a (by intro r hr; simp at hr; subst hr; omega)]⟩
  intro rem
  induction rem with
  | zero =>
    intro j hjr s hraw hdigs hpc hx2 hx8 hx9 hx18 hx19 hx20 hprev
    have hj : j = 36 := by omega
    subst hj
    obtain ⟨u, hst1, hupc, hu8, _, _, hnd, hreg1, hmem1⟩ :=
      hstep1 36 (by decide) s hraw hdigs hpc hx2 hx8 hx9 hx18 hx19 hx20
    refine ⟨u, by simpa using hst1, by simpa using hupc, hu8, fun k hk => ?_, hreg1, hmem1⟩
    by_cases hk36 : k = 36
    · subst hk36; exact hnd
    · have ha0 : (ADDR_NARR + BitVec.ofNat 64 (32 * (133 + k))).toNat = 0x2000 + 32 * (133 + k) := by
        rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      have ha8 : (ADDR_NARR + BitVec.ofNat 64 (32 * (133 + k)) + 8#64).toNat = 0x2000 + 32 * (133 + k) + 8 := by
        rw [BitVec.toNat_add, ha0, show (8#64 : Word).toNat = 8 from rfl]; omega
      have ha16 : (ADDR_NARR + BitVec.ofNat 64 (32 * (133 + k)) + 16#64).toNat = 0x2000 + 32 * (133 + k) + 16 := by
        rw [BitVec.toNat_add, ha0, show (16#64 : Word).toNat = 16 from rfl]; omega
      exact (hprev k (by omega)).of_memEqOutside hmem1
        (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)
        (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)
        (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)
  | succ rem ih =>
    intro j hjr s hraw hdigs hpc hx2 hx8 hx9 hx18 hx19 hx20 hprev
    obtain ⟨u, hst1, hupc, hu8, hu9, hu20, hnd, hreg1, hmem1⟩ :=
      hstep1 j (by omega) s hraw hdigs hpc hx2 hx8 hx9 hx18 hx19 hx20
    have hrawU : readBuffer u 80 S_BYTES = raw :=
      readBuffer_of_memEqOutside hraw hmem1 (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> (right; unfold S_BYTES; omega))
    have hdigsU : SmallDigsInMem u digs 180 := fun k hk => by
      have ha : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * k)).toNat = 0x1a00 + 8 * k := by
        rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hmem1 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]; exact hdigs k hk
    have hprevU : ∀ k (hk : k < j + 1), NodeAt u (ADDR_NARR + BitVec.ofNat 64 (32 * (133 + k))) (p.merkle ⟨k, by unfold N_MERKLE_UNCARRY; omega⟩) := by
      intro k hk
      by_cases hkj : k = j
      · subst hkj; exact hnd
      · have ha0 : (ADDR_NARR + BitVec.ofNat 64 (32 * (133 + k))).toNat = 0x2000 + 32 * (133 + k) := by
          rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
        have ha8 : (ADDR_NARR + BitVec.ofNat 64 (32 * (133 + k)) + 8#64).toNat = 0x2000 + 32 * (133 + k) + 8 := by
          rw [BitVec.toNat_add, ha0, show (8#64 : Word).toNat = 8 from rfl]; omega
        have ha16 : (ADDR_NARR + BitVec.ofNat 64 (32 * (133 + k)) + 16#64).toNat = 0x2000 + 32 * (133 + k) + 16 := by
          rw [BitVec.toNat_add, ha0, show (16#64 : Word).toNat = 16 from rfl]; omega
        exact (hprev k (by omega)).of_memEqOutside hmem1
          (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)
          (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)
          (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)
    obtain ⟨t, hstT, htpc, ht8, htNds, hregT, hmemT⟩ :=
      ih (j + 1) (by omega) u hrawU hdigsU (by simpa [show j + 1 < 37 by omega] using hupc)
        (by rw [hreg1 .x2 (by decide), hx2]) hu8 hu9 (by rw [hreg1 .x18 (by decide), hx18])
        (by rw [hreg1 .x19 (by decide), hx19]) hu20 hprevU
    exact ⟨t, Steps.of_eq (hst1.trans hstT) (by omega) (by omega), htpc, ht8, htNds,
      hreg1.trans hregT (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hmemT a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
            hmem1 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]⟩

/-! ### Region 1 Loop (`[205..222]`): Unpack 5 Carried Remainders into `ADDR_CARRY_REM[0..4]` -/

theorem us_r1_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unpack_sig)
    (hllb : CodeAt image (base - 0x118#64) CODE_load_le_bytes)
    (hbase4 : base.toNat % 4 = 0)
    (raw : Sig) (digs : List Nat) (hdig_lt : ∀ c < 5, digs.getD (4 + c) 0 < 2 ^ 24) :
    let p := mkDecodedSig raw digs
    ∀ (rem c : Nat) (_hcr : c + (rem + 1) = 5) (s : MachineState),
      readBuffer s 80 S_BYTES = raw →
      SmallDigsInMem s digs 180 →
      s.pc = base + BitVec.ofNat 64 (4 * 205) →
      s.getReg .x8 = BitVec.ofNat 64 (80 + 2513 + 13 * c) →
      s.getReg .x9 = BitVec.ofNat 64 c →
      s.getReg .x18 = 5#64 →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      s.getReg .x20 = ADDR_CARRY_REM + BitVec.ofNat 64 (16 * c) →
      (∀ k (hk : k < c),
        s.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * k)) =
          BitVec.ofNat 64 (p.carryRem ⟨k, by unfold N_CARRY_TOTAL; omega⟩ % 2 ^ 64) ∧
        s.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * k + 8)) =
          BitVec.ofNat 64 (p.carryRem ⟨k, by unfold N_CARRY_TOTAL; omega⟩ / 2 ^ 64)) →
      ∃ t : MachineState,
        Steps image s (106 * (rem + 1)) (106 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 223) ∧
        (∀ k (hk : k < 5),
          t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * k)) =
            BitVec.ofNat 64 (p.carryRem ⟨k, by unfold N_CARRY_TOTAL; omega⟩ % 2 ^ 64) ∧
          t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * k + 8)) =
            BitVec.ofNat 64 (p.carryRem ⟨k, by unfold N_CARRY_TOTAL; omega⟩ / 2 ^ 64)) ∧
        RegsPreserved usR0cClob s t ∧
        MemEqOutside [(0x1090 + 16 * c, 0x10e0)] s t := by
  intro p
  have hcarry_eq : ∀ (k : Nat) (hk : k < 5),
      p.carryRem ⟨k, by unfold N_CARRY_TOTAL; omega⟩ =
        (raw.extractLsb' (BIT_OFF_R1 + 104 * k) 104).toNat + digs.getD (4 + k) 0 * 2 ^ 104 := fun k hk => by
    unfold ParsedSig.carryRem p mkDecodedSig; dsimp only
    by_cases h0 : k = 0
    · subst h0; simp
    · rw [dif_neg h0, show k - 1 + 1 = k by omega]
  have hstep1 : ∀ (c : Nat) (hc : c < 5) (s : MachineState),
      readBuffer s 80 S_BYTES = raw → SmallDigsInMem s digs 180 →
      s.pc = base + BitVec.ofNat 64 (4 * 205) →
      s.getReg .x8 = BitVec.ofNat 64 (80 + 2513 + 13 * c) →
      s.getReg .x9 = BitVec.ofNat 64 c →
      s.getReg .x18 = 5#64 →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      s.getReg .x20 = ADDR_CARRY_REM + BitVec.ofNat 64 (16 * c) →
      ∃ u : MachineState,
        Steps image s 106 106 u ∧
        u.pc = base + BitVec.ofNat 64 (4 * (if c + 1 < 5 then 205 else 223)) ∧
        u.getReg .x8 = BitVec.ofNat 64 (80 + 2513 + 13 * (c + 1)) ∧
        u.getReg .x9 = BitVec.ofNat 64 (c + 1) ∧
        u.getReg .x20 = ADDR_CARRY_REM + BitVec.ofNat 64 (16 * (c + 1)) ∧
        u.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * c)) =
          BitVec.ofNat 64 (p.carryRem ⟨c, by unfold N_CARRY_TOTAL; omega⟩ % 2 ^ 64) ∧
        u.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * c + 8)) =
          BitVec.ofNat 64 (p.carryRem ⟨c, by unfold N_CARRY_TOTAL; omega⟩ / 2 ^ 64) ∧
        RegsPreserved usR0cClob s u ∧
        MemEqOutside [(0x1090 + 16 * c, 0x1090 + 16 * (c + 1))] s u := by
    intro c hc s hraw hdigs hpc hx8 hx9 hx18 hx19 hx20
    have hsubP1 : CodeAt image (base + BitVec.ofNat 64 (4 * 205)) usR1Pre1 := by
      simpa [usR1Pre1] using CodeAt.sub hcode 205 2 (by decide)
    have hstP1 := symRun_reloc usSymR1Pre1 usIndepR1Pre1 hsubP1 s hpc
      (by simp [Result.obligs, usSymR1Pre1.res, Oblig.all])
    set u1 := usSymR1Pre1.res.st.toState s _ with hu1
    have hregP1 : RegsPreserved [.x10, .x11] s u1 := SymState.regsPreserved (by decide) s _
    have hmemP1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil usMemR1Pre1 s _
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 207) := by
      simp only [hu1, SymState.toState_pc, usSymR1Pre1.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hf207 : fetch image u1 = some (.base (.JAL .x1 0x1ffbac#21)) := by
      rw [CodeAt.fetch_at hcode 207 _ us_jal_207 u1 hu1pc, dec_jal_207]
    have hj207 := Steps.of_jal_ra hf207
    set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1ffbac#21) with hu2
    have hu2pc : u2.pc = base - 0x118#64 := by
      change u1.pc + signExtend21 0x1ffbac#21 = base - 0x118#64
      rw [hu1pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 207) + signExtend21 0x1ffbac#21 = -0x118#64 by decide,
        ← sub_eq_add_neg]
    have hptr0_toNat : (BitVec.ofNat 64 (80 + 2513 + 13 * c)).toNat = 80 + 2513 + 13 * c := bv_ofNat_toNat_of_lt (by omega)
    obtain ⟨u3, hstL1, hu3pc, hu3_10, hregL1, hmemL1⟩ :=
      loadLeBytes_spec hllb u2 hu2pc (BitVec.ofNat 64 (80 + 2513 + 13 * c)) 8 (by decide) (by decide) (by rw [hptr0_toNat]; omega)
        (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
            simp only [hu1, SymState.toState_getReg, usSymR1Pre1.res, RegFile.get, E.eval, BinOp.eval, hx8, BitVec.add_zero])
        (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
            simp [hu1, usSymR1Pre1.res, RegFile.get, E.eval])
    have hu3pc' : u3.pc = base + BitVec.ofNat 64 (4 * 208) := by
      rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]
      exact jal_ret_pc_eq hbase4 207 (by decide)
    have hmem3_s : ∀ a, u3.getMem a = s.getMem a := fun a => by
      rw [hmemL1, hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemP1]
    have hreg_s3 : ∀ r, r ∉ ([.x1, .x5, .x6, .x7, .x10, .x11, .x28] : List Reg) → u3.getReg r = s.getReg r := fun r hr => by
      rw [hregL1 r (by intro h; apply hr; simp [loadLeBytesClob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide),
          hu2, MachineState.getReg_setPC,
          MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide),
          hregP1 r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl <;> decide)]
    have hcr0_toNat : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * c)).toNat = 0x1090 + 16 * c := by
      rw [BitVec.toNat_add, show ADDR_CARRY_REM.toNat = 0x1090 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hcr8_eq : ADDR_CARRY_REM + BitVec.ofNat 64 (16 * c) + 8#64 = ADDR_CARRY_REM + BitVec.ofNat 64 (16 * c + 8) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add]
    have hcr8_toNat : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * c + 8)).toNat = 0x1090 + 16 * c + 8 := by
      rw [BitVec.toNat_add, show ADDR_CARRY_REM.toNat = 0x1090 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsubM : CodeAt image (base + BitVec.ofNat 64 (4 * 208)) usR1Mid := by
      simpa [usR1Mid] using CodeAt.sub hcode 208 3 (by decide)
    have hstM := symRun_reloc usSymR1Mid usIndepR1Mid hsubM u3 hu3pc'
      (by simp only [Result.obligs, usSymR1Mid.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hreg_s3 .x20 (by decide), hx20, BitVec.add_zero, and_true]
          exact accessValid_of_nat _ 8 (by rw [hcr0_toNat]; unfold MEMORY_BYTES; omega) (by rw [hcr0_toNat]; omega))
    set u4 := usSymR1Mid.res.st.toState u3 _ with hu4
    have hregM : RegsPreserved [.x10, .x11] u3 u4 := SymState.regsPreserved (by decide) u3 _
    have hmemM : MemEqOutside [(0x1090 + 16 * c, 0x1090 + 16 * c + 8)] u3 u4 := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu4, SymState.toState_getMem, memEval_eq_of_ne u3 _ a (by
        intro kv hkv; simp only [usSymR1Mid.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hreg_s3 .x20 (by decide), hx20, BitVec.add_zero] at h1
        rw [hcr0_toNat] at h1; omega)]
    have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 211) := by
      simp only [hu4, SymState.toState_pc, usSymR1Mid.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hf211 : fetch image u4 = some (.base (.JAL .x1 0x1ffb9c#21)) := by
      rw [CodeAt.fetch_at hcode 211 _ us_jal_211 u4 hu4pc, dec_jal_211]
    have hj211 := Steps.of_jal_ra hf211
    set u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 0x1ffb9c#21) with hu5
    have hu5pc : u5.pc = base - 0x118#64 := by
      change u4.pc + signExtend21 0x1ffb9c#21 = base - 0x118#64
      rw [hu4pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 211) + signExtend21 0x1ffb9c#21 = -0x118#64 by decide,
        ← sub_eq_add_neg]
    have hptr1_toNat : (BitVec.ofNat 64 (80 + 2513 + 13 * c + 8)).toNat = 80 + 2513 + 13 * c + 8 := bv_ofNat_toNat_of_lt (by omega)
    obtain ⟨u6, hstL2, hu6pc, hu6_10, hregL2, hmemL2⟩ :=
      loadLeBytes_spec hllb u5 hu5pc (BitVec.ofNat 64 (80 + 2513 + 13 * c + 8)) 5 (by decide) (by decide) (by rw [hptr1_toNat]; omega)
        (by rw [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
            simp only [hu4, SymState.toState_getReg, usSymR1Mid.res, RegFile.get, E.eval, BinOp.eval,
              hreg_s3 .x8 (by decide), hx8, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add])
        (by rw [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
            simp [hu4, usSymR1Mid.res, RegFile.get, E.eval])
    have hu6pc' : u6.pc = base + BitVec.ofNat 64 (4 * 212) := by
      rw [hu6pc, hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu4pc]
      exact jal_ret_pc_eq hbase4 211 (by decide)
    have hmem6_4 : ∀ a, u6.getMem a = u4.getMem a := fun a => by
      rw [hmemL2, hu5, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hreg_s6 : ∀ r, r ∉ ([.x1, .x5, .x6, .x7, .x10, .x11, .x28] : List Reg) → u6.getReg r = s.getReg r := fun r hr => by
      rw [hregL2 r (by intro h; apply hr; simp [loadLeBytesClob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide),
          hu5, MachineState.getReg_setPC,
          MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide),
          hregM r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl <;> decide), hreg_s3 r hr]
    have hdig_addr : ADDR_SMALL_DIGS + ((BitVec.ofNat 64 c + 4#64) <<< 3) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + c)) := by
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add,
        bv_shl_ofNat_eq (c + 4) 3 (by decide) (by omega), show (c + 4) * 2 ^ 3 = 8 * (4 + c) by omega]
    have hdig_toNat : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + c))).toNat = 0x1a00 + 8 * (4 + c) := by
      rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hdig_val : u6.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + c))) = BitVec.ofNat 64 (digs.getD (4 + c) 0) := by
      rw [hmem6_4, hmemM _ (by intro r hr; simp at hr; subst hr; omega), hmem3_s]; exact hdigs (4 + c) (by omega)
    have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 212)) usR1Finish := by
      simpa [usR1Finish] using CodeAt.sub hcode 212 11 (by decide)
    have hstF := symRun_reloc usSymR1Finish usIndepR1Finish hsubF u6 hu6pc'
      (by simp only [Result.obligs, usSymR1Finish.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hreg_s6 .x9 (by decide), hreg_s6 .x19 (by decide), hreg_s6 .x20 (by decide), hx9, hx19, hx20,
            show (3#64 : Word).toNat % 64 = 3 from rfl, hdig_addr, hcr8_eq, BitVec.add_zero, and_true]
          exact ⟨accessValid_of_nat _ 8 (by rw [hcr8_toNat]; unfold MEMORY_BYTES; omega) (by rw [hcr8_toNat]; omega),
            accessValid_of_nat _ 8 (by rw [hdig_toNat]; unfold MEMORY_BYTES; omega) (by rw [hdig_toNat]; omega)⟩)
    set u7 := usSymR1Finish.res.st.toState u6 _ with hu7
    have hregF : RegsPreserved [.x7, .x8, .x9, .x10, .x20, .x28] u6 u7 := SymState.regsPreserved (by decide) u6 _
    have hmemF : MemEqOutside [(0x1090 + 16 * c + 8, 0x1090 + 16 * (c + 1))] u6 u7 := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu7, SymState.toState_getMem, memEval_eq_of_ne u6 _ a (by
        intro kv hkv; simp only [usSymR1Finish.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hreg_s6 .x20 (by decide), hx20, hcr8_eq] at h1
        rw [hcr8_toNat] at h1; omega)]
    have hraw2 : readBuffer u2 80 S_BYTES = raw :=
      readBuffer_of_memEq hraw (fun a => by rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemP1])
    have hraw5 : readBuffer u5 80 S_BYTES = raw :=
      readBuffer_of_memEqOutside (ranges := [(0x1090 + 16 * c, 0x1090 + 16 * c + 8)]) hraw (fun a ha => by
        rw [hu5, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemM a ha, hmem3_s])
        (by intro r hr; simp at hr; subst hr; right; unfold S_BYTES; omega)
    have hparts0 := (carryAt_parts hraw2 c (digs.getD (4 + c) 0) hc (hdig_lt c hc)).1
    have hparts1 := (carryAt_parts hraw5 c (digs.getD (4 + c) 0) hc (hdig_lt c hc)).2
    have hadd1 : BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    have hult_eq : (BitVec.ofNat 64 (c + 1)).ult 5#64 = decide (c + 1 < 5) := by
      simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : c + 1 < 2 ^ 64), show (5#64 : Word).toNat = 5 from rfl]
    refine ⟨u7, Steps.of_eq (hstP1.trans (hj207.trans (hstL1.trans (hstM.trans (hj211.trans (hstL2.trans hstF))))))
        (by rw [show usSymR1Pre1.res.steps = 2 from rfl, show usSymR1Mid.res.steps = 3 from rfl,
                show usSymR1Finish.res.steps = 11 from rfl])
        (by rw [show usSymR1Pre1.res.cycles = 2 from rfl, show usSymR1Mid.res.cycles = 3 from rfl,
                show usSymR1Finish.res.cycles = 11 from rfl]),
      by simp only [hu7, SymState.toState_pc, usSymR1Finish.res, E.eval, BinOp.eval, CmpOp.eval,
           hreg_s6 .x9 (by decide), hreg_s6 .x18 (by decide), hx9, hx18, hadd1, hult_eq]
         by_cases hn : c + 1 < 5
         · simp only [hn, decide_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
         · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl,
      by simp only [hu7, SymState.toState_getReg, usSymR1Finish.res, RegFile.get, E.eval, BinOp.eval,
           hreg_s6 .x8 (by decide), hx8, show (13#64 : Word) = BitVec.ofNat 64 13 from rfl, bv_ofNat_add]
         exact congrArg (BitVec.ofNat 64) (by omega),
      by simp only [hu7, SymState.toState_getReg, usSymR1Finish.res, RegFile.get, E.eval, BinOp.eval,
           hreg_s6 .x9 (by decide), hx9, hadd1],
      by simp only [hu7, SymState.toState_getReg, usSymR1Finish.res, RegFile.get, E.eval, BinOp.eval,
           hreg_s6 .x20 (by decide), hx20, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc, bv_ofNat_add]
         exact congrArg (BitVec.ofNat 64) (by omega),
      by rw [hcarry_eq c hc, hmemF _ (by intro r hr; simp at hr; subst hr; omega), hmem6_4]
         simp only [hu4, SymState.toState_getMem, usSymR1Mid.res, memEval, Addr.eval, E.eval, BinOp.eval,
           hreg_s3 .x20 (by decide), hx20, hu3_10, hptr0_toNat, BitVec.add_zero, ↓reduceIte]; exact hparts0,
      by rw [hcarry_eq c hc]
         simp only [hu7, SymState.toState_getMem, usSymR1Finish.res, memEval, Addr.eval, E.eval, BinOp.eval,
           hreg_s6 .x9 (by decide), hreg_s6 .x19 (by decide), hreg_s6 .x20 (by decide), hx9, hx19, hx20,
           hu6_10, hptr1_toNat, show (3#64 : Word).toNat % 64 = 3 from rfl, show (40#64 : Word).toNat % 64 = 40 from rfl,
           hdig_addr, hcr8_eq, BitVec.add_zero, hdig_val, ↓reduceIte]; exact hparts1,
      fun r hr => by
        rw [hregF r (by intro h; apply hr; simp [usR0cClob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
            hreg_s6 r (by intro h; apply hr; simp [usR0cClob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)],
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [hmemF a (by intro r hr; simp at hr; subst hr; omega), hmem6_4,
            hmemM a (by intro r hr; simp at hr; subst hr; omega), hmem3_s]⟩
  intro rem
  induction rem with
  | zero =>
    intro c hcr s hraw hdigs hpc hx8 hx9 hx18 hx19 hx20 hprev
    have hc : c = 4 := by omega
    subst hc
    obtain ⟨u, hst1, hupc, _, _, _, hlo, hhi, hreg1, hmem1⟩ :=
      hstep1 4 (by decide) s hraw hdigs hpc hx8 hx9 hx18 hx19 hx20
    refine ⟨u, by simpa using hst1, by simpa using hupc, fun k hk => ?_, hreg1, hmem1⟩
    by_cases hk4 : k = 4
    · subst hk4; exact ⟨hlo, hhi⟩
    · have ha0 : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * k)).toNat = 0x1090 + 16 * k := by
        rw [BitVec.toNat_add, show ADDR_CARRY_REM.toNat = 0x1090 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      have ha8 : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * k + 8)).toNat = 0x1090 + 16 * k + 8 := by
        rw [BitVec.toNat_add, show ADDR_CARRY_REM.toNat = 0x1090 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      exact ⟨(hmem1 _ (by intro r hr; simp at hr; subst hr; omega)).trans (hprev k (by omega)).1,
             (hmem1 _ (by intro r hr; simp at hr; subst hr; omega)).trans (hprev k (by omega)).2⟩
  | succ rem ih =>
    intro c hcr s hraw hdigs hpc hx8 hx9 hx18 hx19 hx20 hprev
    obtain ⟨u, hst1, hupc, hu8, hu9, hu20, hlo, hhi, hreg1, hmem1⟩ :=
      hstep1 c (by omega) s hraw hdigs hpc hx8 hx9 hx18 hx19 hx20
    have hrawU : readBuffer u 80 S_BYTES = raw :=
      readBuffer_of_memEqOutside hraw hmem1 (by intro r hr; simp at hr; subst hr; right; unfold S_BYTES; omega)
    have hdigsU : SmallDigsInMem u digs 180 := fun k hk => by
      have ha : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * k)).toNat = 0x1a00 + 8 * k := by
        rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hmem1 _ (by intro r hr; simp at hr; subst hr; omega)]; exact hdigs k hk
    have hprevU : ∀ k (hk : k < c + 1),
        u.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * k)) =
          BitVec.ofNat 64 (p.carryRem ⟨k, by unfold N_CARRY_TOTAL; omega⟩ % 2 ^ 64) ∧
        u.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * k + 8)) =
          BitVec.ofNat 64 (p.carryRem ⟨k, by unfold N_CARRY_TOTAL; omega⟩ / 2 ^ 64) := by
      intro k hk
      by_cases hkc : k = c
      · subst hkc; exact ⟨hlo, hhi⟩
      · have ha0 : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * k)).toNat = 0x1090 + 16 * k := by
          rw [BitVec.toNat_add, show ADDR_CARRY_REM.toNat = 0x1090 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
        have ha8 : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 * k + 8)).toNat = 0x1090 + 16 * k + 8 := by
          rw [BitVec.toNat_add, show ADDR_CARRY_REM.toNat = 0x1090 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
        exact ⟨(hmem1 _ (by intro r hr; simp at hr; subst hr; omega)).trans (hprev k (by omega)).1,
               (hmem1 _ (by intro r hr; simp at hr; subst hr; omega)).trans (hprev k (by omega)).2⟩
    obtain ⟨t, hstT, htpc, htCar, hregT, hmemT⟩ :=
      ih (c + 1) (by omega) u hrawU hdigsU (by simpa [show c + 1 < 5 by omega] using hupc)
        hu8 hu9 (by rw [hreg1 .x18 (by decide), hx18]) (by rw [hreg1 .x19 (by decide), hx19]) hu20 hprevU
    exact ⟨t, Steps.of_eq (hst1.trans hstT) (by omega) (by omega), htpc, htCar,
      hreg1.trans hregT (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [hmemT a (by intro r hr; simp at hr; subst hr; omega),
            hmem1 a (by intro r hr; simp at hr; subst hr; omega)]⟩


end ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigR0m1
