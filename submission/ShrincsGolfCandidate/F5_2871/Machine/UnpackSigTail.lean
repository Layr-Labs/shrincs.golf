import ShrincsGolfCandidate.F5_2871.Machine.SigCodecHelpers

/-!
# W11A-M19-2867 `unpack_sig` Phases 1–2 (`UnpackSigTail.lean`)

Proves:
- Phase 1 (`us_phase1_tail`, `VF_CODE_unpack_sig[0..65]`): prologue stack save at `sp = DATA_BASE`,
  32-limb LE load of `tail1024` (`raw[2739..2866]`), base-`19^7` (×25) and base-`19^3` (×1) digit
  extraction into `ADDR_NARR[0..177].q`, `divmod_u32(TAIL_MIX_RADIX)` into `s4`, and canonical
  `validTail` check (`(limb[7] >>> 23) ||| limb[8] ||| ... ||| limb[31] == 0`).
- Phase 2 (`us_phase2_top_mid`, `VF_CODE_unpack_sig[66..166]`): `topBits` (`247b`) unpacking into
  `ADDR_SALT`, `ADDR_HMSG_TGT1` (`qMsgHi < 18`), and `ADDR_CTRS`, zeroing `ADDR_MIDBUF[0..136)`,
  copying `midLo` (`raw[2618..2738]`, `121 B`) + splicing `46b` `remMid` at `0x1878`
  (`MidBufHolds (allMid.zeroExtend 1088)`), and chain-loop setup.
- Epilogue (`us_epilogue`, `VF_CODE_unpack_sig[290..298]`): restores `ra, s0..s5, sp` and returns.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.SigCodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

abbrev VF_US_BASE : Word := 0x16e4#64
abbrev US_SP_FRAME : Word := 0xfffc70#64  -- DATA_BASE - 64

/-! ### Shared `unpack_sig` Symbolic Blocks (Phases 1–2 & Epilogue) -/

private def usBlkPro : List (BitVec 32) := VF_CODE_unpack_sig.take 14
private def usBlkTLPre : List (BitVec 32) := (VF_CODE_unpack_sig.drop 14).take 2
private def usBlkTLPost : List (BitVec 32) := (VF_CODE_unpack_sig.drop 17).take 5
private def usBlkQInit : List (BitVec 32) := (VF_CODE_unpack_sig.drop 22).take 3
private def usBlkQ7Pre : List (BitVec 32) := (VF_CODE_unpack_sig.drop 25).take 2
private def usBlkQ7Mid : List (BitVec 32) := (VF_CODE_unpack_sig.drop 28).take 3
private def usBlkQInner : List (BitVec 32) := (VF_CODE_unpack_sig.drop 31).take 6
private def usBlkQ7Post : List (BitVec 32) := (VF_CODE_unpack_sig.drop 37).take 2
private def usBlkQ3Pre : List (BitVec 32) := (VF_CODE_unpack_sig.drop 39).take 2
private def usBlkQ3Mid : List (BitVec 32) := (VF_CODE_unpack_sig.drop 42).take 3
private def usBlkMiscPre : List (BitVec 32) := (VF_CODE_unpack_sig.drop 51).take 2
private def usBlkChkInit : List (BitVec 32) := (VF_CODE_unpack_sig.drop 54).take 7
private def usBlkChkLoop : List (BitVec 32) := (VF_CODE_unpack_sig.drop 61).take 4
private def usBlkChkBr : List (BitVec 32) := (VF_CODE_unpack_sig.drop 65).take 1

private def usBlkTopLoad : List (BitVec 32) := (VF_CODE_unpack_sig.drop 66).take 20
private def usBlkSaltSt : List (BitVec 32) := (VF_CODE_unpack_sig.drop 86).take 13
private def usBlkMiscSt : List (BitVec 32) := (VF_CODE_unpack_sig.drop 99).take 15
private def usBlkCtrSt : List (BitVec 32) := (VF_CODE_unpack_sig.drop 114).take 25
private def usBlkMZInit : List (BitVec 32) := (VF_CODE_unpack_sig.drop 139).take 4
private def usBlkMZLoop : List (BitVec 32) := (VF_CODE_unpack_sig.drop 143).take 3
private def usBlkMCInit : List (BitVec 32) := (VF_CODE_unpack_sig.drop 146).take 6
private def usBlkMCAddr1 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 152).take 1
private def usBlkMCAddr2 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 154).take 1
private def usBlkMCPost : List (BitVec 32) := (VF_CODE_unpack_sig.drop 156).take 2
private def usBlkRemSplice : List (BitVec 32) := (VF_CODE_unpack_sig.drop 159).take 3
private def usBlkChainInit : List (BitVec 32) := (VF_CODE_unpack_sig.drop 162).take 5

private def usBlkInv : List (BitVec 32) := (VF_CODE_unpack_sig.drop 289).take 1
private def usBlkEp : List (BitVec 32) := (VF_CODE_unpack_sig.drop 290).take 8

shrincs_block usSymPro := symRun {} usBlkPro 0x1000#64 18
shrincs_block usSymTLPre := symRun {} usBlkTLPre 0x1000#64 4
shrincs_block usSymTLPost := symRun {} usBlkTLPost 0x1000#64 8
shrincs_block usSymQInit := symRun {} usBlkQInit 0x1000#64 5
shrincs_block usSymQ7Pre := symRun {} usBlkQ7Pre 0x1000#64 4
shrincs_block usSymQ7Mid := symRun {} usBlkQ7Mid 0x1000#64 5
shrincs_block usSymQInner := symRun {} usBlkQInner 0x1000#64 8
shrincs_block usSymQ7Post := symRun {} usBlkQ7Post 0x1000#64 4
shrincs_block usSymQ3Pre := symRun {} usBlkQ3Pre 0x1000#64 4
shrincs_block usSymQ3Mid := symRun {} usBlkQ3Mid 0x1000#64 5
shrincs_block usSymMiscPre := symRun {} usBlkMiscPre 0x1000#64 4
shrincs_block usSymChkInit := symRun {} usBlkChkInit 0x1000#64 10
shrincs_block usSymChkLoop := symRun {} usBlkChkLoop 0x1000#64 6
shrincs_block usSymChkBr := symRun {} usBlkChkBr 0x1000#64 3

shrincs_block usSymTopLoad := symRun {} usBlkTopLoad 0x1000#64 24
shrincs_block usSymSaltSt := symRun {} usBlkSaltSt 0x1000#64 18
shrincs_block usSymMiscSt := symRun {} usBlkMiscSt 0x1000#64 20
shrincs_block usSymCtrSt := symRun {} usBlkCtrSt 0x1000#64 30
shrincs_block usSymMZInit := symRun {} usBlkMZInit 0x1000#64 6
shrincs_block usSymMZLoop := symRun {} usBlkMZLoop 0x1000#64 5
shrincs_block usSymMCInit := symRun {} usBlkMCInit 0x1000#64 8
shrincs_block usSymMCAddr1 := symRun {} usBlkMCAddr1 0x1000#64 3
shrincs_block usSymMCAddr2 := symRun {} usBlkMCAddr2 0x1000#64 3
shrincs_block usSymMCPost := symRun {} usBlkMCPost 0x1000#64 4
shrincs_block usSymRemSplice := symRun {} usBlkRemSplice 0x1000#64 5
shrincs_block usSymChainInit := symRun {} usBlkChainInit 0x1000#64 8

shrincs_block usSymInv := symRun {} usBlkInv 0x1000#64 3
shrincs_block usSymEp := symRun {} usBlkEp 0x1000#64 12

private theorem usIndepPro : allPcIndep usBlkPro = true := by decide
private theorem usIndepTLPre : allPcIndep usBlkTLPre = true := by decide
private theorem usIndepTLPost : allPcIndep usBlkTLPost = true := by decide
private theorem usIndepQInit : allPcIndep usBlkQInit = true := by decide
private theorem usIndepQ7Pre : allPcIndep usBlkQ7Pre = true := by decide
private theorem usIndepQ7Mid : allPcIndep usBlkQ7Mid = true := by decide
private theorem usIndepQInner : allPcIndep usBlkQInner = true := by decide
private theorem usIndepQ7Post : allPcIndep usBlkQ7Post = true := by decide
private theorem usIndepQ3Pre : allPcIndep usBlkQ3Pre = true := by decide
private theorem usIndepQ3Mid : allPcIndep usBlkQ3Mid = true := by decide
private theorem usIndepMiscPre : allPcIndep usBlkMiscPre = true := by decide
private theorem usIndepChkInit : allPcIndep usBlkChkInit = true := by decide
private theorem usIndepChkLoop : allPcIndep usBlkChkLoop = true := by decide
private theorem usIndepChkBr : allPcIndep usBlkChkBr = true := by decide
private theorem usIndepTopLoad : allPcIndep usBlkTopLoad = true := by decide
private theorem usIndepSaltSt : allPcIndep usBlkSaltSt = true := by decide
private theorem usIndepMiscSt : allPcIndep usBlkMiscSt = true := by decide
private theorem usIndepCtrSt : allPcIndep usBlkCtrSt = true := by decide
private theorem usIndepMZInit : allPcIndep usBlkMZInit = true := by decide
private theorem usIndepMZLoop : allPcIndep usBlkMZLoop = true := by decide
private theorem usIndepMCInit : allPcIndep usBlkMCInit = true := by decide
private theorem usIndepMCAddr1 : allPcIndep usBlkMCAddr1 = true := by decide
private theorem usIndepMCAddr2 : allPcIndep usBlkMCAddr2 = true := by decide
private theorem usIndepMCPost : allPcIndep usBlkMCPost = true := by decide
private theorem usIndepRemSplice : allPcIndep usBlkRemSplice = true := by decide
private theorem usIndepChainInit : allPcIndep usBlkChainInit = true := by decide
private theorem usIndepInv : allPcIndep usBlkInv = true := by decide
private theorem usIndepEp : allPcIndep usBlkEp = true := by decide

private theorem usMemNilTLPre : usSymTLPre.res.st.mem = [] := rfl
private theorem usMemNilQInit : usSymQInit.res.st.mem = [] := rfl
private theorem usMemNilQ7Pre : usSymQ7Pre.res.st.mem = [] := rfl
private theorem usMemNilQ7Mid : usSymQ7Mid.res.st.mem = [] := rfl
private theorem usMemNilQ7Post : usSymQ7Post.res.st.mem = [] := rfl
private theorem usMemNilQ3Pre : usSymQ3Pre.res.st.mem = [] := rfl
private theorem usMemNilQ3Mid : usSymQ3Mid.res.st.mem = [] := rfl
private theorem usMemNilMiscPre : usSymMiscPre.res.st.mem = [] := rfl
private theorem usMemNilChkInit : usSymChkInit.res.st.mem = [] := rfl
private theorem usMemNilChkLoop : usSymChkLoop.res.st.mem = [] := rfl
private theorem usMemNilChkBr : usSymChkBr.res.st.mem = [] := rfl
private theorem usMemNilTopLoad : usSymTopLoad.res.st.mem = [] := rfl
private theorem usMemNilMZInit : usSymMZInit.res.st.mem = [] := rfl
private theorem usMemNilMCInit : usSymMCInit.res.st.mem = [] := rfl
private theorem usMemNilMCAddr1 : usSymMCAddr1.res.st.mem = [] := rfl
private theorem usMemNilMCAddr2 : usSymMCAddr2.res.st.mem = [] := rfl
private theorem usMemNilMCPost : usSymMCPost.res.st.mem = [] := rfl
private theorem usMemNilChainInit : usSymChainInit.res.st.mem = [] := rfl
private theorem usMemNilInv : usSymInv.res.st.mem = [] := rfl
private theorem usMemNilEp : usSymEp.res.st.mem = [] := rfl

private theorem usSub (off len : Nat) (blk : List (BitVec 32))
    (hblk : blk = (VF_CODE_unpack_sig.drop off).take len)
    (hlen : off + len ≤ VF_CODE_unpack_sig.length) :
    CodeAt verifyImage (VF_US_BASE + BitVec.ofNat 64 (4 * off)) blk := by
  rw [hblk]; exact CodeAt.sub codeAt_VF_unpack_sig off len hlen

private theorem getReg_setByte (s : MachineState) (a : Word) (v : BitVec 8) (r : Reg) :
    (s.setByte a v).getReg r = s.getReg r := rfl

/-- Epilogue of `unpack_sig` (`[290..298]`): restores `ra, s0..s5`, `sp = DATA_BASE`, returns. -/
theorem us_epilogue (s : MachineState) (hpc : s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 290))
    (h2 : s.getReg .x2 = US_SP_FRAME) :
    ∃ t,
      Steps verifyImage s 9 9 t ∧
      t.pc = s.getMem US_SP_FRAME &&& ~~~1#64 ∧
      t.getReg .x1 = s.getMem US_SP_FRAME ∧
      t.getReg .x2 = DATA_BASE ∧
      t.getReg .x8 = s.getMem (US_SP_FRAME + 8#64) ∧
      t.getReg .x9 = s.getMem (US_SP_FRAME + 16#64) ∧
      t.getReg .x18 = s.getMem (US_SP_FRAME + 24#64) ∧
      t.getReg .x19 = s.getMem (US_SP_FRAME + 32#64) ∧
      t.getReg .x20 = s.getMem (US_SP_FRAME + 40#64) ∧
      t.getReg .x21 = s.getMem (US_SP_FRAME + 48#64) ∧
      RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hobl : usSymEp.res.obligs s := by
    simp only [Result.obligs, usSymEp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h2, BitVec.add_zero]
    decide
  have hst := symRun_reloc usSymEp usIndepEp (usSub 290 8 usBlkEp rfl (by decide)) s hpc hobl
  set s1 := usSymEp.res.st.toState s (usSymEp.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 290)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 298) := by
    rw [hs1, SymState.toState_pc]; simp only [usSymEp.res, E.eval]; decide
  have hreg : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21] s s1 := SymState.regsPreserved (by decide) s _
  have hmem : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemNilEp s _
  have hret := Steps.of_ret codeAt_VF_unpack_sig 298 rfl s1 hs1_pc
  refine ⟨s1.setPC (s1.getReg .x1 &&& ~~~1#64),
    Steps.of_eq (hst.trans hret) (by simp [usSymEp.res]) (by simp [usSymEp.res]),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s1.getReg .x1 &&& ~~~1#64 = _
    rw [hs1, SymState.toState_getReg]; simp [usSymEp.res, RegFile.get, E.eval, Addr.eval, h2]
  · rw [MachineState.getReg_setPC, hs1, SymState.toState_getReg]; simp [usSymEp.res, RegFile.get, E.eval, Addr.eval, h2]
  · rw [MachineState.getReg_setPC, hs1, SymState.toState_getReg]; simp [usSymEp.res, RegFile.get, E.eval, BinOp.eval, h2]; decide
  · rw [MachineState.getReg_setPC, hs1, SymState.toState_getReg]; simp [usSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h2]
  · rw [MachineState.getReg_setPC, hs1, SymState.toState_getReg]; simp [usSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h2]
  · rw [MachineState.getReg_setPC, hs1, SymState.toState_getReg]; simp [usSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h2]
  · rw [MachineState.getReg_setPC, hs1, SymState.toState_getReg]; simp [usSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h2]
  · rw [MachineState.getReg_setPC, hs1, SymState.toState_getReg]; simp [usSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h2]
  · rw [MachineState.getReg_setPC, hs1, SymState.toState_getReg]; simp [usSymEp.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h2]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hreg r hr
  · intro a; rw [MachineState.getMem_setPC]; exact hmem a

/-! ### Phase 1 Loop Helpers (`us_tail_load`, `us_q_inner`, `us_q7_grp`, `us_chk_top`) -/

private theorem readBuffer_slice_eq (s : MachineState) (base off len total : Nat)
    (h : off + len ≤ total) :
    readBuffer s (base + off) len = (readBuffer s base total).extractLsb' (8 * off) (8 * len) := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [readBuffer_getLsbD s (base + off) len bit hbit, BitVec.getLsbD_extractLsb']
  simp only [hbit, decide_true, Bool.true_and]
  rw [readBuffer_getLsbD s base total (8 * off + bit) (by omega)]
  have hd : (8 * off + bit) / 8 = off + bit / 8 := by omega
  have hm : (8 * off + bit) % 8 = bit % 8 := by omega
  rw [hd, hm, Nat.add_assoc]

private theorem us_tail_load_loop (raw : Bytes SIG_BYTES) :
    ∀ (rem i : Nat) (_hi : i + rem = 32) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 14) →
      readBuffer s 80 SIG_BYTES = raw →
      s.getReg .x8 = BitVec.ofNat 64 (80 + 2739 + 4 * i) →
      s.getReg .x9 = ADDR_TAIL + BitVec.ofNat 64 (8 * i) →
      s.getReg .x18 = BitVec.ofNat 64 i →
      s.getReg .x19 = 32#64 →
      ∃ t,
        Steps verifyImage s (41 * rem) (41 * rem) t ∧
        t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 22) ∧
        (∀ k : Fin 32, i ≤ k.val →
          t.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * k.val)) =
            BitVec.ofNat 64 (((raw.extractLsb' 21912 1024).toNat / 2 ^ (32 * k.val)) % 2 ^ 32)) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x28, .x29] s t ∧
        MemEqOutside [(ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 256)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc hraw h8 h9 h18 h19
    have hi_lt : i < 32 := by omega
    have hstPre := symRun_reloc usSymTLPre usIndepTLPre (usSub 14 2 usBlkTLPre rfl (by decide)) s hpc
      (by simp [Result.obligs, usSymTLPre.res, Oblig.all])
    set s1 := usSymTLPre.res.st.toState s (usSymTLPre.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 14)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 16) := by
      rw [hs1, SymState.toState_pc]; simp only [usSymTLPre.res, E.eval]; decide
    have hregPre : RegsPreserved [.x10, .x11] s s1 := SymState.regsPreserved (by decide) s _
    have hmemPre : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemNilTLPre s _
    have hfJal : fetch verifyImage s1 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 112)))) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig 16 0xf91ff0ef#32 rfl s1 hs1_pc]; rfl
    have hstJal := Steps.of_jal_ra hfJal
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 112))) with hs2
    have hs2_pc : s2.pc = 0x16b4#64 := by change s1.pc + _ = _; rw [hs1_pc]; decide
    have hs2_ra : s2.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 17) := by
      rw [hs2, jal_getReg_x1, hs1_pc]; decide
    have hs2_10 : s2.getReg .x10 = BitVec.ofNat 64 (80 + 2739 + 4 * i) := by
      rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
      simp only [usSymTLPre.res, RegFile.get, E.eval, BinOp.eval, h8, BitVec.add_zero]
    have hs2_11 : s2.getReg .x11 = 4#64 := by
      rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
      simp [usSymTLPre.res, RegFile.get, E.eval, BinOp.eval]
    obtain ⟨s3, hstLL, hs3_pc, hs3_10, hregLL, hmemLL⟩ :=
      loadLeBytes_spec codeAt_VF_load_le_bytes s2 hs2_pc (BitVec.ofNat 64 (80 + 2739 + 4 * i)) 4
        (by decide) (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
        hs2_10 hs2_11
    rw [hs2_ra] at hs3_pc
    have hs3_pc' : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 17) := by rw [hs3_pc]; decide
    have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 (80 + 2739 + 4 * i) := by
      rw [hregLL .x8 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hregPre .x8 (by decide), h8]
    have hs3_9 : s3.getReg .x9 = ADDR_TAIL + BitVec.ofNat 64 (8 * i) := by
      rw [hregLL .x9 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hregPre .x9 (by decide), h9]
    have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 i := by
      rw [hregLL .x18 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hregPre .x18 (by decide), h18]
    have hs3_19 : s3.getReg .x19 = 32#64 := by
      rw [hregLL .x19 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hregPre .x19 (by decide), h19]
    have hs3_10_val : s3.getReg .x10 =
        BitVec.ofNat 64 (((raw.extractLsb' 21912 1024).toNat / 2 ^ (32 * i)) % 2 ^ 32) := by
      rw [hs3_10, bv_ofNat_toNat_of_lt (by omega)]
      have hrb : readBuffer s2 (80 + 2739 + 4 * i) 4 = (raw.extractLsb' 21912 1024).extractLsb' (32 * i) 32 := by
        have hrb2 : readBuffer s2 80 SIG_BYTES = raw := by
          rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
          refine Finset.sum_congr rfl fun k _ => ?_
          unfold MachineState.getByte; rw [hs2, jal_getMem, hmemPre]
        rw [show 80 + 2739 + 4 * i = 80 + (2739 + 4 * i) by omega,
          readBuffer_slice_eq s2 80 (2739 + 4 * i) 4 SIG_BYTES (by unfold SIG_BYTES; omega), hrb2]
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
          show 32 * i + b < 1024 by omega, show 8 * (2739 + 4 * i) + b = 21912 + (32 * i + b) by omega]
      rw [hrb, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have hoblPost : usSymTLPost.res.obligs s3 := by
      simp only [Result.obligs, usSymTLPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_9,
        BitVec.add_zero, and_true, true_and]
      apply accessValid_of_nat <;> (simp only [ADDR_TAIL, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hstPost := symRun_reloc usSymTLPost usIndepTLPost (usSub 17 5 usBlkTLPost rfl (by decide)) s3 hs3_pc' hoblPost
    set s4 := usSymTLPost.res.st.toState s3 (usSymTLPost.res.pc.eval s3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 17)) - 0x1000#64)) with hs4
    have hregPost : RegsPreserved [.x8, .x9, .x18] s3 s4 := SymState.regsPreserved (by decide) s3 _
    have hmemPost : MemEqOutside [(ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 8 * (i + 1))] s3 s4 := by
      rw [hs4]; apply SymState.memEqOutside s3 _
      intro kv hkv a ha
      have h0 := ha (ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 8 * (i + 1)) (by simp)
      simp only [usSymTLPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; simp only [Addr.eval, E.eval, hs3_9, BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_TAIL, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hs4_slot : s4.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * i)) =
        BitVec.ofNat 64 (((raw.extractLsb' 21912 1024).toNat / 2 ^ (32 * i)) % 2 ^ 32) := by
      rw [hs4, SymState.toState_getMem]; simp only [usSymTLPost.res, memEval, Addr.eval, E.eval, hs3_9,
        BitVec.add_zero, ↓reduceIte, hs3_10_val]
    have hreg04 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x28, .x29] s s4 := fun r hr => by
      have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      rw [hregPost r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregLL r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hs2, jal_getReg_ne _ _ _ hr1,
        hregPre r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hmem04 : MemEqOutside [(ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 8 * (i + 1))] s s4 := fun a ha => by
      rw [hmemPost a ha, hmemLL, hs2, jal_getMem, hmemPre]
    have hst04 : Steps verifyImage s 41 41 s4 :=
      Steps.of_eq (((hstPre.trans hstJal).trans hstLL).trans hstPost)
        (by simp [usSymTLPre.res, usSymTLPost.res]) (by simp [usSymTLPre.res, usSymTLPost.res])
    have hcmp : (BitVec.ofNat 64 i + 1#64).ult 32#64 = decide (i + 1 < 32) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; rfl
    cases m with
    | zero =>
      have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 22) := by
        rw [hs4, SymState.toState_pc]; simp only [usSymTLPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs3_18, hs3_19, hcmp, show ¬ (i + 1 < 32) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      refine ⟨s4, by simpa using hst04, hs4_pc, ?_, hreg04,
        hmem04.mono (fun a ha rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 256) (by simp); omega)⟩
      intro k hk
      have hkeq : k.val = i := by omega
      simpa [hkeq] using hs4_slot
    | succ m' =>
      have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 14) := by
        rw [hs4, SymState.toState_pc]; simp only [usSymTLPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs3_18, hs3_19, hcmp, show i + 1 < 32 by omega, decide_true, ↓reduceIte]
        decide
      have hraw4 : readBuffer s4 80 SIG_BYTES = raw := by
        rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        unfold MachineState.getByte
        rw [hmem04 _ (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; left
          rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
          simp only [ADDR_TAIL, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega)]
      obtain ⟨t, hstT, htpc, httail, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s4 hs4_pc hraw4
          (by rw [hs4, SymState.toState_getReg]; simp only [usSymTLPost.res, RegFile.get, E.eval, BinOp.eval, hs3_8, bv_ofNat_add]
              rw [show 80 + 2739 + 4 * i + 4 = 80 + 2739 + 4 * (i + 1) by omega])
          (by rw [hs4, SymState.toState_getReg]; simp only [usSymTLPost.res, RegFile.get, E.eval, BinOp.eval, hs3_9, BitVec.add_assoc, bv_ofNat_add]
              congr 1)
          (by rw [hs4, SymState.toState_getReg]; simp only [usSymTLPost.res, RegFile.get, E.eval, BinOp.eval, hs3_18, bv_ofNat_add])
          (by rw [hregPost .x19 (by decide), hs3_19])
      refine ⟨t, Steps.of_eq (hst04.trans hstT) (by omega) (by omega), htpc, ?_,
        hreg04.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk
        by_cases hgt : i + 1 ≤ k.val
        · exact httail k hgt
        · have hkeq : k.val = i := by omega
          rw [hmemT _ (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; left
            simp [ADDR_TAIL, BitVec.toNat_add]; omega)]
          simpa [hkeq] using hs4_slot
      · refine (hmem04.mono ?_).trans (hmemT.mono ?_)
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 256) (by simp); omega
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 256) (by simp); omega

/-- Base-19 inner digit-extraction loop (`remu/divu` by `19`, shared by `[31..36]` and `[45..50]`). -/
private theorem us_q_inner_loop (loopIdx : Nat)
    (hcode_eq : (VF_CODE_unpack_sig.drop loopIdx).take 6 = usBlkQInner)
    (hlen : loopIdx + 6 ≤ VF_CODE_unpack_sig.length)
    (baseIdx cnt : Nat) (hcnt : cnt ≤ 7) (hbase : baseIdx + cnt ≤ N_NODES) :
    ∀ (rem j val : Nat) (_hj : j + rem = cnt) (_hpos : 0 < rem) (_hval : val < 2 ^ 64) (s : MachineState),
      s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * loopIdx) →
      s.getReg .x10 = BitVec.ofNat 64 val →
      s.getReg .x18 = ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + j)) →
      s.getReg .x5 = BitVec.ofNat 64 j →
      s.getReg .x6 = BitVec.ofNat 64 cnt →
      s.getReg .x7 = 19#64 →
      ∃ t,
        Steps verifyImage s (6 * rem) (12 * rem) t ∧
        t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * (loopIdx + 6)) ∧
        t.getReg .x10 = BitVec.ofNat 64 (val / 19 ^ rem) ∧
        t.getReg .x18 = ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + cnt)) ∧
        (∀ k < rem,
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + j + k) + 16)) =
            BitVec.ofNat 64 ((val / 19 ^ k) % 19)) ∧
        RegsPreserved [.x5, .x10, .x18, .x28] s t ∧
        MemEqOutside [(ADDR_NARR.toNat + 32 * (baseIdx + j), ADDR_NARR.toNat + 32 * (baseIdx + cnt))] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h0; omega
  | succ m ih =>
    intro j val hj _ hval s hpc h10 h18 h5 h6 h7
    have hsub : CodeAt verifyImage (VF_US_BASE + BitVec.ofNat 64 (4 * loopIdx)) usBlkQInner := by
      rw [← hcode_eq]; exact CodeAt.sub codeAt_VF_unpack_sig loopIdx 6 hlen
    have hobl : usSymQInner.res.obligs s := by
      simp only [Result.obligs, usSymQInner.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h18,
        and_true, true_and]
      apply accessValid_of_nat <;> (simp only [ADDR_NARR, N_NODES, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat] at hbase ⊢; omega)
    have hst := symRun_reloc usSymQInner usIndepQInner hsub s hpc hobl
    set s1 := usSymQInner.res.st.toState s (usSymQInner.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * loopIdx)) - 0x1000#64)) with hs1
    have hreg : RegsPreserved [.x5, .x10, .x18, .x28] s s1 := SymState.regsPreserved (by decide) s _
    have haddr16 : ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + j)) + 16#64 =
        ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + j) + 16) := by
      rw [BitVec.add_assoc, bv_ofNat_add]
    have hmem : MemEqOutside [(ADDR_NARR.toNat + 32 * (baseIdx + j), ADDR_NARR.toNat + 32 * (baseIdx + j + 1))] s s1 := by
      rw [hs1]; apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (ADDR_NARR.toNat + 32 * (baseIdx + j), ADDR_NARR.toNat + 32 * (baseIdx + j + 1)) (by simp)
      simp only [usSymQInner.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; simp only [Addr.eval, E.eval, BinOp.eval, h18, haddr16] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_NODES, BitVec.toNat_add, BitVec.toNat_ofNat] at hbase h0 this; omega
    have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (val / 19) := by
      rw [hs1, SymState.toState_getReg]; simp only [usSymQInner.res, RegFile.get, E.eval, BinOp.eval, h10, h7]
      exact rv64_divu_ofNat val 19 hval (by decide) (by decide)
    have hs1_slot : s1.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + j) + 16)) = BitVec.ofNat 64 (val % 19) := by
      rw [hs1, SymState.toState_getMem]; simp only [usSymQInner.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h18, h10, h7, haddr16, ↓reduceIte]
      exact rv64_remu_ofNat val 19 hval (by decide) (by decide)
    have hs1_18 : s1.getReg .x18 = ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + (j + 1))) := by
      rw [hs1, SymState.toState_getReg]; simp only [usSymQInner.res, RegFile.get, E.eval, BinOp.eval, h18,
        BitVec.add_assoc, bv_ofNat_add]; congr 1
    have hcmp : (BitVec.ofNat 64 j + 1#64).ult (BitVec.ofNat 64 cnt) = decide (j + 1 < cnt) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    cases m with
    | zero =>
      have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * (loopIdx + 6)) := by
        rw [hs1, SymState.toState_pc]; simp only [usSymQInner.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show ¬ (j + 1 < cnt) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off VF_US_BASE _ _ _ (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)
      refine ⟨s1, Steps.of_eq hst (by simp [usSymQInner.res]) (by simp [usSymQInner.res]), hs1_pc,
        by simpa using hs1_10, by simpa [show j + 1 = cnt by omega] using hs1_18, ?_, hreg, ?_⟩
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0; simpa using hs1_slot
      · simpa [show baseIdx + cnt = baseIdx + j + 1 by omega] using hmem
    | succ m' =>
      have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * loopIdx) := by
        rw [hs1, SymState.toState_pc]; simp only [usSymQInner.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show j + 1 < cnt by omega, decide_true, ↓reduceIte]
        exact bv_reloc_off VF_US_BASE _ _ _ (by
          rw [show (0x1000#64 - 0x1000#64 : Word) = 0#64 from rfl, BitVec.add_zero])
      obtain ⟨t, hstT, htpc, ht10, ht18, htmem, hregT, hmemT⟩ :=
        ih (j + 1) (val / 19) (by omega) (by omega) (lt_of_le_of_lt (Nat.div_le_self _ _) hval)
          s1 hs1_pc hs1_10 hs1_18
          (by rw [hs1, SymState.toState_getReg]; simp only [usSymQInner.res, RegFile.get, E.eval, BinOp.eval, h5, bv_ofNat_add])
          (by rw [hreg .x6 (by decide), h6]) (by rw [hreg .x7 (by decide), h7])
      refine ⟨t, Steps.of_eq (hst.trans hstT) (by simp [usSymQInner.res]; omega) (by simp [usSymQInner.res]; omega),
        htpc, by rw [ht10, Nat.div_div_eq_div_mul, ← pow_succ'], ht18, ?_,
        hreg.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk
        cases k with
        | zero =>
          simp only [Nat.add_zero, pow_zero, Nat.div_one]
          rw [hmemT _ (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; left
            simp only [ADDR_NARR, N_NODES, BitVec.toNat_add, BitVec.toNat_ofNat] at hbase ⊢; omega)]
          exact hs1_slot
        | succ k' =>
          have h1 := htmem k' (by omega)
          rw [Nat.div_div_eq_div_mul, ← pow_succ'] at h1
          simpa only [show baseIdx + (j + 1) + k' = baseIdx + j + (k' + 1) by omega] using h1
      · refine (hmem.mono ?_).trans (hmemT.mono ?_)
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_NARR.toNat + 32 * (baseIdx + j), ADDR_NARR.toNat + 32 * (baseIdx + cnt)) (by simp); omega
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_NARR.toNat + 32 * (baseIdx + j), ADDR_NARR.toNat + 32 * (baseIdx + cnt)) (by simp); omega

private theorem us_q7_grp_loop (tailNat : Nat) (htail : tailNat < 2 ^ 1024) :
    ∀ (rem g : Nat) (_hg : g + rem = 25) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 25) →
      s.getReg .x8 = BitVec.ofNat 64 g →
      s.getReg .x9 = 25#64 →
      s.getReg .x18 = ADDR_NARR + BitVec.ofNat 64 (32 * (7 * g)) →
      TailLimbsHold s (tailNat / 19 ^ (7 * g)) →
      ∃ t,
        Steps verifyImage s (313 * rem) (547 * rem) t ∧
        t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 39) ∧
        t.getReg .x18 = ADDR_NARR + BitVec.ofNat 64 (32 * 175) ∧
        TailLimbsHold t (tailNat / 19 ^ 175) ∧
        (∀ k, 7 * g ≤ k → k < 175 →
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k + 16)) =
            BitVec.ofNat 64 ((tailNat / 19 ^ k) % 19)) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x18, .x28, .x29, .x30] s t ∧
        MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256),
                      (ADDR_NARR.toNat + 32 * (7 * g), ADDR_NARR.toNat + 32 * 175)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro g hg _ s hpc h8 h9 h18 htl
    have hg_lt : g < 25 := by omega
    -- [25..26]: `li a0, 19^7`
    have hstPre := symRun_reloc usSymQ7Pre usIndepQ7Pre (usSub 25 2 usBlkQ7Pre rfl (by decide)) s hpc
      (by simp [Result.obligs, usSymQ7Pre.res, Oblig.all])
    set s1 := usSymQ7Pre.res.st.toState s (usSymQ7Pre.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 25)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 27) := by
      rw [hs1, SymState.toState_pc]; simp only [usSymQ7Pre.res, E.eval]; decide
    have hregPre : RegsPreserved [.x10] s s1 := SymState.regsPreserved (by decide) s _
    have hmemPre : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemNilQ7Pre s _
    -- [27]: `jal x1, divmod_u32` (`0xed5ff0ef`, simm = -300)
    have hfJal : fetch verifyImage s1 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 300)))) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig 27 0xed5ff0ef#32 rfl s1 hs1_pc]; rfl
    have hstJal := Steps.of_jal_ra hfJal
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 300))) with hs2
    have hs2_pc : s2.pc = 0x1624#64 := by change s1.pc + _ = _; rw [hs1_pc]; decide
    have hs2_ra : s2.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 28) := by rw [hs2, jal_getReg_x1, hs1_pc]; decide
    obtain ⟨s3, hstDM, hs3_pc, hs3_10, hs3_tl, hregDM, hmemDM⟩ :=
      divmodU32_spec codeAt_VF_divmod_u32 s2 hs2_pc (tailNat / 19 ^ (7 * g)) (19 ^ 7)
        (lt_of_le_of_lt (Nat.div_le_self _ _) htail) (by decide) (by decide)
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
            simp only [usSymQ7Pre.res, RegFile.get, E.eval, BinOp.eval]; decide)
        (fun k => by rw [hs2, jal_getMem, hmemPre]; exact htl k)
    rw [hs2_ra] at hs3_pc
    have hs3_pc' : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 28) := by rw [hs3_pc]; decide
    -- [28..30]: `li t0, 0; li t1, 7; li t2, 19`
    have hstMid := symRun_reloc usSymQ7Mid usIndepQ7Mid (usSub 28 3 usBlkQ7Mid rfl (by decide)) s3 hs3_pc'
      (by simp [Result.obligs, usSymQ7Mid.res, Oblig.all])
    set s4 := usSymQ7Mid.res.st.toState s3 (usSymQ7Mid.res.pc.eval s3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)) with hs4
    have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 31) := by
      rw [hs4, SymState.toState_pc]; simp only [usSymQ7Mid.res, E.eval]; decide
    have hregMid : RegsPreserved [.x5, .x6, .x7] s3 s4 := SymState.regsPreserved (by decide) s3 _
    have hmemMid : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil usMemNilQ7Mid s3 _
    -- [31..36]: inner loop (`cnt = 7`)
    set grpVal := (tailNat / 19 ^ (7 * g)) % 19 ^ 7
    have hgrp_lt : grpVal < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    obtain ⟨s5, hstIn, hs5_pc, _, hs5_18, hs5_q, hregIn, hmemIn⟩ :=
      us_q_inner_loop 31 rfl (by decide) (7 * g) 7 le_rfl (by unfold N_NODES; omega)
        7 0 grpVal (by decide) (by decide) hgrp_lt s4 hs4_pc
        (by rw [hregMid .x10 (by decide), hs3_10])
        (by rw [hregMid .x18 (by decide), hregDM .x18 (by decide), hs2, jal_getReg_ne _ _ _ (by decide),
              hregPre .x18 (by decide), h18]; simp)
        (by rw [hs4, SymState.toState_getReg]; simp [usSymQ7Mid.res, RegFile.get, E.eval])
        (by rw [hs4, SymState.toState_getReg]; simp [usSymQ7Mid.res, RegFile.get, E.eval])
        (by rw [hs4, SymState.toState_getReg]; simp [usSymQ7Mid.res, RegFile.get, E.eval])
    -- [37..38]: `addi s0, s0, 1; bltu s0, s1, -52`
    have hstPost := symRun_reloc usSymQ7Post usIndepQ7Post (usSub 37 2 usBlkQ7Post rfl (by decide)) s5 hs5_pc
      (by simp [Result.obligs, usSymQ7Post.res, Oblig.all])
    set s6 := usSymQ7Post.res.st.toState s5 (usSymQ7Post.res.pc.eval s5 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 37)) - 0x1000#64)) with hs6
    have hregPost : RegsPreserved [.x8] s5 s6 := SymState.regsPreserved (by decide) s5 _
    have hmemPost : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil usMemNilQ7Post s5 _
    have hs5_8 : s5.getReg .x8 = BitVec.ofNat 64 g := by
      rw [hregIn .x8 (by decide), hregMid .x8 (by decide), hregDM .x8 (by decide), hs2, jal_getReg_ne _ _ _ (by decide),
        hregPre .x8 (by decide), h8]
    have hs5_9 : s5.getReg .x9 = 25#64 := by
      rw [hregIn .x9 (by decide), hregMid .x9 (by decide), hregDM .x9 (by decide), hs2, jal_getReg_ne _ _ _ (by decide),
        hregPre .x9 (by decide), h9]
    have hreg06 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x18, .x28, .x29, .x30] s s6 := fun r hr => by
      have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      rw [hregPost r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregIn r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregMid r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregDM r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hs2, jal_getReg_ne _ _ _ hr1,
        hregPre r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hmem06 : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256),
                                (ADDR_NARR.toNat + 32 * (7 * g), ADDR_NARR.toNat + 32 * (7 * (g + 1)))] s s6 := by
      intro a ha
      have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256) (by simp)
      have h1 := ha (ADDR_NARR.toNat + 32 * (7 * g), ADDR_NARR.toNat + 32 * (7 * (g + 1))) (by simp)
      rw [hmemPost, hmemIn a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simpa [Nat.mul_add] using h1),
        hmemMid, hmemDM a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0),
        hs2, jal_getMem, hmemPre]
    have hdiv_next : tailNat / 19 ^ (7 * g) / 19 ^ 7 = tailNat / 19 ^ (7 * (g + 1)) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add, show 7 * g + 7 = 7 * (g + 1) by omega]
    have hs6_tl : TailLimbsHold s6 (tailNat / 19 ^ (7 * (g + 1))) := fun k => by
      rw [hmemPost, hmemIn _ (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; left
        have := k.isLt; simp only [ADDR_TAIL, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
        hmemMid, ← hdiv_next]
      exact hs3_tl k
    have hs6_q : ∀ k, 7 * g ≤ k → k < 7 * (g + 1) →
        s6.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k + 16)) =
          BitVec.ofNat 64 ((tailNat / 19 ^ k) % 19) := fun k hk1 hk2 => by
      rw [hmemPost]
      have h1 := hs5_q (k - 7 * g) (by omega)
      simp only [Nat.add_zero, show 7 * g + (k - 7 * g) = k by omega] at h1
      rw [h1]; congr 1
      set X := tailNat / 19 ^ (7 * g)
      set j := k - 7 * g
      have hj : j < 7 := by omega
      have hpow : 19 ^ 7 = 19 ^ j * (19 * 19 ^ (7 - j - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have hd := Nat.div_add_mod X (19 ^ 7)
      have hX : X = 19 ^ j * (19 * (19 ^ (7 - j - 1) * (X / 19 ^ 7))) + X % 19 ^ 7 := by
        have h1' : 19 ^ 7 * (X / 19 ^ 7) = 19 ^ j * (19 * (19 ^ (7 - j - 1) * (X / 19 ^ 7))) := by
          rw [hpow]; ring
        omega
      have hmod : (X / 19 ^ j) % 19 = (X % 19 ^ 7 / 19 ^ j) % 19 := by
        conv_lhs => rw [hX, Nat.mul_add_div (by positivity : 0 < 19 ^ j), Nat.mul_add_mod_self_left]
      rw [← hmod, Nat.div_div_eq_div_mul, ← pow_add, show 7 * g + j = k by omega]
    have hst06 : Steps verifyImage s 313 547 s6 :=
      Steps.of_eq (((((hstPre.trans hstJal).trans hstDM).trans hstMid).trans hstIn).trans hstPost)
        (by simp [usSymQ7Pre.res, usSymQ7Mid.res, usSymQ7Post.res])
        (by simp [usSymQ7Pre.res, usSymQ7Mid.res, usSymQ7Post.res])
    have hcmp : (BitVec.ofNat 64 g + 1#64).ult 25#64 = decide (g + 1 < 25) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; rfl
    cases m with
    | zero =>
      have hg24 : g = 24 := by omega
      have hs6_pc : s6.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 39) := by
        rw [hs6, SymState.toState_pc]; simp only [usSymQ7Post.res, E.eval, BinOp.eval, CmpOp.eval,
          hs5_8, hs5_9, hcmp, show ¬ (g + 1 < 25) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      refine ⟨s6, by simpa using hst06, hs6_pc,
        by rw [hregPost .x18 (by decide), hs5_18]; subst hg24; rfl,
        by subst hg24; exact hs6_tl,
        fun k hk1 hk2 => hs6_q k hk1 (by omega), hreg06,
        by subst hg24; simpa using hmem06⟩
    | succ m' =>
      have hs6_pc : s6.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 25) := by
        rw [hs6, SymState.toState_pc]; simp only [usSymQ7Post.res, E.eval, BinOp.eval, CmpOp.eval,
          hs5_8, hs5_9, hcmp, show g + 1 < 25 by omega, decide_true, ↓reduceIte]
        decide
      obtain ⟨t, hstT, htpc, ht18, httl, htq, hregT, hmemT⟩ :=
        ih (g + 1) (by omega) (by omega) s6 hs6_pc
          (by rw [hs6, SymState.toState_getReg]; simp only [usSymQ7Post.res, RegFile.get, E.eval, BinOp.eval, hs5_8, bv_ofNat_add])
          (by rw [hregPost .x9 (by decide), hs5_9])
          (by rw [hregPost .x18 (by decide), hs5_18]; rw [show 7 * g + 7 = 7 * (g + 1) by omega])
          hs6_tl
      refine ⟨t, Steps.of_eq (hst06.trans hstT) (by omega) (by omega), htpc, ht18, httl, ?_,
        hreg06.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk1 hk2
        by_cases hgt : 7 * (g + 1) ≤ k
        · exact htq k hgt hk2
        · rw [hmemT _ (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl
            · right; simp [ADDR_TAIL, ADDR_NARR, BitVec.toNat_add]; omega
            · left; simp [ADDR_NARR, BitVec.toNat_add]; omega)]
          exact hs6_q k hk1 (by omega)
      · refine (hmem06.mono ?_).trans (hmemT.mono ?_)
        · intro a ha rng hrng
          have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256) (by simp)
          have h1 := ha (ADDR_NARR.toNat + 32 * (7 * g), ADDR_NARR.toNat + 32 * 175) (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> omega
        · intro a ha rng hrng
          have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256) (by simp)
          have h1 := ha (ADDR_NARR.toNat + 32 * (7 * g), ADDR_NARR.toNat + 32 * 175) (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> omega

private theorem us_chk_top_loop (topNat : Nat) :
    ∀ (rem i : Nat) (_hi : i + rem = 32) (_hpos : 0 < rem) (acc : Word) (s : MachineState),
      s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 61) →
      s.getReg .x5 = ADDR_TAIL + BitVec.ofNat 64 (8 * i) →
      s.getReg .x6 = ADDR_TAIL + 256#64 →
      s.getReg .x7 = acc →
      TailLimbsHold s topNat →
      ∃ t,
        Steps verifyImage s (4 * rem) (4 * rem) t ∧
        t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 65) ∧
        (t.getReg .x7 = 0#64 ↔ acc = 0#64 ∧ ∀ k : Fin 32, i ≤ k.val →
          BitVec.ofNat 64 ((topNat / 2 ^ (32 * k.val)) % 2 ^ 32) = 0#64) ∧
        RegsPreserved [.x5, .x7, .x28] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ acc s hpc h5 h6 h7 htl
    have hi_lt : i < 32 := by omega
    have hobl : usSymChkLoop.res.obligs s := by
      simp only [Result.obligs, usSymChkLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5,
        BitVec.add_zero, and_true, true_and]
      apply accessValid_of_nat <;> (simp only [ADDR_TAIL, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst := symRun_reloc usSymChkLoop usIndepChkLoop (usSub 61 4 usBlkChkLoop rfl (by decide)) s hpc hobl
    set s1 := usSymChkLoop.res.st.toState s (usSymChkLoop.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 61)) - 0x1000#64)) with hs1
    have hreg : RegsPreserved [.x5, .x7, .x28] s s1 := SymState.regsPreserved (by decide) s _
    have hmem : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemNilChkLoop s _
    have hs1_7 : s1.getReg .x7 = acc ||| BitVec.ofNat 64 ((topNat / 2 ^ (32 * i)) % 2 ^ 32) := by
      rw [hs1, SymState.toState_getReg]; simp only [usSymChkLoop.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        h5, h7, BitVec.add_zero]
      exact congrArg (acc ||| ·) (htl ⟨i, hi_lt⟩)
    have hcmp : (ADDR_TAIL + BitVec.ofNat 64 (8 * i) + 8#64).ult (ADDR_TAIL + 256#64) = decide (i + 1 < 32) := by
      rw [bv_ult_eq]; simp only [ADDR_TAIL, BitVec.toNat_add, BitVec.toNat_ofNat]
      by_cases hlt : i + 1 < 32 <;> (simp [hlt]; omega)
    have hor_zero : ∀ a b : Word, (a ||| b = 0#64) ↔ a = 0#64 ∧ b = 0#64 := fun a b => by
      constructor
      · intro h; constructor <;>
          (apply BitVec.eq_of_getLsbD_eq; intro k hk
           have hk' := congrArg (fun x : Word => x.getLsbD k) h
           simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hk'
           simp only [BitVec.getLsbD_zero]; first | exact hk'.1 | exact hk'.2)
      · rintro ⟨rfl, rfl⟩; rfl
    cases m with
    | zero =>
      have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 65) := by
        rw [hs1, SymState.toState_pc]; simp only [usSymChkLoop.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show ¬ (i + 1 < 32) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      refine ⟨s1, Steps.of_eq hst (by simp [usSymChkLoop.res]) (by simp [usSymChkLoop.res]), hs1_pc,
        ?_, hreg, hmem⟩
      rw [hs1_7, hor_zero]
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨h1, fun k hk => ?_⟩
        have hkeq : k.val = i := by omega
        simpa [hkeq] using h2
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2 ⟨i, hi_lt⟩ le_rfl⟩
    | succ m' =>
      have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 61) := by
        rw [hs1, SymState.toState_pc]; simp only [usSymChkLoop.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show i + 1 < 32 by omega, decide_true, ↓reduceIte]
        decide
      obtain ⟨t, hstT, htpc, ht7, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) (acc ||| BitVec.ofNat 64 ((topNat / 2 ^ (32 * i)) % 2 ^ 32))
          s1 hs1_pc
          (by rw [hs1, SymState.toState_getReg]; simp only [usSymChkLoop.res, RegFile.get, E.eval, BinOp.eval, h5,
                BitVec.add_assoc, bv_ofNat_add]; congr 1)
          (by rw [hreg .x6 (by decide), h6]) hs1_7 (fun k => by rw [hmem]; exact htl k)
      refine ⟨t, Steps.of_eq (hst.trans hstT) (by simp [usSymChkLoop.res]; omega) (by simp [usSymChkLoop.res]; omega),
        htpc, ?_, hreg.trans hregT (fun _ h => h) (fun _ h => h), fun a => by rw [hmemT, hmem]⟩
      rw [ht7, hor_zero]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨h1, fun k hk => ?_⟩
        by_cases hgt : i + 1 ≤ k.val
        · exact h3 k hgt
        · have hkeq : k.val = i := by omega
          simpa [hkeq] using h2
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ⟨i, hi_lt⟩ le_rfl⟩, fun k hk => h2 k (by omega)⟩

private theorem topNat_lt_pow247_iff_limbs_zero (topNat : Nat) (htop : topNat < 2 ^ 1024) :
    ((BitVec.ofNat 64 ((topNat / 2 ^ (32 * 7)) % 2 ^ 32) >>> 23) = 0#64 ∧
      ∀ k : Fin 32, 8 ≤ k.val → BitVec.ofNat 64 ((topNat / 2 ^ (32 * k.val)) % 2 ^ 32) = 0#64) ↔
    topNat < 2 ^ 247 := by
  constructor
  · rintro ⟨h7, hall⟩
    have hge : ∀ n : Nat, n ≤ 24 → topNat / 2 ^ (32 * (32 - n)) = 0 := by
      intro n
      induction n with
      | zero => intro _; exact Nat.div_eq_of_lt htop
      | succ n ih =>
        intro hn
        have hhi := ih (by omega)
        have hki : 8 ≤ 32 - (n + 1) := by omega
        have hlt32 : 32 - (n + 1) < 32 := by omega
        have hk := congrArg BitVec.toNat (hall ⟨32 - (n + 1), hlt32⟩ hki)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide : 2 ^ 32 < 2 ^ 64)),
          BitVec.toNat_zero] at hk
        have hstep : topNat / 2 ^ (32 * (32 - (n + 1))) / 2 ^ 32 = 0 := by
          rw [Nat.div_div_eq_div_mul, ← pow_add, show 32 * (32 - (n + 1)) + 32 = 32 * (32 - n) by omega]; exact hhi
        have hd := Nat.div_add_mod (topNat / 2 ^ (32 * (32 - (n + 1)))) (2 ^ 32)
        rw [hstep, hk] at hd; omega
    have h8 := hge 24 le_rfl
    simp only [show 32 * (32 - 24) = 256 by decide] at h8
    have hlt256 : topNat < 2 ^ 256 := by
      by_contra h
      have hge1 : 1 ≤ topNat / 2 ^ 256 := Nat.div_pos (by omega) (by positivity)
      omega
    have h7_nat := congrArg BitVec.toNat h7
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide : 2 ^ 32 < 2 ^ 64)),
      BitVec.toNat_zero, Nat.shiftRight_eq_div_pow] at h7_nat
    have hmod32 : (topNat / 2 ^ 224) % 2 ^ 32 = topNat / 2 ^ 224 := by
      apply Nat.mod_eq_of_lt
      exact Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hlt256)
    simp only [show 32 * 7 = 224 by decide] at h7_nat
    rw [hmod32, Nat.div_div_eq_div_mul, ← pow_add, show 224 + 23 = 247 by decide] at h7_nat
    by_contra h
    have hge1 : 1 ≤ topNat / 2 ^ 247 := Nat.div_pos (by omega) (by positivity)
    omega
  · intro hlt
    refine ⟨?_, fun k hk => ?_⟩
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide : 2 ^ 32 < 2 ^ 64)),
        BitVec.toNat_zero, Nat.shiftRight_eq_div_pow]
      have hlt23 : (topNat / 2 ^ (32 * 7)) % 2 ^ 32 < 2 ^ 23 := by
        have h1 : topNat / 2 ^ (32 * 7) < 2 ^ 23 :=
          Nat.div_lt_of_lt_mul (by rw [← pow_add]; simpa using hlt)
        exact lt_of_le_of_lt (Nat.mod_le _ _) h1
      exact Nat.div_eq_of_lt hlt23
    · have hpow : 2 ^ 247 ≤ 2 ^ (32 * k.val) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt hpow)]; simp

private theorem tailNat_lt_limit_iff (tailNat : Nat) :
    tailNat / 19 ^ N_QUINTS / TAIL_MIX_RADIX < 2 ^ TOP_BITS ↔ tailNat < TAIL_LIMIT := by
  rw [Nat.div_div_eq_div_mul]
  have hlim : TAIL_LIMIT = 2 ^ TOP_BITS * (19 ^ N_QUINTS * TAIL_MIX_RADIX) := by
    unfold TAIL_LIMIT; ring
  rw [hlim, Nat.div_lt_iff_lt_mul (by unfold TAIL_MIX_RADIX; positivity)]

/-- Phase 1 of `unpack_sig` (`[0..65]`): loads `tail1024`, extracts all 178 base-19 digits into
    `ADDR_NARR[0..177].q`, extracts `misc` (`qMsgHi + 18*(ctr0Hi + ...)`) into `x20`, checks `validTail`. -/
theorem us_phase1_tail (s : MachineState) (hpc : s.pc = VF_US_BASE)
    (hsp : s.getReg .x2 = DATA_BASE) (raw : Bytes SIG_BYTES)
    (hraw : readBuffer s 80 SIG_BYTES = raw) :
    let tailNat := (raw.extractLsb' 21912 1024).toNat
    ∃ st cyc t,
      st ≤ 10000 ∧ cyc ≤ 16200 ∧
      Steps verifyImage s st cyc t ∧
      t.getReg .x2 = US_SP_FRAME ∧
      t.getMem US_SP_FRAME = s.getReg .x1 ∧
      t.getMem (US_SP_FRAME + 8#64) = s.getReg .x8 ∧
      t.getMem (US_SP_FRAME + 16#64) = s.getReg .x9 ∧
      t.getMem (US_SP_FRAME + 24#64) = s.getReg .x18 ∧
      t.getMem (US_SP_FRAME + 32#64) = s.getReg .x19 ∧
      t.getMem (US_SP_FRAME + 40#64) = s.getReg .x20 ∧
      t.getMem (US_SP_FRAME + 48#64) = s.getReg .x21 ∧
      t.pc = (if tailNat < TAIL_LIMIT then VF_US_BASE + BitVec.ofNat 64 (4 * 66)
              else VF_US_BASE + BitVec.ofNat 64 (4 * 289)) ∧
      (tailNat < TAIL_LIMIT →
        TailLimbsHold t (tailNat / 19 ^ N_QUINTS / TAIL_MIX_RADIX) ∧
        t.getReg .x20 = BitVec.ofNat 64 ((tailNat / 19 ^ N_QUINTS) % TAIL_MIX_RADIX) ∧
        (∀ k : Fin N_NODES,
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) =
            BitVec.ofNat 64 (((tailNat % 19 ^ N_QUINTS) / 19 ^ k.val) % 19))) ∧
      RegsPreserved [.x1, .x2, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x19, .x20, .x28, .x29, .x30] s t ∧
      MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256),
                    (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES),
                    (US_SP_FRAME.toNat, DATA_BASE.toNat)] s t := by
  set tailNat := (raw.extractLsb' 21912 1024).toNat
  have htail_lt : tailNat < 2 ^ 1024 := (raw.extractLsb' 21912 1024).isLt
  -- Prologue `[0..13]`
  have hsubPro := CodeAt.sub codeAt_VF_unpack_sig 0 14 (by decide)
  have hoblPro : usSymPro.res.obligs s := by
    simp only [Result.obligs, usSymPro.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp, BitVec.add_zero]
    decide
  have hstPro := symRun_reloc usSymPro usIndepPro (by simpa [usBlkPro] using hsubPro) s hpc hoblPro
  set s1 := usSymPro.res.st.toState s (usSymPro.res.pc.eval s + (VF_US_BASE - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 14) := by
    rw [hs1, SymState.toState_pc]; simp only [usSymPro.res, E.eval]; decide
  have hregPro : RegsPreserved [.x2, .x8, .x9, .x18, .x19] s s1 := SymState.regsPreserved (by decide) s _
  have hmemPro : MemEqOutside [(US_SP_FRAME.toNat, DATA_BASE.toNat)] s s1 := by
    rw [hs1]; apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (US_SP_FRAME.toNat, DATA_BASE.toNat) (by simp)
    simp only [usSymPro.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hsp, BitVec.add_zero] at heq
       subst heq; revert h0; decide)
  have hs1_2 : s1.getReg .x2 = US_SP_FRAME := by
    rw [hs1, SymState.toState_getReg]; simp [usSymPro.res, RegFile.get, E.eval, BinOp.eval, hsp]; decide
  have hs1_sp :
      s1.getMem US_SP_FRAME = s.getReg .x1 ∧
      s1.getMem (US_SP_FRAME + 8#64) = s.getReg .x8 ∧
      s1.getMem (US_SP_FRAME + 16#64) = s.getReg .x9 ∧
      s1.getMem (US_SP_FRAME + 24#64) = s.getReg .x18 ∧
      s1.getMem (US_SP_FRAME + 32#64) = s.getReg .x19 ∧
      s1.getMem (US_SP_FRAME + 40#64) = s.getReg .x20 ∧
      s1.getMem (US_SP_FRAME + 48#64) = s.getReg .x21 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hs1, SymState.toState_getMem]; simp [usSymPro.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, US_SP_FRAME, DATA_BASE])
  have hraw1 : readBuffer s1 80 SIG_BYTES = raw := by
    rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    unfold MachineState.getByte
    rw [hmemPro _ (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng; left
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
      simp only [US_SP_FRAME, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega)]
  -- `us_tail_load` `[14..21]` (32 limbs)
  obtain ⟨s2, hstTL, hs2_pc, hs2_tl, hregTL, hmemTL⟩ :=
    us_tail_load_loop raw 32 0 (by decide) (by decide) s1 hs1_pc hraw1
      (by rw [hs1, SymState.toState_getReg]; simp [usSymPro.res, RegFile.get, E.eval, BinOp.eval])
      (by rw [hs1, SymState.toState_getReg]; simp [usSymPro.res, RegFile.get, E.eval, BinOp.eval, ADDR_TAIL])
      (by rw [hs1, SymState.toState_getReg]; simp [usSymPro.res, RegFile.get, E.eval])
      (by rw [hs1, SymState.toState_getReg]; simp [usSymPro.res, RegFile.get, E.eval])
  -- `us_q7_grp` init `[22..24]` + loop `[25..38]` (25 × 7 = 175 digits)
  have hstQI := symRun_reloc usSymQInit usIndepQInit (usSub 22 3 usBlkQInit rfl (by decide)) s2 hs2_pc
    (by simp [Result.obligs, usSymQInit.res, Oblig.all])
  set s3 := usSymQInit.res.st.toState s2 (usSymQInit.res.pc.eval s2 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 22)) - 0x1000#64)) with hs3
  have hs3_pc : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 25) := by
    rw [hs3, SymState.toState_pc]; simp only [usSymQInit.res, E.eval]; decide
  have hregQI : RegsPreserved [.x8, .x9, .x18] s2 s3 := SymState.regsPreserved (by decide) s2 _
  have hmemQI : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil usMemNilQInit s2 _
  obtain ⟨s4, hstQ7, hs4_pc, hs4_18, hs4_tl, hs4_q, hregQ7, hmemQ7⟩ :=
    us_q7_grp_loop tailNat htail_lt 25 0 (by decide) (by decide) s3 hs3_pc
      (by rw [hs3, SymState.toState_getReg]; simp [usSymQInit.res, RegFile.get, E.eval])
      (by rw [hs3, SymState.toState_getReg]; simp [usSymQInit.res, RegFile.get, E.eval])
      (by rw [hs3, SymState.toState_getReg]; simp [usSymQInit.res, RegFile.get, E.eval, ADDR_NARR])
      (fun k => by rw [hmemQI, Nat.mul_zero, pow_zero, Nat.div_one]; exact hs2_tl k (Nat.zero_le _))
  -- `us_q3` `[39..50]` (top 3 base-19 digits -> NARR[175..177].q)
  have hstQ3P := symRun_reloc usSymQ3Pre usIndepQ3Pre (usSub 39 2 usBlkQ3Pre rfl (by decide)) s4 hs4_pc
    (by simp [Result.obligs, usSymQ3Pre.res, Oblig.all])
  set s4a := usSymQ3Pre.res.st.toState s4 (usSymQ3Pre.res.pc.eval s4 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 39)) - 0x1000#64)) with hs4a
  have hs4a_pc : s4a.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 41) := by
    rw [hs4a, SymState.toState_pc]; simp only [usSymQ3Pre.res, E.eval]; decide
  have hregQ3P : RegsPreserved [.x10] s4 s4a := SymState.regsPreserved (by decide) s4 _
  have hmemQ3P : ∀ a, s4a.getMem a = s4.getMem a := SymState.memEq_of_nil usMemNilQ3Pre s4 _
  have hfJal3 : fetch verifyImage s4a = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 356)))) := by
    rw [CodeAt.fetch_at codeAt_VF_unpack_sig 41 0xe9dff0ef#32 rfl s4a hs4a_pc]; rfl
  have hstJal3 := Steps.of_jal_ra hfJal3
  set s4b := (s4a.setReg .x1 (s4a.pc + 4#64)).setPC (s4a.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 356))) with hs4b
  have hs4b_pc : s4b.pc = 0x1624#64 := by change s4a.pc + _ = _; rw [hs4a_pc]; decide
  have hs4b_ra : s4b.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 42) := by rw [hs4b, jal_getReg_x1, hs4a_pc]; decide
  obtain ⟨s5, hstDM3, hs5_pc, hs5_10, hs5_tl, hregDM3, hmemDM3⟩ :=
    divmodU32_spec codeAt_VF_divmod_u32 s4b hs4b_pc (tailNat / 19 ^ 175) (19 ^ 3)
      (lt_of_le_of_lt (Nat.div_le_self _ _) htail_lt) (by decide) (by decide)
      (by rw [hs4b, jal_getReg_ne _ _ _ (by decide), hs4a, SymState.toState_getReg]
          simp only [usSymQ3Pre.res, RegFile.get, E.eval, BinOp.eval]; decide)
      (fun k => by rw [hs4b, jal_getMem, hmemQ3P]; exact hs4_tl k)
  rw [hs4b_ra] at hs5_pc
  have hs5_pc' : s5.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 42) := by rw [hs5_pc]; decide
  have hstQ3M := symRun_reloc usSymQ3Mid usIndepQ3Mid (usSub 42 3 usBlkQ3Mid rfl (by decide)) s5 hs5_pc'
    (by simp [Result.obligs, usSymQ3Mid.res, Oblig.all])
  set s5a := usSymQ3Mid.res.st.toState s5 (usSymQ3Mid.res.pc.eval s5 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 42)) - 0x1000#64)) with hs5a
  have hs5a_pc : s5a.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 45) := by
    rw [hs5a, SymState.toState_pc]; simp only [usSymQ3Mid.res, E.eval]; decide
  have hregQ3M : RegsPreserved [.x5, .x6, .x7] s5 s5a := SymState.regsPreserved (by decide) s5 _
  have hmemQ3M : ∀ a, s5a.getMem a = s5.getMem a := SymState.memEq_of_nil usMemNilQ3Mid s5 _
  set q3Val := (tailNat / 19 ^ 175) % 19 ^ 3
  have hq3_lt : q3Val < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨s6, hstQ3, hs6_pc, _, _, hs6_q, hregQ3, hmemQ3⟩ :=
    us_q_inner_loop 45 (by decide) (by decide) 175 3 (by decide) (by decide)
      3 0 q3Val (by decide) (by decide) hq3_lt s5a hs5a_pc
      (by rw [hregQ3M .x10 (by decide), hs5_10])
      (by rw [hregQ3M .x18 (by decide), hregDM3 .x18 (by decide), hs4b, jal_getReg_ne _ _ _ (by decide),
            hregQ3P .x18 (by decide), hs4_18])
      (by rw [hs5a, SymState.toState_getReg]; simp [usSymQ3Mid.res, RegFile.get, E.eval])
      (by rw [hs5a, SymState.toState_getReg]; simp [usSymQ3Mid.res, RegFile.get, E.eval])
      (by rw [hs5a, SymState.toState_getReg]; simp [usSymQ3Mid.res, RegFile.get, E.eval])
  -- `us_misc`: `divmod_u32(TAIL_MIX_RADIX)` `[51..53]`
  have hdiv178 : tailNat / 19 ^ 175 / 19 ^ 3 = tailNat / 19 ^ N_QUINTS := by
    rw [Nat.div_div_eq_div_mul, ← pow_add]
  have hs6_tl : TailLimbsHold s6 (tailNat / 19 ^ N_QUINTS) := fun k => by
    rw [hmemQ3 _ (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng; left
      have := k.isLt; simp only [ADDR_TAIL, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
      hmemQ3M, ← hdiv178]
    exact hs5_tl k
  have hstMP := symRun_reloc usSymMiscPre usIndepMiscPre (usSub 51 2 usBlkMiscPre rfl (by decide)) s6 hs6_pc
    (by simp [Result.obligs, usSymMiscPre.res, Oblig.all])
  set s6a := usSymMiscPre.res.st.toState s6 (usSymMiscPre.res.pc.eval s6 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 51)) - 0x1000#64)) with hs6a
  have hs6a_pc : s6a.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 53) := by
    rw [hs6a, SymState.toState_pc]; simp only [usSymMiscPre.res, E.eval]; decide
  have hregMP : RegsPreserved [.x10] s6 s6a := SymState.regsPreserved (by decide) s6 _
  have hmemMP : ∀ a, s6a.getMem a = s6.getMem a := SymState.memEq_of_nil usMemNilMiscPre s6 _
  have hfJalM : fetch verifyImage s6a = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 404)))) := by
    rw [CodeAt.fetch_at codeAt_VF_unpack_sig 53 0xe6dff0ef#32 rfl s6a hs6a_pc]; rfl
  have hstJalM := Steps.of_jal_ra hfJalM
  set s6b := (s6a.setReg .x1 (s6a.pc + 4#64)).setPC (s6a.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 404))) with hs6b
  have hs6b_pc : s6b.pc = 0x1624#64 := by change s6a.pc + _ = _; rw [hs6a_pc]; decide
  have hs6b_ra : s6b.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 54) := by rw [hs6b, jal_getReg_x1, hs6a_pc]; decide
  obtain ⟨s6c, hstDMM, hs6c_pc, hs6c_10, hs6c_tl, hregDMM, hmemDMM⟩ :=
    divmodU32_spec codeAt_VF_divmod_u32 s6b hs6b_pc (tailNat / 19 ^ N_QUINTS) TAIL_MIX_RADIX
      (lt_of_le_of_lt (Nat.div_le_self _ _) htail_lt) (by decide) (by decide)
      (by rw [hs6b, jal_getReg_ne _ _ _ (by decide), hs6a, SymState.toState_getReg]
          simp [usSymMiscPre.res, RegFile.get, E.eval, BinOp.eval, TAIL_MIX_RADIX])
      (fun k => by rw [hs6b, jal_getMem, hmemMP]; exact hs6_tl k)
  rw [hs6b_ra] at hs6c_pc
  have hs6c_pc' : s6c.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 54) := by rw [hs6c_pc]; decide
  -- `[54..60]` (`s4 = misc` + chk init: `t0 = 0x1940, t1 = 0x1a00, t2 = limb[7] >>> 23`)
  have hoblCI : usSymChkInit.res.obligs s6c := by
    simp [Result.obligs, usSymChkInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
  have hstCI := symRun_reloc usSymChkInit usIndepChkInit (usSub 54 7 usBlkChkInit rfl (by decide)) s6c hs6c_pc' hoblCI
  set s7 := usSymChkInit.res.st.toState s6c (usSymChkInit.res.pc.eval s6c + ((VF_US_BASE + BitVec.ofNat 64 (4 * 54)) - 0x1000#64)) with hs7
  have hs7_pc : s7.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 61) := by
    rw [hs7, SymState.toState_pc]; simp only [usSymChkInit.res, E.eval]; decide
  have hregCI : RegsPreserved [.x5, .x6, .x7, .x20] s6c s7 := SymState.regsPreserved (by decide) s6c _
  have hmemCI : ∀ a, s7.getMem a = s6c.getMem a := SymState.memEq_of_nil usMemNilChkInit s6c _
  set topNat := tailNat / 19 ^ N_QUINTS / TAIL_MIX_RADIX
  have hs7_tl : TailLimbsHold s7 topNat := fun k => by rw [hmemCI]; exact hs6c_tl k
  have hs7_7 : s7.getReg .x7 = BitVec.ofNat 64 ((topNat / 2 ^ (32 * 7)) % 2 ^ 32) >>> 23 := by
    rw [hs7, SymState.toState_getReg]
    simp only [usSymChkInit.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    have hl7 : s6c.getMem 0x1938#64 = BitVec.ofNat 64 ((topNat / 2 ^ (32 * 7)) % 2 ^ 32) :=
      hs6c_tl ⟨7, by decide⟩
    change s6c.getMem 0x1938#64 >>> ((23#64 : Word).toNat % 64) = _
    rw [hl7]; rfl
  -- `[61..64]` `us_chk_top` (24 limbs: `8..31`) + `[65]` branch
  obtain ⟨s8, hstChk, hs8_pc, hs8_7, hregChk, hmemChk⟩ :=
    us_chk_top_loop topNat 24 8 (by decide) (by decide)
      (BitVec.ofNat 64 ((topNat / 2 ^ (32 * 7)) % 2 ^ 32) >>> 23) s7 hs7_pc
      (by rw [hs7, SymState.toState_getReg]; simp [usSymChkInit.res, RegFile.get, E.eval, BinOp.eval, ADDR_TAIL])
      (by rw [hs7, SymState.toState_getReg]; simp [usSymChkInit.res, RegFile.get, E.eval, BinOp.eval, ADDR_TAIL])
      hs7_7 hs7_tl
  have hstBr := symRun_reloc usSymChkBr usIndepChkBr (usSub 65 1 usBlkChkBr rfl (by decide)) s8 hs8_pc
    (by simp [Result.obligs, usSymChkBr.res, Oblig.all])
  set s9 := usSymChkBr.res.st.toState s8 (usSymChkBr.res.pc.eval s8 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 65)) - 0x1000#64)) with hs9
  have hregBr : RegsPreserved [] s8 s9 := SymState.regsPreserved (by decide) s8 _
  have hmemBr : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil usMemNilChkBr s8 _
  have htop_lt1024 : topNat < 2 ^ 1024 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt (Nat.div_le_self _ _) htail_lt)
  have hvalid_iff : s8.getReg .x7 = 0#64 ↔ tailNat < TAIL_LIMIT := by
    rw [hs8_7, topNat_lt_pow247_iff_limbs_zero topNat htop_lt1024, tailNat_lt_limit_iff]
  have hs9_pc : s9.pc = if tailNat < TAIL_LIMIT then VF_US_BASE + BitVec.ofNat 64 (4 * 66)
                        else VF_US_BASE + BitVec.ofNat 64 (4 * 289) := by
    rw [hs9, SymState.toState_pc]; simp only [usSymChkBr.res, E.eval, CmpOp.eval]
    by_cases hval : tailNat < TAIL_LIMIT
    · have h0 : s8.getReg .x7 = 0#64 := hvalid_iff.mpr hval
      simp only [hval, ↓reduceIte, h0, bne_self_eq_false, Bool.false_eq_true]; decide
    · have hne : s8.getReg .x7 ≠ 0#64 := fun h => hval (hvalid_iff.mp h)
      have hbne : (s8.getReg .x7 != 0#64) = true := bne_iff_ne.mpr hne
      simp only [hval, ↓reduceIte, hbne]; decide
  have hmem19 : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256),
                              (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES)] s1 s9 := by
    intro a ha
    have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256) (by simp)
    have h1 := ha (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES) (by simp)
    rw [hmemBr, hmemChk, hmemCI,
      hmemDMM a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0),
      hs6b, jal_getMem, hmemMP,
      hmemQ3 a (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng
        exact h1.imp (fun h => lt_of_lt_of_le h (Nat.le_add_right _ _))
          (fun h => le_trans (Nat.add_le_add_left (by decide) _) h)),
      hmemQ3M, hmemDM3 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0),
      hs4b, jal_getMem, hmemQ3P,
      hmemQ7 a (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl
        · exact h0
        · exact h1.imp (fun h => by simpa using h) (fun h => le_trans (Nat.add_le_add_left (by decide) _) h)),
      hmemQI, hmemTL a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simpa using h0)]
  have hmem19_sp : ∀ off : Nat, off ≤ 48 → s9.getMem (US_SP_FRAME + BitVec.ofNat 64 off) = s1.getMem (US_SP_FRAME + BitVec.ofNat 64 off) :=
    fun off hoff => hmem19 _ (fun rng hrng => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;> (right; simp only [US_SP_FRAME, ADDR_TAIL, ADDR_NARR, N_NODES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  have hreg19 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x19, .x20, .x28, .x29, .x30] s1 s9 := fun r hr => by
    have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    rw [hregBr r (by simp),
      hregChk r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregCI r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregDMM r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hs6b, jal_getReg_ne _ _ _ hr1,
      hregMP r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregQ3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregQ3M r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregDM3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hs4b, jal_getReg_ne _ _ _ hr1,
      hregQ3P r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregQ7 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregQI r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregTL r (fun hm => hr (reg_mem_of_subset rfl hm))]
  have hmod178_digit : ∀ k : Nat, k < 178 →
      (tailNat / 19 ^ k) % 19 = ((tailNat % 19 ^ N_QUINTS) / 19 ^ k) % 19 := fun k hk => by
    have hpow : 19 ^ N_QUINTS = 19 ^ k * (19 * 19 ^ (178 - k - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; unfold N_QUINTS; omega
    have hd := Nat.div_add_mod tailNat (19 ^ N_QUINTS)
    have hX : tailNat = 19 ^ k * (19 * (19 ^ (178 - k - 1) * (tailNat / 19 ^ N_QUINTS))) + tailNat % 19 ^ N_QUINTS := by
      have h1' : 19 ^ N_QUINTS * (tailNat / 19 ^ N_QUINTS) = 19 ^ k * (19 * (19 ^ (178 - k - 1) * (tailNat / 19 ^ N_QUINTS))) := by
        rw [hpow]; ring
      omega
    conv_lhs => rw [hX, Nat.mul_add_div (by positivity : 0 < 19 ^ k), Nat.mul_add_mod_self_left]
  refine ⟨_, _, s9,
    by simp only [usSymPro.res, usSymQInit.res, usSymQ3Pre.res, usSymQ3Mid.res, usSymMiscPre.res, usSymChkInit.res, usSymChkBr.res]; omega,
    by simp only [usSymPro.res, usSymQInit.res, usSymQ3Pre.res, usSymQ3Mid.res, usSymMiscPre.res, usSymChkInit.res, usSymChkBr.res]; omega,
    ((((((((((((((hstPro.trans hstTL).trans hstQI).trans hstQ7).trans hstQ3P).trans hstJal3).trans hstDM3).trans hstQ3M).trans hstQ3).trans hstMP).trans hstJalM).trans hstDMM).trans hstCI).trans hstChk).trans hstBr),
    by rw [hreg19 .x2 (by decide), hs1_2],
    by have := hmem19_sp 0 (by decide); simp only [BitVec.add_zero] at this; rw [this, hs1_sp.1],
    by rw [hmem19_sp 8 (by decide), hs1_sp.2.1],
    by rw [hmem19_sp 16 (by decide), hs1_sp.2.2.1],
    by rw [hmem19_sp 24 (by decide), hs1_sp.2.2.2.1],
    by rw [hmem19_sp 32 (by decide), hs1_sp.2.2.2.2.1],
    by rw [hmem19_sp 40 (by decide), hs1_sp.2.2.2.2.2.1],
    by rw [hmem19_sp 48 (by decide), hs1_sp.2.2.2.2.2.2],
    hs9_pc, ?_, ?_, ?_⟩
  · intro _
    refine ⟨fun k => by rw [hmemBr, hmemChk]; exact hs7_tl k, ?_, ?_⟩
    · rw [hregBr .x20 (by decide), hregChk .x20 (by decide), hs7, SymState.toState_getReg]
      simp only [usSymChkInit.res, RegFile.get, E.eval, BinOp.eval, hs6c_10, BitVec.add_zero]
    · intro k
      have hk_lt : k.val < N_NODES := k.isLt; unfold N_NODES at hk_lt
      rw [hmemBr, hmemChk, hmemCI,
        hmemDMM _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp [ADDR_TAIL, ADDR_NARR, BitVec.toNat_add]; omega),
        hs6b, jal_getMem, hmemMP]
      by_cases h175 : k.val < 175
      · rw [hmemQ3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_NARR, BitVec.toNat_add]; omega),
          hmemQ3M, hmemDM3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp [ADDR_TAIL, ADDR_NARR, BitVec.toNat_add]; omega),
          hs4b, jal_getMem, hmemQ3P, hs4_q k.val (Nat.zero_le _) h175, hmod178_digit k.val (by omega)]
      · have h1 := hs6_q (k.val - 175) (by have := k.isLt; unfold N_NODES at this; omega)
        simp only [Nat.add_zero, show 175 + (k.val - 175) = k.val by omega] at h1
        rw [h1]; congr 1; rw [← hmod178_digit k.val (by have := k.isLt; unfold N_NODES at this; omega)]
        set X := tailNat / 19 ^ 175
        set j := k.val - 175
        have hj : j < 3 := by have := k.isLt; unfold N_NODES at this; omega
        have hpow : 19 ^ 3 = 19 ^ j * (19 * 19 ^ (3 - j - 1)) := by rw [← pow_succ', ← pow_add]; congr 1; omega
        have hd := Nat.div_add_mod X (19 ^ 3)
        have hX : X = 19 ^ j * (19 * (19 ^ (3 - j - 1) * (X / 19 ^ 3))) + X % 19 ^ 3 := by
          have h1' : 19 ^ 3 * (X / 19 ^ 3) = 19 ^ j * (19 * (19 ^ (3 - j - 1) * (X / 19 ^ 3))) := by rw [hpow]; ring
          omega
        have h2 : (X / 19 ^ j) % 19 = (X % 19 ^ 3 / 19 ^ j) % 19 := by
          conv_lhs => rw [hX, Nat.mul_add_div (by positivity : 0 < 19 ^ j), Nat.mul_add_mod_self_left]
        rw [← h2, Nat.div_div_eq_div_mul, ← pow_add, show 175 + j = k.val by omega]
  · intro r hr
    rw [hreg19 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregPro r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a ha
    have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256) (by simp)
    have h1 := ha (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES) (by simp)
    have h2 := ha (US_SP_FRAME.toNat, DATA_BASE.toNat) (by simp)
    rw [hmem19 a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> assumption),
      hmemPro a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h2)]

/-! ### Phase 2 Helpers (`us_mid_zero`, `us_mid_copy`, `us_phase2_top_mid`) -/

private theorem us_mid_zero_loop :
    ∀ (rem i : Nat) (_hi : i + rem = 17) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 143) →
      s.getReg .x5 = ADDR_MIDBUF + BitVec.ofNat 64 (8 * i) →
      s.getReg .x6 = ADDR_MIDBUF + 136#64 →
      ∃ t,
        Steps verifyImage s (3 * rem) (3 * rem) t ∧
        t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 146) ∧
        (∀ j, i ≤ j → j < 17 → t.getMem (ADDR_MIDBUF + BitVec.ofNat 64 (8 * j)) = 0#64) ∧
        RegsPreserved [.x5] s t ∧
        MemEqOutside [(ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 136)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc h5 h6
    have hi_lt : i < 17 := by omega
    have hobl : usSymMZLoop.res.obligs s := by
      simp only [Result.obligs, usSymMZLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5,
        BitVec.add_zero, and_true, true_and]
      apply accessValid_of_nat <;> (simp only [ADDR_MIDBUF, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst := symRun_reloc usSymMZLoop usIndepMZLoop (usSub 143 3 usBlkMZLoop rfl (by decide)) s hpc hobl
    set s1 := usSymMZLoop.res.st.toState s (usSymMZLoop.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 143)) - 0x1000#64)) with hs1
    have hreg : RegsPreserved [.x5] s s1 := SymState.regsPreserved (by decide) s _
    have hmem : MemEqOutside [(ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 8 * (i + 1))] s s1 := by
      rw [hs1]; apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 8 * (i + 1)) (by simp)
      simp only [usSymMZLoop.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; simp only [Addr.eval, E.eval, h5, BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hs1_slot : s1.getMem (ADDR_MIDBUF + BitVec.ofNat 64 (8 * i)) = 0#64 := by
      rw [hs1, SymState.toState_getMem]; simp [usSymMZLoop.res, memEval, Addr.eval, E.eval, h5]
    have hcmp : (ADDR_MIDBUF + BitVec.ofNat 64 (8 * i) + 8#64).ult (ADDR_MIDBUF + 136#64) = decide (i + 1 < 17) := by
      rw [bv_ult_eq]; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat]
      by_cases hlt : i + 1 < 17 <;> (simp [hlt]; omega)
    cases m with
    | zero =>
      have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 146) := by
        rw [hs1, SymState.toState_pc]; simp only [usSymMZLoop.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show ¬ (i + 1 < 17) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      refine ⟨s1, Steps.of_eq hst (by simp [usSymMZLoop.res]) (by simp [usSymMZLoop.res]), hs1_pc, ?_, hreg,
        hmem.mono (fun a ha rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 136) (by simp); omega)⟩
      intro j hj1 hj2; have hjeq : j = i := by omega
      rw [hjeq]; exact hs1_slot
    | succ m' =>
      have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 143) := by
        rw [hs1, SymState.toState_pc]; simp only [usSymMZLoop.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show i + 1 < 17 by omega, decide_true, ↓reduceIte]
        decide
      obtain ⟨t, hstT, htpc, htz, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s1 hs1_pc
          (by rw [hs1, SymState.toState_getReg]; simp only [usSymMZLoop.res, RegFile.get, E.eval, BinOp.eval, h5,
                BitVec.add_assoc, bv_ofNat_add]; congr 1)
          (by rw [hreg .x6 (by decide), h6])
      refine ⟨t, Steps.of_eq (hst.trans hstT) (by simp [usSymMZLoop.res]; omega) (by simp [usSymMZLoop.res]; omega),
        htpc, ?_, hreg.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro j hj1 hj2
        by_cases hgt : i + 1 ≤ j
        · exact htz j hgt hj2
        · have hjeq : j = i := by omega
          rw [hjeq, hmemT _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_MIDBUF, BitVec.toNat_add]; omega)]
          exact hs1_slot
      · refine (hmem.mono ?_).trans (hmemT.mono ?_)
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 136) (by simp); omega
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 136) (by simp); omega

private theorem us_mid_copy_loop (raw : Bytes SIG_BYTES) :
    ∀ (rem i : Nat) (_hi : i + rem = 121) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 152) →
      readBuffer s 80 SIG_BYTES = raw →
      s.getReg .x5 = BitVec.ofNat 64 (80 + 2618) →
      s.getReg .x6 = ADDR_MIDBUF →
      s.getReg .x7 = BitVec.ofNat 64 i →
      s.getReg .x28 = 121#64 →
      ∃ t,
        Steps verifyImage s (6 * rem) (6 * rem) t ∧
        t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 158) ∧
        (∀ j, i ≤ j → j < 121 → t.getByte (ADDR_MIDBUF + BitVec.ofNat 64 j) = raw.extractLsb' (20944 + 8 * j) 8) ∧
        (∀ a : Word, (a.toNat < ADDR_MIDBUF.toNat + i ∨ ADDR_MIDBUF.toNat + 121 ≤ a.toNat) → t.getByte a = s.getByte a) ∧
        RegsPreserved [.x7, .x29, .x30] s t ∧
        MemEqOutside [(ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 136)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc hraw h5 h6 h7 h28
    have hi_lt : i < 121 := by omega
    have hst1 := symRun_reloc usSymMCAddr1 usIndepMCAddr1 (usSub 152 1 usBlkMCAddr1 rfl (by decide)) s hpc
      (by simp [Result.obligs, usSymMCAddr1.res, Oblig.all])
    set s1 := usSymMCAddr1.res.st.toState s (usSymMCAddr1.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 152)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 153) := by
      rw [hs1, SymState.toState_pc]; simp only [usSymMCAddr1.res, E.eval]; decide
    have hreg1 : RegsPreserved [.x29] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemNilMCAddr1 s _
    have hs1_29 : s1.getReg .x29 = BitVec.ofNat 64 (80 + 2618 + i) := by
      rw [hs1, SymState.toState_getReg]; simp only [usSymMCAddr1.res, RegFile.get, E.eval, BinOp.eval, h5, h7, bv_ofNat_add]
    have hfL : fetch verifyImage s1 = some (.base (.LBU .x30 .x29 0#12)) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig 153 0x000ecf03#32 rfl s1 hs1_pc]; rfl
    have hvL : accessValid (s1.getReg .x29 + signExtend12 0#12) 1 = true := by
      rw [hs1_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega) (by omega)
    have hstL := Steps.of_lbu hfL hvL
    set s2 := (s1.setReg .x30 ((s1.getByte (s1.getReg .x29 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64) with hs2
    have hs2_pc : s2.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 154) := by change s1.pc + 4#64 = _; rw [hs1_pc]; decide
    have hs2_30 : s2.getReg .x30 = (raw.extractLsb' (20944 + 8 * i) 8).zeroExtend 64 := by
      rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1_29,
        show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      apply congrArg (BitVec.zeroExtend 64)
      have hb : s1.getByte (BitVec.ofNat 64 (80 + 2618 + i)) = s.getByte (BitVec.ofNat 64 (80 + 2618 + i)) := by
        unfold MachineState.getByte; rw [hmem1]
      rw [hb]
      have hrb := readBuffer_slice_eq s 80 (2618 + i) 1 SIG_BYTES (by unfold SIG_BYTES; omega)
      rw [hraw] at hrb
      have h1 : readBuffer s (80 + (2618 + i)) 1 = s.getByte (BitVec.ofNat 64 (80 + 2618 + i)) := by
        apply BitVec.eq_of_getLsbD_eq; intro bit hbit
        rw [readBuffer_getLsbD s _ 1 bit hbit]; simp only [Nat.div_eq_of_lt hbit, Nat.mod_eq_of_lt hbit, Nat.add_zero, show 80 + (2618 + i) = 80 + 2618 + i by omega]
      rw [← h1, hrb]; congr 1; omega
    have hst2 := symRun_reloc usSymMCAddr2 usIndepMCAddr2 (usSub 154 1 usBlkMCAddr2 rfl (by decide)) s2 hs2_pc
      (by simp [Result.obligs, usSymMCAddr2.res, Oblig.all])
    set s3 := usSymMCAddr2.res.st.toState s2 (usSymMCAddr2.res.pc.eval s2 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 154)) - 0x1000#64)) with hs3
    have hs3_pc : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 155) := by
      rw [hs3, SymState.toState_pc]; simp only [usSymMCAddr2.res, E.eval]; decide
    have hreg2 : RegsPreserved [.x29] s2 s3 := SymState.regsPreserved (by decide) s2 _
    have hmem2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil usMemNilMCAddr2 s2 _
    have hs2_6 : s2.getReg .x6 = ADDR_MIDBUF := by
      rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hreg1 .x6 (by decide), h6]
    have hs2_7 : s2.getReg .x7 = BitVec.ofNat 64 i := by
      rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hreg1 .x7 (by decide), h7]
    have hs3_29 : s3.getReg .x29 = ADDR_MIDBUF + BitVec.ofNat 64 i := by
      rw [hs3, SymState.toState_getReg]; simp only [usSymMCAddr2.res, RegFile.get, E.eval, BinOp.eval, hs2_6, hs2_7]
    have hs3_30 : s3.getReg .x30 = (raw.extractLsb' (20944 + 8 * i) 8).zeroExtend 64 := by
      rw [hreg2 .x30 (by decide), hs2_30]
    have hfS : fetch verifyImage s3 = some (.base (.SB .x29 .x30 0#12)) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig 155 0x01ee8023#32 rfl s3 hs3_pc]; rfl
    have hvS : accessValid (s3.getReg .x29 + signExtend12 0#12) 1 = true := by
      rw [hs3_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by simp only [ADDR_MIDBUF, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by omega)
    have hstS := Steps.of_sb hfS hvS
    set s4 := (s3.setByte (s3.getReg .x29 + signExtend12 0#12) ((s3.getReg .x30).truncate 8)).setPC (s3.pc + 4#64) with hs4
    have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 156) := by change s3.pc + 4#64 = _; rw [hs3_pc]; decide
    have hstP := symRun_reloc usSymMCPost usIndepMCPost (usSub 156 2 usBlkMCPost rfl (by decide)) s4 hs4_pc
      (by simp [Result.obligs, usSymMCPost.res, Oblig.all])
    set s5 := usSymMCPost.res.st.toState s4 (usSymMCPost.res.pc.eval s4 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 156)) - 0x1000#64)) with hs5
    have hregP : RegsPreserved [.x7] s4 s5 := SymState.regsPreserved (by decide) s4 _
    have hmemP : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil usMemNilMCPost s4 _
    have hreg05 : RegsPreserved [.x7, .x29, .x30] s s5 := fun r hr => by
      have hr30 : r ≠ .x30 := fun h => hr (by subst h; decide)
      rw [hregP r (fun hm => hr (reg_mem_of_subset rfl hm)), hs4, MachineState.getReg_setPC, getReg_setByte,
        hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs2, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ hr30.symm, hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hs4_7 : s4.getReg .x7 = BitVec.ofNat 64 i := by
      rw [hs4, MachineState.getReg_setPC, getReg_setByte, hreg2 .x7 (by decide), hs2, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (by decide), hreg1 .x7 (by decide), h7]
    have hs4_28 : s4.getReg .x28 = 121#64 := by
      rw [hs4, MachineState.getReg_setPC, getReg_setByte, hreg2 .x28 (by decide), hs2, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (by decide), hreg1 .x28 (by decide), h28]
    have hs5_bi : s5.getByte (ADDR_MIDBUF + BitVec.ofNat 64 i) = raw.extractLsb' (20944 + 8 * i) 8 := by
      unfold MachineState.getByte; rw [hmemP, hs4, MachineState.getMem_setPC]
      change (s3.setByte _ _).getByte _ = _
      rw [hs3_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, getByte_setByte_eq, hs3_30]
      apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hb, show b < 64 by omega]
    have hs5_bne : ∀ a, a ≠ ADDR_MIDBUF + BitVec.ofNat 64 i → s5.getByte a = s.getByte a := fun a hne => by
      unfold MachineState.getByte; rw [hmemP, hs4, MachineState.getMem_setPC]
      change (s3.setByte _ _).getByte a = _
      rw [hs3_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, getByte_setByte_ne _ _ _ _ hne]
      unfold MachineState.getByte; rw [hmem2, hs2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hmem05 : MemEqOutside [(ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 136)] s s5 := fun a ha => by
      have h0 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 136) (by simp)
      rw [hmemP, hs4, MachineState.getMem_setPC]
      rw [hs3_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, getMem_setByte_ne _ _ _ _
        (fun heq => by have := congrArg BitVec.toNat heq; rw [alignToDword_toNat] at this; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega),
        hmem2, hs2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hcmp : (BitVec.ofNat 64 i + 1#64).ult 121#64 = decide (i + 1 < 121) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; rfl
    have hst05 : Steps verifyImage s 6 6 s5 :=
      Steps.of_eq ((((hst1.trans hstL).trans hst2).trans hstS).trans hstP)
        (by simp [usSymMCAddr1.res, usSymMCAddr2.res, usSymMCPost.res])
        (by simp [usSymMCAddr1.res, usSymMCAddr2.res, usSymMCPost.res])
    cases m with
    | zero =>
      have hs5_pc : s5.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 158) := by
        rw [hs5, SymState.toState_pc]; simp only [usSymMCPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs4_7, hs4_28, hcmp, show ¬ (i + 1 < 121) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      refine ⟨s5, by simpa using hst05, hs5_pc, ?_, ?_, hreg05, hmem05⟩
      · intro j hj1 hj2
        have hjeq : j = i := by omega
        rw [hjeq]; exact hs5_bi
      · intro a ha; apply hs5_bne; intro heq
        have := congrArg BitVec.toNat heq; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at ha this; omega
    | succ m' =>
      have hs5_pc : s5.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 152) := by
        rw [hs5, SymState.toState_pc]; simp only [usSymMCPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs4_7, hs4_28, hcmp, show i + 1 < 121 by omega, decide_true, ↓reduceIte]
        decide
      have hraw5 : readBuffer s5 80 SIG_BYTES = raw := by
        rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        have hb : s5.getByte (BitVec.ofNat 64 (80 + k)) = s.getByte (BitVec.ofNat 64 (80 + k)) :=
          hs5_bne _ (fun heq => by
            have := congrArg BitVec.toNat heq
            simp only [ADDR_MIDBUF, SIG_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat] at hk' this; omega)
        rw [hb]
      obtain ⟨t, hstT, htpc, htb, htbout, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s5 hs5_pc hraw5
          (by rw [hreg05 .x5 (by decide), h5]) (by rw [hreg05 .x6 (by decide), h6])
          (by rw [hs5, SymState.toState_getReg]; simp only [usSymMCPost.res, RegFile.get, E.eval, BinOp.eval, hs4_7, bv_ofNat_add])
          (by rw [hreg05 .x28 (by decide), h28])
      refine ⟨t, Steps.of_eq (hst05.trans hstT) (by omega) (by omega), htpc, ?_, ?_,
        hreg05.trans hregT (fun _ h => h) (fun _ h => h), hmem05.trans hmemT⟩
      · intro j hj1 hj2
        by_cases hgt : i + 1 ≤ j
        · exact htb j hgt hj2
        · have hjeq : j = i := by omega
          rw [hjeq, htbout _ (by left; simp [ADDR_MIDBUF, BitVec.toNat_add]; omega)]; exact hs5_bi
      · intro a ha
        rw [htbout a (by omega)]
        exact hs5_bne a (fun heq => by have := congrArg BitVec.toNat heq; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at ha this; omega)

private theorem bv_word_of_limbs (topNat : Nat) (htop : topNat < 2 ^ TOP_BITS) (w : Nat) (_hw : w < 4) :
    (BitVec.ofNat 64 ((topNat / 2 ^ (32 * (2 * w))) % 2 ^ 32) |||
     (BitVec.ofNat 64 ((topNat / 2 ^ (32 * (2 * w + 1))) % 2 ^ 32) <<< 32)) =
      (BitVec.ofNat TOP_BITS topNat).extractLsb' (64 * w) 64 := by
  have hlo : (topNat / 2 ^ (32 * (2 * w))) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hhi : (topNat / 2 ^ (32 * (2 * w + 1))) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hsum : (topNat / 2 ^ (32 * (2 * w))) % 2 ^ 32 +
      ((topNat / 2 ^ (32 * (2 * w + 1))) % 2 ^ 32) * 2 ^ 32 < 2 ^ 64 := by omega
  rw [bv_or_shift_eq_add hlo (by decide) (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htop,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hsum]
  set X := topNat / 2 ^ (64 * w)
  have h1 : topNat / 2 ^ (32 * (2 * w)) = X := by congr 2; omega
  have h2 : topNat / 2 ^ (32 * (2 * w + 1)) = X / 2 ^ 32 := by
    rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
  rw [h1, h2]
  have h3 := Nat.div_add_mod (X % 2 ^ 64) (2 ^ 32)
  have h4 : (X % 2 ^ 64) % 2 ^ 32 = X % 2 ^ 32 := Nat.mod_mod_of_dvd X (by decide)
  have h5 : (X % 2 ^ 64) / 2 ^ 32 = (X / 2 ^ 32) % 2 ^ 32 := by
    have h6 := Nat.div_add_mod X (2 ^ 64)
    have h7 : X = 2 ^ 32 * (2 ^ 32 * (X / 2 ^ 64)) + X % 2 ^ 64 := by
      have : 2 ^ 64 * (X / 2 ^ 64) = 2 ^ 32 * (2 ^ 32 * (X / 2 ^ 64)) := by ring
      omega
    have h8 : X / 2 ^ 32 = 2 ^ 32 * (X / 2 ^ 64) + (X % 2 ^ 64) / 2 ^ 32 := by
      conv_lhs => rw [h7, Nat.mul_add_div (by positivity : 0 < 2 ^ 32)]
    rw [h8, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (show X % 2 ^ 64 < 2 ^ 32 * 2 ^ 32 from Nat.mod_lt X (by decide)))]
  rw [h4, h5] at h3; omega

private theorem bv_merge_words (topBits : BitVec TOP_BITS) (a b : Nat) (hb1 : 1 ≤ b) (hb2 : b < 64) :
    ((topBits.extractLsb' (64 * a) 64 >>> b) ||| (topBits.extractLsb' (64 * (a + 1)) 64 <<< (64 - b))) =
      topBits.extractLsb' (64 * a + b) 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases hlt : i < 64 - b
  · have hsum : b + i < 64 := by omega
    simp [hlt, hsum, show 64 * a + (b + i) = 64 * a + b + i by omega]
  · have hge : ¬ (b + i < 64) := by omega
    have hsub : i - (64 - b) < 64 := by omega
    simp [hlt, hge, hsub, show 64 * (a + 1) + (i - (64 - b)) = 64 * a + b + i by omega]

/-- Phase 2 of `unpack_sig` (`[66..166]`): unpacks `ADDR_SALT`, `ADDR_HMSG_TGT1`, `ADDR_CTRS`,
    zeroes+fills `ADDR_MIDBUF` (`MidBufHolds (allMid.zeroExtend 1088)`), initializes chain loop. -/
theorem us_phase2_top_mid (s : MachineState) (hpc : s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 66))
    (raw : Bytes SIG_BYTES) (hraw : readBuffer s 80 SIG_BYTES = raw)
    (hvalid : (raw.extractLsb' 21912 1024).toNat < TAIL_LIMIT)
    (htl : TailLimbsHold s ((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS / TAIL_MIX_RADIX))
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (((raw.extractLsb' 21912 1024).toNat / 19 ^ N_QUINTS) % TAIL_MIX_RADIX)) :
    let tailNat := (raw.extractLsb' 21912 1024).toNat
    let topBits : BitVec TOP_BITS := BitVec.ofNat TOP_BITS (tailNat / 19 ^ N_QUINTS / TAIL_MIX_RADIX)
    let allMid : BitVec 1014 := topBits.extractLsb' 0 46 ++ raw.extractLsb' 20944 968
    ∃ st cyc t,
      st ≤ 950 ∧ cyc ≤ 950 ∧
      Steps verifyImage s st cyc t ∧
      t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 167) ∧
      t.getMem ADDR_SALT = saltLo (decodeSig raw).salt ∧
      t.getMem (ADDR_SALT + 8#64) = saltHi (decodeSig raw).salt ∧
      t.getMem (ADDR_SALT + 16#64) = BitVec.ofNat 64 (saltTop1 (decodeSig raw).salt) ∧
      t.getMem ADDR_HMSG_TGT1 = BitVec.ofNat 64 ((tailNat / 19 ^ N_QUINTS) % 18) ∧
      (∀ l : Fin 4, t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = ((decodeSig raw).ht l).ctr.zeroExtend 64) ∧
      MidBufHolds t (allMid.zeroExtend 1088) ∧
      t.getReg .x8 = 80#64 ∧
      t.getReg .x9 = ADDR_NARR ∧
      t.getReg .x18 = 0#64 ∧
      t.getReg .x19 = BitVec.ofNat 64 N_CHAIN ∧
      t.getReg .x20 = 0#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x18, .x19, .x20, .x21, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(ADDR_SALT.toNat, ADDR_CTRS.toNat + 32),
                    (ADDR_HMSG_TGT1.toNat, ADDR_HMSG_TGT1.toNat + 8),
                    (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 136)] s t := by
  set tailNat := (raw.extractLsb' 21912 1024).toNat
  set r0 := tailNat / 19 ^ N_QUINTS
  set misc := r0 % TAIL_MIX_RADIX
  set topNat := r0 / TAIL_MIX_RADIX
  set topBits : BitVec TOP_BITS := BitVec.ofNat TOP_BITS topNat
  set allMid : BitVec 1014 := topBits.extractLsb' 0 46 ++ raw.extractLsb' 20944 968
  have htop_lt : topNat < 2 ^ TOP_BITS := (tailNat_lt_limit_iff tailNat).mpr hvalid
  have hmisc_lt : misc < TAIL_MIX_RADIX := Nat.mod_lt _ (by decide)
  -- 1. Load T0..T3 and `s5 = remMid` (`[66..85]`)
  have hstTL := symRun_reloc usSymTopLoad usIndepTopLoad (usSub 66 20 usBlkTopLoad rfl (by decide)) s hpc
    (by simp [Result.obligs, usSymTopLoad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
  set s1 := usSymTopLoad.res.st.toState s (usSymTopLoad.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 66)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 86) := by
    rw [hs1, SymState.toState_pc]; simp only [usSymTopLoad.res, E.eval]; decide
  have hregTL : RegsPreserved [.x5, .x6, .x7, .x21, .x28, .x29, .x30] s s1 := SymState.regsPreserved (by decide) s _
  have hmemTL : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemNilTopLoad s _
  have htl0 : s.getMem 0x1900#64 = BitVec.ofNat 64 ((topNat / 2 ^ (32 * 0)) % 2 ^ 32) := htl ⟨0, by decide⟩
  have htl1 : s.getMem 0x1908#64 = BitVec.ofNat 64 ((topNat / 2 ^ (32 * 1)) % 2 ^ 32) := htl ⟨1, by decide⟩
  have htl2 : s.getMem 0x1910#64 = BitVec.ofNat 64 ((topNat / 2 ^ (32 * 2)) % 2 ^ 32) := htl ⟨2, by decide⟩
  have htl3 : s.getMem 0x1918#64 = BitVec.ofNat 64 ((topNat / 2 ^ (32 * 3)) % 2 ^ 32) := htl ⟨3, by decide⟩
  have htl4 : s.getMem 0x1920#64 = BitVec.ofNat 64 ((topNat / 2 ^ (32 * 4)) % 2 ^ 32) := htl ⟨4, by decide⟩
  have htl5 : s.getMem 0x1928#64 = BitVec.ofNat 64 ((topNat / 2 ^ (32 * 5)) % 2 ^ 32) := htl ⟨5, by decide⟩
  have htl6 : s.getMem 0x1930#64 = BitVec.ofNat 64 ((topNat / 2 ^ (32 * 6)) % 2 ^ 32) := htl ⟨6, by decide⟩
  have htl7 : s.getMem 0x1938#64 = BitVec.ofNat 64 ((topNat / 2 ^ (32 * 7)) % 2 ^ 32) := htl ⟨7, by decide⟩
  have hs1_T0 : s1.getReg .x6 = topBits.extractLsb' 0 64 := by
    rw [hs1, SymState.toState_getReg]; simp only [usSymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      show (32#64 : Word).toNat % 64 = 32 from rfl, htl0, htl1]
    exact bv_word_of_limbs topNat htop_lt 0 (by decide)
  have hs1_T1 : s1.getReg .x7 = topBits.extractLsb' 64 64 := by
    rw [hs1, SymState.toState_getReg]; simp only [usSymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      show (32#64 : Word).toNat % 64 = 32 from rfl, htl2, htl3]
    exact bv_word_of_limbs topNat htop_lt 1 (by decide)
  have hs1_T2 : s1.getReg .x28 = topBits.extractLsb' 128 64 := by
    rw [hs1, SymState.toState_getReg]; simp only [usSymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      show (32#64 : Word).toNat % 64 = 32 from rfl, htl4, htl5]
    exact bv_word_of_limbs topNat htop_lt 2 (by decide)
  have hs1_T3 : s1.getReg .x29 = topBits.extractLsb' 192 64 := by
    rw [hs1, SymState.toState_getReg]; simp only [usSymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      show (32#64 : Word).toNat % 64 = 32 from rfl, htl6, htl7]
    exact bv_word_of_limbs topNat htop_lt 3 (by decide)
  have hs1_rem : s1.getReg .x21 = (topBits.extractLsb' 0 46).zeroExtend 64 := by
    rw [hs1, SymState.toState_getReg]
    simp only [usSymTopLoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      show (32#64 : Word).toNat % 64 = 32 from rfl, show (18#64 : Word).toNat % 64 = 18 from rfl, htl0, htl1]
    have hT0 := bv_word_of_limbs topNat htop_lt 0 (by decide)
    change ((BitVec.ofNat 64 ((topNat / 2 ^ (32 * 0)) % 2 ^ 32) |||
             BitVec.ofNat 64 ((topNat / 2 ^ (32 * 1)) % 2 ^ 32) <<< 32) <<< 18) >>> 18 = _
    rw [hT0]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
      BitVec.zeroExtend, BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and, Nat.zero_add]
    by_cases hb46 : b < 46
    · simp [hb46, show 18 + b < 64 by omega, show ¬ (18 + b < 18) by omega, show 18 + b - 18 = b by omega, show b < 64 by omega]; rfl
    · simp [hb46, show ¬ (18 + b < 64) by omega]
  -- 2. Store `ADDR_SALT` (`[86..98]`)
  have hstSS := symRun_reloc usSymSaltSt usIndepSaltSt (usSub 86 13 usBlkSaltSt rfl (by decide)) s1 hs1_pc
    (by simp [Result.obligs, usSymSaltSt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
  set s2 := usSymSaltSt.res.st.toState s1 (usSymSaltSt.res.pc.eval s1 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 86)) - 0x1000#64)) with hs2
  have hs2_pc : s2.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 99) := by
    rw [hs2, SymState.toState_pc]; simp only [usSymSaltSt.res, E.eval]; decide
  have hregSS : RegsPreserved [.x5, .x30, .x31] s1 s2 := SymState.regsPreserved (by decide) s1 _
  have hmemSS : MemEqOutside [(ADDR_SALT.toNat, ADDR_SALT.toNat + 24)] s1 s2 := by
    rw [hs2]; apply SymState.memEqOutside s1 _
    intro kv hkv a ha
    have h0 := ha (ADDR_SALT.toNat, ADDR_SALT.toNat + 24) (by simp)
    simp only [usSymSaltSt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, BitVec.add_zero] at heq; subst heq; revert h0; decide)
  have hsalt_eq : (decodeSig raw).salt = topBits.extractLsb' 46 129 := by
    unfold decodeSig
    change (BitVec.ofNat TOP_BITS (tailNat / 19 ^ N_QUINTS / 18 / 21 / 18 / 17 / 14)).extractLsb' 46 129 = _
    have hdiv : tailNat / 19 ^ N_QUINTS / 18 / 21 / 18 / 17 / 14 = topNat := by
      simp only [topNat, r0, TAIL_MIX_RADIX, Nat.div_div_eq_div_mul]; rw [show 19 ^ N_QUINTS * 18 * 21 * 18 * 17 * 14 = 19 ^ N_QUINTS * (18 * 21 * 18 * 17 * 14) by ring]
    rw [hdiv]
  have hs2_salt0 : s2.getMem ADDR_SALT = saltLo (decodeSig raw).salt := by
    rw [hs2, SymState.toState_getMem]; simp only [usSymSaltSt.res, memEval, Addr.eval, E.eval, BinOp.eval,
      ADDR_SALT, hs1_T0, hs1_T1, show (46#64 : Word).toNat % 64 = 46 from rfl,
      show (18#64 : Word).toNat % 64 = 18 from rfl]
    simp only [show (0x10a0#64 : Word) ≠ 0x10b0#64 by decide, show (0x10a0#64 : Word) ≠ 0x10a8#64 by decide,
      ↓reduceIte, hsalt_eq, saltLo]
    rw [bv_merge_words topBits 0 46 (by decide) (by decide)]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [BitVec.getLsbD_extractLsb', hb, show b < 129 by omega]
  have hs2_salt1 : s2.getMem (ADDR_SALT + 8#64) = saltHi (decodeSig raw).salt := by
    rw [hs2, SymState.toState_getMem]; simp only [usSymSaltSt.res, memEval, Addr.eval, E.eval, BinOp.eval,
      ADDR_SALT, hs1_T1, hs1_T2, show (46#64 : Word).toNat % 64 = 46 from rfl,
      show (18#64 : Word).toNat % 64 = 18 from rfl]
    simp only [show (0x10a0#64 + 8#64 : Word) ≠ 0x10b0#64 by decide,
      show (0x10a0#64 + 8#64 : Word) = 0x10a8#64 by decide, ↓reduceIte, hsalt_eq, saltHi]
    rw [bv_merge_words topBits 1 46 (by decide) (by decide)]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [BitVec.getLsbD_extractLsb', hb, show 64 + b < 129 by omega, show 64 * 1 + 46 + b = 46 + (64 + b) by omega]
  have hs2_salt2 : s2.getMem (ADDR_SALT + 16#64) = BitVec.ofNat 64 (saltTop1 (decodeSig raw).salt) := by
    rw [hs2, SymState.toState_getMem]; simp only [usSymSaltSt.res, memEval, Addr.eval, E.eval, BinOp.eval,
      ADDR_SALT, hs1_T2, show (46#64 : Word).toNat % 64 = 46 from rfl]
    simp only [show (0x10a0#64 + 16#64 : Word) = 0x10b0#64 by decide, ↓reduceIte, hsalt_eq, saltTop1]
    have hbit : (topBits.extractLsb' 46 129).extractLsb' 128 1 = topBits.extractLsb' 174 1 := by
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp [BitVec.getLsbD_extractLsb', hb, show 128 + b < 129 by omega, show 46 + (128 + b) = 174 + b by omega]
    rw [hbit]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and]
    cases b with
    | zero =>
      simp only [Nat.add_zero, show (1 : Nat).testBit 0 = true from rfl, Bool.and_true,
        show (46 : Nat) < 64 by decide, decide_true, Bool.true_and, show 128 + 46 = 174 by decide]
      have h1 := BitVec.getLsbD_extractLsb' (x := topBits) (start := 174) (len := 1) (i := 0)
      rw [BitVec.getLsbD] at h1
      simpa using h1.symm
    | succ b' =>
      have h1z : (1 : Nat).testBit (b' + 1) = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega : b' + 1 ≠ 0))]; rfl
      have hlt2 : (topBits.extractLsb' 174 1).toNat < 2 := (topBits.extractLsb' 174 1).isLt
      rw [h1z, Bool.and_false]; symm
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (lt_of_lt_of_le hlt2 (show 2 ^ 1 ≤ 2 ^ (b' + 1) from Nat.pow_le_pow_right (by decide) (by omega)))]; rfl
  -- 3. Unpack `misc` (`s4`) -> `ADDR_HMSG_TGT1` (`qMsgHi`) & `a0..a3 = ctr0Hi..ctr3Hi` (`[99..113]`)
  have hstMS := symRun_reloc usSymMiscSt usIndepMiscSt (usSub 99 15 usBlkMiscSt rfl (by decide)) s2 hs2_pc
    (by simp [Result.obligs, usSymMiscSt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
  set s2a := usSymMiscSt.res.st.toState s2 (usSymMiscSt.res.pc.eval s2 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 99)) - 0x1000#64)) with hs2a
  have hs2a_pc : s2a.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 114) := by
    rw [hs2a, SymState.toState_pc]; simp only [usSymMiscSt.res, E.eval]; decide
  have hregMS : RegsPreserved [.x5, .x10, .x11, .x12, .x13, .x20, .x31] s2 s2a := SymState.regsPreserved (by decide) s2 _
  have hmemMS : MemEqOutside [(ADDR_HMSG_TGT1.toNat, ADDR_HMSG_TGT1.toNat + 8)] s2 s2a := by
    rw [hs2a]; apply SymState.memEqOutside s2 _
    intro kv hkv a ha
    have h0 := ha (ADDR_HMSG_TGT1.toNat, ADDR_HMSG_TGT1.toNat + 8) (by simp)
    simp only [usSymMiscSt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    intro heq; simp only [Addr.eval, E.eval, BinOp.eval, BitVec.add_zero] at heq; subst heq; revert h0; decide
  have hs2_20 : s2.getReg .x20 = BitVec.ofNat 64 misc := by
    rw [hregSS .x20 (by decide), hregTL .x20 (by decide), h20]
  have hm_lt64 : misc < 2 ^ 64 := lt_trans hmisc_lt (by decide)
  have hm1_lt64 : misc / 18 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hm_lt64
  have hm2_lt64 : misc / 18 / 21 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hm1_lt64
  have hm3_lt64 : misc / 18 / 21 / 18 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hm2_lt64
  have hmod_r0_eq : ∀ d1 d2 : Nat, d1 * d2 ∣ TAIL_MIX_RADIX → (misc / d1) % d2 = (r0 / d1) % d2 := by
    intro d1 d2 ⟨q, hq⟩
    have hd1 : 0 < d1 := by
      by_contra h0; have : d1 = 0 := by omega
      subst this; simp [TAIL_MIX_RADIX] at hq
    have h1 := Nat.div_add_mod r0 TAIL_MIX_RADIX
    have hX : r0 = d1 * (d2 * (q * (r0 / TAIL_MIX_RADIX))) + misc := by
      have : TAIL_MIX_RADIX * (r0 / TAIL_MIX_RADIX) = d1 * (d2 * (q * (r0 / TAIL_MIX_RADIX))) := by rw [hq]; ring
      omega
    conv_rhs => rw [hX, Nat.mul_add_div hd1, Nat.mul_add_mod_self_left]
  have hqm_eq : misc % 18 = r0 % 18 := by simpa using hmod_r0_eq 1 18 ⟨21 * 18 * 17 * 14, by decide⟩
  have hc0h_eq : (misc / 18) % 21 = (r0 / 18) % 21 := hmod_r0_eq 18 21 ⟨18 * 17 * 14, by decide⟩
  have hc1h_eq : (misc / 18 / 21) % 18 = (r0 / 18 / 21) % 18 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; exact hmod_r0_eq (18 * 21) 18 ⟨17 * 14, by decide⟩
  have hc2h_eq : (misc / 18 / 21 / 18) % 17 = (r0 / 18 / 21 / 18) % 17 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    exact hmod_r0_eq (18 * 21 * 18) 17 ⟨14, by decide⟩
  have hc3h_eq : misc / 18 / 21 / 18 / 17 = (r0 / 18 / 21 / 18 / 17) % 14 := by
    have hlt14 : misc / 18 / 21 / 18 / 17 < 14 := by
      simp only [Nat.div_div_eq_div_mul]; exact Nat.div_lt_of_lt_mul (by exact hmisc_lt)
    rw [← Nat.mod_eq_of_lt hlt14, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    exact hmod_r0_eq (18 * 21 * 18 * 17) 14 ⟨1, by decide⟩
  have hs2a_qm : s2a.getMem ADDR_HMSG_TGT1 = BitVec.ofNat 64 (r0 % 18) := by
    rw [hs2a, SymState.toState_getMem]; simp only [usSymMiscSt.res, memEval, Addr.eval, E.eval, BinOp.eval,
      ADDR_HMSG_TGT1, hs2_20, ↓reduceIte]
    rw [rv64_remu_ofNat misc 18 hm_lt64 (by decide) (by decide), hqm_eq]
  have hs2a_10 : s2a.getReg .x10 = BitVec.ofNat 64 ((r0 / 18) % 21) := by
    rw [hs2a, SymState.toState_getReg]; simp only [usSymMiscSt.res, RegFile.get, E.eval, BinOp.eval, hs2_20]
    rw [rv64_divu_ofNat misc 18 hm_lt64 (by decide) (by decide),
      rv64_remu_ofNat (misc / 18) 21 hm1_lt64 (by decide) (by decide), hc0h_eq]
  have hs2a_11 : s2a.getReg .x11 = BitVec.ofNat 64 ((r0 / 18 / 21) % 18) := by
    rw [hs2a, SymState.toState_getReg]; simp only [usSymMiscSt.res, RegFile.get, E.eval, BinOp.eval, hs2_20]
    rw [rv64_divu_ofNat misc 18 hm_lt64 (by decide) (by decide),
      rv64_divu_ofNat (misc / 18) 21 hm1_lt64 (by decide) (by decide),
      rv64_remu_ofNat (misc / 18 / 21) 18 hm2_lt64 (by decide) (by decide), hc1h_eq]
  have hs2a_12 : s2a.getReg .x12 = BitVec.ofNat 64 ((r0 / 18 / 21 / 18) % 17) := by
    rw [hs2a, SymState.toState_getReg]; simp only [usSymMiscSt.res, RegFile.get, E.eval, BinOp.eval, hs2_20]
    rw [rv64_divu_ofNat misc 18 hm_lt64 (by decide) (by decide),
      rv64_divu_ofNat (misc / 18) 21 hm1_lt64 (by decide) (by decide),
      rv64_divu_ofNat (misc / 18 / 21) 18 hm2_lt64 (by decide) (by decide),
      rv64_remu_ofNat (misc / 18 / 21 / 18) 17 hm3_lt64 (by decide) (by decide), hc2h_eq]
  have hs2a_13 : s2a.getReg .x13 = BitVec.ofNat 64 ((r0 / 18 / 21 / 18 / 17) % 14) := by
    rw [hs2a, SymState.toState_getReg]; simp only [usSymMiscSt.res, RegFile.get, E.eval, BinOp.eval, hs2_20]
    rw [rv64_divu_ofNat misc 18 hm_lt64 (by decide) (by decide),
      rv64_divu_ofNat (misc / 18) 21 hm1_lt64 (by decide) (by decide),
      rv64_divu_ofNat (misc / 18 / 21) 18 hm2_lt64 (by decide) (by decide),
      rv64_divu_ofNat (misc / 18 / 21 / 18) 17 hm3_lt64 (by decide) (by decide), hc3h_eq]
  -- 4. Store `ADDR_CTRS` (`[114..138]`)
  have hstCS := symRun_reloc usSymCtrSt usIndepCtrSt (usSub 114 25 usBlkCtrSt rfl (by decide)) s2a hs2a_pc
    (by simp [Result.obligs, usSymCtrSt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
  set s3 := usSymCtrSt.res.st.toState s2a (usSymCtrSt.res.pc.eval s2a + ((VF_US_BASE + BitVec.ofNat 64 (4 * 114)) - 0x1000#64)) with hs3
  have hs3_pc : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 139) := by
    rw [hs3, SymState.toState_pc]; simp only [usSymCtrSt.res, E.eval]; decide
  have hregCS : RegsPreserved [.x5, .x10, .x11, .x12, .x13, .x30, .x31] s2a s3 := SymState.regsPreserved (by decide) s2a _
  have hmemCS : MemEqOutside [(ADDR_CTRS.toNat, ADDR_CTRS.toNat + 32)] s2a s3 := by
    rw [hs3]; apply SymState.memEqOutside s2a _
    intro kv hkv a ha
    have h0 := ha (ADDR_CTRS.toNat, ADDR_CTRS.toNat + 32) (by simp)
    simp only [usSymCtrSt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, BitVec.add_zero] at heq; subst heq; revert h0; decide)
  have hs2a_T2 : s2a.getReg .x28 = topBits.extractLsb' 128 64 := by
    rw [hregMS .x28 (by decide), hregSS .x28 (by decide), hs1_T2]
  have hs2a_T3 : s2a.getReg .x29 = topBits.extractLsb' 192 64 := by
    rw [hregMS .x29 (by decide), hregSS .x29 (by decide), hs1_T3]
  have htop_div_eq : tailNat / 19 ^ N_QUINTS / 18 / 21 / 18 / 17 / 14 = topNat := by
    simp only [topNat, r0, TAIL_MIX_RADIX, Nat.div_div_eq_div_mul]; rw [show 19 ^ N_QUINTS * 18 * 21 * 18 * 17 * 14 = 19 ^ N_QUINTS * (18 * 21 * 18 * 17 * 14) by ring]
  have hctr_combine : ∀ (lo : BitVec 18) (hi : Nat), hi < 32 →
      ((lo.zeroExtend 64) ||| (BitVec.ofNat 64 hi <<< 18)) =
        (BitVec.ofNat 23 (lo.toNat + 2 ^ 18 * hi)).zeroExtend 64 := by
    intro lo hi hhi
    have hlt23 : lo.toNat + 2 ^ 18 * hi < 2 ^ 23 := by have := lo.isLt; omega
    have hsum : lo.toNat + hi * 2 ^ 18 < 2 ^ 64 := by omega
    rw [show lo.zeroExtend 64 = BitVec.ofNat 64 lo.toNat from BitVec.eq_of_toNat_eq (by simp [BitVec.zeroExtend]),
      bv_or_shift_eq_add lo.isLt (by decide) (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hsum]; rw [Nat.mul_comm, Nat.mod_eq_of_lt hlt23, Nat.mod_eq_of_lt (by omega)]
  have hs3_ctrs : ∀ l : Fin 4, s3.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = ((decodeSig raw).ht l).ctr.zeroExtend 64 := by
    intro l; fin_cases l
    · -- L0: `(T2 >>> 47 ||| ((T3 &&& 1) <<< 17)) ||| (ctr0Hi <<< 18)`
      have hlo0 : ((topBits.extractLsb' 128 64 >>> 47) ||| ((topBits.extractLsb' 192 64 &&& 1#64) <<< 17)) =
          (topBits.extractLsb' 175 18).zeroExtend 64 := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', BitVec.zeroExtend, BitVec.getLsbD_setWidth,
          hb, decide_true, Bool.true_and]
        by_cases h17 : b < 17
        · simp [h17, show b < 18 by omega, show 47 + b < 64 by omega, show 128 + (47 + b) = 175 + b by omega]
        · by_cases h18 : b = 17
          · subst h18; simp [show (1#64 : Word).getLsbD 0 = true from rfl]
          · have h1z : (1#64 : Word).getLsbD (b - 17) = false := by
              rw [BitVec.getLsbD, BitVec.toNat_ofNat]
              simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (show 1 < 2 ^ (b - 17) from Nat.one_lt_two_pow (by omega))]
            simp [h17, show ¬ (b < 18) by omega, show ¬ (47 + b < 64) by omega, h1z]
      rw [hs3, SymState.toState_getMem]; simp only [usSymCtrSt.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_CTRS, hs2a_T2, hs2a_T3, hs2a_10,
        show (47#64 : Word).toNat % 64 = 47 from rfl, show (17#64 : Word).toNat % 64 = 17 from rfl,
        show (18#64 : Word).toNat % 64 = 18 from rfl]
      simp only [show (0x10c0#64 + BitVec.ofNat 64 (8 * 0) : Word) = 0x10c0#64 by decide,
        show (0x10c0#64 : Word) ≠ 0x10d8#64 by decide,
        show (0x10c0#64 : Word) ≠ 0x10d0#64 by decide,
        show (0x10c0#64 : Word) ≠ 0x10c8#64 by decide, ↓reduceIte]
      rw [hlo0, hctr_combine _ _ (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
      unfold decodeSig
      change _ = (BitVec.ofNat 23 (((BitVec.ofNat TOP_BITS (tailNat / 19 ^ N_QUINTS / 18 / 21 / 18 / 17 / 14)).extractLsb' 175 18).toNat + 2 ^ 18 * (r0 / 18 % 21))).zeroExtend 64
      rw [htop_div_eq]
    · -- L1: `(((T3 >>> 1) <<< 46) >>> 46) ||| (ctr1Hi <<< 18)`
      have hlo1 : (((topBits.extractLsb' 192 64 >>> 1) <<< 46) >>> 46) =
          (topBits.extractLsb' 193 18).zeroExtend 64 := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
          BitVec.zeroExtend, BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and]
        by_cases h18 : b < 18
        · simp [h18, show 46 + b < 64 by omega, show ¬ (46 + b < 46) by omega,
            show 1 + b < 64 by omega, show 192 + (1 + b) = 193 + b by omega]
        · simp [h18, show ¬ (46 + b < 64) by omega]
      rw [hs3, SymState.toState_getMem]; simp only [usSymCtrSt.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_CTRS, hs2a_T3, hs2a_11,
        show (1#64 : Word).toNat % 64 = 1 from rfl, show (46#64 : Word).toNat % 64 = 46 from rfl,
        show (18#64 : Word).toNat % 64 = 18 from rfl]
      simp only [show (0x10c0#64 + BitVec.ofNat 64 (8 * 1) : Word) = 0x10c8#64 by decide,
        show (0x10c8#64 : Word) ≠ 0x10d8#64 by decide,
        show (0x10c8#64 : Word) ≠ 0x10d0#64 by decide, ↓reduceIte]
      rw [hlo1, hctr_combine _ _ (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
      unfold decodeSig
      change _ = (BitVec.ofNat 23 (((BitVec.ofNat TOP_BITS (tailNat / 19 ^ N_QUINTS / 18 / 21 / 18 / 17 / 14)).extractLsb' 193 18).toNat + 2 ^ 18 * (r0 / 18 / 21 % 18))).zeroExtend 64
      rw [htop_div_eq]
    · -- L2: `(((T3 >>> 19) <<< 46) >>> 46) ||| (ctr2Hi <<< 18)`
      have hlo2 : (((topBits.extractLsb' 192 64 >>> 19) <<< 46) >>> 46) =
          (topBits.extractLsb' 211 18).zeroExtend 64 := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
          BitVec.zeroExtend, BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and]
        by_cases h18 : b < 18
        · simp [h18, show 46 + b < 64 by omega, show ¬ (46 + b < 46) by omega,
            show 19 + b < 64 by omega, show 192 + (19 + b) = 211 + b by omega]
        · simp [h18, show ¬ (46 + b < 64) by omega]
      rw [hs3, SymState.toState_getMem]; simp only [usSymCtrSt.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_CTRS, hs2a_T3, hs2a_12,
        show (19#64 : Word).toNat % 64 = 19 from rfl, show (46#64 : Word).toNat % 64 = 46 from rfl,
        show (18#64 : Word).toNat % 64 = 18 from rfl]
      simp only [show (0x10c0#64 + BitVec.ofNat 64 (8 * 2) : Word) = 0x10d0#64 by decide,
        show (0x10d0#64 : Word) ≠ 0x10d8#64 by decide, ↓reduceIte]
      rw [hlo2, hctr_combine _ _ (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
      unfold decodeSig
      change _ = (BitVec.ofNat 23 (((BitVec.ofNat TOP_BITS (tailNat / 19 ^ N_QUINTS / 18 / 21 / 18 / 17 / 14)).extractLsb' 211 18).toNat + 2 ^ 18 * (r0 / 18 / 21 / 18 % 17))).zeroExtend 64
      rw [htop_div_eq]
    · -- L3: `(T3 >>> 37) ||| (ctr3Hi <<< 18)`
      have hlo3 : (topBits.extractLsb' 192 64 >>> 37) =
          (topBits.extractLsb' 229 18).zeroExtend 64 := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
          BitVec.zeroExtend, BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and]
        by_cases h18 : b < 18
        · simp [h18, show 37 + b < 64 by omega, show 192 + (37 + b) = 229 + b by omega]
        · simp only [h18, decide_false, Bool.false_and]
          by_cases h64 : 37 + b < 64
          · simp only [h64, decide_true, Bool.true_and]
            rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
              Nat.div_eq_of_lt (lt_of_lt_of_le topBits.isLt (Nat.pow_le_pow_right (by decide) (by unfold TOP_BITS; omega)))]; rfl
          · simp [h64]
      rw [hs3, SymState.toState_getMem]; simp only [usSymCtrSt.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_CTRS, hs2a_T3, hs2a_13,
        show (37#64 : Word).toNat % 64 = 37 from rfl, show (18#64 : Word).toNat % 64 = 18 from rfl]
      simp only [show (0x10c0#64 + BitVec.ofNat 64 (8 * 3) : Word) = 0x10d8#64 by decide, ↓reduceIte]
      rw [hlo3, hctr_combine _ _ (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
      unfold decodeSig
      change _ = (BitVec.ofNat 23 (((BitVec.ofNat TOP_BITS (tailNat / 19 ^ N_QUINTS / 18 / 21 / 18 / 17 / 14)).extractLsb' 229 18).toNat + 2 ^ 18 * (r0 / 18 / 21 / 18 / 17 % 14))).zeroExtend 64
      rw [htop_div_eq]
  -- 5. Zero `ADDR_MIDBUF[0..136)` (`[139..145]`)
  have hstMZI := symRun_reloc usSymMZInit usIndepMZInit (usSub 139 4 usBlkMZInit rfl (by decide)) s3 hs3_pc
    (by simp [Result.obligs, usSymMZInit.res, Oblig.all])
  set s4 := usSymMZInit.res.st.toState s3 (usSymMZInit.res.pc.eval s3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 139)) - 0x1000#64)) with hs4
  have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 143) := by
    rw [hs4, SymState.toState_pc]; simp only [usSymMZInit.res, E.eval]; decide
  have hregMZI : RegsPreserved [.x5, .x6] s3 s4 := SymState.regsPreserved (by decide) s3 _
  have hmemMZI : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil usMemNilMZInit s3 _
  obtain ⟨s5, hstMZ, hs5_pc, hs5_zero, hregMZ, hmemMZ⟩ :=
    us_mid_zero_loop 17 0 (by decide) (by decide) s4 hs4_pc
      (by rw [hs4, SymState.toState_getReg]; simp [usSymMZInit.res, RegFile.get, E.eval, BinOp.eval, ADDR_MIDBUF])
      (by rw [hs4, SymState.toState_getReg]; simp [usSymMZInit.res, RegFile.get, E.eval, BinOp.eval, ADDR_MIDBUF])
  -- 6. Copy 121 bytes of `midLo` (`[146..157]`)
  have hstMCI := symRun_reloc usSymMCInit usIndepMCInit (usSub 146 6 usBlkMCInit rfl (by decide)) s5 hs5_pc
    (by simp [Result.obligs, usSymMCInit.res, Oblig.all])
  set s6 := usSymMCInit.res.st.toState s5 (usSymMCInit.res.pc.eval s5 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 146)) - 0x1000#64)) with hs6
  have hs6_pc : s6.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 152) := by
    rw [hs6, SymState.toState_pc]; simp only [usSymMCInit.res, E.eval]; decide
  have hregMCI : RegsPreserved [.x5, .x6, .x7, .x28] s5 s6 := SymState.regsPreserved (by decide) s5 _
  have hmemMCI : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil usMemNilMCInit s5 _
  have hraw6 : readBuffer s6 80 SIG_BYTES = raw := by
    rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    unfold MachineState.getByte
    have hlt_a : (alignToDword (BitVec.ofNat 64 (80 + k))).toNat < 0x10a0 := by
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
      unfold SIG_BYTES at hk'; omega
    rw [hmemMCI,
      hmemMZ _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_MIDBUF]; omega),
      hmemMZI,
      hmemCS _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_CTRS]; omega),
      hmemMS _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_HMSG_TGT1]; omega),
      hmemSS _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_SALT]; omega),
      hmemTL]
  obtain ⟨s7, hstMC, hs7_pc, hs7_bytes, hs7_bout, hregMC, hmemMC⟩ :=
    us_mid_copy_loop raw 121 0 (by decide) (by decide) s6 hs6_pc hraw6
      (by rw [hs6, SymState.toState_getReg]; simp [usSymMCInit.res, RegFile.get, E.eval, BinOp.eval])
      (by rw [hs6, SymState.toState_getReg]; simp [usSymMCInit.res, RegFile.get, E.eval, BinOp.eval, ADDR_MIDBUF])
      (by rw [hs6, SymState.toState_getReg]; simp [usSymMCInit.res, RegFile.get, E.eval])
      (by rw [hs6, SymState.toState_getReg]; simp [usSymMCInit.res, RegFile.get, E.eval])
  -- 7. `[158]` `lbu t2, 120(t1)` + `[159..161]` splice `remMid` (`s5`) at `0x1878` + `[162..166]` chain init
  have hs7_6 : s7.getReg .x6 = ADDR_MIDBUF := by
    rw [hregMC .x6 (by decide), hs6, SymState.toState_getReg]; simp [usSymMCInit.res, RegFile.get, E.eval, BinOp.eval, ADDR_MIDBUF]
  have hs7_21 : s7.getReg .x21 = (topBits.extractLsb' 0 46).zeroExtend 64 := by
    rw [hregMC .x21 (by decide), hregMCI .x21 (by decide), hregMZ .x21 (by decide), hregMZI .x21 (by decide),
      hregCS .x21 (by decide), hregMS .x21 (by decide), hregSS .x21 (by decide), hs1_rem]
  have hfL120 : fetch verifyImage s7 = some (.base (.LBU .x7 .x6 120#12)) := by
    rw [CodeAt.fetch_at codeAt_VF_unpack_sig 158 0x07834383#32 rfl s7 hs7_pc]; rfl
  have hvL120 : accessValid (s7.getReg .x6 + signExtend12 120#12) 1 = true := by
    rw [hs7_6, show signExtend12 120#12 = 120#64 from rfl]; decide
  have hstL120 := Steps.of_lbu hfL120 hvL120
  set s7a := (s7.setReg .x7 ((s7.getByte (s7.getReg .x6 + signExtend12 120#12)).zeroExtend 64)).setPC (s7.pc + 4#64) with hs7a
  have hs7a_pc : s7a.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 159) := by change s7.pc + 4#64 = _; rw [hs7_pc]; decide
  have hs7a_6 : s7a.getReg .x6 = ADDR_MIDBUF := by
    rw [hs7a, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs7_6]
  have hs7a_7 : s7a.getReg .x7 = (raw.extractLsb' (20944 + 8 * 120) 8).zeroExtend 64 := by
    rw [hs7a, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs7_6,
      show signExtend12 120#12 = 120#64 from rfl, hs7_bytes 120 (Nat.zero_le _) (by decide)]
  have hs7a_21 : s7a.getReg .x21 = (topBits.extractLsb' 0 46).zeroExtend 64 := by
    rw [hs7a, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs7_21]
  have hoblRS : usSymRemSplice.res.obligs s7a := by
    simp only [Result.obligs, usSymRemSplice.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs7a_6]
    decide
  have hstRS := symRun_reloc usSymRemSplice usIndepRemSplice (usSub 159 3 usBlkRemSplice rfl (by decide)) s7a hs7a_pc hoblRS
  set s8 := usSymRemSplice.res.st.toState s7a (usSymRemSplice.res.pc.eval s7a + ((VF_US_BASE + BitVec.ofNat 64 (4 * 159)) - 0x1000#64)) with hs8
  have hs8_pc : s8.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 162) := by
    rw [hs8, SymState.toState_pc]; simp only [usSymRemSplice.res, E.eval]; decide
  have hregRS : RegsPreserved [.x7, .x28] s7a s8 := SymState.regsPreserved (by decide) s7a _
  have hmemRS : MemEqOutside [(ADDR_MIDBUF.toNat + 120, ADDR_MIDBUF.toNat + 128)] s7a s8 := by
    rw [hs8]; apply SymState.memEqOutside s7a _
    intro kv hkv a ha
    have h0 := ha (ADDR_MIDBUF.toNat + 120, ADDR_MIDBUF.toNat + 128) (by simp)
    simp only [usSymRemSplice.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hs7a_6] at heq; subst heq; revert h0; decide
  have hs8_w120 : s8.getMem (ADDR_MIDBUF + 120#64) = (allMid.zeroExtend 1088).extractLsb' 960 64 := by
    rw [hs8, SymState.toState_getMem]
    simp only [usSymRemSplice.res, memEval, Addr.eval, E.eval, BinOp.eval, hs7a_6, hs7a_7, hs7a_21,
      show (8#64 : Word).toNat % 64 = 8 from rfl, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, allMid, hb, decide_true, Bool.true_and,
      show 960 + b < 1088 by omega]
    by_cases hb8 : b < 8
    · simp [hb8, show 960 + b < 1014 by omega, show 960 + b < 968 by omega,
        show 20944 + 8 * 120 + b = 20944 + (960 + b) by omega]
    · by_cases hb54 : b < 54
      · simp [hb8, show ¬ (960 + b < 968) by omega, show 960 + b < 1014 by omega,
          show b - 8 < 46 by omega, show b - 8 < 64 by omega, show 960 + b - 968 = b - 8 by omega]
      · simp [hb8, show ¬ (960 + b < 968) by omega, show ¬ (b - 8 < 46) by omega, show ¬ (960 + b - 968 < 46) by omega, show ¬ (960 + b < 1014) by omega]
  have hstCI := symRun_reloc usSymChainInit usIndepChainInit (usSub 162 5 usBlkChainInit rfl (by decide)) s8 hs8_pc
    (by simp [Result.obligs, usSymChainInit.res, Oblig.all])
  set s9 := usSymChainInit.res.st.toState s8 (usSymChainInit.res.pc.eval s8 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 162)) - 0x1000#64)) with hs9
  have hs9_pc : s9.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 167) := by
    rw [hs9, SymState.toState_pc]; simp only [usSymChainInit.res, E.eval]; decide
  have hregCI : RegsPreserved [.x8, .x9, .x18, .x19, .x20] s8 s9 := SymState.regsPreserved (by decide) s8 _
  have hmemCI : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil usMemNilChainInit s8 _
  have hmem39 : MemEqOutside [(ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 136)] s3 s9 := fun a ha => by
    have h0 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 136) (by simp)
    rw [hmemCI,
      hmemRS a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
      hs7a, MachineState.getMem_setPC, MachineState.getMem_setReg,
      hmemMC a ha, hmemMCI,
      hmemMZ a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simpa using h0),
      hmemMZI]
  refine ⟨_, _, s9,
    by simp only [usSymTopLoad.res, usSymSaltSt.res, usSymMiscSt.res, usSymCtrSt.res, usSymMZInit.res,
      usSymMCInit.res, usSymRemSplice.res, usSymChainInit.res]; omega,
    by simp only [usSymTopLoad.res, usSymSaltSt.res, usSymMiscSt.res, usSymCtrSt.res, usSymMZInit.res,
      usSymMCInit.res, usSymRemSplice.res, usSymChainInit.res]; omega,
    ((((((((((hstTL.trans hstSS).trans hstMS).trans hstCS).trans hstMZI).trans hstMZ).trans hstMCI).trans hstMC).trans hstL120).trans hstRS).trans hstCI),
    hs9_pc, ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [hs9, SymState.toState_getReg]; simp [usSymChainInit.res, RegFile.get, E.eval],
    by rw [hs9, SymState.toState_getReg]; simp [usSymChainInit.res, RegFile.get, E.eval, ADDR_NARR],
    by rw [hs9, SymState.toState_getReg]; simp [usSymChainInit.res, RegFile.get, E.eval],
    by rw [hs9, SymState.toState_getReg]; simp [usSymChainInit.res, RegFile.get, E.eval, N_CHAIN],
    by rw [hs9, SymState.toState_getReg]; simp [usSymChainInit.res, RegFile.get, E.eval],
    ?_, ?_⟩
  · rw [hmem39 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
      hmemCS _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
      hmemMS _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hs2_salt0]
  · rw [hmem39 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
      hmemCS _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
      hmemMS _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hs2_salt1]
  · rw [hmem39 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
      hmemCS _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
      hmemMS _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hs2_salt2]
  · rw [hmem39 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
      hmemCS _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide), hs2a_qm]
  · intro l
    rw [hmem39 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; have := l.isLt; simp [ADDR_CTRS, ADDR_MIDBUF, BitVec.toNat_add]; omega)]
    exact hs3_ctrs l
  · -- `MidBufHolds s9 (allMid.zeroExtend 1088)`
    intro i hi
    by_cases h120 : i < 120
    · unfold MachineState.getByte
      rw [hmemCI,
        hmemRS _ (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; left
          rw [alignToDword_toNat]; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
        hs7a, MachineState.getMem_setPC, MachineState.getMem_setReg]
      change s7.getByte (ADDR_MIDBUF + BitVec.ofNat 64 i) = _
      rw [hs7_bytes i (Nat.zero_le _) (by omega)]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [allMid, BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
        hb, decide_true, Bool.true_and, show 8 * i + b < 1088 by omega, show 8 * i + b < 1014 by omega,
        show 8 * i + b < 968 by omega, ↓reduceIte, show 20944 + 8 * i + b = 20944 + (8 * i + b) by omega]
    · by_cases h128 : i < 128
      · have hge := getByte_aligned_eq s9 ADDR_MIDBUF (by decide) 15 (i - 120) (by omega) (by simp [ADDR_MIDBUF]; omega)
        have ha1 : BitVec.ofNat 64 (ADDR_MIDBUF.toNat + (8 * 15 + (i - 120))) = ADDR_MIDBUF + BitVec.ofNat 64 i := by
          apply BitVec.eq_of_toNat_eq; simp [ADDR_MIDBUF, BitVec.toNat_add]; omega
        rw [ha1] at hge
        rw [hge, hmemCI, show ADDR_MIDBUF + BitVec.ofNat 64 (8 * 15) = ADDR_MIDBUF + 120#64 from rfl, hs8_w120]
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [extractByte, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
          BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, show (i - 120) * 8 + b < 64 by omega,
          show 960 + ((i - 120) * 8 + b) = 8 * i + b by omega, show 8 * i + b < 1088 by omega]; rfl
      · have hge := getByte_aligned_eq s9 ADDR_MIDBUF (by decide) 16 (i - 128) (by omega) (by simp [ADDR_MIDBUF]; omega)
        have ha1 : BitVec.ofNat 64 (ADDR_MIDBUF.toNat + (8 * 16 + (i - 128))) = ADDR_MIDBUF + BitVec.ofNat 64 i := by
          apply BitVec.eq_of_toNat_eq; simp [ADDR_MIDBUF, BitVec.toNat_add]; omega
        rw [ha1] at hge
        have hzero16 : s9.getMem (ADDR_MIDBUF + BitVec.ofNat 64 (8 * 16)) = 0#64 := by
          rw [hmemCI,
            hmemRS _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
            hs7a, MachineState.getMem_setPC, MachineState.getMem_setReg]
          have hzero7 : ∀ b < 8, s7.getByte (alignToDword (ADDR_MIDBUF + 128#64) + BitVec.ofNat 64 b) =
              s6.getByte (alignToDword (ADDR_MIDBUF + 128#64) + BitVec.ofNat 64 b) := fun b hb =>
            hs7_bout _ (by right; simp only [BitVec.toNat_add, alignToDword_toNat, ADDR_MIDBUF, BitVec.toNat_ofNat]; omega)
          have hmem76 : s7.getMem (ADDR_MIDBUF + 128#64) = s6.getMem (ADDR_MIDBUF + 128#64) :=
            getMem_eq_of_getByte_range hzero7 (by decide) (by decide)
          rw [show BitVec.ofNat 64 (8 * 16) = 128#64 from rfl, hmem76, hmemMCI]
          exact hs5_zero 16 (Nat.zero_le _) (by decide)
        rw [hge, hzero16]
        unfold extractByte; simp
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hb,
          decide_true, Bool.true_and, show 8 * i + b < 1088 by omega, BitVec.getLsbD_zero]
        have hge1014 : 1014 ≤ 8 * i + b := by omega
        symm
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (lt_of_lt_of_le allMid.isLt (Nat.pow_le_pow_right (by decide) hge1014))]; rfl
  · intro r hr
    have hr7 : r ≠ .x7 := fun h => hr (by subst h; decide)
    rw [hregCI r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregRS r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hs7a, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr7.symm,
      hregMC r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregMCI r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregMZ r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregMZI r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregCS r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregMS r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregSS r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregTL r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a ha
    have h0 := ha (ADDR_SALT.toNat, ADDR_CTRS.toNat + 32) (by simp)
    have h1 := ha (ADDR_HMSG_TGT1.toNat, ADDR_HMSG_TGT1.toNat + 8) (by simp)
    have h2 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 136) (by simp)
    rw [hmem39 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
      hmemCS a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_SALT, ADDR_CTRS, BitVec.toNat_ofNat] at h0 ⊢; omega),
      hmemMS a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1),
      hmemSS a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_SALT, ADDR_CTRS, BitVec.toNat_ofNat] at h0 ⊢; omega),
      hmemTL]

end ShrincsGolfCandidate.F5_2871.Machine.SigCodec
