import ShrincsGolfCandidate.F5_2871.Machine.SigCodecHelpers

/-!
# F5_2871 `unpack_sig` Phases 1–2 (`UnpackSigTail.lean`)

Proves:
- Phase 1 (`us_phase1_tail`, `VF_CODE_unpack_sig[0..60]`): prologue stack save at `sp = DATA_BASE`,
  36-limb LE load of `tail1152` (bytes `2700..2847` of the 2844-byte buffer at `80`: the 140-byte
  signature tail and the 4 bytes after the 2844-byte signature), base-`35^6` (×29) and base-`35^3` (×1)
  digit extraction into `ADDR_NARR[0..176].q`, and `validTail` check (`ADDR_TAIL[6] >>> 18 = 0`,
  `ADDR_TAIL[7..35] = 0`, i.e. `tail1152 / 35^177 < 2^210`).
- Phase 2 (`us_phase2_top_mid`, `VF_CODE_unpack_sig[61..139]`): `topBits` unpacking into `ADDR_SALT`
  (97-bit salt: low word, 33-bit high word, zero third word) and `ADDR_CTRS`, zeroing
  `ADDR_MIDBUF[0..128)`, copying `midLo` (`raw[2604..2703]`) + 3-byte `remMid`
  into `ADDR_MIDBUF` (`MidBufHolds (allMid.zeroExtend 1024)`), and chain-loop setup.
- Epilogue (`us_epilogue`, `VF_CODE_unpack_sig[230..238]`): restores `ra, s0..s5, sp` and returns.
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

abbrev VF_US_BASE : Word := 0x16c0#64
abbrev US_SP_FRAME : Word := 0xfffb10#64  -- DATA_BASE - 64

/-! ### Shared `unpack_sig` Symbolic Blocks (Phases 1–2 & Epilogue) -/

private def usBlkPro : List (BitVec 32) := VF_CODE_unpack_sig.take 14
private def usBlkTLPre : List (BitVec 32) := (VF_CODE_unpack_sig.drop 14).take 2
private def usBlkTLPost : List (BitVec 32) := (VF_CODE_unpack_sig.drop 17).take 5
private def usBlkQInit : List (BitVec 32) := (VF_CODE_unpack_sig.drop 22).take 3
private def usBlkQ6Pre : List (BitVec 32) := (VF_CODE_unpack_sig.drop 25).take 2
private def usBlkQ6Mid : List (BitVec 32) := (VF_CODE_unpack_sig.drop 28).take 3
private def usBlkQInner : List (BitVec 32) := (VF_CODE_unpack_sig.drop 31).take 6
private def usBlkQ6Post : List (BitVec 32) := (VF_CODE_unpack_sig.drop 37).take 2
private def usBlkQ3Pre : List (BitVec 32) := (VF_CODE_unpack_sig.drop 39).take 2
private def usBlkQ3Mid : List (BitVec 32) := (VF_CODE_unpack_sig.drop 42).take 3

private def usBlkMZInit : List (BitVec 32) := (VF_CODE_unpack_sig.drop 111).take 4
private def usBlkMZLoop : List (BitVec 32) := (VF_CODE_unpack_sig.drop 115).take 3
private def usBlkMCInit : List (BitVec 32) := (VF_CODE_unpack_sig.drop 118).take 6
private def usBlkMCAddr1 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 124).take 1
private def usBlkMCAddr2 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 126).take 1
private def usBlkMCPost : List (BitVec 32) := (VF_CODE_unpack_sig.drop 128).take 2
private def usBlkRem1 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 131).take 1
private def usBlkRem2 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 133).take 1
private def usBlkChainInit : List (BitVec 32) := (VF_CODE_unpack_sig.drop 135).take 5

private def usBlkEp : List (BitVec 32) := (VF_CODE_unpack_sig.drop 230).take 8

shrincs_block usSymPro := symRun {} usBlkPro 0x1000#64 18
shrincs_block usSymTLPre := symRun {} usBlkTLPre 0x1000#64 4
shrincs_block usSymTLPost := symRun {} usBlkTLPost 0x1000#64 8
shrincs_block usSymQInit := symRun {} usBlkQInit 0x1000#64 5
shrincs_block usSymQ6Pre := symRun {} usBlkQ6Pre 0x1000#64 4
shrincs_block usSymQ6Mid := symRun {} usBlkQ6Mid 0x1000#64 5
shrincs_block usSymQInner := symRun {} usBlkQInner 0x1000#64 8
shrincs_block usSymQ6Post := symRun {} usBlkQ6Post 0x1000#64 4
shrincs_block usSymQ3Pre := symRun {} usBlkQ3Pre 0x1000#64 4
shrincs_block usSymQ3Mid := symRun {} usBlkQ3Mid 0x1000#64 5

shrincs_block usSymMZInit := symRun {} usBlkMZInit 0x1000#64 6
shrincs_block usSymMZLoop := symRun {} usBlkMZLoop 0x1000#64 5
shrincs_block usSymMCInit := symRun {} usBlkMCInit 0x1000#64 8
shrincs_block usSymMCAddr1 := symRun {} usBlkMCAddr1 0x1000#64 3
shrincs_block usSymMCAddr2 := symRun {} usBlkMCAddr2 0x1000#64 3
shrincs_block usSymMCPost := symRun {} usBlkMCPost 0x1000#64 4
shrincs_block usSymRem1 := symRun {} usBlkRem1 0x1000#64 3
shrincs_block usSymRem2 := symRun {} usBlkRem2 0x1000#64 3
shrincs_block usSymChainInit := symRun {} usBlkChainInit 0x1000#64 8

shrincs_block usSymEp := symRun {} usBlkEp 0x1000#64 12

private theorem usIndepPro : allPcIndep usBlkPro = true := by decide
private theorem usIndepTLPre : allPcIndep usBlkTLPre = true := by decide
private theorem usIndepTLPost : allPcIndep usBlkTLPost = true := by decide
private theorem usIndepQInit : allPcIndep usBlkQInit = true := by decide
private theorem usIndepQ6Pre : allPcIndep usBlkQ6Pre = true := by decide
private theorem usIndepQ6Mid : allPcIndep usBlkQ6Mid = true := by decide
private theorem usIndepQInner : allPcIndep usBlkQInner = true := by decide
private theorem usIndepQ6Post : allPcIndep usBlkQ6Post = true := by decide
private theorem usIndepQ3Pre : allPcIndep usBlkQ3Pre = true := by decide
private theorem usIndepQ3Mid : allPcIndep usBlkQ3Mid = true := by decide
private theorem usIndepMZInit : allPcIndep usBlkMZInit = true := by decide
private theorem usIndepMZLoop : allPcIndep usBlkMZLoop = true := by decide
private theorem usIndepMCInit : allPcIndep usBlkMCInit = true := by decide
private theorem usIndepMCAddr1 : allPcIndep usBlkMCAddr1 = true := by decide
private theorem usIndepMCAddr2 : allPcIndep usBlkMCAddr2 = true := by decide
private theorem usIndepMCPost : allPcIndep usBlkMCPost = true := by decide
private theorem usIndepRem1 : allPcIndep usBlkRem1 = true := by decide
private theorem usIndepRem2 : allPcIndep usBlkRem2 = true := by decide
private theorem usIndepChainInit : allPcIndep usBlkChainInit = true := by decide
private theorem usIndepEp : allPcIndep usBlkEp = true := by decide

private theorem usMemNilTLPre : usSymTLPre.res.st.mem = [] := rfl
private theorem usMemNilQInit : usSymQInit.res.st.mem = [] := rfl
private theorem usMemNilQ6Pre : usSymQ6Pre.res.st.mem = [] := rfl
private theorem usMemNilQ6Mid : usSymQ6Mid.res.st.mem = [] := rfl
private theorem usMemNilQ6Post : usSymQ6Post.res.st.mem = [] := rfl
private theorem usMemNilQ3Pre : usSymQ3Pre.res.st.mem = [] := rfl
private theorem usMemNilQ3Mid : usSymQ3Mid.res.st.mem = [] := rfl
private theorem usMemNilMZInit : usSymMZInit.res.st.mem = [] := rfl
private theorem usMemNilMCInit : usSymMCInit.res.st.mem = [] := rfl
private theorem usMemNilMCAddr1 : usSymMCAddr1.res.st.mem = [] := rfl
private theorem usMemNilMCAddr2 : usSymMCAddr2.res.st.mem = [] := rfl
private theorem usMemNilMCPost : usSymMCPost.res.st.mem = [] := rfl
private theorem usMemNilRem1 : usSymRem1.res.st.mem = [] := rfl
private theorem usMemNilRem2 : usSymRem2.res.st.mem = [] := rfl
private theorem usMemNilChainInit : usSymChainInit.res.st.mem = [] := rfl
private theorem usMemNilEp : usSymEp.res.st.mem = [] := rfl

private theorem usQ3InnerCodeEq : (VF_CODE_unpack_sig.drop 45).take 6 = usBlkQInner := by decide

theorem usSub (idx len : Nat) (blk : List (BitVec 32))
    (h : (VF_CODE_unpack_sig.drop idx).take len = blk) (hb : idx + len ≤ 239) :
    CodeAt verifyImage (VF_US_BASE + BitVec.ofNat 64 (4 * idx)) blk := by
  rw [← h]
  exact CodeAt.sub codeAt_VF_unpack_sig idx len (by have : VF_CODE_unpack_sig.length = 239 := rfl; omega)

private theorem getReg_setByte (s : MachineState) (a : Word) (v : BitVec 8) (r : Reg) :
    (s.setByte a v).getReg r = s.getReg r := rfl

private theorem bv_mask_getLsbD_false (m k b : Nat) (hm : m < 2 ^ k) (hkb : k ≤ b) :
    (BitVec.ofNat 64 m).getLsbD b = false := by
  rw [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hlt : m % 2 ^ 64 < 2 ^ b := lt_of_le_of_lt (Nat.mod_le _ _)
    (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hkb))
  rw [Nat.div_eq_of_lt hlt]; rfl

/-- Epilogue of `unpack_sig` (`[230..238]`): restores `ra, s0..s5`, `sp = DATA_BASE`, returns. -/
theorem us_epilogue (s : MachineState) (hpc : s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 230))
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
  have hst := symRun_reloc usSymEp usIndepEp (usSub 230 8 usBlkEp rfl (by decide)) s hpc hobl
  set s1 := usSymEp.res.st.toState s (usSymEp.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 230)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 238) := by
    rw [hs1, SymState.toState_pc]; simp only [usSymEp.res, E.eval]; decide
  have hreg : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21] s s1 := SymState.regsPreserved (by decide) s _
  have hmem : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemNilEp s _
  have hret := Steps.of_ret codeAt_VF_unpack_sig 238 rfl s1 hs1_pc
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

/-! ### Phase 1 Loop Helpers (`us_tail_load`, `us_q_inner`, `us_q6_grp`, `us_chk_top`) -/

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

private theorem us_tail_load_loop (raw : Bytes 2844) :
    ∀ (rem i : Nat) (_hi : i + rem = 36) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 14) →
      readBuffer s 80 2844 = raw →
      s.getReg .x8 = BitVec.ofNat 64 (80 + 2700 + 4 * i) →
      s.getReg .x9 = ADDR_TAIL + BitVec.ofNat 64 (8 * i) →
      s.getReg .x18 = BitVec.ofNat 64 i →
      s.getReg .x19 = 36#64 →
      ∃ t,
        Steps verifyImage s (41 * rem) (41 * rem) t ∧
        t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 22) ∧
        (∀ k : Fin 36, i ≤ k.val →
          t.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * k.val)) =
            BitVec.ofNat 64 (((raw.extractLsb' 21600 1152).toNat / 2 ^ (32 * k.val)) % 2 ^ 32)) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x28, .x29] s t ∧
        MemEqOutside [(ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 288)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc hraw h8 h9 h18 h19
    have hi_lt : i < 36 := by omega
    -- [14..15]
    have hstPre := symRun_reloc usSymTLPre usIndepTLPre (usSub 14 2 usBlkTLPre rfl (by decide)) s hpc
      (by simp [Result.obligs, usSymTLPre.res, Oblig.all])
    set s1 := usSymTLPre.res.st.toState s (usSymTLPre.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 14)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 16) := by
      rw [hs1, SymState.toState_pc]; simp only [usSymTLPre.res, E.eval]; decide
    have hregPre : RegsPreserved [.x10, .x11] s s1 := SymState.regsPreserved (by decide) s _
    have hmemPre : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemNilTLPre s _
    -- [16]: `jal x1, load_le_bytes` (`0xf91ff0ef`, simm = -112)
    have hfJal : fetch verifyImage s1 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 112)))) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig 16 0xf91ff0ef#32 rfl s1 hs1_pc]; rfl
    have hstJal := Steps.of_jal_ra hfJal
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 112))) with hs2
    have hs2_pc : s2.pc = 0x1690#64 := by change s1.pc + _ = _; rw [hs1_pc]; decide
    have hs2_ra : s2.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 17) := by rw [hs2, jal_getReg_x1, hs1_pc]; decide
    obtain ⟨s3, hstLLB, hs3_pc, hs3_10, hregLLB, hmemLLB⟩ :=
      loadLeBytes_spec codeAt_VF_load_le_bytes s2 hs2_pc (BitVec.ofNat 64 (80 + 2700 + 4 * i)) 4
        (by decide) (by decide) (by simp only [MEMORY_BYTES, BitVec.toNat_ofNat]; omega)
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
            simp [usSymTLPre.res, RegFile.get, E.eval, BinOp.eval, h8])
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
            simp [usSymTLPre.res, RegFile.get, E.eval])
    rw [hs2_ra] at hs3_pc
    have hs3_pc' : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 17) := by
      rw [hs3_pc]; decide
    have hmem03 : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [hmemLLB, hs2, jal_getMem, hmemPre]
    have hs3_val : s3.getReg .x10 = BitVec.ofNat 64 (((raw.extractLsb' 21600 1152).toNat / 2 ^ (32 * i)) % 2 ^ 32) := by
      rw [hs3_10]
      have hrb2 : readBuffer s2 (BitVec.ofNat 64 (80 + 2700 + 4 * i)).toNat 4 = readBuffer s (80 + (2700 + 4 * i)) 4 := by
        have haddr : (BitVec.ofNat 64 (80 + 2700 + 4 * i)).toNat = 80 + (2700 + 4 * i) := by
          rw [bv_ofNat_toNat_of_lt (by omega)]; omega
        rw [haddr]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hb : s2.getByte (BitVec.ofNat 64 (80 + (2700 + 4 * i) + k)) = s.getByte (BitVec.ofNat 64 (80 + (2700 + 4 * i) + k)) := by
          unfold MachineState.getByte; rw [hs2, jal_getMem, hmemPre]
        rw [hb]
      rw [hrb2, readBuffer_slice_eq s 80 (2700 + 4 * i) 4 2844 (by omega), hraw]
      congr 1
      have hex : (raw.extractLsb' (8 * (2700 + 4 * i)) (8 * 4)) =
          (raw.extractLsb' 21600 1152).extractLsb' (32 * i) 32 := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
          show 32 * i + b < 1152 by omega, show 21600 + (32 * i + b) = 8 * (2700 + 4 * i) + b by omega]
      rw [hex, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    -- [17..21]: store + increment + branch
    have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 (80 + 2700 + 4 * i) := by
      rw [hregLLB .x8 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hregPre .x8 (by decide), h8]
    have hs3_9 : s3.getReg .x9 = ADDR_TAIL + BitVec.ofNat 64 (8 * i) := by
      rw [hregLLB .x9 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hregPre .x9 (by decide), h9]
    have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 i := by
      rw [hregLLB .x18 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hregPre .x18 (by decide), h18]
    have hs3_19 : s3.getReg .x19 = 36#64 := by
      rw [hregLLB .x19 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hregPre .x19 (by decide), h19]
    have hoblPost : usSymTLPost.res.obligs s3 := by
      simp only [Result.obligs, usSymTLPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_9, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_TAIL, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hstPost := symRun_reloc usSymTLPost usIndepTLPost (usSub 17 5 usBlkTLPost rfl (by decide)) s3 hs3_pc' hoblPost
    set s4 := usSymTLPost.res.st.toState s3 (usSymTLPost.res.pc.eval s3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 17)) - 0x1000#64)) with hs4
    have hregPost : RegsPreserved [.x8, .x9, .x18] s3 s4 := SymState.regsPreserved (by decide) s3 _
    have hmemPost : MemEqOutside [(ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 8 * (i + 1))] s3 s4 := by
      rw [hs4]; apply SymState.memEqOutside s3 _
      intro kv hkv a ha
      have h0 := ha (ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 8 * (i + 1)) (by simp)
      simp only [usSymTLPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hs3_9, BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_TAIL, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hmem04 : MemEqOutside [(ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 8 * (i + 1))] s s4 :=
      fun a ha => (hmemPost a ha).trans (hmem03 a)
    have hreg04 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x28, .x29] s s4 := fun r hr => by
      have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      rw [hregPost r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregLLB r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hs2, jal_getReg_ne _ _ _ hr1,
        hregPre r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hs4_slot : s4.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * i)) =
        BitVec.ofNat 64 (((raw.extractLsb' 21600 1152).toNat / 2 ^ (32 * i)) % 2 ^ 32) := by
      rw [hs4, SymState.toState_getMem]; simp only [usSymTLPost.res, memEval, Addr.eval, E.eval,
        hs3_9, BitVec.add_zero, ↓reduceIte, hs3_val]
    have hcmp : (BitVec.ofNat 64 i + 1#64).ult 36#64 = decide (i + 1 < 36) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; rfl
    have hst04 : Steps verifyImage s 41 41 s4 :=
      Steps.of_eq (((hstPre.trans hstJal).trans hstLLB).trans hstPost)
        (by simp [usSymTLPre.res, usSymTLPost.res]) (by simp [usSymTLPre.res, usSymTLPost.res])
    cases m with
    | zero =>
      have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 22) := by
        rw [hs4, SymState.toState_pc]; simp only [usSymTLPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs3_18, hs3_19, hcmp, show ¬ (i + 1 < 36) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      refine ⟨s4, by simpa using hst04, hs4_pc, ?_, hreg04, ?_⟩
      · intro k hk
        have hkeq : k.val = i := by omega
        rw [hkeq]; exact hs4_slot
      · exact hmem04.mono (fun a ha rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 288) (by simp); omega)
    | succ m' =>
      have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 14) := by
        rw [hs4, SymState.toState_pc]; simp only [usSymTLPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs3_18, hs3_19, hcmp, show i + 1 < 36 by omega, decide_true, ↓reduceIte]
        decide
      have hraw4 : readBuffer s4 80 2844 = raw := by
        rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        have hb : s4.getByte (BitVec.ofNat 64 (80 + k)) = s.getByte (BitVec.ofNat 64 (80 + k)) :=
          hmem04.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_TAIL, BitVec.toNat_ofNat]; omega)
            (BitVec.ofNat 64 (80 + k)) (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng; left
              rw [bv_ofNat_toNat_of_lt (by omega)]
              simp only [ADDR_TAIL, BitVec.toNat_ofNat]; omega)
        rw [hb]
      obtain ⟨t, hstT, htpc, htmem, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s4 hs4_pc hraw4
          (by rw [hs4, SymState.toState_getReg]; simp only [usSymTLPost.res, RegFile.get, E.eval, BinOp.eval, hs3_8,
                show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega))
          (by rw [hs4, SymState.toState_getReg]; simp only [usSymTLPost.res, RegFile.get, E.eval, BinOp.eval, hs3_9]
              apply BitVec.eq_of_toNat_eq; simp only [ADDR_TAIL, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (by rw [hs4, SymState.toState_getReg]; simp only [usSymTLPost.res, RegFile.get, E.eval, BinOp.eval, hs3_18, bv_ofNat_add])
          (by rw [hregPost .x19 (by decide), hs3_19])
      refine ⟨t, Steps.of_eq (hst04.trans hstT) (by omega) (by omega), htpc, ?_,
        hreg04.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk
        by_cases hgt : i + 1 ≤ k.val
        · exact htmem k hgt
        · have hkeq : k.val = i := by omega
          rw [hkeq, hmemT _ (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_TAIL, BitVec.toNat_add]; omega)]
          exact hs4_slot
      · refine (hmem04.mono ?_).trans (hmemT.mono ?_)
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 288) (by simp); omega
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 288) (by simp); omega

private theorem us_q_inner_loop (loopIdx : Nat) (hcodeEq : (VF_CODE_unpack_sig.drop loopIdx).take 6 = usBlkQInner)
    (hidxBound : loopIdx + 6 ≤ 239) (baseIdx cnt : Nat) (hcnt : cnt ≤ 6) (hbase : baseIdx + cnt ≤ N_NODES) :
    ∀ (rem j val : Nat) (_hj : j + rem = cnt) (_hpos : 0 < rem) (_hval : val < 2 ^ 64) (s : MachineState),
      s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * loopIdx) →
      s.getReg .x10 = BitVec.ofNat 64 val →
      s.getReg .x18 = ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + j)) →
      s.getReg .x5 = BitVec.ofNat 64 j →
      s.getReg .x6 = BitVec.ofNat 64 cnt →
      s.getReg .x7 = 35#64 →
      ∃ t,
        Steps verifyImage s (6 * rem) (12 * rem) t ∧
        t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * (loopIdx + 6)) ∧
        t.getReg .x10 = BitVec.ofNat 64 (val / 35 ^ rem) ∧
        t.getReg .x18 = ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + cnt)) ∧
        (∀ k, k < rem →
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + j + k) + 16)) =
            BitVec.ofNat 64 ((val / 35 ^ k) % 35)) ∧
        RegsPreserved [.x5, .x10, .x18, .x28] s t ∧
        MemEqOutside [(ADDR_NARR.toNat + 32 * (baseIdx + j), ADDR_NARR.toNat + 32 * (baseIdx + cnt))] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h0; omega
  | succ m ih =>
    intro j val hj _ hval s hpc h10 h18 h5 h6 h7
    have hsub : CodeAt verifyImage (VF_US_BASE + BitVec.ofNat 64 (4 * loopIdx)) usBlkQInner := by
      rw [← hcodeEq]; exact CodeAt.sub codeAt_VF_unpack_sig loopIdx 6 (by have : VF_CODE_unpack_sig.length = 239 := rfl; omega)
    have hobl : usSymQInner.res.obligs s := by
      simp only [Result.obligs, usSymQInner.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h18]
      apply accessValid_of_nat <;> (simp only [ADDR_NARR, MEMORY_BYTES, N_NODES, BitVec.toNat_add, BitVec.toNat_ofNat] at hbase ⊢; omega)
    have hst := symRun_reloc usSymQInner usIndepQInner hsub s hpc hobl
    set s1 := usSymQInner.res.st.toState s (usSymQInner.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * loopIdx)) - 0x1000#64)) with hs1
    have hreg : RegsPreserved [.x5, .x10, .x18, .x28] s s1 := SymState.regsPreserved (by decide) s _
    have hmem : MemEqOutside [(ADDR_NARR.toNat + 32 * (baseIdx + j), ADDR_NARR.toNat + 32 * (baseIdx + j + 1))] s s1 := by
      rw [hs1]; apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (ADDR_NARR.toNat + 32 * (baseIdx + j), ADDR_NARR.toNat + 32 * (baseIdx + j + 1)) (by simp)
      simp only [usSymQInner.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, h18] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_NARR, N_NODES, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 hbase this; omega
    have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (val / 35) := by
      rw [hs1, SymState.toState_getReg]; simp only [usSymQInner.res, RegFile.get, E.eval, BinOp.eval, h10, h7]
      exact rv64_divu_ofNat val 35 hval (by decide) (by decide)
    have hs1_18 : s1.getReg .x18 = ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + (j + 1))) := by
      rw [hs1, SymState.toState_getReg]; simp only [usSymQInner.res, RegFile.get, E.eval, BinOp.eval, h18]
      apply BitVec.eq_of_toNat_eq; simp only [ADDR_NARR, N_NODES, BitVec.toNat_add, BitVec.toNat_ofNat] at hbase ⊢; omega
    have hs1_slot : s1.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + j) + 16)) = BitVec.ofNat 64 (val % 35) := by
      rw [hs1, SymState.toState_getMem]; simp only [usSymQInner.res, memEval, Addr.eval, E.eval, BinOp.eval, h18, h10, h7]
      have ha : ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + j) + 16) = ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + j)) + 16#64 := by
        apply BitVec.eq_of_toNat_eq; simp only [ADDR_NARR, N_NODES, BitVec.toNat_add, BitVec.toNat_ofNat] at hbase ⊢; omega
      rw [ha, if_pos rfl]
      exact rv64_remu_ofNat val 35 hval (by decide) (by decide)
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
        ih (j + 1) (val / 35) (by omega) (by omega) (lt_of_le_of_lt (Nat.div_le_self _ _) hval)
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

private theorem us_q6_grp_loop (tailNat : Nat) (htail : tailNat < 2 ^ 1152) :
    ∀ (rem g : Nat) (_hg : g + rem = 29) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 25) →
      s.getReg .x8 = BitVec.ofNat 64 g →
      s.getReg .x9 = 29#64 →
      s.getReg .x18 = ADDR_NARR + BitVec.ofNat 64 (32 * (6 * g)) →
      TailLimbsHold s (tailNat / 35 ^ (6 * g)) →
      ∃ t,
        Steps verifyImage s (339 * rem) (591 * rem) t ∧
        t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 39) ∧
        t.getReg .x18 = ADDR_NARR + BitVec.ofNat 64 (32 * 174) ∧
        TailLimbsHold t (tailNat / 35 ^ 174) ∧
        (∀ k, 6 * g ≤ k → k < 174 →
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k + 16)) =
            BitVec.ofNat 64 ((tailNat / 35 ^ k) % 35)) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x18, .x28, .x29, .x30] s t ∧
        MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288),
                      (ADDR_NARR.toNat + 32 * (6 * g), ADDR_NARR.toNat + 32 * 174)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro g hg _ s hpc h8 h9 h18 htl
    have hg_lt : g < 29 := by omega
    -- [25..26]: `li a0, 35^6`
    have hstPre := symRun_reloc usSymQ6Pre usIndepQ6Pre (usSub 25 2 usBlkQ6Pre rfl (by decide)) s hpc
      (by simp [Result.obligs, usSymQ6Pre.res, Oblig.all])
    set s1 := usSymQ6Pre.res.st.toState s (usSymQ6Pre.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 25)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 27) := by
      rw [hs1, SymState.toState_pc]; simp only [usSymQ6Pre.res, E.eval]; decide
    have hregPre : RegsPreserved [.x10] s s1 := SymState.regsPreserved (by decide) s _
    have hmemPre : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemNilQ6Pre s _
    -- [27]: `jal x1, divmod_u32` (`0xed5ff0ef`, simm = -300)
    have hfJal : fetch verifyImage s1 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 300)))) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig 27 0xed5ff0ef#32 rfl s1 hs1_pc]; rfl
    have hstJal := Steps.of_jal_ra hfJal
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 300))) with hs2
    have hs2_pc : s2.pc = 0x1600#64 := by change s1.pc + _ = _; rw [hs1_pc]; decide
    have hs2_ra : s2.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 28) := by rw [hs2, jal_getReg_x1, hs1_pc]; decide
    obtain ⟨s3, hstDM, hs3_pc, hs3_10, hs3_tl, hregDM, hmemDM⟩ :=
      divmodU32_spec codeAt_VF_divmod_u32 s2 hs2_pc (tailNat / 35 ^ (6 * g)) (35 ^ 6)
        (lt_of_le_of_lt (Nat.div_le_self _ _) htail) (by decide) (by decide)
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
            simp only [usSymQ6Pre.res, RegFile.get, E.eval, BinOp.eval]; decide)
        (fun k => by rw [hs2, jal_getMem, hmemPre]; exact htl k)
    rw [hs2_ra] at hs3_pc
    have hs3_pc' : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 28) := by rw [hs3_pc]; decide
    -- [28..30]: `li t0, 0; li t1, 6; li t2, 35`
    have hstMid := symRun_reloc usSymQ6Mid usIndepQ6Mid (usSub 28 3 usBlkQ6Mid rfl (by decide)) s3 hs3_pc'
      (by simp [Result.obligs, usSymQ6Mid.res, Oblig.all])
    set s4 := usSymQ6Mid.res.st.toState s3 (usSymQ6Mid.res.pc.eval s3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)) with hs4
    have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 31) := by
      rw [hs4, SymState.toState_pc]; simp only [usSymQ6Mid.res, E.eval]; decide
    have hregMid : RegsPreserved [.x5, .x6, .x7] s3 s4 := SymState.regsPreserved (by decide) s3 _
    have hmemMid : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil usMemNilQ6Mid s3 _
    -- [31..36]: inner loop (`cnt = 6`)
    set grpVal := (tailNat / 35 ^ (6 * g)) % 35 ^ 6
    have hgrp_lt : grpVal < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    obtain ⟨s5, hstIn, hs5_pc, _, hs5_18, hs5_q, hregIn, hmemIn⟩ :=
      us_q_inner_loop 31 rfl (by decide) (6 * g) 6 le_rfl (by unfold N_NODES; omega)
        6 0 grpVal (by decide) (by decide) hgrp_lt s4 hs4_pc
        (by rw [hregMid .x10 (by decide), hs3_10])
        (by rw [hregMid .x18 (by decide), hregDM .x18 (by decide), hs2, jal_getReg_ne _ _ _ (by decide),
              hregPre .x18 (by decide), h18]; simp)
        (by rw [hs4, SymState.toState_getReg]; simp [usSymQ6Mid.res, RegFile.get, E.eval])
        (by rw [hs4, SymState.toState_getReg]; simp [usSymQ6Mid.res, RegFile.get, E.eval])
        (by rw [hs4, SymState.toState_getReg]; simp [usSymQ6Mid.res, RegFile.get, E.eval])
    -- [37..38]: `addi s0, s0, 1; bltu s0, s1, -52`
    have hstPost := symRun_reloc usSymQ6Post usIndepQ6Post (usSub 37 2 usBlkQ6Post rfl (by decide)) s5 hs5_pc
      (by simp [Result.obligs, usSymQ6Post.res, Oblig.all])
    set s6 := usSymQ6Post.res.st.toState s5 (usSymQ6Post.res.pc.eval s5 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 37)) - 0x1000#64)) with hs6
    have hregPost : RegsPreserved [.x8] s5 s6 := SymState.regsPreserved (by decide) s5 _
    have hmemPost : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil usMemNilQ6Post s5 _
    have hs5_8 : s5.getReg .x8 = BitVec.ofNat 64 g := by
      rw [hregIn .x8 (by decide), hregMid .x8 (by decide), hregDM .x8 (by decide), hs2, jal_getReg_ne _ _ _ (by decide),
        hregPre .x8 (by decide), h8]
    have hs5_9 : s5.getReg .x9 = 29#64 := by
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
    have hmem06 : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288),
                                (ADDR_NARR.toNat + 32 * (6 * g), ADDR_NARR.toNat + 32 * (6 * (g + 1)))] s s6 := by
      intro a ha
      have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288) (by simp)
      have h1 := ha (ADDR_NARR.toNat + 32 * (6 * g), ADDR_NARR.toNat + 32 * (6 * (g + 1))) (by simp)
      rw [hmemPost, hmemIn a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
        hmemMid, hmemDM a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
        hs2, jal_getMem, hmemPre]
    have hs6_tl : TailLimbsHold s6 (tailNat / 35 ^ (6 * (g + 1))) := fun k => by
      rw [hmemPost, hmemIn _ (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; left
        have := k.isLt; simp only [ADDR_TAIL, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega), hmemMid]
      have hdiv : tailNat / 35 ^ (6 * g) / 35 ^ 6 = tailNat / 35 ^ (6 * (g + 1)) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, show 6 * g + 6 = 6 * (g + 1) by omega]
      rw [← hdiv]; exact hs3_tl k
    have hs6_q : ∀ k, k < 6 →
        s6.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (6 * g + k) + 16)) =
          BitVec.ofNat 64 ((tailNat / 35 ^ (6 * g + k)) % 35) := fun k hk => by
      rw [hmemPost]
      have h1 := hs5_q k hk
      simp only [Nat.add_zero] at h1; rw [h1]; congr 1
      have hpow : 35 ^ 6 = 35 ^ k * (35 * 35 ^ (6 - k - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      set X := tailNat / 35 ^ (6 * g)
      have hdiv : (X % 35 ^ 6) / 35 ^ k % 35 = (X / 35 ^ k) % 35 := by
        have hd := Nat.div_add_mod X (35 ^ 6)
        have hX : X = 35 ^ k * (35 * (35 ^ (6 - k - 1) * (X / 35 ^ 6))) + X % 35 ^ 6 := by
          have h1' : 35 ^ 6 * (X / 35 ^ 6) = 35 ^ k * (35 * (35 ^ (6 - k - 1) * (X / 35 ^ 6))) := by
            rw [hpow]; ring
          omega
        conv_rhs => rw [hX, Nat.mul_add_div (by positivity : 0 < 35 ^ k), Nat.mul_add_mod_self_left]
      rw [hdiv, Nat.div_div_eq_div_mul, ← pow_add]
    have hcmp : (BitVec.ofNat 64 g + 1#64).ult 29#64 = decide (g + 1 < 29) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; rfl
    have hst06 : Steps verifyImage s 339 591 s6 :=
      Steps.of_eq (((((hstPre.trans hstJal).trans hstDM).trans hstMid).trans hstIn).trans hstPost)
        (by simp [usSymQ6Pre.res, usSymQ6Mid.res, usSymQ6Post.res])
        (by simp [usSymQ6Pre.res, usSymQ6Mid.res, usSymQ6Post.res])
    cases m with
    | zero =>
      have hs6_pc : s6.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 39) := by
        rw [hs6, SymState.toState_pc]; simp only [usSymQ6Post.res, E.eval, BinOp.eval, CmpOp.eval,
          hs5_8, hs5_9, hcmp, show ¬ (g + 1 < 29) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      have hg28 : 6 * (g + 1) = 174 := by omega
      refine ⟨s6, by simpa using hst06, hs6_pc,
        by rw [hregPost .x18 (by decide), hs5_18, show 6 * g + 6 = 174 by omega],
        by simpa [hg28] using hs6_tl, ?_, hreg06, by simpa [hg28] using hmem06⟩
      · intro k hk1 hk2; have h1 := hs6_q (k - 6 * g) (by omega)
        simpa [show 6 * g + (k - 6 * g) = k by omega] using h1
    | succ m' =>
      have hs6_pc : s6.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 25) := by
        rw [hs6, SymState.toState_pc]; simp only [usSymQ6Post.res, E.eval, BinOp.eval, CmpOp.eval,
          hs5_8, hs5_9, hcmp, show g + 1 < 29 by omega, decide_true, ↓reduceIte]
        decide
      obtain ⟨t, hstT, htpc, ht18, httl, htq, hregT, hmemT⟩ :=
        ih (g + 1) (by omega) (by omega) s6 hs6_pc
          (by rw [hs6, SymState.toState_getReg]; simp only [usSymQ6Post.res, RegFile.get, E.eval, BinOp.eval, hs5_8, bv_ofNat_add])
          (by rw [hregPost .x9 (by decide), hs5_9])
          (by rw [hregPost .x18 (by decide), hs5_18]; exact congrArg (ADDR_NARR + BitVec.ofNat 64 ·) (by omega))
          hs6_tl
      refine ⟨t, Steps.of_eq (hst06.trans hstT) (by omega) (by omega), htpc, ht18, httl, ?_,
        hreg06.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk1 hk2
        by_cases hhi : 6 * (g + 1) ≤ k
        · exact htq k hhi hk2
        · rw [hmemT _ (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl
            · right; simp only [ADDR_TAIL, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            · left; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
          have h1 := hs6_q (k - 6 * g) (by omega)
          simpa [show 6 * g + (k - 6 * g) = k by omega] using h1
      · refine (hmem06.mono ?_).trans (hmemT.mono ?_)
        · intro a ha rng hrng
          have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288) (by simp)
          have h1 := ha (ADDR_NARR.toNat + 32 * (6 * g), ADDR_NARR.toNat + 32 * 174) (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> omega
        · intro a ha rng hrng
          have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288) (by simp)
          have h1 := ha (ADDR_NARR.toNat + 32 * (6 * g), ADDR_NARR.toNat + 32 * 174) (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> omega

/-- Phase 1 of `unpack_sig` (`[0..50]`, S 2843): loads `tail1152` (bytes `2700..2843` of the 2844-byte buffer
    at `80`: the 143-byte tail and the byte after the signature) and extracts all 177 base-35 digits into
    `ADDR_NARR[0..176].q`; the limbs then hold `tail1152 / 35^177`. The validity check moved to `us43_tail`. -/
theorem us_phase1_tail (s : MachineState) (hpc : s.pc = VF_US_BASE)
    (hsp : s.getReg .x2 = DATA_BASE) (raw : Bytes 2844)
    (hraw : readBuffer s 80 2844 = raw) :
    let tailNat := (raw.extractLsb' 21600 1152).toNat
    ∃ st cyc t,
      st ≤ 13000 ∧ cyc ≤ 21000 ∧
      Steps verifyImage s st cyc t ∧
      t.getReg .x2 = US_SP_FRAME ∧
      t.getMem US_SP_FRAME = s.getReg .x1 ∧
      t.getMem (US_SP_FRAME + 8#64) = s.getReg .x8 ∧
      t.getMem (US_SP_FRAME + 16#64) = s.getReg .x9 ∧
      t.getMem (US_SP_FRAME + 24#64) = s.getReg .x18 ∧
      t.getMem (US_SP_FRAME + 32#64) = s.getReg .x19 ∧
      t.getMem (US_SP_FRAME + 40#64) = s.getReg .x20 ∧
      t.getMem (US_SP_FRAME + 48#64) = s.getReg .x21 ∧
      t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 51) ∧
      TailLimbsHold t (tailNat / 35 ^ N_QUINTS) ∧
      (∀ k : Fin N_NODES,
        t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) =
          BitVec.ofNat 64 (((tailNat % 35 ^ N_QUINTS) / 35 ^ k.val) % 35)) ∧
      RegsPreserved [.x1, .x2, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x19, .x28, .x29, .x30] s t ∧
      MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288),
                    (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES),
                    (US_SP_FRAME.toNat, DATA_BASE.toNat)] s t := by
  set tailNat := (raw.extractLsb' 21600 1152).toNat
  have htail_lt : tailNat < 2 ^ 1152 := (raw.extractLsb' 21600 1152).isLt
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
  have hraw1 : readBuffer s1 80 2844 = raw := by
    rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have hb : s1.getByte (BitVec.ofNat 64 (80 + k)) = s.getByte (BitVec.ofNat 64 (80 + k)) :=
      hmemPro.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
        (BitVec.ofNat 64 (80 + k)) (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; left
          rw [bv_ofNat_toNat_of_lt (by omega)]
          simp only [US_SP_FRAME, BitVec.toNat_ofNat]; omega)
    rw [hb]
  -- `us_tail_load` `[14..21]`
  obtain ⟨s2, hstTL, hs2_pc, hs2_tl, hregTL, hmemTL⟩ :=
    us_tail_load_loop raw 36 0 (by decide) (by decide) s1 hs1_pc hraw1
      (by rw [hs1, SymState.toState_getReg]; simp [usSymPro.res, RegFile.get, E.eval, BinOp.eval])
      (by rw [hs1, SymState.toState_getReg]; simp [usSymPro.res, RegFile.get, E.eval, BinOp.eval, ADDR_TAIL])
      (by rw [hs1, SymState.toState_getReg]; simp [usSymPro.res, RegFile.get, E.eval])
      (by rw [hs1, SymState.toState_getReg]; simp [usSymPro.res, RegFile.get, E.eval])
  -- `[22..24]` init + `us_q6_grp` `[25..38]`
  have hstQI := symRun_reloc usSymQInit usIndepQInit (usSub 22 3 usBlkQInit rfl (by decide)) s2 hs2_pc
    (by simp [Result.obligs, usSymQInit.res, Oblig.all])
  set s3 := usSymQInit.res.st.toState s2 (usSymQInit.res.pc.eval s2 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 22)) - 0x1000#64)) with hs3
  have hs3_pc : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 25) := by
    rw [hs3, SymState.toState_pc]; simp only [usSymQInit.res, E.eval]; decide
  have hregQI : RegsPreserved [.x8, .x9, .x18] s2 s3 := SymState.regsPreserved (by decide) s2 _
  have hmemQI : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil usMemNilQInit s2 _
  obtain ⟨s4, hstQ6, hs4_pc, hs4_18, hs4_tl, hs4_q, hregQ6, hmemQ6⟩ :=
    us_q6_grp_loop tailNat htail_lt 29 0 (by decide) (by decide) s3 hs3_pc
      (by rw [hs3, SymState.toState_getReg]; simp [usSymQInit.res, RegFile.get, E.eval])
      (by rw [hs3, SymState.toState_getReg]; simp [usSymQInit.res, RegFile.get, E.eval])
      (by rw [hs3, SymState.toState_getReg]; simp [usSymQInit.res, RegFile.get, E.eval, ADDR_NARR])
      (fun k => by rw [hmemQI, show tailNat / 35 ^ (6 * 0) = tailNat by simp]; exact hs2_tl k (Nat.zero_le _))
  -- `[39..40]` + `divmod(35^3)` `[41]` + `[42..44]` + `us_q3_inner` `[45..50]`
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
  have hs4b_pc : s4b.pc = 0x1600#64 := by change s4a.pc + _ = _; rw [hs4a_pc]; decide
  have hs4b_ra : s4b.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 42) := by rw [hs4b, jal_getReg_x1, hs4a_pc]; decide
  obtain ⟨s5, hstDM3, hs5_pc, hs5_10, hs5_tl, hregDM3, hmemDM3⟩ :=
    divmodU32_spec codeAt_VF_divmod_u32 s4b hs4b_pc (tailNat / 35 ^ 174) (35 ^ 3)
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
  set q3Val := (tailNat / 35 ^ 174) % 35 ^ 3
  have hq3_lt : q3Val < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨s6, hstQ3, hs6_pc, _, _, hs6_q, hregQ3, hmemQ3⟩ :=
    us_q_inner_loop 45 usQ3InnerCodeEq (by decide) 174 3 (by decide) (by decide)
      3 0 q3Val (by decide) (by decide) hq3_lt s5a hs5a_pc
      (by rw [hregQ3M .x10 (by decide), hs5_10])
      (by rw [hregQ3M .x18 (by decide), hregDM3 .x18 (by decide), hs4b, jal_getReg_ne _ _ _ (by decide),
            hregQ3P .x18 (by decide), hs4_18])
      (by rw [hs5a, SymState.toState_getReg]; simp [usSymQ3Mid.res, RegFile.get, E.eval])
      (by rw [hs5a, SymState.toState_getReg]; simp [usSymQ3Mid.res, RegFile.get, E.eval])
      (by rw [hs5a, SymState.toState_getReg]; simp [usSymQ3Mid.res, RegFile.get, E.eval])
  have hdiv177 : tailNat / 35 ^ 174 / 35 ^ 3 = tailNat / 35 ^ N_QUINTS := by
    rw [Nat.div_div_eq_div_mul, ← pow_add]
  have hs6_tl : TailLimbsHold s6 (tailNat / 35 ^ N_QUINTS) := fun k => by
    rw [hmemQ3 _ (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng; left
      have := k.isLt; simp only [ADDR_TAIL, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
      hmemQ3M, ← hdiv177]
    exact hs5_tl k
  set s9 := s6 with hs9
  have hmem19 : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288),
                              (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES)] s1 s9 := by
    intro a ha
    have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288) (by simp)
    have h1 := ha (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES) (by simp)
    rw [hmemQ3 a (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng
        exact h1.imp (fun h => lt_of_lt_of_le h (Nat.le_add_right _ _))
          (fun h => le_trans (Nat.add_le_add_left (by decide) _) h)),
      hmemQ3M, hmemDM3 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0),
      hs4b, jal_getMem, hmemQ3P,
      hmemQ6 a (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl
        · exact h0
        · exact h1.imp (fun h => by simpa using h) (fun h => le_trans (Nat.add_le_add_left (by decide) _) h)),
      hmemQI, hmemTL a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simpa using h0)]
  have hmem19_sp : ∀ off : Nat, off ≤ 48 → s9.getMem (US_SP_FRAME + BitVec.ofNat 64 off) = s1.getMem (US_SP_FRAME + BitVec.ofNat 64 off) :=
    fun off hoff => hmem19 _ (fun rng hrng => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;> (right; simp only [US_SP_FRAME, ADDR_TAIL, ADDR_NARR, N_NODES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  have hreg19 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x19, .x28, .x29, .x30] s1 s9 := fun r hr => by
    have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    rw [hregQ3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregQ3M r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregDM3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hs4b, jal_getReg_ne _ _ _ hr1,
      hregQ3P r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregQ6 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregQI r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregTL r (fun hm => hr (reg_mem_of_subset rfl hm))]
  have hmod177_digit : ∀ k : Nat, k < 177 →
      (tailNat / 35 ^ k) % 35 = ((tailNat % 35 ^ N_QUINTS) / 35 ^ k) % 35 := fun k hk => by
    have hpow : 35 ^ N_QUINTS = 35 ^ k * (35 * 35 ^ (177 - k - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; unfold N_QUINTS; omega
    have hd := Nat.div_add_mod tailNat (35 ^ N_QUINTS)
    have hX : tailNat = 35 ^ k * (35 * (35 ^ (177 - k - 1) * (tailNat / 35 ^ N_QUINTS))) + tailNat % 35 ^ N_QUINTS := by
      have h1' : 35 ^ N_QUINTS * (tailNat / 35 ^ N_QUINTS) = 35 ^ k * (35 * (35 ^ (177 - k - 1) * (tailNat / 35 ^ N_QUINTS))) := by
        rw [hpow]; ring
      omega
    conv_lhs => rw [hX, Nat.mul_add_div (by positivity : 0 < 35 ^ k), Nat.mul_add_mod_self_left]
  refine ⟨_, _, s9,
    by simp only [usSymPro.res, usSymQInit.res, usSymQ3Pre.res, usSymQ3Mid.res]; omega,
    by simp only [usSymPro.res, usSymQInit.res, usSymQ3Pre.res, usSymQ3Mid.res]; omega,
    ((((((((hstPro.trans hstTL).trans hstQI).trans hstQ6).trans hstQ3P).trans hstJal3).trans hstDM3).trans hstQ3M).trans hstQ3),
    by rw [hreg19 .x2 (by decide), hs1_2],
    by have := hmem19_sp 0 (by decide); simp only [BitVec.add_zero] at this; rw [this, hs1_sp.1],
    by rw [hmem19_sp 8 (by decide), hs1_sp.2.1],
    by rw [hmem19_sp 16 (by decide), hs1_sp.2.2.1],
    by rw [hmem19_sp 24 (by decide), hs1_sp.2.2.2.1],
    by rw [hmem19_sp 32 (by decide), hs1_sp.2.2.2.2.1],
    by rw [hmem19_sp 40 (by decide), hs1_sp.2.2.2.2.2.1],
    by rw [hmem19_sp 48 (by decide), hs1_sp.2.2.2.2.2.2],
    hs6_pc, hs6_tl, ?_, ?_, ?_⟩
  · intro k
    by_cases h174 : k.val < 174
    · rw [hmemQ3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_NARR, BitVec.toNat_add]; omega),
        hmemQ3M, hmemDM3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp [ADDR_TAIL, ADDR_NARR, BitVec.toNat_add]; omega),
        hs4b, jal_getMem, hmemQ3P, hs4_q k.val (Nat.zero_le _) h174, hmod177_digit k.val (by omega)]
    · have h1 := hs6_q (k.val - 174) (by have := k.isLt; unfold N_NODES at this; omega)
      simp only [Nat.add_zero, show 174 + (k.val - 174) = k.val by omega] at h1
      rw [h1]; congr 1; rw [← hmod177_digit k.val (by have := k.isLt; unfold N_NODES at this; omega)]
      set X := tailNat / 35 ^ 174
      set j := k.val - 174
      have hj : j < 3 := by have := k.isLt; unfold N_NODES at this; omega
      have hpow : 35 ^ 3 = 35 ^ j * (35 * 35 ^ (3 - j - 1)) := by rw [← pow_succ', ← pow_add]; congr 1; omega
      have hd := Nat.div_add_mod X (35 ^ 3)
      have hX : X = 35 ^ j * (35 * (35 ^ (3 - j - 1) * (X / 35 ^ 3))) + X % 35 ^ 3 := by
        have h1' : 35 ^ 3 * (X / 35 ^ 3) = 35 ^ j * (35 * (35 ^ (3 - j - 1) * (X / 35 ^ 3))) := by rw [hpow]; ring
        omega
      have h2 : (X / 35 ^ j) % 35 = (X % 35 ^ 3 / 35 ^ j) % 35 := by
        conv_lhs => rw [hX, Nat.mul_add_div (by positivity : 0 < 35 ^ j), Nat.mul_add_mod_self_left]
      rw [← h2, Nat.div_div_eq_div_mul, ← pow_add, show 174 + j = k.val by omega]
  · intro r hr
    rw [hreg19 r (fun hm => hr (reg_mem_of_subset rfl hm)), hregPro r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a ha
    have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288) (by simp)
    have h1 := ha (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES) (by simp)
    have h2 := ha (US_SP_FRAME.toNat, DATA_BASE.toNat) (by simp)
    rw [hmem19 a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> omega),
      hmemPro a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega)]

/-! ### Phase 2 Loop Helpers (`us_mid_zero`, `us_mid_copy`) and `us_phase2_top_mid` -/

private theorem us_mid_zero_loop :
    ∀ (rem i : Nat) (_hi : i + rem = 16) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 115) →
      s.getReg .x5 = ADDR_MIDBUF + BitVec.ofNat 64 (8 * i) →
      s.getReg .x6 = ADDR_MIDBUF + 128#64 →
      ∃ t,
        Steps verifyImage s (3 * rem) (3 * rem) t ∧
        t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 118) ∧
        (∀ k, i ≤ k → k < 16 → t.getMem (ADDR_MIDBUF + BitVec.ofNat 64 (8 * k)) = 0#64) ∧
        RegsPreserved [.x5] s t ∧
        MemEqOutside [(ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 128)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc h5 h6
    have hi_lt : i < 16 := by omega
    have hobl : usSymMZLoop.res.obligs s := by
      simp only [Result.obligs, usSymMZLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_MIDBUF, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst := symRun_reloc usSymMZLoop usIndepMZLoop (usSub 115 3 usBlkMZLoop rfl (by decide)) s hpc hobl
    set s1 := usSymMZLoop.res.st.toState s (usSymMZLoop.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 115)) - 0x1000#64)) with hs1
    have hreg : RegsPreserved [.x5] s s1 := SymState.regsPreserved (by decide) s _
    have hmem : MemEqOutside [(ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 8 * (i + 1))] s s1 := by
      rw [hs1]; apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 8 * (i + 1)) (by simp)
      simp only [usSymMZLoop.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, h5, BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hs1_i : s1.getMem (ADDR_MIDBUF + BitVec.ofNat 64 (8 * i)) = 0#64 := by
      rw [hs1, SymState.toState_getMem]; simp [usSymMZLoop.res, memEval, Addr.eval, E.eval, h5]
    have hptr : ADDR_MIDBUF + BitVec.ofNat 64 (8 * i) + 8#64 = ADDR_MIDBUF + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      exact congrArg (ADDR_MIDBUF + BitVec.ofNat 64 ·) (by omega)
    have hcmp : (ADDR_MIDBUF + BitVec.ofNat 64 (8 * i) + 8#64).ult (ADDR_MIDBUF + 128#64) = decide (i + 1 < 16) := by
      rw [hptr, bv_ult_eq]; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat]
      by_cases hlt : i + 1 < 16 <;> (simp [hlt]; omega)
    cases m with
    | zero =>
      have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 118) := by
        rw [hs1, SymState.toState_pc]; simp only [usSymMZLoop.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show ¬ (i + 1 < 16) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      refine ⟨s1, Steps.of_eq hst (by simp [usSymMZLoop.res]) (by simp [usSymMZLoop.res]), hs1_pc, ?_, hreg,
        by simpa [show 8 * (i + 1) = 128 by omega] using hmem⟩
      · intro k hk1 hk2
        have hkeq : k = i := by omega
        rw [hkeq]; exact hs1_i
    | succ m' =>
      have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 115) := by
        rw [hs1, SymState.toState_pc]; simp only [usSymMZLoop.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show i + 1 < 16 by omega, decide_true, ↓reduceIte]
        decide
      obtain ⟨t, hstT, htpc, htz, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s1 hs1_pc
          (by rw [hs1, SymState.toState_getReg]; simp only [usSymMZLoop.res, RegFile.get, E.eval, BinOp.eval, h5, hptr])
          (by rw [hreg .x6 (by decide), h6])
      refine ⟨t, Steps.of_eq (hst.trans hstT) (by simp [usSymMZLoop.res]; omega) (by simp [usSymMZLoop.res]; omega),
        htpc, ?_, hreg.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk1 hk2
        by_cases hgt : i + 1 ≤ k
        · exact htz k hgt hk2
        · have hkeq : k = i := by omega
          rw [hkeq, hmemT _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_MIDBUF, BitVec.toNat_add]; omega)]
          exact hs1_i
      · refine (hmem.mono ?_).trans (hmemT.mono ?_)
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 128) (by simp); omega
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 128) (by simp); omega

private theorem us_mid_copy_loop (raw : Bytes SIG_BYTES) :
    ∀ (rem i : Nat) (_hi : i + rem = 96) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 124) →
      readBuffer s 80 SIG_BYTES = raw →
      s.getReg .x5 = BitVec.ofNat 64 (80 + 2604) →
      s.getReg .x6 = ADDR_MIDBUF →
      s.getReg .x7 = BitVec.ofNat 64 i →
      s.getReg .x28 = 96#64 →
      ∃ t,
        Steps verifyImage s (6 * rem) (6 * rem) t ∧
        t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 130) ∧
        (∀ j, i ≤ j → j < 96 → t.getByte (ADDR_MIDBUF + BitVec.ofNat 64 j) = raw.extractLsb' (20832 + 8 * j) 8) ∧
        (∀ a : Word, (a.toNat < ADDR_MIDBUF.toNat + i ∨ ADDR_MIDBUF.toNat + 96 ≤ a.toNat) → t.getByte a = s.getByte a) ∧
        RegsPreserved [.x7, .x29, .x30] s t ∧
        MemEqOutside [(ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 128)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc hraw h5 h6 h7 h28
    have hi_lt : i < 96 := by omega
    have hst1 := symRun_reloc usSymMCAddr1 usIndepMCAddr1 (usSub 124 1 usBlkMCAddr1 rfl (by decide)) s hpc
      (by simp [Result.obligs, usSymMCAddr1.res, Oblig.all])
    set s1 := usSymMCAddr1.res.st.toState s (usSymMCAddr1.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 124)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 125) := by
      rw [hs1, SymState.toState_pc]; simp only [usSymMCAddr1.res, E.eval]; decide
    have hreg1 : RegsPreserved [.x29] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemNilMCAddr1 s _
    have hs1_29 : s1.getReg .x29 = BitVec.ofNat 64 (80 + (2604 + i)) := by
      rw [hs1, SymState.toState_getReg]; simp only [usSymMCAddr1.res, RegFile.get, E.eval, BinOp.eval, h5, h7, bv_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    -- [125]: `lbu x30, 0(x29)`
    have hfL : fetch verifyImage s1 = some (.base (.LBU .x30 .x29 0#12)) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig 125 0x000ecf03#32 rfl s1 hs1_pc]; rfl
    have hstL := Steps.of_lbu hfL (by
      rw [hs1_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega) (by omega))
    set s2 := (s1.setReg .x30 ((s1.getByte (s1.getReg .x29 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64) with hs2
    have hs2_pc : s2.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 126) := by change s1.pc + 4#64 = _; rw [hs1_pc]; decide
    -- [126]: `add x29, x6, x7`
    have hst2 := symRun_reloc usSymMCAddr2 usIndepMCAddr2 (usSub 126 1 usBlkMCAddr2 rfl (by decide)) s2 hs2_pc
      (by simp [Result.obligs, usSymMCAddr2.res, Oblig.all])
    set s3 := usSymMCAddr2.res.st.toState s2 (usSymMCAddr2.res.pc.eval s2 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 126)) - 0x1000#64)) with hs3
    have hs3_pc : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 127) := by
      rw [hs3, SymState.toState_pc]; simp only [usSymMCAddr2.res, E.eval]; decide
    have hreg2 : RegsPreserved [.x29] s2 s3 := SymState.regsPreserved (by decide) s2 _
    have hmem2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil usMemNilMCAddr2 s2 _
    have hs3_29 : s3.getReg .x29 = ADDR_MIDBUF + BitVec.ofNat 64 i := by
      rw [hs3, SymState.toState_getReg]; simp only [usSymMCAddr2.res, RegFile.get, E.eval, BinOp.eval,
        hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x30 .x6 _ (by decide),
        MachineState.getReg_setReg_ne s1 .x30 .x7 _ (by decide), hreg1 .x6 (by decide), hreg1 .x7 (by decide), h6, h7]
    have hs3_30 : s3.getReg .x30 = (raw.extractLsb' (20832 + 8 * i) 8).zeroExtend 64 := by
      rw [hreg2 .x30 (by decide), hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x30) (by decide)]
      have hb : s1.getByte (s1.getReg .x29 + signExtend12 0#12) = raw.extractLsb' (20832 + 8 * i) 8 := by
        have h1 : s1.getByte (BitVec.ofNat 64 (80 + (2604 + i))) = s.getByte (BitVec.ofNat 64 (80 + (2604 + i))) := by
          unfold MachineState.getByte; rw [hmem1]
        rw [hs1_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, h1, ← hraw,
          ← readBuffer_extractByte s 80 SIG_BYTES (2604 + i) (by unfold SIG_BYTES; omega)]
        congr 1; omega
      rw [hb]
    -- [127]: `sb x30, 0(x29)`
    have hfS : fetch verifyImage s3 = some (.base (.SB .x29 .x30 0#12)) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig 127 0x01ee8023#32 rfl s3 hs3_pc]; rfl
    have hstS := Steps.of_sb hfS (by
      rw [hs3_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by simp [ADDR_MIDBUF, MEMORY_BYTES, BitVec.toNat_add]; omega) (by omega))
    set s4 := (s3.setByte (s3.getReg .x29 + signExtend12 0#12) (BitVec.truncate 8 (s3.getReg .x30))).setPC (s3.pc + 4#64) with hs4
    have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 128) := by change s3.pc + 4#64 = _; rw [hs3_pc]; decide
    -- [128..129]: `addi x7, x7, 1; bltu x7, x28, -20`
    have hstP := symRun_reloc usSymMCPost usIndepMCPost (usSub 128 2 usBlkMCPost rfl (by decide)) s4 hs4_pc
      (by simp [Result.obligs, usSymMCPost.res, Oblig.all])
    set s5 := usSymMCPost.res.st.toState s4 (usSymMCPost.res.pc.eval s4 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 128)) - 0x1000#64)) with hs5
    have hregP : RegsPreserved [.x7] s4 s5 := SymState.regsPreserved (by decide) s4 _
    have hmemP : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil usMemNilMCPost s4 _
    have hreg05 : RegsPreserved [.x7, .x29, .x30] s s5 := fun r hr => by
      have hr30 : r ≠ .x30 := fun h => hr (by subst h; decide)
      rw [hregP r (fun hm => hr (reg_mem_of_subset rfl hm)), hs4, MachineState.getReg_setPC,
        getReg_setByte, hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs2, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ hr30.symm, hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hs4_7 : s4.getReg .x7 = BitVec.ofNat 64 i := by
      rw [hs4, MachineState.getReg_setPC, getReg_setByte, hreg2 .x7 (by decide), hs2, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (by decide), hreg1 .x7 (by decide), h7]
    have hs4_28 : s4.getReg .x28 = 96#64 := by
      rw [hs4, MachineState.getReg_setPC, getReg_setByte, hreg2 .x28 (by decide), hs2, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (by decide), hreg1 .x28 (by decide), h28]
    have hs5_bi : s5.getByte (ADDR_MIDBUF + BitVec.ofNat 64 i) = raw.extractLsb' (20832 + 8 * i) 8 := by
      unfold MachineState.getByte; rw [hmemP, hs4, MachineState.getMem_setPC]
      change (s3.setByte _ _).getByte _ = _
      rw [hs3_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, getByte_setByte_eq, hs3_30]
      apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hb, show b < 64 by omega]
    have hs5_bne : ∀ a, a ≠ ADDR_MIDBUF + BitVec.ofNat 64 i → s5.getByte a = s.getByte a := fun a hne => by
      unfold MachineState.getByte; rw [hmemP, hs4, MachineState.getMem_setPC]
      change (s3.setByte _ _).getByte a = _
      rw [hs3_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, getByte_setByte_ne _ _ _ _ hne]
      unfold MachineState.getByte; rw [hmem2, hs2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hmem05 : MemEqOutside [(ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 128)] s s5 := fun a ha => by
      have h0 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 128) (by simp)
      rw [hmemP, hs4, MachineState.getMem_setPC]
      rw [hs3_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, getMem_setByte_ne _ _ _ _
        (fun heq => by have := congrArg BitVec.toNat heq; rw [alignToDword_toNat] at this; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega),
        hmem2, hs2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hcmp : (BitVec.ofNat 64 i + 1#64).ult 96#64 = decide (i + 1 < 96) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; rfl
    have hst05 : Steps verifyImage s 6 6 s5 :=
      Steps.of_eq ((((hst1.trans hstL).trans hst2).trans hstS).trans hstP)
        (by simp [usSymMCAddr1.res, usSymMCAddr2.res, usSymMCPost.res])
        (by simp [usSymMCAddr1.res, usSymMCAddr2.res, usSymMCPost.res])
    cases m with
    | zero =>
      have hs5_pc : s5.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 130) := by
        rw [hs5, SymState.toState_pc]; simp only [usSymMCPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs4_7, hs4_28, hcmp, show ¬ (i + 1 < 96) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      refine ⟨s5, by simpa using hst05, hs5_pc, ?_, ?_, hreg05, hmem05⟩
      · intro j hj1 hj2
        have hjeq : j = i := by omega
        rw [hjeq]; exact hs5_bi
      · intro a ha; apply hs5_bne; intro heq
        have := congrArg BitVec.toNat heq; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at ha this; omega
    | succ m' =>
      have hs5_pc : s5.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 124) := by
        rw [hs5, SymState.toState_pc]; simp only [usSymMCPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs4_7, hs4_28, hcmp, show i + 1 < 96 by omega, decide_true, ↓reduceIte]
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

/-! ### S 2843 `us43_tail` (`VF_CODE_s43[0..105]` at `0x256c`, called from `unpack_sig[51]`) -/

abbrev US_S43_BASE : Word := 0x256c#64

def us43Clob : List Reg :=
  [.x1, .x2, .x5, .x6, .x7, .x10, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x28, .x29, .x30, .x31]

def us43Ranges : List (Nat × Nat) :=
  [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288), (ADDR_SALT.toNat, ADDR_QT.toNat + 32),
   (US_SP_FRAME.toNat - 16, US_SP_FRAME.toNat)]

private def utBlkT0 : List (BitVec 32) := VF_CODE_s43.take 4
private def utBlkT1 : List (BitVec 32) := (VF_CODE_s43.drop 5).take 3
private def utBlkT2 : List (BitVec 32) := (VF_CODE_s43.drop 9).take 3
private def utBlkT3 : List (BitVec 32) := (VF_CODE_s43.drop 13).take 6
private def utBlkChk : List (BitVec 32) := (VF_CODE_s43.drop 19).take 4
private def utBlkFail : List (BitVec 32) := (VF_CODE_s43.drop 23).take 2
private def utBlkV1 : List (BitVec 32) := (VF_CODE_s43.drop 25).take 41
private def utBlkV2 : List (BitVec 32) := (VF_CODE_s43.drop 67).take 3
private def utBlkV3 : List (BitVec 32) := (VF_CODE_s43.drop 71).take 3
private def utBlkV4 : List (BitVec 32) := (VF_CODE_s43.drop 75).take 3
private def utBlkV5 : List (BitVec 32) := (VF_CODE_s43.drop 79).take 3
private def utBlkV6 : List (BitVec 32) := (VF_CODE_s43.drop 82).take 21
private def utBlkRet : List (BitVec 32) := (VF_CODE_s43.drop 103).take 2

shrincs_block utSymT0 := symRun {} utBlkT0 0x1000#64 6
shrincs_block utSymT1 := symRun {} utBlkT1 0x1000#64 5
shrincs_block utSymT2 := symRun {} utBlkT2 0x1000#64 5
shrincs_block utSymT3 := symRun {} utBlkT3 0x1000#64 8
shrincs_block utSymChk := symRun {} utBlkChk 0x1000#64 6
shrincs_block utSymFail := symRun {} utBlkFail 0x1000#64 4
shrincs_block utSymV1 := symRun {} utBlkV1 0x1000#64 43
shrincs_block utSymV2 := symRun {} utBlkV2 0x1000#64 5
shrincs_block utSymV3 := symRun {} utBlkV3 0x1000#64 5
shrincs_block utSymV4 := symRun {} utBlkV4 0x1000#64 5
shrincs_block utSymV5 := symRun {} utBlkV5 0x1000#64 5
shrincs_block utSymV6 := symRun { noAlias := true } utBlkV6 0x1000#64 23
shrincs_block utSymRet := symRun {} utBlkRet 0x1000#64 4

private theorem utIndepT0 : allPcIndep utBlkT0 = true := by decide
private theorem utIndepT1 : allPcIndep utBlkT1 = true := by decide
private theorem utIndepT2 : allPcIndep utBlkT2 = true := by decide
private theorem utIndepT3 : allPcIndep utBlkT3 = true := by decide
private theorem utIndepChk : allPcIndep utBlkChk = true := by decide
private theorem utIndepFail : allPcIndep utBlkFail = true := by decide
private theorem utIndepV1 : allPcIndep utBlkV1 = true := by decide
private theorem utIndepV2 : allPcIndep utBlkV2 = true := by decide
private theorem utIndepV3 : allPcIndep utBlkV3 = true := by decide
private theorem utIndepV4 : allPcIndep utBlkV4 = true := by decide
private theorem utIndepV5 : allPcIndep utBlkV5 = true := by decide
private theorem utIndepV6 : allPcIndep utBlkV6 = true := by decide
private theorem utIndepRet : allPcIndep utBlkRet = true := by decide

private theorem utMemNilT1 : utSymT1.res.st.mem = [] := rfl
private theorem utMemNilT2 : utSymT2.res.st.mem = [] := rfl
private theorem utMemNilT3 : utSymT3.res.st.mem = [] := rfl
private theorem utMemNilChk : utSymChk.res.st.mem = [] := rfl
private theorem utMemNilFail : utSymFail.res.st.mem = [] := rfl
private theorem utMemNilRet : utSymRet.res.st.mem = [] := rfl

private theorem utSub (off len : Nat) (blk : List (BitVec 32))
    (hblk : blk = (VF_CODE_s43.drop off).take len) (hlen : off + len ≤ VF_CODE_s43.length) :
    CodeAt verifyImage (US_S43_BASE + BitVec.ofNat 64 (4 * off)) blk := by
  rw [hblk]; exact CodeAt.sub codeAt_VF_s43 off len hlen

private theorem rp_jal {clob : List Reg} (h : Reg.x1 ∈ clob) (s : MachineState) (v p : Word) :
    RegsPreserved clob s ((s.setReg .x1 v).setPC p) := fun r hr => by
  rw [MachineState.getReg_setPC]; exact setReg_regsPreserved h s v r hr

private theorem rp_lbu {clob : List Reg} {rd : Reg} (h : rd ∈ clob) (s : MachineState) (v p : Word) :
    RegsPreserved clob s ((s.setReg rd v).setPC p) := fun r hr => by
  rw [MachineState.getReg_setPC]; exact setReg_regsPreserved h s v r hr

private theorem me_setReg (R : List (Nat × Nat)) (s : MachineState) (rd : Reg) (v p : Word) :
    MemEqOutside R s ((s.setReg rd v).setPC p) := fun a _ => by
  rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

private theorem me_us43 {R : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside R s t)
    (hsub : ∀ rng ∈ R, rng ∈ us43Ranges) : MemEqOutside us43Ranges s t :=
  h.mono (fun _ ha rng hr => ha rng (hsub rng hr))

private theorem me_nil_us43 {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) :
    MemEqOutside us43Ranges s t := fun a _ => h a

private theorem tl_of_mem {s t : MachineState} {N : Nat} (htl : TailLimbsHold s N)
    (h : ∀ k : Fin 36, t.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * k.val)) =
      s.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * k.val))) : TailLimbsHold t N := fun k => by
  rw [h k]; exact htl k

/-- `[0..12]` of `us43_tail`: frame push of `ra`, then three `divmod_u32` passes by `D01`, `D23`, `NA`. -/
private theorem ut_div3 (s : MachineState) (M : Nat) (hM : M < 2 ^ 1152)
    (hpc : s.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 0)) (hsp : s.getReg .x2 = US_SP_FRAME)
    (htl : TailLimbsHold s M) :
    ∃ st cyc t, st ≤ 910 ∧ cyc ≤ 1600 ∧ Steps verifyImage s st cyc t ∧
      t.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 13) ∧
      t.getReg .x2 = 0xfffb00#64 ∧
      t.getMem 0xfffb00#64 = s.getReg .x1 ∧
      t.getReg .x19 = BitVec.ofNat 64 (M % LABEL_D01) ∧
      t.getReg .x20 = BitVec.ofNat 64 (M / LABEL_D01 % LABEL_D23) ∧
      t.getReg .x10 = BitVec.ofNat 64 (M / LABEL_D01 / LABEL_D23 % JOINT_NA) ∧
      TailLimbsHold t (M / LABEL_D01 / LABEL_D23 / JOINT_NA) ∧
      RegsPreserved us43Clob s t ∧ MemEqOutside us43Ranges s t := by
  -- [0..3]: `addi sp,sp,-16; sd ra,0(sp); a0 := D01`
  have hst0 := symRun_reloc utSymT0 utIndepT0 (utSub 0 4 utBlkT0 rfl (by decide)) s hpc
    (by simp only [Result.obligs, utSymT0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp]; decide)
  set s1 := utSymT0.res.st.toState s (utSymT0.res.pc.eval s + ((US_S43_BASE + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 4) := by
    rw [hs1, SymState.toState_pc]; simp only [utSymT0.res, E.eval]; decide
  have hreg1 : RegsPreserved [.x2, .x10] s s1 := SymState.regsPreserved (by decide) s _
  have hs1_2 : s1.getReg .x2 = 0xfffb00#64 := by
    rw [hs1, SymState.toState_getReg]; simp only [utSymT0.res, RegFile.get, E.eval, BinOp.eval, hsp]; decide
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 LABEL_D01 := by
    rw [hs1, SymState.toState_getReg]; simp only [utSymT0.res, RegFile.get, E.eval, BinOp.eval]
  have hs1_fr : s1.getMem 0xfffb00#64 = s.getReg .x1 := by
    rw [hs1, SymState.toState_getMem]; simp only [utSymT0.res, memEval, Addr.eval, E.eval, hsp]
    exact if_pos (by decide)
  have hmem1 : MemEqOutside [(US_SP_FRAME.toNat - 16, US_SP_FRAME.toNat)] s s1 := by
    rw [hs1]; apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (US_SP_FRAME.toNat - 16, US_SP_FRAME.toNat) (by simp)
    simp only [utSymT0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hsp] at heq
    rw [heq] at h0; revert h0; decide
  have htl1 : TailLimbsHold s1 M := tl_of_mem htl (fun k => hmem1 _ (by
    intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left
    have := k.isLt; simp only [ADDR_TAIL, US_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  -- [4]: `jal ra, divmod_u32`
  have hf4 : fetch verifyImage s1 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 3964)))) := by
    rw [CodeAt.fetch_at codeAt_VF_s43 4 0x884ff0ef#32 rfl s1 hs1_pc]; rfl
  have hstJ1 := Steps.of_jal_ra hf4
  set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 3964))) with hs2
  have hs2_pc : s2.pc = 0x1600#64 := by change s1.pc + _ = _; rw [hs1_pc]; decide
  have hs2_ra : s2.getReg .x1 = US_S43_BASE + BitVec.ofNat 64 (4 * 5) := by rw [hs2, jal_getReg_x1, hs1_pc]; decide
  obtain ⟨s3, hstD1, hs3_pc, hs3_10, hs3_tl, hregD1, hmemD1⟩ :=
    divmodU32_spec codeAt_VF_divmod_u32 s2 hs2_pc M LABEL_D01 hM (by decide) (by decide)
      (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1_10]) (fun k => by rw [hs2, jal_getMem]; exact htl1 k)
  rw [hs2_ra] at hs3_pc
  have hs3_pc' : s3.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 5) := by rw [hs3_pc]; decide
  -- [5..7]: `s3 := a0; a0 := D23`
  have hst1 := symRun_reloc utSymT1 utIndepT1 (utSub 5 3 utBlkT1 rfl (by decide)) s3 hs3_pc'
    (by simp [Result.obligs, utSymT1.res, Oblig.all])
  set s4 := utSymT1.res.st.toState s3 (utSymT1.res.pc.eval s3 + ((US_S43_BASE + BitVec.ofNat 64 (4 * 5)) - 0x1000#64)) with hs4
  have hs4_pc : s4.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 8) := by
    rw [hs4, SymState.toState_pc]; simp only [utSymT1.res, E.eval]; decide
  have hreg4 : RegsPreserved [.x19, .x10] s3 s4 := SymState.regsPreserved (by decide) s3 _
  have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil utMemNilT1 s3 _
  have hs4_19 : s4.getReg .x19 = BitVec.ofNat 64 (M % LABEL_D01) := by
    rw [hs4, SymState.toState_getReg]; simp only [utSymT1.res, RegFile.get, E.eval, BinOp.eval, hs3_10]
  have hs4_10 : s4.getReg .x10 = BitVec.ofNat 64 LABEL_D23 := by
    rw [hs4, SymState.toState_getReg]; simp only [utSymT1.res, RegFile.get, E.eval, BinOp.eval]
  -- [8]: `jal ra, divmod_u32`
  have hf8 : fetch verifyImage s4 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 3980)))) := by
    rw [CodeAt.fetch_at codeAt_VF_s43 8 0x874ff0ef#32 rfl s4 hs4_pc]; rfl
  have hstJ2 := Steps.of_jal_ra hf8
  set s5 := (s4.setReg .x1 (s4.pc + 4#64)).setPC (s4.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 3980))) with hs5
  have hs5_pc : s5.pc = 0x1600#64 := by change s4.pc + _ = _; rw [hs4_pc]; decide
  have hs5_ra : s5.getReg .x1 = US_S43_BASE + BitVec.ofNat 64 (4 * 9) := by rw [hs5, jal_getReg_x1, hs4_pc]; decide
  obtain ⟨s6, hstD2, hs6_pc, hs6_10, hs6_tl, hregD2, hmemD2⟩ :=
    divmodU32_spec codeAt_VF_divmod_u32 s5 hs5_pc (M / LABEL_D01) LABEL_D23
      (lt_of_le_of_lt (Nat.div_le_self _ _) hM) (by decide) (by decide)
      (by rw [hs5, jal_getReg_ne _ _ _ (by decide), hs4_10])
      (fun k => by rw [hs5, jal_getMem, hmem4]; exact hs3_tl k)
  rw [hs5_ra] at hs6_pc
  have hs6_pc' : s6.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 9) := by rw [hs6_pc]; decide
  -- [9..11]: `s4 := a0; a0 := NA`
  have hst2 := symRun_reloc utSymT2 utIndepT2 (utSub 9 3 utBlkT2 rfl (by decide)) s6 hs6_pc'
    (by simp [Result.obligs, utSymT2.res, Oblig.all])
  set s7 := utSymT2.res.st.toState s6 (utSymT2.res.pc.eval s6 + ((US_S43_BASE + BitVec.ofNat 64 (4 * 9)) - 0x1000#64)) with hs7
  have hs7_pc : s7.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 12) := by
    rw [hs7, SymState.toState_pc]; simp only [utSymT2.res, E.eval]; decide
  have hreg7 : RegsPreserved [.x20, .x10] s6 s7 := SymState.regsPreserved (by decide) s6 _
  have hmem7 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil utMemNilT2 s6 _
  have hs7_20 : s7.getReg .x20 = BitVec.ofNat 64 (M / LABEL_D01 % LABEL_D23) := by
    rw [hs7, SymState.toState_getReg]; simp only [utSymT2.res, RegFile.get, E.eval, BinOp.eval, hs6_10]
  have hs7_10 : s7.getReg .x10 = BitVec.ofNat 64 JOINT_NA := by
    rw [hs7, SymState.toState_getReg]; simp only [utSymT2.res, RegFile.get, E.eval, BinOp.eval]
  -- [12]: `jal ra, divmod_u32`
  have hf12 : fetch verifyImage s7 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 3996)))) := by
    rw [CodeAt.fetch_at codeAt_VF_s43 12 0x864ff0ef#32 rfl s7 hs7_pc]; rfl
  have hstJ3 := Steps.of_jal_ra hf12
  set s8 := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 3996))) with hs8
  have hs8_pc : s8.pc = 0x1600#64 := by change s7.pc + _ = _; rw [hs7_pc]; decide
  have hs8_ra : s8.getReg .x1 = US_S43_BASE + BitVec.ofNat 64 (4 * 13) := by rw [hs8, jal_getReg_x1, hs7_pc]; decide
  obtain ⟨s9, hstD3, hs9_pc, hs9_10, hs9_tl, hregD3, hmemD3⟩ :=
    divmodU32_spec codeAt_VF_divmod_u32 s8 hs8_pc (M / LABEL_D01 / LABEL_D23) JOINT_NA
      (lt_of_le_of_lt (le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)) hM) (by decide) (by decide)
      (by rw [hs8, jal_getReg_ne _ _ _ (by decide), hs7_10])
      (fun k => by rw [hs8, jal_getMem, hmem7]; exact hs6_tl k)
  rw [hs8_ra] at hs9_pc
  have hsub : ∀ r ∈ divmodClob, r ∈ us43Clob := fun r hr => reg_mem_of_subset rfl hr
  have hR : ∀ rng ∈ [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288)], rng ∈ us43Ranges := by
    intro rng hr; simp only [List.mem_singleton] at hr; subst hr; simp [us43Ranges]
  refine ⟨_, _, s9, ?_, ?_,
    ((((((((hst0.trans hstJ1).trans hstD1).trans hst1).trans hstJ2).trans hstD2).trans hst2).trans hstJ3).trans hstD3),
    hs9_pc, ?_, ?_, ?_, ?_, hs9_10, hs9_tl, ?_, ?_⟩
  · simp only [utSymT0.res, utSymT1.res, utSymT2.res]; omega
  · simp only [utSymT0.res, utSymT1.res, utSymT2.res]; omega
  · rw [hregD3 .x2 (by decide), hs8, jal_getReg_ne _ _ _ (by decide), hreg7 .x2 (by decide),
      hregD2 .x2 (by decide), hs5, jal_getReg_ne _ _ _ (by decide), hreg4 .x2 (by decide),
      hregD1 .x2 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hs1_2]
  · rw [hmemD3 _ (by intro rng hr; simp only [List.mem_singleton] at hr; subst hr; simp [ADDR_TAIL]),
      hs8, jal_getMem, hmem7, hmemD2 _ (by intro rng hr; simp only [List.mem_singleton] at hr; subst hr; simp [ADDR_TAIL]),
      hs5, jal_getMem, hmem4, hmemD1 _ (by intro rng hr; simp only [List.mem_singleton] at hr; subst hr; simp [ADDR_TAIL]),
      hs2, jal_getMem, hs1_fr]
  · rw [hregD3 .x19 (by decide), hs8, jal_getReg_ne _ _ _ (by decide), hreg7 .x19 (by decide),
      hregD2 .x19 (by decide), hs5, jal_getReg_ne _ _ _ (by decide), hs4_19]
  · rw [hregD3 .x20 (by decide), hs8, jal_getReg_ne _ _ _ (by decide), hs7_20]
  · exact ((((((((hreg1.mono (fun r hr => reg_mem_of_subset rfl hr)).trans
      (rp_jal (by decide) s1 _ _) (fun _ h => h) (fun _ h => h)).trans hregD1 (fun _ h => h) hsub).trans
      hreg4 (fun _ h => h) (fun r hr => reg_mem_of_subset rfl hr)).trans
      (rp_jal (by decide) s4 _ _) (fun _ h => h) (fun _ h => h)).trans hregD2 (fun _ h => h) hsub).trans
      hreg7 (fun _ h => h) (fun r hr => reg_mem_of_subset rfl hr)).trans
      (rp_jal (by decide) s7 _ _) (fun _ h => h) (fun _ h => h)).trans hregD3 (fun _ h => h) hsub
  · exact (((((((((me_us43 hmem1 (by intro rng hr; simp only [List.mem_singleton] at hr; subst hr; simp [us43Ranges])).trans
      (me_setReg _ s1 .x1 _ _)).trans (me_us43 hmemD1 hR)).trans (me_nil_us43 hmem4)).trans
      (me_setReg _ s4 .x1 _ _)).trans (me_us43 hmemD2 hR)).trans (me_nil_us43 hmem7)).trans
      (me_setReg _ s7 .x1 _ _)).trans (me_us43 hmemD3 hR))

private theorem ut_word_of_limbs (topNat : Nat) (htop : topNat < 2 ^ TOP_BITS) (w : Nat) (_hw : w < 4) :
    let lo := (topNat / 2 ^ (32 * (2 * w))) % 2 ^ 32
    let hi := (topNat / 2 ^ (32 * (2 * w + 1))) % 2 ^ 32
    (BitVec.ofNat 64 lo ||| (BitVec.ofNat 64 hi <<< 32)) =
      (BitVec.ofNat TOP_BITS topNat).extractLsb' (64 * w) 64 := by
  intro lo hi
  have hlo : lo < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hhi : hi < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hprod : hi * 2 ^ 32 < 2 ^ 64 := by
    have : hi * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hhi (by decide)
    exact lt_of_lt_of_le this (by decide)
  rw [bv_or_shift_eq_add hlo (by decide) hprod]
  apply BitVec.eq_of_toNat_eq
  rw [bv_ofNat_toNat_of_lt (by clear htop; omega), BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt htop, Nat.shiftRight_eq_div_pow]
  set X := topNat / 2 ^ (64 * w)
  have hlo' : lo = X % 2 ^ 32 := by
    dsimp only [lo, X]; rw [show 32 * (2 * w) = 64 * w by ring]
  have hhi' : hi = (X / 2 ^ 32) % 2 ^ 32 := by
    dsimp only [hi, X]; rw [show 32 * (2 * w + 1) = 64 * w + 32 by ring, pow_add, ← Nat.div_div_eq_div_mul]
  rw [hlo', hhi']
  have hd := Nat.div_add_mod (X % 2 ^ 64) (2 ^ 32)
  have hm1 : (X % 2 ^ 64) % 2 ^ 32 = X % 2 ^ 32 := Nat.mod_mod_of_dvd X (by decide)
  have hd1 : (X % 2 ^ 64) / 2 ^ 32 = (X / 2 ^ 32) % 2 ^ 32 := by
    have h64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
    have hX := Nat.div_add_mod X (2 ^ 64)
    have hX' : X = 2 ^ 32 * (2 ^ 32 * (X / 2 ^ 64)) + X % 2 ^ 64 := by
      have h1' : 2 ^ 64 * (X / 2 ^ 64) = 2 ^ 32 * (2 ^ 32 * (X / 2 ^ 64)) := by rw [h64]; ring
      clear htop; omega
    have hlt : X % 2 ^ 64 / 2 ^ 32 < 2 ^ 32 := by
      apply Nat.div_lt_of_lt_mul; rw [← h64]; exact Nat.mod_lt _ (by decide)
    conv_rhs => rw [hX', Nat.mul_add_div (by decide : 0 < 2 ^ 32), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hm1, hd1] at hd; rw [mul_comm _ (2 ^ 32), add_comm]; exact hd


private theorem ut_chk_loop (topNat : Nat) :
    ∀ (rem i : Nat) (_hi : i + rem = 36) (_hpos : 0 < rem) (acc : Word) (s : MachineState),
      s.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 19) →
      s.getReg .x5 = ADDR_TAIL + BitVec.ofNat 64 (8 * i) →
      s.getReg .x6 = ADDR_TAIL + 288#64 →
      s.getReg .x7 = acc →
      TailLimbsHold s topNat →
      ∃ t,
        Steps verifyImage s (4 * rem) (4 * rem) t ∧
        t.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 23) ∧
        (t.getReg .x7 = 0#64 ↔ (acc = 0#64 ∧ ∀ k : Fin 36, i ≤ k.val → (topNat / 2 ^ (32 * k.val)) % 2 ^ 32 = 0)) ∧
        RegsPreserved [.x5, .x7, .x28] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ acc s hpc h5 h6 h7 htl
    have hi_lt : i < 36 := by omega
    have hobl : utSymChk.res.obligs s := by
      simp only [Result.obligs, utSymChk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_TAIL, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst := symRun_reloc utSymChk utIndepChk (utSub 19 4 utBlkChk rfl (by decide)) s hpc hobl
    set s1 := utSymChk.res.st.toState s (utSymChk.res.pc.eval s + ((US_S43_BASE + BitVec.ofNat 64 (4 * 19)) - 0x1000#64)) with hs1
    have hreg : RegsPreserved [.x5, .x7, .x28] s s1 := SymState.regsPreserved (by decide) s _
    have hmem : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil utMemNilChk s _
    set limb := (topNat / 2 ^ (32 * i)) % 2 ^ 32
    have hlimb_lt : limb < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    have hs1_7 : s1.getReg .x7 = acc ||| BitVec.ofNat 64 limb := by
      rw [hs1, SymState.toState_getReg]; simp only [utSymChk.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        h5, h7, BitVec.add_zero, htl ⟨i, hi_lt⟩]; rfl
    have hor0 : (acc ||| BitVec.ofNat 64 limb = 0#64) ↔ (acc = 0#64 ∧ limb = 0) := by
      constructor
      · intro h
        have h1 : ∀ b < 64, (acc ||| BitVec.ofNat 64 limb).getLsbD b = false := fun b hb => by rw [h]; simp
        have ha : acc = 0#64 := by
          apply BitVec.eq_of_getLsbD_eq; intro b hb
          have := h1 b hb; simp only [BitVec.getLsbD_or, Bool.or_eq_false_iff] at this; simp [this.1]
        have hl : BitVec.ofNat 64 limb = 0#64 := by
          apply BitVec.eq_of_getLsbD_eq; intro b hb
          have := h1 b hb; simp only [BitVec.getLsbD_or, Bool.or_eq_false_iff] at this; simp [this.2]
        refine ⟨ha, ?_⟩
        have := congrArg BitVec.toNat hl; rwa [bv_ofNat_toNat_of_lt hlimb_lt] at this
      · rintro ⟨rfl, hl⟩; rw [hl]; simp
    have hptr_next : ADDR_TAIL + BitVec.ofNat 64 (8 * i) + 8#64 = ADDR_TAIL + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      exact congrArg (ADDR_TAIL + BitVec.ofNat 64 ·) (by omega)
    have hcmp : (ADDR_TAIL + BitVec.ofNat 64 (8 * i) + 8#64).ult (ADDR_TAIL + 288#64) = decide (i + 1 < 36) := by
      rw [hptr_next, bv_ult_eq]; simp only [ADDR_TAIL, BitVec.toNat_add, BitVec.toNat_ofNat]
      by_cases hlt : i + 1 < 36 <;> (simp [hlt]; omega)
    cases m with
    | zero =>
      have hs1_pc : s1.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 23) := by
        rw [hs1, SymState.toState_pc]; simp only [utSymChk.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show ¬ (i + 1 < 36) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      refine ⟨s1, Steps.of_eq hst (by simp [utSymChk.res]) (by simp [utSymChk.res]), hs1_pc, ?_, hreg, hmem⟩
      rw [hs1_7, hor0]; constructor
      · rintro ⟨ha, hl⟩; refine ⟨ha, fun k hk => ?_⟩
        have hkeq : k.val = i := by omega
        rw [hkeq]; exact hl
      · rintro ⟨ha, hall⟩; exact ⟨ha, hall ⟨i, hi_lt⟩ le_rfl⟩
    | succ m' =>
      have hs1_pc : s1.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 19) := by
        rw [hs1, SymState.toState_pc]; simp only [utSymChk.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show i + 1 < 36 by omega, decide_true, ↓reduceIte]
        decide
      obtain ⟨t, hstT, htpc, ht7, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) (acc ||| BitVec.ofNat 64 limb) s1 hs1_pc
          (by rw [hs1, SymState.toState_getReg]; simp only [utSymChk.res, RegFile.get, E.eval, BinOp.eval, h5, hptr_next])
          (by rw [hreg .x6 (by decide), h6]) hs1_7 (fun k => by rw [hmem]; exact htl k)
      refine ⟨t, Steps.of_eq (hst.trans hstT) (by simp [utSymChk.res]; omega) (by simp [utSymChk.res]; omega),
        htpc, ?_, hreg.trans hregT (fun _ h => h) (fun _ h => h), fun a => (hmemT a).trans (hmem a)⟩
      rw [ht7, hor0]; constructor
      · rintro ⟨⟨ha, hl⟩, hall⟩; refine ⟨ha, fun k hk => ?_⟩
        by_cases hgt : i + 1 ≤ k.val
        · exact hall k hgt
        · have hkeq : k.val = i := by omega
          rw [hkeq]; exact hl
      · rintro ⟨ha, hall⟩; exact ⟨⟨ha, hall ⟨i, hi_lt⟩ le_rfl⟩, fun k hk => hall k (by omega)⟩

private theorem top_lt_pow192_iff (topNat : Nat) (htop : topNat < 2 ^ 1152) :
    (∀ k : Fin 36, 6 ≤ k.val → (topNat / 2 ^ (32 * k.val)) % 2 ^ 32 = 0) ↔ topNat < 2 ^ 192 := by
  constructor
  · intro hall
    have hge : ∀ m, m ≤ 30 → topNat / 2 ^ (32 * (36 - m)) = 0 := by
      intro m; induction m with
      | zero => intro _; exact Nat.div_eq_of_lt htop
      | succ m' ih =>
        intro hm
        have hprev := ih (by omega)
        set k := 36 - (m' + 1)
        have hk7 : 6 ≤ k := by omega
        have hk36 : k < 36 := by omega
        have hmod0 : (topNat / 2 ^ (32 * k)) % 2 ^ 32 = 0 := hall ⟨k, hk36⟩ hk7
        have hdiv0 : (topNat / 2 ^ (32 * k)) / 2 ^ 32 = 0 := by
          rw [Nat.div_div_eq_div_mul, ← pow_add, show 32 * k + 32 = 32 * (36 - m') by omega]; exact hprev
        have hd := Nat.div_add_mod (topNat / 2 ^ (32 * k)) (2 ^ 32)
        rw [hdiv0, hmod0] at hd; omega
    have h7 := hge 30 le_rfl
    have hlt : topNat < 2 ^ 192 := by
      by_contra h
      have hge1 : 1 ≤ topNat / 2 ^ 192 := Nat.div_pos (by omega) (by positivity)
      simp only [show 32 * (36 - 30) = 192 by decide] at h7; omega
    exact hlt
  · intro hlt k hk
    have hpow : 2 ^ 192 ≤ 2 ^ (32 * k.val) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt hpow)]; simp

private theorem top_lt_pow179_iff (topNat : Nat) (htop : topNat < 2 ^ 1152) :
    (BitVec.ofNat 64 ((topNat / 2 ^ (32 * 5)) % 2 ^ 32) >>> 19 = 0#64 ∧
      ∀ k : Fin 36, 6 ≤ k.val → (topNat / 2 ^ (32 * k.val)) % 2 ^ 32 = 0) ↔ topNat < 2 ^ 179 := by
  rw [top_lt_pow192_iff topNat htop]
  have hshr : ∀ x : Nat, x < 2 ^ 32 → (BitVec.ofNat 64 x >>> 19 = 0#64 ↔ x < 2 ^ 19) := by
    intro x hx
    constructor
    · intro h
      have h' := congrArg BitVec.toNat h
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hx (by decide)),
        Nat.shiftRight_eq_div_pow] at h'
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h'
      by_contra hc
      have : 1 ≤ x / 2 ^ 19 := Nat.div_pos (by omega) (by positivity)
      omega
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hx (by decide)),
        Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]; rfl
  constructor
  · rintro ⟨h6, h192⟩
    have hdiv : topNat / 2 ^ 160 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact h192)
    have h6' := (hshr _ (Nat.mod_lt _ (by decide))).mp h6
    rw [show 32 * 5 = 160 from rfl, Nat.mod_eq_of_lt hdiv] at h6'
    have h179 := (Nat.div_lt_iff_lt_mul (by positivity)).mp h6'
    rwa [← pow_add] at h179
  · intro h179
    refine ⟨?_, lt_trans h179 (by decide)⟩
    apply (hshr _ (Nat.mod_lt _ (by decide))).mpr
    have hdiv : topNat / 2 ^ 160 < 2 ^ 19 :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← pow_add]; exact h179)
    rw [show 32 * 5 = 160 from rfl, Nat.mod_eq_of_lt (lt_trans hdiv (by decide))]; exact hdiv


/-! #### `us43_tail` bit fields of the top word (`x : BitVec 179`) -/

private theorem sh_ofNat (n : Nat) (h : n < 64) : (BitVec.ofNat 64 n).toNat % 64 = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt h]

private theorem f_rem (x : BitVec TOP_BITS) : x.extractLsb' 0 64 &&& 1023#64 = (x.extractLsb' 0 10).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (1023#64 : Word).toNat = 2 ^ 10 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.extractLsb'_toNat, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.shiftRight_zero, Nat.reducePow]
  omega

private theorem f_salt0 (x : BitVec TOP_BITS) :
    (x.extractLsb' 0 64 >>> 10) ||| (x.extractLsb' 64 64 <<< 54) = saltLo (x.extractLsb' 10 97) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [saltLo, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h54 : b < 54
  · simp [h54, show 10 + b < 64 by omega, show b < 97 by omega]
  · simp [h54, show ¬ (10 + b < 64) by omega, show b - 54 < 64 by omega, show b < 97 by omega,
      show 64 + (b - 54) = 10 + b by omega]

private theorem f_salt1 (x : BitVec TOP_BITS) :
    (x.extractLsb' 64 64 <<< 21) >>> 31 = saltHi (x.extractLsb' 10 97) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [saltHi, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', hb,
    decide_true, Bool.true_and]
  by_cases h33 : b < 33
  · simp [h33, show 31 + b < 64 by omega, show ¬ (31 + b < 21) by omega, show 31 + b - 21 < 64 by omega,
      show 64 + b < 97 by omega, show 64 + (31 + b - 21) = 10 + (64 + b) by omega]
  · simp [h33, show ¬ (31 + b < 64) by omega, show ¬ (64 + b < 97) by omega]

private theorem f_a4 (x : BitVec TOP_BITS) :
    (x.extractLsb' 64 64 <<< 3) >>> 46 = (x.extractLsb' 107 18).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and]
  by_cases h18 : b < 18
  · simp [h18, show 46 + b < 64 by omega, show ¬ (46 + b < 3) by omega, show 46 + b - 3 < 64 by omega,
      show 64 + (46 + b - 3) = 107 + b by omega]
  · simp [h18, show ¬ (46 + b < 64) by omega]

private theorem f_a5 (x : BitVec TOP_BITS) :
    (x.extractLsb' 64 64 >>> 61) ||| ((x.extractLsb' 128 64 <<< 49) >>> 46) = (x.extractLsb' 125 18).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and]
  by_cases h3 : b < 3
  · simp [h3, show 61 + b < 64 by omega, show 46 + b < 64 by omega, show 46 + b < 49 by omega, show b < 18 by omega,
      show 64 + (61 + b) = 125 + b by omega]
  · by_cases h18 : b < 18
    · simp [h3, h18, show ¬ (61 + b < 64) by omega, show 46 + b < 64 by omega, show ¬ (46 + b < 49) by omega,
        show 46 + b - 49 < 64 by omega, show 128 + (46 + b - 49) = 125 + b by omega]
    · simp [h3, h18, show ¬ (61 + b < 64) by omega, show ¬ (46 + b < 64) by omega]

private theorem f_a6 (x : BitVec TOP_BITS) :
    (x.extractLsb' 128 64 <<< 31) >>> 46 = (x.extractLsb' 143 18).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and]
  by_cases h18 : b < 18
  · simp [h18, show 46 + b < 64 by omega, show ¬ (46 + b < 31) by omega, show 46 + b - 31 < 64 by omega,
      show 128 + (46 + b - 31) = 143 + b by omega]
  · simp [h18, show ¬ (46 + b < 64) by omega]

private theorem f_a7 (x : BitVec TOP_BITS) :
    (x.extractLsb' 128 64 <<< 13) >>> 46 = (x.extractLsb' 161 18).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and]
  by_cases h18 : b < 18
  · simp [h18, show 46 + b < 64 by omega, show ¬ (46 + b < 13) by omega, show 46 + b - 13 < 64 by omega,
      show 128 + (46 + b - 13) = 161 + b by omega]
  · simp [h18, show ¬ (46 + b < 64) by omega]

private theorem bv_ctr_word (k : Nat) (hk : k < 256) (y : BitVec 18) :
    ((BitVec.ofNat 8 k).zeroExtend 64 <<< 18) ||| y.zeroExtend 64 = BitVec.ofNat 64 (k * 2 ^ 18 + y.toNat) := by
  have hy := y.isLt
  have hb : ((BitVec.ofNat 8 k).zeroExtend 64).toNat = k := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hz : (y.zeroExtend 64).toNat = y.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
  rw [BitVec.or_comm, bv_or_shift_eq_add_bv _ _ 18 (by rw [hz]; exact hy) (by decide) (by rw [hb]; omega), hb, hz]
  congr 1; omega

private theorem qt_rem (r d T : Nat) (hr : r < 2 ^ 32) (hd0 : 0 < d) (hd : d < 2 ^ 32) (hT : T ≤ 2 ^ 16) :
    rv64_remu (BitVec.ofNat 64 r) (BitVec.ofNat 64 d) * BitVec.ofNat 64 T = BitVec.ofNat 64 (r % d * T) := by
  rw [rv64_remu_ofNat r d (by omega) hd0 (by omega)]
  apply BitVec.eq_of_toNat_eq
  have hm : r % d < 2 ^ 32 := lt_of_le_of_lt (Nat.mod_le _ _) hr
  rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), BitVec.toNat_ofNat]

private theorem qt_div (r d T : Nat) (hr : r < 2 ^ 32) (hd0 : 0 < d) (hd : d < 2 ^ 32) (hT : T ≤ 2 ^ 16) :
    rv64_divu (BitVec.ofNat 64 r) (BitVec.ofNat 64 d) * BitVec.ofNat 64 T = BitVec.ofNat 64 (r / d * T) := by
  rw [rv64_divu_ofNat r d (by omega) hd0 (by omega)]
  apply BitVec.eq_of_toNat_eq
  have hm : r / d < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) hr
  rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), BitVec.toNat_ofNat]

/-- `us43_tail[66..66+3]`: `lbu t5, 0(t4); slli t5,t5,18; or t5,t5,a4; sd t5,0(t0)` (counter `L`). -/
private theorem ut_ctr0 (s : MachineState) (A k : Nat) (hA : A + 4 < 2 ^ 24) (hk : k < 256) (y : BitVec 18)
    (hpc : s.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 66))
    (h29 : s.getReg .x29 = BitVec.ofNat 64 A) (h5 : s.getReg .x5 = 0x10c0#64)
    (hb : s.getByte (BitVec.ofNat 64 (A + 0)) = BitVec.ofNat 8 k) (hlow : s.getReg .x14 = y.zeroExtend 64) :
    ∃ t, Steps verifyImage s (1 + utSymV2.res.steps) (1 + utSymV2.res.cycles) t ∧
      t.pc = US_S43_BASE + BitVec.ofNat 64 (4 * (66 + 4)) ∧
      t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * 0)) = BitVec.ofNat 64 (k * 2 ^ 18 + y.toNat) ∧
      RegsPreserved [.x30] s t ∧ MemEqOutside [(ADDR_CTRS.toNat + 8 * 0, ADDR_CTRS.toNat + 8 * 0 + 8)] s t := by
  have hf : fetch verifyImage s = some (.base (.LBU .x30 .x29 (BitVec.ofNat 12 0))) := by
    rw [CodeAt.fetch_at codeAt_VF_s43 66 0x000ecf03#32 rfl s hpc]; rfl
  have haddr : s.getReg .x29 + signExtend12 (BitVec.ofNat 12 0) = BitVec.ofNat 64 (A + 0) := by
    rw [h29, show signExtend12 (BitVec.ofNat 12 0) = BitVec.ofNat 64 0 by decide, bv_ofNat_add]
  have hval : accessValid (BitVec.ofNat 64 (A + 0)) 1 = true :=
    accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega) (by omega)
  have hstL := Steps.of_lbu hf (by rw [haddr]; exact hval)
  set s1 := (s.setReg .x30 ((s.getByte (s.getReg .x29 + signExtend12 (BitVec.ofNat 12 0))).zeroExtend 64)).setPC
    (s.pc + 4#64) with hs1
  have hs1_pc : s1.pc = US_S43_BASE + BitVec.ofNat 64 (4 * (66 + 1)) := by
    change s.pc + 4#64 = _; rw [hpc]; decide
  have hs1_30 : s1.getReg .x30 = (BitVec.ofNat 8 k).zeroExtend 64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x30) (by decide), haddr, hb]
  have hs1_5 : s1.getReg .x5 = 0x10c0#64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), h5]
  have hs1_r : s1.getReg .x14 = y.zeroExtend 64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hlow]
  have hst := symRun_reloc utSymV2 utIndepV2 (utSub (66 + 1) 3 utBlkV2 rfl (by decide)) s1 hs1_pc
    (by simp only [Result.obligs, utSymV2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs1_5]; decide)
  set s2 := utSymV2.res.st.toState s1 (utSymV2.res.pc.eval s1 + ((US_S43_BASE + BitVec.ofNat 64 (4 * (66 + 1))) - 0x1000#64)) with hs2
  have hreg2 : RegsPreserved [.x30] s1 s2 := SymState.regsPreserved (by decide) s1 _
  refine ⟨s2, hstL.trans hst, ?_, ?_, ?_, ?_⟩
  · rw [hs2, SymState.toState_pc]; simp only [utSymV2.res, E.eval]; decide
  · rw [hs2, SymState.toState_getMem]
    simp only [utSymV2.res, memEval, Addr.eval, E.eval, BinOp.eval, hs1_5, hs1_30, hs1_r, sh_ofNat 18 (by decide)]
    rw [if_pos (by decide)]; exact bv_ctr_word k hk y
  · exact (rp_lbu (by decide) s _ _).trans hreg2 (fun _ h => h) (fun _ h => h)
  · have hm1 : MemEqOutside [(ADDR_CTRS.toNat + 8 * 0, ADDR_CTRS.toNat + 8 * 0 + 8)] s s1 := me_setReg _ s .x30 _ _
    refine hm1.trans ?_
    rw [hs2]; apply SymState.memEqOutside s1 _
    intro kv hkv a ha
    have h0 := ha (ADDR_CTRS.toNat + 8 * 0, ADDR_CTRS.toNat + 8 * 0 + 8) (by simp)
    simp only [utSymV2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hs1_5] at heq
    rw [heq] at h0; revert h0; decide

/-- `us43_tail[70..70+3]`: `lbu t5, 1(t4); slli t5,t5,18; or t5,t5,a5; sd t5,8(t0)` (counter `L`). -/
private theorem ut_ctr1 (s : MachineState) (A k : Nat) (hA : A + 4 < 2 ^ 24) (hk : k < 256) (y : BitVec 18)
    (hpc : s.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 70))
    (h29 : s.getReg .x29 = BitVec.ofNat 64 A) (h5 : s.getReg .x5 = 0x10c0#64)
    (hb : s.getByte (BitVec.ofNat 64 (A + 1)) = BitVec.ofNat 8 k) (hlow : s.getReg .x15 = y.zeroExtend 64) :
    ∃ t, Steps verifyImage s (1 + utSymV3.res.steps) (1 + utSymV3.res.cycles) t ∧
      t.pc = US_S43_BASE + BitVec.ofNat 64 (4 * (70 + 4)) ∧
      t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * 1)) = BitVec.ofNat 64 (k * 2 ^ 18 + y.toNat) ∧
      RegsPreserved [.x30] s t ∧ MemEqOutside [(ADDR_CTRS.toNat + 8 * 1, ADDR_CTRS.toNat + 8 * 1 + 8)] s t := by
  have hf : fetch verifyImage s = some (.base (.LBU .x30 .x29 (BitVec.ofNat 12 1))) := by
    rw [CodeAt.fetch_at codeAt_VF_s43 70 0x001ecf03#32 rfl s hpc]; rfl
  have haddr : s.getReg .x29 + signExtend12 (BitVec.ofNat 12 1) = BitVec.ofNat 64 (A + 1) := by
    rw [h29, show signExtend12 (BitVec.ofNat 12 1) = BitVec.ofNat 64 1 by decide, bv_ofNat_add]
  have hval : accessValid (BitVec.ofNat 64 (A + 1)) 1 = true :=
    accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega) (by omega)
  have hstL := Steps.of_lbu hf (by rw [haddr]; exact hval)
  set s1 := (s.setReg .x30 ((s.getByte (s.getReg .x29 + signExtend12 (BitVec.ofNat 12 1))).zeroExtend 64)).setPC
    (s.pc + 4#64) with hs1
  have hs1_pc : s1.pc = US_S43_BASE + BitVec.ofNat 64 (4 * (70 + 1)) := by
    change s.pc + 4#64 = _; rw [hpc]; decide
  have hs1_30 : s1.getReg .x30 = (BitVec.ofNat 8 k).zeroExtend 64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x30) (by decide), haddr, hb]
  have hs1_5 : s1.getReg .x5 = 0x10c0#64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), h5]
  have hs1_r : s1.getReg .x15 = y.zeroExtend 64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hlow]
  have hst := symRun_reloc utSymV3 utIndepV3 (utSub (70 + 1) 3 utBlkV3 rfl (by decide)) s1 hs1_pc
    (by simp only [Result.obligs, utSymV3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs1_5]; decide)
  set s2 := utSymV3.res.st.toState s1 (utSymV3.res.pc.eval s1 + ((US_S43_BASE + BitVec.ofNat 64 (4 * (70 + 1))) - 0x1000#64)) with hs2
  have hreg2 : RegsPreserved [.x30] s1 s2 := SymState.regsPreserved (by decide) s1 _
  refine ⟨s2, hstL.trans hst, ?_, ?_, ?_, ?_⟩
  · rw [hs2, SymState.toState_pc]; simp only [utSymV3.res, E.eval]; decide
  · rw [hs2, SymState.toState_getMem]
    simp only [utSymV3.res, memEval, Addr.eval, E.eval, BinOp.eval, hs1_5, hs1_30, hs1_r, sh_ofNat 18 (by decide)]
    rw [if_pos (by decide)]; exact bv_ctr_word k hk y
  · exact (rp_lbu (by decide) s _ _).trans hreg2 (fun _ h => h) (fun _ h => h)
  · have hm1 : MemEqOutside [(ADDR_CTRS.toNat + 8 * 1, ADDR_CTRS.toNat + 8 * 1 + 8)] s s1 := me_setReg _ s .x30 _ _
    refine hm1.trans ?_
    rw [hs2]; apply SymState.memEqOutside s1 _
    intro kv hkv a ha
    have h0 := ha (ADDR_CTRS.toNat + 8 * 1, ADDR_CTRS.toNat + 8 * 1 + 8) (by simp)
    simp only [utSymV3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hs1_5] at heq
    rw [heq] at h0; revert h0; decide

/-- `us43_tail[74..74+3]`: `lbu t5, 2(t4); slli t5,t5,18; or t5,t5,a6; sd t5,16(t0)` (counter `L`). -/
private theorem ut_ctr2 (s : MachineState) (A k : Nat) (hA : A + 4 < 2 ^ 24) (hk : k < 256) (y : BitVec 18)
    (hpc : s.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 74))
    (h29 : s.getReg .x29 = BitVec.ofNat 64 A) (h5 : s.getReg .x5 = 0x10c0#64)
    (hb : s.getByte (BitVec.ofNat 64 (A + 2)) = BitVec.ofNat 8 k) (hlow : s.getReg .x16 = y.zeroExtend 64) :
    ∃ t, Steps verifyImage s (1 + utSymV4.res.steps) (1 + utSymV4.res.cycles) t ∧
      t.pc = US_S43_BASE + BitVec.ofNat 64 (4 * (74 + 4)) ∧
      t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * 2)) = BitVec.ofNat 64 (k * 2 ^ 18 + y.toNat) ∧
      RegsPreserved [.x30] s t ∧ MemEqOutside [(ADDR_CTRS.toNat + 8 * 2, ADDR_CTRS.toNat + 8 * 2 + 8)] s t := by
  have hf : fetch verifyImage s = some (.base (.LBU .x30 .x29 (BitVec.ofNat 12 2))) := by
    rw [CodeAt.fetch_at codeAt_VF_s43 74 0x002ecf03#32 rfl s hpc]; rfl
  have haddr : s.getReg .x29 + signExtend12 (BitVec.ofNat 12 2) = BitVec.ofNat 64 (A + 2) := by
    rw [h29, show signExtend12 (BitVec.ofNat 12 2) = BitVec.ofNat 64 2 by decide, bv_ofNat_add]
  have hval : accessValid (BitVec.ofNat 64 (A + 2)) 1 = true :=
    accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega) (by omega)
  have hstL := Steps.of_lbu hf (by rw [haddr]; exact hval)
  set s1 := (s.setReg .x30 ((s.getByte (s.getReg .x29 + signExtend12 (BitVec.ofNat 12 2))).zeroExtend 64)).setPC
    (s.pc + 4#64) with hs1
  have hs1_pc : s1.pc = US_S43_BASE + BitVec.ofNat 64 (4 * (74 + 1)) := by
    change s.pc + 4#64 = _; rw [hpc]; decide
  have hs1_30 : s1.getReg .x30 = (BitVec.ofNat 8 k).zeroExtend 64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x30) (by decide), haddr, hb]
  have hs1_5 : s1.getReg .x5 = 0x10c0#64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), h5]
  have hs1_r : s1.getReg .x16 = y.zeroExtend 64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hlow]
  have hst := symRun_reloc utSymV4 utIndepV4 (utSub (74 + 1) 3 utBlkV4 rfl (by decide)) s1 hs1_pc
    (by simp only [Result.obligs, utSymV4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs1_5]; decide)
  set s2 := utSymV4.res.st.toState s1 (utSymV4.res.pc.eval s1 + ((US_S43_BASE + BitVec.ofNat 64 (4 * (74 + 1))) - 0x1000#64)) with hs2
  have hreg2 : RegsPreserved [.x30] s1 s2 := SymState.regsPreserved (by decide) s1 _
  refine ⟨s2, hstL.trans hst, ?_, ?_, ?_, ?_⟩
  · rw [hs2, SymState.toState_pc]; simp only [utSymV4.res, E.eval]; decide
  · rw [hs2, SymState.toState_getMem]
    simp only [utSymV4.res, memEval, Addr.eval, E.eval, BinOp.eval, hs1_5, hs1_30, hs1_r, sh_ofNat 18 (by decide)]
    rw [if_pos (by decide)]; exact bv_ctr_word k hk y
  · exact (rp_lbu (by decide) s _ _).trans hreg2 (fun _ h => h) (fun _ h => h)
  · have hm1 : MemEqOutside [(ADDR_CTRS.toNat + 8 * 2, ADDR_CTRS.toNat + 8 * 2 + 8)] s s1 := me_setReg _ s .x30 _ _
    refine hm1.trans ?_
    rw [hs2]; apply SymState.memEqOutside s1 _
    intro kv hkv a ha
    have h0 := ha (ADDR_CTRS.toNat + 8 * 2, ADDR_CTRS.toNat + 8 * 2 + 8) (by simp)
    simp only [utSymV4.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hs1_5] at heq
    rw [heq] at h0; revert h0; decide

/-- `us43_tail[78..78+3]`: `lbu t5, 3(t4); slli t5,t5,18; or t5,t5,a7; sd t5,24(t0)` (counter `L`). -/
private theorem ut_ctr3 (s : MachineState) (A k : Nat) (hA : A + 4 < 2 ^ 24) (hk : k < 256) (y : BitVec 18)
    (hpc : s.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 78))
    (h29 : s.getReg .x29 = BitVec.ofNat 64 A) (h5 : s.getReg .x5 = 0x10c0#64)
    (hb : s.getByte (BitVec.ofNat 64 (A + 3)) = BitVec.ofNat 8 k) (hlow : s.getReg .x17 = y.zeroExtend 64) :
    ∃ t, Steps verifyImage s (1 + utSymV5.res.steps) (1 + utSymV5.res.cycles) t ∧
      t.pc = US_S43_BASE + BitVec.ofNat 64 (4 * (78 + 4)) ∧
      t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * 3)) = BitVec.ofNat 64 (k * 2 ^ 18 + y.toNat) ∧
      RegsPreserved [.x30] s t ∧ MemEqOutside [(ADDR_CTRS.toNat + 8 * 3, ADDR_CTRS.toNat + 8 * 3 + 8)] s t := by
  have hf : fetch verifyImage s = some (.base (.LBU .x30 .x29 (BitVec.ofNat 12 3))) := by
    rw [CodeAt.fetch_at codeAt_VF_s43 78 0x003ecf03#32 rfl s hpc]; rfl
  have haddr : s.getReg .x29 + signExtend12 (BitVec.ofNat 12 3) = BitVec.ofNat 64 (A + 3) := by
    rw [h29, show signExtend12 (BitVec.ofNat 12 3) = BitVec.ofNat 64 3 by decide, bv_ofNat_add]
  have hval : accessValid (BitVec.ofNat 64 (A + 3)) 1 = true :=
    accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega) (by omega)
  have hstL := Steps.of_lbu hf (by rw [haddr]; exact hval)
  set s1 := (s.setReg .x30 ((s.getByte (s.getReg .x29 + signExtend12 (BitVec.ofNat 12 3))).zeroExtend 64)).setPC
    (s.pc + 4#64) with hs1
  have hs1_pc : s1.pc = US_S43_BASE + BitVec.ofNat 64 (4 * (78 + 1)) := by
    change s.pc + 4#64 = _; rw [hpc]; decide
  have hs1_30 : s1.getReg .x30 = (BitVec.ofNat 8 k).zeroExtend 64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x30) (by decide), haddr, hb]
  have hs1_5 : s1.getReg .x5 = 0x10c0#64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), h5]
  have hs1_r : s1.getReg .x17 = y.zeroExtend 64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hlow]
  have hst := symRun_reloc utSymV5 utIndepV5 (utSub (78 + 1) 3 utBlkV5 rfl (by decide)) s1 hs1_pc
    (by simp only [Result.obligs, utSymV5.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs1_5]; decide)
  set s2 := utSymV5.res.st.toState s1 (utSymV5.res.pc.eval s1 + ((US_S43_BASE + BitVec.ofNat 64 (4 * (78 + 1))) - 0x1000#64)) with hs2
  have hreg2 : RegsPreserved [.x30] s1 s2 := SymState.regsPreserved (by decide) s1 _
  refine ⟨s2, hstL.trans hst, ?_, ?_, ?_, ?_⟩
  · rw [hs2, SymState.toState_pc]; simp only [utSymV5.res, E.eval]; decide
  · rw [hs2, SymState.toState_getMem]
    simp only [utSymV5.res, memEval, Addr.eval, E.eval, BinOp.eval, hs1_5, hs1_30, hs1_r, sh_ofNat 18 (by decide)]
    rw [if_pos (by decide)]; exact bv_ctr_word k hk y
  · exact (rp_lbu (by decide) s _ _).trans hreg2 (fun _ h => h) (fun _ h => h)
  · have hm1 : MemEqOutside [(ADDR_CTRS.toNat + 8 * 3, ADDR_CTRS.toNat + 8 * 3 + 8)] s s1 := me_setReg _ s .x30 _ _
    refine hm1.trans ?_
    rw [hs2]; apply SymState.memEqOutside s1 _
    intro kv hkv a ha
    have h0 := ha (ADDR_CTRS.toNat + 8 * 3, ADDR_CTRS.toNat + 8 * 3 + 8) (by simp)
    simp only [utSymV5.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hs1_5] at heq
    rw [heq] at h0; revert h0; decide

/-- `us43_tail[25..65]`: top word split into `s5 = remMid`, the salt words and the four low counter fields;
`t4 := JU_BASE + 4 j`, `t0 := ADDR_CTRS`. -/
private theorem ut_v1 (s : MachineState) (top j : Nat) (htop : top < 2 ^ TOP_BITS) (hj : j < JOINT_NA)
    (hpc : s.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 25)) (h18 : s.getReg .x18 = BitVec.ofNat 64 j)
    (htl : TailLimbsHold s top) :
    ∃ t, Steps verifyImage s utSymV1.res.steps utSymV1.res.cycles t ∧
      t.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 66) ∧
      t.getReg .x5 = 0x10c0#64 ∧
      t.getReg .x29 = BitVec.ofNat 64 (0xfb7a00 + 4 * j) ∧
      t.getReg .x21 = ((BitVec.ofNat TOP_BITS top).extractLsb' 0 10).zeroExtend 64 ∧
      t.getReg .x14 = ((BitVec.ofNat TOP_BITS top).extractLsb' 107 18).zeroExtend 64 ∧
      t.getReg .x15 = ((BitVec.ofNat TOP_BITS top).extractLsb' 125 18).zeroExtend 64 ∧
      t.getReg .x16 = ((BitVec.ofNat TOP_BITS top).extractLsb' 143 18).zeroExtend 64 ∧
      t.getReg .x17 = ((BitVec.ofNat TOP_BITS top).extractLsb' 161 18).zeroExtend 64 ∧
      t.getMem ADDR_SALT = saltLo ((BitVec.ofNat TOP_BITS top).extractLsb' 10 97) ∧
      t.getMem (ADDR_SALT + 8#64) = saltHi ((BitVec.ofNat TOP_BITS top).extractLsb' 10 97) ∧
      t.getMem (ADDR_SALT + 16#64) = 0#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x17, .x21, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(ADDR_SALT.toNat, ADDR_SALT.toNat + 24)] s t := by
  set x : BitVec TOP_BITS := BitVec.ofNat TOP_BITS top with hx
  have hst := symRun_reloc utSymV1 utIndepV1 (utSub 25 41 utBlkV1 rfl (by decide)) s hpc
    (by simp [Result.obligs, utSymV1.res, Oblig.all])
  set s1 := utSymV1.res.st.toState s (utSymV1.res.pc.eval s + ((US_S43_BASE + BitVec.ofNat 64 (4 * 25)) - 0x1000#64)) with hs1
  have htl0 : s.getMem 0x18c0#64 = BitVec.ofNat 64 ((top / 2 ^ (32 * 0)) % 2 ^ 32) := htl ⟨0, by decide⟩
  have htl1 : s.getMem 0x18c8#64 = BitVec.ofNat 64 ((top / 2 ^ (32 * 1)) % 2 ^ 32) := htl ⟨1, by decide⟩
  have htl2 : s.getMem 0x18d0#64 = BitVec.ofNat 64 ((top / 2 ^ (32 * 2)) % 2 ^ 32) := htl ⟨2, by decide⟩
  have htl3 : s.getMem 0x18d8#64 = BitVec.ofNat 64 ((top / 2 ^ (32 * 3)) % 2 ^ 32) := htl ⟨3, by decide⟩
  have htl4 : s.getMem 0x18e0#64 = BitVec.ofNat 64 ((top / 2 ^ (32 * 4)) % 2 ^ 32) := htl ⟨4, by decide⟩
  have htl5 : s.getMem 0x18e8#64 = BitVec.ofNat 64 ((top / 2 ^ (32 * 5)) % 2 ^ 32) := htl ⟨5, by decide⟩
  have hW0 : (s.getMem 0x18c0#64 ||| (s.getMem 0x18c8#64 <<< 32)) = x.extractLsb' 0 64 := by
    rw [htl0, htl1]; exact ut_word_of_limbs top htop 0 (by decide)
  have hW1 : (s.getMem 0x18d0#64 ||| (s.getMem 0x18d8#64 <<< 32)) = x.extractLsb' 64 64 := by
    rw [htl2, htl3]; exact ut_word_of_limbs top htop 1 (by decide)
  have hW2 : (s.getMem 0x18e0#64 ||| (s.getMem 0x18e8#64 <<< 32)) = x.extractLsb' 128 64 := by
    rw [htl4, htl5]; exact ut_word_of_limbs top htop 2 (by decide)
  have hreg : RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x17, .x21, .x28, .x29, .x30, .x31] s s1 :=
    SymState.regsPreserved (by decide) s _
  refine ⟨s1, hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hreg, ?_⟩
  · rw [hs1, SymState.toState_pc]; simp only [utSymV1.res, E.eval]; decide
  · rw [hs1, SymState.toState_getReg]; simp only [utSymV1.res, RegFile.get, E.eval, BinOp.eval]
  · rw [hs1, SymState.toState_getReg]
    simp only [utSymV1.res, RegFile.get, E.eval, BinOp.eval, h18, sh_ofNat 2 (by decide)]
    have hj' : j < 15290 := hj
    have hsh : BitVec.ofNat 64 j <<< 2 = BitVec.ofNat 64 (4 * j) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      ring
    rw [hsh, show (16480768#64 : Word) = BitVec.ofNat 64 16480768 from rfl, bv_ofNat_add]
    congr 1; omega
  · rw [hs1, SymState.toState_getReg]
    simp only [utSymV1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, sh_ofNat 32 (by decide), hW0]
    exact f_rem x
  · rw [hs1, SymState.toState_getReg]
    simp only [utSymV1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, sh_ofNat 32 (by decide), hW1,
      sh_ofNat 3 (by decide), sh_ofNat 46 (by decide)]
    exact f_a4 x
  · rw [hs1, SymState.toState_getReg]
    simp only [utSymV1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, sh_ofNat 32 (by decide), hW1, hW2,
      sh_ofNat 61 (by decide), sh_ofNat 49 (by decide), sh_ofNat 46 (by decide)]
    exact f_a5 x
  · rw [hs1, SymState.toState_getReg]
    simp only [utSymV1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, sh_ofNat 32 (by decide), hW2,
      sh_ofNat 31 (by decide), sh_ofNat 46 (by decide)]
    exact f_a6 x
  · rw [hs1, SymState.toState_getReg]
    simp only [utSymV1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, sh_ofNat 32 (by decide), hW2,
      sh_ofNat 13 (by decide), sh_ofNat 46 (by decide)]
    exact f_a7 x
  · rw [hs1, SymState.toState_getMem]
    simp (config := { decide := true }) only [utSymV1.res, memEval, Addr.eval, E.eval, BinOp.eval,
      sh_ofNat 32 (by decide), hW0, hW1, sh_ofNat 10 (by decide), sh_ofNat 54 (by decide), ADDR_SALT, ite_false,
      ite_true]
    exact f_salt0 x
  · rw [hs1, SymState.toState_getMem]
    simp (config := { decide := true }) only [utSymV1.res, memEval, Addr.eval, E.eval, BinOp.eval,
      sh_ofNat 32 (by decide), hW1, sh_ofNat 21 (by decide), sh_ofNat 31 (by decide), ADDR_SALT, ite_false,
      ite_true]
    exact f_salt1 x
  · rw [hs1, SymState.toState_getMem]
    simp (config := { decide := true }) only [utSymV1.res, memEval, Addr.eval, E.eval, ADDR_SALT, ite_true]
  · rw [hs1]; apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (ADDR_SALT.toNat, ADDR_SALT.toNat + 24) (by simp)
    simp only [utSymV1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval] at heq; rw [heq] at h0; revert h0; decide)

/-- `us43_tail[82..102]`: `QT[l] := q_l * T_l` (`q0,q1 = r01 mod/div 1275`, `q2,q3 = r23 mod/div 1273`), `a0 := 0`. -/
private theorem ut_qt (s : MachineState) (r01 r23 : Nat) (h01 : r01 < LABEL_D01) (h23 : r23 < LABEL_D23)
    (hpc : s.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 82)) (h5 : s.getReg .x5 = 0x10c0#64)
    (h19 : s.getReg .x19 = BitVec.ofNat 64 r01) (h20 : s.getReg .x20 = BitVec.ofNat 64 r23)
    (hT : ∀ l : Fin 4, s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 88)) = BitVec.ofNat 64 (htT l)) :
    ∃ t, Steps verifyImage s utSymV6.res.steps utSymV6.res.cycles t ∧
      t.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 103) ∧
      t.getReg .x10 = 0#64 ∧
      (∀ l : Fin 4, t.getMem (ADDR_QT + BitVec.ofNat 64 (8 * l.val)) =
        BitVec.ofNat 64 (tailLabelDigits r01 r23 l * htT l)) ∧
      RegsPreserved [.x6, .x7, .x10, .x29, .x30, .x31] s t ∧
      MemEqOutside [(ADDR_QT.toNat, ADDR_QT.toNat + 32)] s t := by
  have hst := symRun_reloc utSymV6 utIndepV6 (utSub 82 21 utBlkV6 rfl (by decide)) s hpc
    (by simp only [Result.obligs, utSymV6.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h5]; decide)
  set s1 := utSymV6.res.st.toState s (utSymV6.res.pc.eval s + ((US_S43_BASE + BitVec.ofNat 64 (4 * 82)) - 0x1000#64)) with hs1
  have hT0 : s.getMem 0xfffba8#64 = BitVec.ofNat 64 (htT ⟨0, by decide⟩) := hT ⟨0, by decide⟩
  have hT1 : s.getMem 0xfffc28#64 = BitVec.ofNat 64 (htT ⟨1, by decide⟩) := hT ⟨1, by decide⟩
  have hT2 : s.getMem 0xfffca8#64 = BitVec.ofNat 64 (htT ⟨2, by decide⟩) := hT ⟨2, by decide⟩
  have hT3 : s.getMem 0xfffd28#64 = BitVec.ofNat 64 (htT ⟨3, by decide⟩) := hT ⟨3, by decide⟩
  have hr01 : r01 < 2 ^ 32 := lt_trans h01 (by decide)
  have hr23 : r23 < 2 ^ 32 := lt_trans h23 (by decide)
  refine ⟨s1, hst, ?_, ?_, ?_, SymState.regsPreserved (by decide) s _, ?_⟩
  · rw [hs1, SymState.toState_pc]; simp only [utSymV6.res, E.eval]; decide
  · rw [hs1, SymState.toState_getReg]; simp only [utSymV6.res, RegFile.get, E.eval, BinOp.eval]
  · intro l
    rw [hs1, SymState.toState_getMem]
    match l with
    | ⟨0, _⟩ =>
      simp (config := { decide := true }) only [utSymV6.res, memEval, Addr.eval, E.eval, BinOp.eval, h5, h19,
        hT0, ADDR_QT, ite_false, ite_true]
      exact qt_rem r01 1275 _ hr01 (by decide) (by decide) (htT_le _)
    | ⟨1, _⟩ =>
      simp (config := { decide := true }) only [utSymV6.res, memEval, Addr.eval, E.eval, BinOp.eval, h5, h19,
        hT1, ADDR_QT, ite_false, ite_true]
      exact qt_div r01 1275 _ hr01 (by decide) (by decide) (htT_le _)
    | ⟨2, _⟩ =>
      simp (config := { decide := true }) only [utSymV6.res, memEval, Addr.eval, E.eval, BinOp.eval, h5, h20,
        hT2, ADDR_QT, ite_false, ite_true]
      exact qt_rem r23 1273 _ hr23 (by decide) (by decide) (htT_le _)
    | ⟨3, _⟩ =>
      simp (config := { decide := true }) only [utSymV6.res, memEval, Addr.eval, E.eval, BinOp.eval, h5, h20,
        hT3, ADDR_QT, ite_false, ite_true]
      exact qt_div r23 1273 _ hr23 (by decide) (by decide) (htT_le _)
  · rw [hs1]; apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (ADDR_QT.toNat, ADDR_QT.toNat + 32) (by simp)
    simp only [utSymV6.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, h5] at heq; rw [heq] at h0; revert h0; decide)

/-- `us43_tail[13..18]`: `s2 := a0; t0 := ADDR_TAIL + 48; t1 := ADDR_TAIL + 288; t2 := limb5 >> 19`. -/
private theorem ut_t3 (s : MachineState) (top : Nat) (hpc : s.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 13))
    (htl : TailLimbsHold s top) :
    ∃ t, Steps verifyImage s utSymT3.res.steps utSymT3.res.cycles t ∧
      t.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 19) ∧ t.getReg .x18 = s.getReg .x10 ∧
      t.getReg .x5 = ADDR_TAIL + BitVec.ofNat 64 (8 * 6) ∧ t.getReg .x6 = ADDR_TAIL + 288#64 ∧
      t.getReg .x7 = BitVec.ofNat 64 ((top / 2 ^ (32 * 5)) % 2 ^ 32) >>> 19 ∧
      RegsPreserved [.x5, .x6, .x7, .x18] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hst := symRun_reloc utSymT3 utIndepT3 (utSub 13 6 utBlkT3 rfl (by decide)) s hpc
    (by simp only [Result.obligs, utSymT3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval] <;> decide)
  set s1 := utSymT3.res.st.toState s (utSymT3.res.pc.eval s + ((US_S43_BASE + BitVec.ofNat 64 (4 * 13)) - 0x1000#64)) with hs1
  have h5' : s.getMem 0x18e8#64 = BitVec.ofNat 64 ((top / 2 ^ (32 * 5)) % 2 ^ 32) := htl ⟨5, by decide⟩
  have h7 : s1.getReg .x7 = s.getMem 0x18e8#64 >>> 19 := by
    rw [hs1, SymState.toState_getReg]
    simp only [utSymT3.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, sh_ofNat 19 (by decide)] <;>
      (congr 2 <;> decide)
  refine ⟨s1, hst, ?_, ?_, ?_, ?_, by rw [h7, h5'], SymState.regsPreserved (by decide) s _,
    SymState.memEq_of_nil utMemNilT3 s _⟩
  · rw [hs1, SymState.toState_pc]; simp only [utSymT3.res, E.eval]; decide
  · rw [hs1, SymState.toState_getReg]; simp only [utSymT3.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]
  · rw [hs1, SymState.toState_getReg]; simp only [utSymT3.res, RegFile.get, E.eval, BinOp.eval] <;> decide
  · rw [hs1, SymState.toState_getReg]; simp only [utSymT3.res, RegFile.get, E.eval, BinOp.eval] <;> decide

/-- `us43_tail[23..24]`: `a0 := 1; bne t2, zero, ut_ret`. -/
private theorem ut_fail (s : MachineState) (hpc : s.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 23)) :
    ∃ t, Steps verifyImage s utSymFail.res.steps utSymFail.res.cycles t ∧
      t.pc = (if s.getReg .x7 = 0#64 then US_S43_BASE + BitVec.ofNat 64 (4 * 25)
              else US_S43_BASE + BitVec.ofNat 64 (4 * 103)) ∧
      t.getReg .x10 = 1#64 ∧ RegsPreserved [.x10] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hst := symRun_reloc utSymFail utIndepFail (utSub 23 2 utBlkFail rfl (by decide)) s hpc
    (by simp [Result.obligs, utSymFail.res, Oblig.all])
  set s1 := utSymFail.res.st.toState s (utSymFail.res.pc.eval s + ((US_S43_BASE + BitVec.ofNat 64 (4 * 23)) - 0x1000#64)) with hs1
  refine ⟨s1, hst, ?_, ?_, SymState.regsPreserved (by decide) s _, SymState.memEq_of_nil utMemNilFail s _⟩
  · rw [hs1, SymState.toState_pc]; simp only [utSymFail.res, E.eval, CmpOp.eval]
    by_cases h0 : s.getReg .x7 = 0#64
    · simp only [h0, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true]; decide
    · have hbne : (s.getReg .x7 != 0#64) = true := bne_iff_ne.mpr h0
      simp only [h0, ↓reduceIte, hbne]; decide
  · rw [hs1, SymState.toState_getReg]; simp only [utSymFail.res, RegFile.get, E.eval, BinOp.eval] <;> decide

/-- `us43_tail[103..105]`: `ld ra, 0(sp); addi sp, sp, 16; ret`. -/
private theorem ut_ret (s : MachineState) (hpc : s.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 103))
    (h2 : s.getReg .x2 = 0xfffb00#64) :
    ∃ t, Steps verifyImage s (utSymRet.res.steps + 1) (utSymRet.res.cycles + 1) t ∧
      t.pc = s.getMem 0xfffb00#64 &&& ~~~1#64 ∧ t.getReg .x1 = s.getMem 0xfffb00#64 ∧
      t.getReg .x2 = US_SP_FRAME ∧ RegsPreserved [.x1, .x2] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hst := symRun_reloc utSymRet utIndepRet (utSub 103 2 utBlkRet rfl (by decide)) s hpc
    (by simp only [Result.obligs, utSymRet.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h2] <;> decide)
  set s1 := utSymRet.res.st.toState s (utSymRet.res.pc.eval s + ((US_S43_BASE + BitVec.ofNat 64 (4 * 103)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 105) := by
    rw [hs1, SymState.toState_pc]; simp only [utSymRet.res, E.eval]; decide
  have hs1_1 : s1.getReg .x1 = s.getMem 0xfffb00#64 := by
    rw [hs1, SymState.toState_getReg]
    simp only [utSymRet.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h2, BitVec.add_zero]
  have hs1_2 : s1.getReg .x2 = US_SP_FRAME := by
    rw [hs1, SymState.toState_getReg]; simp only [utSymRet.res, RegFile.get, E.eval, BinOp.eval, h2] <;> decide
  have hreg1 : RegsPreserved [.x1, .x2] s s1 := SymState.regsPreserved (by decide) s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil utMemNilRet s _
  have hr := Steps.of_ret codeAt_VF_s43 105 rfl s1 hs1_pc
  refine ⟨_, hst.trans hr, ?_, ?_, ?_, ?_, ?_⟩
  · change s1.getReg .x1 &&& ~~~1#64 = _; rw [hs1_1]
  · rw [MachineState.getReg_setPC, hs1_1]
  · rw [MachineState.getReg_setPC, hs1_2]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hreg1 r hr
  · intro a; rw [MachineState.getMem_setPC]; exact hmem1 a

private theorem me_wide {lo hi lo' hi' : Nat} {s t : MachineState} (h : MemEqOutside [(lo, hi)] s t)
    (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : MemEqOutside [(lo', hi')] s t :=
  h.mono (fun a ha rng hr => by
    simp only [List.mem_singleton] at hr; subst hr
    have := ha (lo', hi') (by simp)
    dsimp only at this ⊢; omega)

private theorem ju_byte {R : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside R s t)
    (hR : ∀ rng ∈ R, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 ∧ (rng.2 ≤ 0xfb7a00 ∨ 0xfc7000 ≤ rng.1))
    (n : Nat) (hn : 0xfb7a00 ≤ n) (hn' : n < 0xfc7000) :
    t.getByte (BitVec.ofNat 64 n) = s.getByte (BitVec.ofNat 64 n) := by
  apply h.getByte (fun rng hr => ⟨(hR rng hr).1, (hR rng hr).2.1⟩)
  intro rng hr
  rw [bv_ofNat_toNat_of_lt (by omega)]
  rcases (hR rng hr).2.2 with h1 | h1
  · right; omega
  · left; omega

private theorem ht_out_us43 : ∀ l : Fin 4, ∀ rng ∈ us43Ranges,
    (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 88)).toNat < rng.1 ∨
      rng.2 ≤ (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 88)).toNat := by decide

private theorem ht_out_qt : ∀ l : Fin 4, ∀ rng ∈ [(ADDR_SALT.toNat, ADDR_QT.toNat + 32)],
    (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 88)).toNat < rng.1 ∨
      rng.2 ≤ (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 88)).toNat := by decide

/-- `us43_tail[25..102]` (valid branch): salt, the four counters, `QT[l]`, `a0 := 0`. -/
private theorem ut_top (s : MachineState) (top j r01 r23 : Nat) (ku : Nat → Nat) (hku : ∀ l, l < 4 → ku l < 256)
    (htop : top < 2 ^ TOP_BITS) (hj : j < JOINT_NA) (h01 : r01 < LABEL_D01) (h23 : r23 < LABEL_D23)
    (hpc : s.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 25)) (h18 : s.getReg .x18 = BitVec.ofNat 64 j)
    (h19 : s.getReg .x19 = BitVec.ofNat 64 r01) (h20 : s.getReg .x20 = BitVec.ofNat 64 r23)
    (htl : TailLimbsHold s top)
    (hT : ∀ l : Fin 4, s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 88)) = BitVec.ofNat 64 (htT l))
    (hju : ∀ l, l < 4 → s.getByte (BitVec.ofNat 64 (0xfb7a00 + 4 * j + l)) = BitVec.ofNat 8 (ku l)) :
    ∃ st cyc t, st ≤ 100 ∧ cyc ≤ 300 ∧ Steps verifyImage s st cyc t ∧
      t.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 103) ∧ t.getReg .x10 = 0#64 ∧
      t.getReg .x21 = ((BitVec.ofNat TOP_BITS top).extractLsb' 0 10).zeroExtend 64 ∧
      t.getMem ADDR_SALT = saltLo ((BitVec.ofNat TOP_BITS top).extractLsb' 10 97) ∧
      t.getMem (ADDR_SALT + 8#64) = saltHi ((BitVec.ofNat TOP_BITS top).extractLsb' 10 97) ∧
      t.getMem (ADDR_SALT + 16#64) = 0#64 ∧
      (∀ l : Fin 4, t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) =
          BitVec.ofNat 64 (ku l.val * 2 ^ 18 + ((BitVec.ofNat TOP_BITS top).extractLsb' (107 + 18 * l.val) 18).toNat)) ∧
      (∀ l : Fin 4, t.getMem (ADDR_QT + BitVec.ofNat 64 (8 * l.val)) =
          BitVec.ofNat 64 (tailLabelDigits r01 r23 l * htT l)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x14, .x15, .x16, .x17, .x21, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(ADDR_SALT.toNat, ADDR_QT.toNat + 32)] s t := by
  have hjn : j < 15290 := hj
  obtain ⟨s1, hst1, hs1_pc, hs1_5, hs1_29, hs1_21, hs1_14, hs1_15, hs1_16, hs1_17, hs1_s0, hs1_s1, hs1_s2,
    hreg1, hmem1⟩ := ut_v1 s top j htop hj hpc h18 htl
  have hb1 : ∀ l, l < 4 → s1.getByte (BitVec.ofNat 64 (0xfb7a00 + 4 * j + l)) = BitVec.ofNat 8 (ku l) :=
    fun l hl => (ju_byte hmem1 (by decide) _ (by omega) (by omega)).trans (hju l hl)
  obtain ⟨s2, hst2, hs2_pc, hs2_c, hreg2, hmem2⟩ :=
    ut_ctr0 s1 (0xfb7a00 + 4 * j) (ku 0) (by omega) (hku 0 (by decide)) _ hs1_pc hs1_29 hs1_5
      (hb1 0 (by decide)) hs1_14
  have hb2 : ∀ l, l < 4 → s2.getByte (BitVec.ofNat 64 (0xfb7a00 + 4 * j + l)) = BitVec.ofNat 8 (ku l) :=
    fun l hl => (ju_byte hmem2 (by decide) _ (by omega) (by omega)).trans (hb1 l hl)
  obtain ⟨s3, hst3, hs3_pc, hs3_c, hreg3, hmem3⟩ :=
    ut_ctr1 s2 (0xfb7a00 + 4 * j) (ku 1) (by omega) (hku 1 (by decide)) _ hs2_pc
      (by rw [hreg2 .x29 (by decide), hs1_29]) (by rw [hreg2 .x5 (by decide), hs1_5])
      (hb2 1 (by decide)) (by rw [hreg2 .x15 (by decide), hs1_15])
  have hb3 : ∀ l, l < 4 → s3.getByte (BitVec.ofNat 64 (0xfb7a00 + 4 * j + l)) = BitVec.ofNat 8 (ku l) :=
    fun l hl => (ju_byte hmem3 (by decide) _ (by omega) (by omega)).trans (hb2 l hl)
  obtain ⟨s4, hst4, hs4_pc, hs4_c, hreg4, hmem4⟩ :=
    ut_ctr2 s3 (0xfb7a00 + 4 * j) (ku 2) (by omega) (hku 2 (by decide)) _ hs3_pc
      (by rw [hreg3 .x29 (by decide), hreg2 .x29 (by decide), hs1_29])
      (by rw [hreg3 .x5 (by decide), hreg2 .x5 (by decide), hs1_5])
      (hb3 2 (by decide)) (by rw [hreg3 .x16 (by decide), hreg2 .x16 (by decide), hs1_16])
  have hb4 : ∀ l, l < 4 → s4.getByte (BitVec.ofNat 64 (0xfb7a00 + 4 * j + l)) = BitVec.ofNat 8 (ku l) :=
    fun l hl => (ju_byte hmem4 (by decide) _ (by omega) (by omega)).trans (hb3 l hl)
  obtain ⟨s5, hst5, hs5_pc, hs5_c, hreg5, hmem5⟩ :=
    ut_ctr3 s4 (0xfb7a00 + 4 * j) (ku 3) (by omega) (hku 3 (by decide)) _ hs4_pc
      (by rw [hreg4 .x29 (by decide), hreg3 .x29 (by decide), hreg2 .x29 (by decide), hs1_29])
      (by rw [hreg4 .x5 (by decide), hreg3 .x5 (by decide), hreg2 .x5 (by decide), hs1_5])
      (hb4 3 (by decide)) (by rw [hreg4 .x17 (by decide), hreg3 .x17 (by decide), hreg2 .x17 (by decide), hs1_17])
  have hw5 : MemEqOutside [(ADDR_SALT.toNat, ADDR_QT.toNat + 32)] s s5 :=
    (((me_wide hmem1 (by decide) (by decide)).trans (me_wide hmem2 (by decide) (by decide))).trans
      (me_wide hmem3 (by decide) (by decide))).trans
      ((me_wide hmem4 (by decide) (by decide)).trans (me_wide hmem5 (by decide) (by decide)))
  obtain ⟨s6, hst6, hs6_pc, hs6_10, hs6_q, hreg6, hmem6⟩ :=
    ut_qt s5 r01 r23 h01 h23 hs5_pc
      (by rw [hreg5 .x5 (by decide), hreg4 .x5 (by decide), hreg3 .x5 (by decide), hreg2 .x5 (by decide), hs1_5])
      (by rw [hreg5 .x19 (by decide), hreg4 .x19 (by decide), hreg3 .x19 (by decide), hreg2 .x19 (by decide),
        hreg1 .x19 (by decide), h19])
      (by rw [hreg5 .x20 (by decide), hreg4 .x20 (by decide), hreg3 .x20 (by decide), hreg2 .x20 (by decide),
        hreg1 .x20 (by decide), h20])
      (fun l => (hw5 _ (ht_out_qt l)).trans (hT l))
  refine ⟨_, _, s6, ?_, ?_, ((((hst1.trans hst2).trans hst3).trans hst4).trans hst5).trans hst6, hs6_pc, hs6_10,
    ?_, ?_, ?_, ?_, ?_, hs6_q, ?_, ?_⟩
  · simp only [utSymV1.res, utSymV2.res, utSymV3.res, utSymV4.res, utSymV5.res, utSymV6.res] <;> omega
  · simp only [utSymV1.res, utSymV2.res, utSymV3.res, utSymV4.res, utSymV5.res, utSymV6.res] <;> omega
  · rw [hreg6 .x21 (by decide), hreg5 .x21 (by decide), hreg4 .x21 (by decide), hreg3 .x21 (by decide),
      hreg2 .x21 (by decide), hs1_21]
  · exact (hmem6 _ (by decide)).trans ((hmem5 _ (by decide)).trans ((hmem4 _ (by decide)).trans
      ((hmem3 _ (by decide)).trans ((hmem2 _ (by decide)).trans hs1_s0))))
  · exact (hmem6 _ (by decide)).trans ((hmem5 _ (by decide)).trans ((hmem4 _ (by decide)).trans
      ((hmem3 _ (by decide)).trans ((hmem2 _ (by decide)).trans hs1_s1))))
  · exact (hmem6 _ (by decide)).trans ((hmem5 _ (by decide)).trans ((hmem4 _ (by decide)).trans
      ((hmem3 _ (by decide)).trans ((hmem2 _ (by decide)).trans hs1_s2))))
  · intro l
    fin_cases l
    · exact (hmem6 _ (by decide)).trans ((hmem5 _ (by decide)).trans ((hmem4 _ (by decide)).trans
        ((hmem3 _ (by decide)).trans hs2_c)))
    · exact (hmem6 _ (by decide)).trans ((hmem5 _ (by decide)).trans ((hmem4 _ (by decide)).trans hs3_c))
    · exact (hmem6 _ (by decide)).trans ((hmem5 _ (by decide)).trans hs4_c)
    · exact (hmem6 _ (by decide)).trans hs5_c
  · exact ((((hreg1.mono (fun r hr => reg_mem_of_subset rfl hr)).trans hreg2 (fun _ h => h)
      (fun r hr => reg_mem_of_subset rfl hr)).trans hreg3 (fun _ h => h) (fun r hr => reg_mem_of_subset rfl hr)).trans
      hreg4 (fun _ h => h) (fun r hr => reg_mem_of_subset rfl hr)).trans
      hreg5 (fun _ h => h) (fun r hr => reg_mem_of_subset rfl hr) |>.trans
      hreg6 (fun _ h => h) (fun r hr => reg_mem_of_subset rfl hr)
  · exact hw5.trans (me_wide hmem6 (by decide) (by decide))

/-- The `jal ra, us43_tail` at `unpack_sig[51]` through the return to `unpack_sig[52]`. -/
theorem us43_tail_spec (s : MachineState) (M : Nat) (hM : M < 2 ^ 1152) (ku : Nat → Nat)
    (hku : ∀ l, l < 4 → ku l < 256)
    (hpc : s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 51)) (hsp : s.getReg .x2 = US_SP_FRAME)
    (htl : TailLimbsHold s M)
    (hT : ∀ l : Fin 4, s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 88)) = BitVec.ofNat 64 (htT l))
    (hju : ∀ l, l < 4 → s.getByte (BitVec.ofNat 64 (0xfb7a00 + 4 * (M / LABEL_D01 / LABEL_D23 % JOINT_NA) + l)) =
      BitVec.ofNat 8 (ku l)) :
    ∃ st cyc t, st ≤ 1200 ∧ cyc ≤ 2400 ∧ Steps verifyImage s st cyc t ∧
      t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 52) ∧ t.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 52) ∧
      t.getReg .x2 = US_SP_FRAME ∧
      t.getReg .x10 = (if M / LABEL_D01 / LABEL_D23 / JOINT_NA < 2 ^ TOP_BITS then 0#64 else 1#64) ∧
      (M / LABEL_D01 / LABEL_D23 / JOINT_NA < 2 ^ TOP_BITS →
        let topBits : BitVec TOP_BITS := BitVec.ofNat TOP_BITS (M / LABEL_D01 / LABEL_D23 / JOINT_NA)
        t.getReg .x21 = (topBits.extractLsb' 0 10).zeroExtend 64 ∧
        t.getMem ADDR_SALT = saltLo (topBits.extractLsb' 10 97) ∧
        t.getMem (ADDR_SALT + 8#64) = saltHi (topBits.extractLsb' 10 97) ∧ t.getMem (ADDR_SALT + 16#64) = 0#64 ∧
        (∀ l : Fin 4, t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) =
            BitVec.ofNat 64 (ku l.val * 2 ^ 18 + (topBits.extractLsb' (107 + 18 * l.val) 18).toNat)) ∧
        (∀ l : Fin 4, t.getMem (ADDR_QT + BitVec.ofNat 64 (8 * l.val)) =
            BitVec.ofNat 64 (tailLabelDigits (M % LABEL_D01) (M / LABEL_D01 % LABEL_D23) l * htT l))) ∧
      RegsPreserved us43Clob s t ∧ MemEqOutside us43Ranges s t := by
  have hf : fetch verifyImage s = some (.base (.JAL .x1 (BitVec.ofNat 21 3552))) := by
    rw [CodeAt.fetch_at codeAt_VF_unpack_sig 51 0x5e1000ef#32 rfl s hpc]; rfl
  have hstJ := Steps.of_jal_ra hf
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 (BitVec.ofNat 21 3552)) with hs1
  have hs1_pc : s1.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 0) := by change s.pc + _ = _; rw [hpc]; decide
  have hs1_ra : s1.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 52) := by rw [hs1, jal_getReg_x1, hpc]; decide
  have hs1_2 : s1.getReg .x2 = US_SP_FRAME := by rw [hs1, jal_getReg_ne _ _ _ (by decide), hsp]
  have hm01 : MemEqOutside us43Ranges s s1 := me_setReg _ s .x1 _ _
  have hs1_tl : TailLimbsHold s1 M := fun k => by rw [hs1, jal_getMem]; exact htl k
  obtain ⟨st2, cy2, s2, hst2_le, hcy2_le, hst2, hs2_pc, hs2_2, hs2_fr, hs2_19, hs2_20, hs2_10, hs2_tl, hreg2,
    hmem2⟩ := ut_div3 s1 M hM hs1_pc hs1_2 hs1_tl
  obtain ⟨s3, hst3, hs3_pc, hs3_18, hs3_5, hs3_6, hs3_7, hreg3, hmem3⟩ :=
    ut_t3 s2 (M / LABEL_D01 / LABEL_D23 / JOINT_NA) hs2_pc hs2_tl
  have htop1152 : M / LABEL_D01 / LABEL_D23 / JOINT_NA < 2 ^ 1152 :=
    lt_of_le_of_lt (le_trans (Nat.div_le_self _ _) (le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _))) hM
  obtain ⟨s4, hst4, hs4_pc, hs4_7, hreg4, hmem4⟩ :=
    ut_chk_loop (M / LABEL_D01 / LABEL_D23 / JOINT_NA) 30 6 rfl (by decide) _ s3 hs3_pc hs3_5 hs3_6 hs3_7
      (tl_of_mem hs2_tl (fun k => hmem3 _))
  have hiff : s4.getReg .x7 = 0#64 ↔ M / LABEL_D01 / LABEL_D23 / JOINT_NA < 2 ^ TOP_BITS :=
    hs4_7.trans (top_lt_pow179_iff _ htop1152)
  obtain ⟨s5, hst5, hs5_pc, hs5_10, hreg5, hmem5⟩ := ut_fail s4 hs4_pc
  have hm05 : MemEqOutside us43Ranges s s5 :=
    ((hm01.trans hmem2).trans (me_nil_us43 hmem3)).trans ((me_nil_us43 hmem4).trans (me_nil_us43 hmem5))
  have hs5_2 : s5.getReg .x2 = 0xfffb00#64 := by
    rw [hreg5 .x2 (by decide), hreg4 .x2 (by decide), hreg3 .x2 (by decide), hs2_2]
  have hs5_fr : s5.getMem 0xfffb00#64 = VF_US_BASE + BitVec.ofNat 64 (4 * 52) := by
    rw [hmem5, hmem4, hmem3, hs2_fr, hs1_ra]
  have hreg05 : RegsPreserved us43Clob s s5 :=
    ((((rp_jal (by decide) s _ _).trans hreg2 (fun _ h => h) (fun _ h => h)).trans hreg3 (fun _ h => h)
      (fun r hr => reg_mem_of_subset rfl hr)).trans hreg4 (fun _ h => h) (fun r hr => reg_mem_of_subset rfl hr)).trans
      hreg5 (fun _ h => h) (fun r hr => reg_mem_of_subset rfl hr)
  by_cases hv : M / LABEL_D01 / LABEL_D23 / JOINT_NA < 2 ^ TOP_BITS
  · have h7 : s4.getReg .x7 = 0#64 := hiff.mpr hv
    have hs5_pc' : s5.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 25) := by rw [hs5_pc, if_pos h7]
    have hjn : M / LABEL_D01 / LABEL_D23 % JOINT_NA < 15290 := Nat.mod_lt _ (by decide)
    have hju5 : ∀ l, l < 4 → s5.getByte (BitVec.ofNat 64 (0xfb7a00 + 4 * (M / LABEL_D01 / LABEL_D23 % JOINT_NA) + l)) =
        BitVec.ofNat 8 (ku l) :=
      fun l hl => (ju_byte hm05 (by decide) _ (by omega) (by omega)).trans (hju l hl)
    obtain ⟨st6, cy6, s6, hst6_le, hcy6_le, hst6, hs6_pc, hs6_10, hs6_21, hs6_s0, hs6_s1, hs6_s2, hs6_c, hs6_q,
      hreg6, hmem6⟩ :=
      ut_top s5 (M / LABEL_D01 / LABEL_D23 / JOINT_NA) (M / LABEL_D01 / LABEL_D23 % JOINT_NA) (M % LABEL_D01)
        (M / LABEL_D01 % LABEL_D23) ku hku hv (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        (Nat.mod_lt _ (by decide)) hs5_pc'
        (by rw [hreg5 .x18 (by decide), hreg4 .x18 (by decide), hs3_18, hs2_10])
        (by rw [hreg5 .x19 (by decide), hreg4 .x19 (by decide), hreg3 .x19 (by decide), hs2_19])
        (by rw [hreg5 .x20 (by decide), hreg4 .x20 (by decide), hreg3 .x20 (by decide), hs2_20])
        (tl_of_mem (tl_of_mem (tl_of_mem hs2_tl (fun k => hmem3 _)) (fun k => hmem4 _)) (fun k => hmem5 _))
        (fun l => (hm05 _ (ht_out_us43 l)).trans (hT l)) hju5
    have hs6_2 : s6.getReg .x2 = 0xfffb00#64 := by rw [hreg6 .x2 (by decide), hs5_2]
    have hs6_fr : s6.getMem 0xfffb00#64 = VF_US_BASE + BitVec.ofNat 64 (4 * 52) :=
      (hmem6 0xfffb00#64 (by decide)).trans hs5_fr
    obtain ⟨t, hst7, ht_pc, ht_1, ht_2, hreg7, hmem7⟩ := ut_ret s6 hs6_pc hs6_2
    refine ⟨_, _, t, ?_, ?_, (((((hstJ.trans hst2).trans hst3).trans hst4).trans hst5).trans hst6).trans hst7,
      ?_, ?_, ht_2, ?_, ?_, ?_, ?_⟩
    · simp only [utSymT3.res, utSymFail.res, utSymRet.res] <;> omega
    · simp only [utSymT3.res, utSymFail.res, utSymRet.res] <;> omega
    · rw [ht_pc, hs6_fr]; decide
    · rw [ht_1, hs6_fr]
    · rw [hreg7 .x10 (by decide), hs6_10, if_pos hv]
    · intro _
      exact ⟨(hreg7 .x21 (by decide)).trans hs6_21, (hmem7 _).trans hs6_s0, (hmem7 _).trans hs6_s1,
        (hmem7 _).trans hs6_s2, fun l => (hmem7 _).trans (hs6_c l), fun l => (hmem7 _).trans (hs6_q l)⟩
    · exact (hreg05.trans hreg6 (fun _ h => h) (fun r hr => reg_mem_of_subset rfl hr)).trans hreg7 (fun _ h => h)
        (fun r hr => reg_mem_of_subset rfl hr)
    · exact (hm05.trans (me_us43 hmem6 (by
        intro rng hr; simp only [List.mem_singleton] at hr; subst hr; simp [us43Ranges]))).trans (me_nil_us43 hmem7)
  · have h7 : s4.getReg .x7 ≠ 0#64 := fun h => hv (hiff.mp h)
    have hs5_pc' : s5.pc = US_S43_BASE + BitVec.ofNat 64 (4 * 103) := by rw [hs5_pc, if_neg h7]
    obtain ⟨t, hst7, ht_pc, ht_1, ht_2, hreg7, hmem7⟩ := ut_ret s5 hs5_pc' hs5_2
    refine ⟨_, _, t, ?_, ?_, ((((hstJ.trans hst2).trans hst3).trans hst4).trans hst5).trans hst7,
      ?_, ?_, ht_2, ?_, fun h => absurd h hv, ?_, ?_⟩
    · simp only [utSymT3.res, utSymFail.res, utSymRet.res] <;> omega
    · simp only [utSymT3.res, utSymFail.res, utSymRet.res] <;> omega
    · rw [ht_pc, hs5_fr]; decide
    · rw [ht_1, hs5_fr]
    · rw [hreg7 .x10 (by decide), hs5_10, if_neg hv]
    · exact hreg05.trans hreg7 (fun _ h => h) (fun r hr => reg_mem_of_subset rfl hr)
    · exact hm05.trans (me_nil_us43 hmem7)

-- UT_NEXT

/-! ### Phase 2 (S 2843): `unpack_sig[52..139]` -/

private def usBlkBr52 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 52).take 1
private def usBlkJ53 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 53).take 1
shrincs_block usSymBr52 := symRun {} usBlkBr52 0x1000#64 3
shrincs_block usSymJ53 := symRun {} usBlkJ53 0x1000#64 3
private theorem usIndepBr52 : allPcIndep usBlkBr52 = true := by decide
private theorem usIndepJ53 : allPcIndep usBlkJ53 = true := by decide
private theorem usMemNilBr52 : usSymBr52.res.st.mem = [] := rfl
private theorem usMemNilJ53 : usSymJ53.res.st.mem = [] := rfl

/-- `unpack_sig[52]` with `a0 ≠ 0`: `bne a0, zero, us_invalid`. -/
theorem us_invalid52 (s : MachineState) (hpc : s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 52))
    (h10 : s.getReg .x10 ≠ 0#64) :
    Steps verifyImage s 1 1 (s.setPC (VF_US_BASE + BitVec.ofNat 64 (4 * 229))) := by
  have hf : fetch verifyImage s = some (.base (.BNE .x10 .x0 (BitVec.ofNat 13 708))) := by
    rw [CodeAt.fetch_at codeAt_VF_unpack_sig 52 0x2c051263#32 rfl s hpc]; rfl
  have hs : ordinaryStep s (.base (.BNE .x10 .x0 (BitVec.ofNat 13 708))) =
      some (s.setPC (VF_US_BASE + BitVec.ofNat 64 (4 * 229))) := by
    have h0 : s.getReg .x0 = 0#64 := by simp [MachineState.getReg]
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hpc]
    rw [if_neg (by rw [h0]; exact h10)]
    congr 1
  exact Steps.step hf hs (Steps.refl _)

/-- `unpack_sig[52..139]` with `a0 = 0`: zero + fill `ADDR_MIDBUF` (96 sig bytes from 2604, then `remMid` at 96..98),
chain-loop setup. -/
theorem us_phase2_mid (s : MachineState) (hpc : s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 52))
    (h10 : s.getReg .x10 = 0#64) (raw : Bytes SIG_BYTES) (hraw : readBuffer s 80 SIG_BYTES = raw)
    (rem : BitVec 10) (h21 : s.getReg .x21 = rem.zeroExtend 64) :
    let allMid : BitVec 778 := rem ++ raw.extractLsb' 20832 768
    ∃ st cyc t, st ≤ 900 ∧ cyc ≤ 900 ∧ Steps verifyImage s st cyc t ∧
      t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 140) ∧
      MidBufHolds t (allMid.zeroExtend 1024) ∧ t.getReg .x8 = 80#64 ∧ t.getReg .x9 = ADDR_NARR ∧
      t.getReg .x18 = 0#64 ∧ t.getReg .x19 = BitVec.ofNat 64 N_CHAIN ∧ t.getReg .x20 = 0#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x18, .x19, .x20, .x28, .x29, .x30] s t ∧
      MemEqOutside [(ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 128)] s t := by
  intro allMid
  have hstB := symRun_reloc usSymBr52 usIndepBr52 (usSub 52 1 usBlkBr52 rfl (by decide)) s hpc
    (by simp [Result.obligs, usSymBr52.res, Oblig.all])
  set s1 := usSymBr52.res.st.toState s (usSymBr52.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 52)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 53) := by
    rw [hs1, SymState.toState_pc]
    simp only [usSymBr52.res, E.eval, CmpOp.eval, h10, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] <;> decide
  have hregB : RegsPreserved [] s s1 := SymState.regsPreserved (by decide) s _
  have hmemB : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemNilBr52 s _
  have hstJ := symRun_reloc usSymJ53 usIndepJ53 (usSub 53 1 usBlkJ53 rfl (by decide)) s1 hs1_pc
    (by simp [Result.obligs, usSymJ53.res, Oblig.all])
  set s3 := usSymJ53.res.st.toState s1 (usSymJ53.res.pc.eval s1 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 53)) - 0x1000#64)) with hs3
  have hs3_pc : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 111) := by
    rw [hs3, SymState.toState_pc]; simp only [usSymJ53.res, E.eval] <;> decide
  have hregJ : RegsPreserved [] s1 s3 := SymState.regsPreserved (by decide) s1 _
  have hmemJ : ∀ a, s3.getMem a = s1.getMem a := SymState.memEq_of_nil usMemNilJ53 s1 _
  have hreg03 : RegsPreserved [] s s3 := hregB.trans hregJ (fun _ h => h) (fun _ h => h)
  have hmem03 : ∀ a, s3.getMem a = s.getMem a := fun a => (hmemJ a).trans (hmemB a)
  -- Zero `ADDR_MIDBUF` (`[111..117]`) + copy `midLo` (`[118..129]`)
  have hstMZI := symRun_reloc usSymMZInit usIndepMZInit (usSub 111 4 usBlkMZInit rfl (by decide)) s3 hs3_pc
    (by simp [Result.obligs, usSymMZInit.res, Oblig.all])
  set s4 := usSymMZInit.res.st.toState s3 (usSymMZInit.res.pc.eval s3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 111)) - 0x1000#64)) with hs4
  have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 115) := by
    rw [hs4, SymState.toState_pc]; simp only [usSymMZInit.res, E.eval]; decide
  have hregMZI : RegsPreserved [.x5, .x6] s3 s4 := SymState.regsPreserved (by decide) s3 _
  have hmemMZI : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil usMemNilMZInit s3 _
  obtain ⟨s5, hstMZ, hs5_pc, hs5_zero, hregMZ, hmemMZ⟩ :=
    us_mid_zero_loop 16 0 (by decide) (by decide) s4 hs4_pc
      (by rw [hs4, SymState.toState_getReg]; simp [usSymMZInit.res, RegFile.get, E.eval, BinOp.eval, ADDR_MIDBUF])
      (by rw [hs4, SymState.toState_getReg]; simp [usSymMZInit.res, RegFile.get, E.eval, BinOp.eval, ADDR_MIDBUF])
  have hstMCI := symRun_reloc usSymMCInit usIndepMCInit (usSub 118 6 usBlkMCInit rfl (by decide)) s5 hs5_pc
    (by simp [Result.obligs, usSymMCInit.res, Oblig.all])
  set s6 := usSymMCInit.res.st.toState s5 (usSymMCInit.res.pc.eval s5 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 118)) - 0x1000#64)) with hs6
  have hs6_pc : s6.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 124) := by
    rw [hs6, SymState.toState_pc]; simp only [usSymMCInit.res, E.eval]; decide
  have hregMCI : RegsPreserved [.x5, .x6, .x7, .x28] s5 s6 := SymState.regsPreserved (by decide) s5 _
  have hmemMCI : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil usMemNilMCInit s5 _
  have hmem06 : MemEqOutside [(ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 128)] s s6 := by
    intro a ha
    rw [hmemMCI, hmemMZ a (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng
      have h1 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 128) (by simp); simpa using h1),
      hmemMZI, hmem03]
  have hraw6 : readBuffer s6 80 SIG_BYTES = raw := by
    rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have hb : s6.getByte (BitVec.ofNat 64 (80 + k)) = s.getByte (BitVec.ofNat 64 (80 + k)) :=
      hmem06.getByte (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; decide)
        (BitVec.ofNat 64 (80 + k)) (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          rw [bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
          left; simp only [ADDR_MIDBUF, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega)
    rw [hb]
  obtain ⟨s7, hstMC, hs7_pc, hs7_bytes, hs7_bout, hregMC, hmemMC⟩ :=
    us_mid_copy_loop raw 96 0 (by decide) (by decide) s6 hs6_pc hraw6
      (by rw [hs6, SymState.toState_getReg]; simp [usSymMCInit.res, RegFile.get, E.eval, BinOp.eval])
      (by rw [hs6, SymState.toState_getReg]; simp [usSymMCInit.res, RegFile.get, E.eval, BinOp.eval, ADDR_MIDBUF])
      (by rw [hs6, SymState.toState_getReg]; simp [usSymMCInit.res, RegFile.get, E.eval])
      (by rw [hs6, SymState.toState_getReg]; simp [usSymMCInit.res, RegFile.get, E.eval])
  -- `[130]`: `sb x21, 96(x6)` (`0x07530023`)
  have hs7_6 : s7.getReg .x6 = ADDR_MIDBUF := by
    rw [hregMC .x6 (by decide), hs6, SymState.toState_getReg]; simp [usSymMCInit.res, RegFile.get, E.eval, BinOp.eval, ADDR_MIDBUF]
  have hs7_21 : s7.getReg .x21 = rem.zeroExtend 64 := by
    rw [hregMC .x21 (by decide), hregMCI .x21 (by decide), hregMZ .x21 (by decide),
      hregMZI .x21 (by decide), hreg03 .x21 (by decide), h21]
  have hfSb0 : fetch verifyImage s7 = some (.base (.SB .x6 .x21 96#12)) := by
    rw [CodeAt.fetch_at codeAt_VF_unpack_sig 130 0x07530023#32 rfl s7 hs7_pc]; rfl
  have hstSb0 := Steps.of_sb hfSb0 (by rw [hs7_6, show signExtend12 96#12 = 96#64 from rfl]; decide)
  set s7a := (s7.setByte (s7.getReg .x6 + signExtend12 96#12) (BitVec.truncate 8 (s7.getReg .x21))).setPC (s7.pc + 4#64) with hs7a
  have hs7a_pc : s7a.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 131) := by change s7.pc + 4#64 = _; rw [hs7_pc]; decide
  -- `[131]`: `srli x30, x21, 8`
  have hstR1 := symRun_reloc usSymRem1 usIndepRem1 (usSub 131 1 usBlkRem1 rfl (by decide)) s7a hs7a_pc
    (by simp [Result.obligs, usSymRem1.res, Oblig.all])
  set s7b := usSymRem1.res.st.toState s7a (usSymRem1.res.pc.eval s7a + ((VF_US_BASE + BitVec.ofNat 64 (4 * 131)) - 0x1000#64)) with hs7b
  have hs7b_pc : s7b.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 132) := by
    rw [hs7b, SymState.toState_pc]; simp only [usSymRem1.res, E.eval]; decide
  have hregR1 : RegsPreserved [.x30] s7a s7b := SymState.regsPreserved (by decide) s7a _
  have hmemR1 : ∀ a, s7b.getMem a = s7a.getMem a := SymState.memEq_of_nil usMemNilRem1 s7a _
  have hs7b_6 : s7b.getReg .x6 = ADDR_MIDBUF := by rw [hregR1 .x6 (by decide), hs7a, MachineState.getReg_setPC, getReg_setByte, hs7_6]
  have hs7b_30 : s7b.getReg .x30 = (rem.zeroExtend 64) >>> 8 := by
    rw [hs7b, SymState.toState_getReg]; simp only [usSymRem1.res, RegFile.get, E.eval, BinOp.eval,
      hs7a, MachineState.getReg_setPC, getReg_setByte, hs7_21, show (8#64 : Word).toNat % 64 = 8 from rfl]
  -- `[132]`: `sb x30, 97(x6)` (`0x07e300a3`)
  have hfSb1 : fetch verifyImage s7b = some (.base (.SB .x6 .x30 97#12)) := by
    rw [CodeAt.fetch_at codeAt_VF_unpack_sig 132 0x07e300a3#32 rfl s7b hs7b_pc]; rfl
  have hstSb1 := Steps.of_sb hfSb1 (by rw [hs7b_6, show signExtend12 97#12 = 97#64 from rfl]; decide)
  set s7c := (s7b.setByte (s7b.getReg .x6 + signExtend12 97#12) (BitVec.truncate 8 (s7b.getReg .x30))).setPC (s7b.pc + 4#64) with hs7c
  have hs7c_pc : s7c.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 133) := by change s7b.pc + 4#64 = _; rw [hs7b_pc]; decide
  -- `[133]`: `srli x30, x21, 16`
  have hstR2 := symRun_reloc usSymRem2 usIndepRem2 (usSub 133 1 usBlkRem2 rfl (by decide)) s7c hs7c_pc
    (by simp [Result.obligs, usSymRem2.res, Oblig.all])
  set s7d := usSymRem2.res.st.toState s7c (usSymRem2.res.pc.eval s7c + ((VF_US_BASE + BitVec.ofNat 64 (4 * 133)) - 0x1000#64)) with hs7d
  have hs7d_pc : s7d.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 134) := by
    rw [hs7d, SymState.toState_pc]; simp only [usSymRem2.res, E.eval]; decide
  have hregR2 : RegsPreserved [.x30] s7c s7d := SymState.regsPreserved (by decide) s7c _
  have hmemR2 : ∀ a, s7d.getMem a = s7c.getMem a := SymState.memEq_of_nil usMemNilRem2 s7c _
  have hs7d_6 : s7d.getReg .x6 = ADDR_MIDBUF := by rw [hregR2 .x6 (by decide), hs7c, MachineState.getReg_setPC, getReg_setByte, hs7b_6]
  have hs7d_30 : s7d.getReg .x30 = (rem.zeroExtend 64) >>> 16 := by
    rw [hs7d, SymState.toState_getReg]; simp only [usSymRem2.res, RegFile.get, E.eval, BinOp.eval,
      hs7c, MachineState.getReg_setPC, getReg_setByte, hregR1 .x21 (by decide),
      hs7a, MachineState.getReg_setPC, getReg_setByte, hs7_21, show (16#64 : Word).toNat % 64 = 16 from rfl]
  -- `[134]`: `sb x30, 98(x6)` (`0x07e30123`)
  have hfSb2 : fetch verifyImage s7d = some (.base (.SB .x6 .x30 98#12)) := by
    rw [CodeAt.fetch_at codeAt_VF_unpack_sig 134 0x07e30123#32 rfl s7d hs7d_pc]; rfl
  have hstSb2 := Steps.of_sb hfSb2 (by rw [hs7d_6, show signExtend12 98#12 = 98#64 from rfl]; decide)
  set s8 := (s7d.setByte (s7d.getReg .x6 + signExtend12 98#12) (BitVec.truncate 8 (s7d.getReg .x30))).setPC (s7d.pc + 4#64) with hs8
  have hs8_pc : s8.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 135) := by change s7d.pc + 4#64 = _; rw [hs7d_pc]; decide
  -- `[135..139]`: chain init
  have hstCI := symRun_reloc usSymChainInit usIndepChainInit (usSub 135 5 usBlkChainInit rfl (by decide)) s8 hs8_pc
    (by simp [Result.obligs, usSymChainInit.res, Oblig.all])
  set s9 := usSymChainInit.res.st.toState s8 (usSymChainInit.res.pc.eval s8 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 135)) - 0x1000#64)) with hs9
  have hs9_pc : s9.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 140) := by
    rw [hs9, SymState.toState_pc]; simp only [usSymChainInit.res, E.eval]; decide
  have hregCI : RegsPreserved [.x8, .x9, .x18, .x19, .x20] s8 s9 := SymState.regsPreserved (by decide) s8 _
  have hmemCI : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil usMemNilChainInit s8 _
  have hmem78 : MemEqOutside [(ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 128)] s7 s8 := fun a ha => by
    have h0 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 128) (by simp)
    rw [hs8, MachineState.getMem_setPC, hs7d_6, show signExtend12 98#12 = 98#64 from rfl,
      getMem_setByte_ne _ _ _ _ (fun heq => by have := congrArg BitVec.toNat heq; simp only [ADDR_MIDBUF, alignToDword_toNat, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega),
      hmemR2, hs7c, MachineState.getMem_setPC, hs7b_6, show signExtend12 97#12 = 97#64 from rfl,
      getMem_setByte_ne _ _ _ _ (fun heq => by have := congrArg BitVec.toNat heq; simp only [ADDR_MIDBUF, alignToDword_toNat, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega),
      hmemR1, hs7a, MachineState.getMem_setPC, hs7_6, show signExtend12 96#12 = 96#64 from rfl,
      getMem_setByte_ne _ _ _ _ (fun heq => by have := congrArg BitVec.toNat heq; simp only [ADDR_MIDBUF, alignToDword_toNat, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega)]
  refine ⟨_, _, s9,
    by simp only [usSymBr52.res, usSymJ53.res, usSymMZInit.res, usSymMCInit.res, usSymRem1.res, usSymRem2.res, usSymChainInit.res]; omega,
    by simp only [usSymBr52.res, usSymJ53.res, usSymMZInit.res, usSymMCInit.res, usSymRem1.res, usSymRem2.res, usSymChainInit.res]; omega,
    ((((((((((hstB.trans hstJ).trans hstMZI).trans hstMZ).trans hstMCI).trans hstMC).trans hstSb0).trans hstR1).trans hstSb1).trans hstR2).trans hstSb2).trans hstCI,
    hs9_pc, ?_,
    by rw [hs9, SymState.toState_getReg]; simp [usSymChainInit.res, RegFile.get, E.eval],
    by rw [hs9, SymState.toState_getReg]; simp [usSymChainInit.res, RegFile.get, E.eval, ADDR_NARR],
    by rw [hs9, SymState.toState_getReg]; simp [usSymChainInit.res, RegFile.get, E.eval],
    by rw [hs9, SymState.toState_getReg]; simp [usSymChainInit.res, RegFile.get, E.eval, N_CHAIN],
    by rw [hs9, SymState.toState_getReg]; simp [usSymChainInit.res, RegFile.get, E.eval],
    ?_, ?_⟩
  · -- `MidBufHolds s9 (allMid.zeroExtend 1024)`
    have hbyte_s8 : ∀ a : Word, s8.getByte a =
        if a = ADDR_MIDBUF + 98#64 then BitVec.truncate 8 ((rem.zeroExtend 64) >>> 16)
        else if a = ADDR_MIDBUF + 97#64 then BitVec.truncate 8 ((rem.zeroExtend 64) >>> 8)
        else if a = ADDR_MIDBUF + 96#64 then BitVec.truncate 8 (rem.zeroExtend 64)
        else s7.getByte a := fun a => by
      have hb2 : s8.getByte a = if a = ADDR_MIDBUF + 98#64 then BitVec.truncate 8 (s7d.getReg .x30) else s7d.getByte a := by
        unfold MachineState.getByte; rw [hs8, MachineState.getMem_setPC]
        change (s7d.setByte _ _).getByte a = _
        rw [hs7d_6, show signExtend12 98#12 = 98#64 from rfl]
        by_cases h : a = ADDR_MIDBUF + 98#64
        · subst h; rw [if_pos rfl, getByte_setByte_eq]
        · rw [if_neg h, getByte_setByte_ne _ _ _ _ h]; rfl
      have hb1 : s7d.getByte a = if a = ADDR_MIDBUF + 97#64 then BitVec.truncate 8 (s7b.getReg .x30) else s7b.getByte a := by
        unfold MachineState.getByte; rw [hmemR2, hs7c, MachineState.getMem_setPC]
        change (s7b.setByte _ _).getByte a = _
        rw [hs7b_6, show signExtend12 97#12 = 97#64 from rfl]
        by_cases h : a = ADDR_MIDBUF + 97#64
        · subst h; rw [if_pos rfl, getByte_setByte_eq]
        · rw [if_neg h, getByte_setByte_ne _ _ _ _ h]; rfl
      have hb0 : s7b.getByte a = if a = ADDR_MIDBUF + 96#64 then BitVec.truncate 8 (s7.getReg .x21) else s7.getByte a := by
        unfold MachineState.getByte; rw [hmemR1, hs7a, MachineState.getMem_setPC]
        change (s7.setByte _ _).getByte a = _
        rw [hs7_6, show signExtend12 96#12 = 96#64 from rfl]
        by_cases h : a = ADDR_MIDBUF + 96#64
        · subst h; rw [if_pos rfl, getByte_setByte_eq]
        · rw [if_neg h, getByte_setByte_ne _ _ _ _ h]; rfl
      rw [hb2, hb1, hb0, hs7d_30, hs7b_30, hs7_21]
    intro i hi
    have hs9_b : s9.getByte (ADDR_MIDBUF + BitVec.ofNat 64 i) = s8.getByte (ADDR_MIDBUF + BitVec.ofNat 64 i) := by
      unfold MachineState.getByte; rw [hmemCI]
    rw [hs9_b, hbyte_s8]
    have hne : ∀ k : Nat, k ≠ i → k < 128 → ADDR_MIDBUF + BitVec.ofNat 64 i ≠ ADDR_MIDBUF + BitVec.ofNat 64 k := fun k hk _ heq => hk (by
      have := congrArg BitVec.toNat heq; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)
    by_cases h96 : i < 96
    · rw [if_neg (hne 98 (by omega) (by decide)), if_neg (hne 97 (by omega) (by decide)),
        if_neg (hne 96 (by omega) (by decide)), hs7_bytes i (Nat.zero_le _) h96]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [allMid, BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
        hb, decide_true, Bool.true_and, show 8 * i + b < 1024 by omega, show 8 * i + b < 778 by omega,
        show 8 * i + b < 768 by omega, ↓reduceIte, show 20832 + 8 * i + b = 20832 + (8 * i + b) by omega]
    · by_cases heq96 : i = 96
      · subst heq96
        rw [if_neg (hne 98 (by omega) (by decide)), if_neg (hne 97 (by omega) (by decide)), if_pos rfl]
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
          BitVec.getLsbD_append, allMid, hb, decide_true, Bool.true_and, show b < 64 by omega,
          show 8 * 96 + b < 1024 by omega, show 8 * 96 + b < 778 by omega, show ¬ (8 * 96 + b < 768) by omega,
          ↓reduceIte, show 8 * 96 + b - 768 = b by omega, Nat.zero_add]
      · by_cases heq97 : i = 97
        · subst heq97
          rw [if_neg (hne 98 (by omega) (by decide)), if_pos rfl]
          apply BitVec.eq_of_getLsbD_eq; intro b hb
          simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
            BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, allMid, hb, decide_true, Bool.true_and,
            show 8 + b < 64 by omega,
            show 8 * 97 + b < 1024 by omega, show ¬ (8 * 97 + b < 768) by omega,
            ↓reduceIte, show 8 * 97 + b - 768 = 8 + b by omega, Nat.zero_add]
        · by_cases heq98 : i = 98
          · subst heq98
            rw [if_pos rfl]
            apply BitVec.eq_of_getLsbD_eq; intro b hb
            simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
              BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, allMid, hb, decide_true, Bool.true_and,
              show 16 + b < 64 by omega,
              show 8 * 98 + b < 1024 by omega, show ¬ (8 * 98 + b < 768) by omega, show ¬ (8 * 98 + b < 778) by omega,
              ↓reduceIte, show 8 * 98 + b - 768 = 16 + b by omega, Nat.zero_add, decide_false, Bool.false_and]
          · rw [if_neg (hne 98 (by omega) (by decide)), if_neg (hne 97 (by omega) (by decide)),
              if_neg (hne 96 (by omega) (by decide)),
              hs7_bout _ (by right; simp [ADDR_MIDBUF, BitVec.toNat_add]; omega)]
            have hzero_b : s6.getByte (ADDR_MIDBUF + BitVec.ofNat 64 i) = 0#8 := by
              have hge := getByte_aligned_eq s6 ADDR_MIDBUF (by decide) (i / 8) (i % 8) (Nat.mod_lt _ (by decide))
                (by simp [ADDR_MIDBUF]; omega)
              have ha1 : BitVec.ofNat 64 (ADDR_MIDBUF.toNat + (8 * (i / 8) + i % 8)) = ADDR_MIDBUF + BitVec.ofNat 64 i := by
                apply BitVec.eq_of_toNat_eq; simp [ADDR_MIDBUF, BitVec.toNat_add]; omega
              rw [ha1] at hge; rw [hge, hmemMCI, hs5_zero (i / 8) (Nat.zero_le _) (by omega)]
              unfold extractByte; simp
            rw [hzero_b]
            apply BitVec.eq_of_getLsbD_eq; intro b hb
            simp only [BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hb,
              decide_true, Bool.true_and, show 8 * i + b < 1024 by omega, BitVec.getLsbD_zero]
            have hge : 778 ≤ 8 * i + b := by omega
            rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
              Nat.div_eq_of_lt (lt_of_lt_of_le allMid.isLt (Nat.pow_le_pow_right (by decide) hge))]; rfl
  · intro r hr
    rw [hregCI r (fun hm => hr (reg_mem_of_subset rfl hm)), hs8, MachineState.getReg_setPC, getReg_setByte,
      hregR2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs7c, MachineState.getReg_setPC, getReg_setByte,
      hregR1 r (fun hm => hr (reg_mem_of_subset rfl hm)), hs7a, MachineState.getReg_setPC, getReg_setByte,
      hregMC r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregMCI r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregMZ r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregMZI r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hreg03 r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a ha
    rw [hmemCI, hmem78 a ha, hmemMC a ha, hmem06 a ha]

end ShrincsGolfCandidate.F5_2871.Machine.SigCodec
