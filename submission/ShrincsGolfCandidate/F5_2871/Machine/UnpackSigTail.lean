import ShrincsGolfCandidate.F5_2871.Machine.SigCodecHelpers

/-!
# F5_2871 `unpack_sig` Phases 1–2 (`UnpackSigTail.lean`)

Proves (n2851, Radix-19 tail; adapted from n2852 and dadon's promoted submission b2fc7259):
- Phase 1 (`us_phase1_tail`, `VF_CODE_unpack_sig[0..52]` + `mix_unpack`): prologue stack save, LE load of
  `tail1024` (`raw[2722..2849]`: 32 four-byte limbs, `ADDR_TAIL = 0x18f8`; n2850), base-`19^7`
  (×25) and base-`19^2` (×1) digit extraction into `ADDR_NARR[0..176].q`, then `mix_unpack`: counters → `ADDR_CTRS`,
  rank digits → `ADDR_DSCR`, `validTail` iff `top = U / RANK_PROD < 2^135`, `s5 = top mod 2^6` (remMid),
  salt `= top >> 6` → `ADDR_SALT[0..2]`, then `j [112]` (valid) / `[227]`.
- Phase 2 (`us_phase2_mid`, `VF_CODE_unpack_sig[112..136]`): zeroing `ADDR_MIDBUF[0..192)`, copying `midLo`
  (`raw[2603..2721]`, 119 bytes), `[131]` `sb s5, 119(t1)` (remMid), chain-loop setup.
- Epilogue (`us_epilogue`, `VF_CODE_unpack_sig[228..236]`): restores `ra, s0..s5, sp` and returns.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.SigCodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.CtrMix
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

abbrev VF_US_BASE : Word := 0x16ac#64
abbrev US_SP_FRAME : Word := 0xfffc70#64  -- DATA_BASE - 64
/-- Rank digits `d_0..d_3` scratch (`0x10e0..0x1100`, right after `ADDR_CTRS`). -/
abbrev ADDR_DSCR : Word := 0x10e0#64

/-! ### Shared `unpack_sig` Symbolic Blocks (Phases 1–2 & Epilogue) -/

private def usBlkPro : List (BitVec 32) := VF_CODE_unpack_sig.take 14
private def usBlkTLPre : List (BitVec 32) := (VF_CODE_unpack_sig.drop 14).take 2
private def usBlkTLPost : List (BitVec 32) := (VF_CODE_unpack_sig.drop 17).take 5
private def usBlkQInit : List (BitVec 32) := (VF_CODE_unpack_sig.drop 22).take 3   -- n2850: `[22]` = `addi s0, zero, 0` in place
private def usBlkQ13Pre : List (BitVec 32) := (VF_CODE_unpack_sig.drop 25).take 2
private def usBlkQ13Mid : List (BitVec 32) := (VF_CODE_unpack_sig.drop 28).take 3
private def usBlkQInner : List (BitVec 32) := (VF_CODE_unpack_sig.drop 31).take 6
private def usBlkQ13Post : List (BitVec 32) := (VF_CODE_unpack_sig.drop 37).take 2
private def usBlkQ10Pre : List (BitVec 32) := (VF_CODE_unpack_sig.drop 39).take 2
private def usBlkQ10Mid : List (BitVec 32) := (VF_CODE_unpack_sig.drop 42).take 3

private def usBlkMZInit : List (BitVec 32) := (VF_CODE_unpack_sig.drop 112).take 4
private def usBlkMZLoop : List (BitVec 32) := (VF_CODE_unpack_sig.drop 116).take 3
private def usBlkMCInit : List (BitVec 32) := (VF_CODE_unpack_sig.drop 119).take 6
private def usBlkMCAddr1 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 125).take 1
private def usBlkMCAddr2 : List (BitVec 32) := (VF_CODE_unpack_sig.drop 127).take 1
private def usBlkMCPost : List (BitVec 32) := (VF_CODE_unpack_sig.drop 129).take 2
private def usBlkChainInit : List (BitVec 32) := (VF_CODE_unpack_sig.drop 132).take 5

private def usBlkInv : List (BitVec 32) := (VF_CODE_unpack_sig.drop 227).take 1
private def usBlkEp : List (BitVec 32) := (VF_CODE_unpack_sig.drop 228).take 8

/-! ### a2: `mix_unpack` blocks (`VF_CODE_mix_unpack`, 75 words; n2850: no `us_rd1`) -/

private def muBlkInit : List (BitVec 32) := VF_CODE_mix_unpack.take 5
private def muBlkLd : List (BitVec 32) := (VF_CODE_mix_unpack.drop 5).take 1
private def muBlkPost : List (BitVec 32) := (VF_CODE_mix_unpack.drop 7).take 5
private def muBlkChkI : List (BitVec 32) := (VF_CODE_mix_unpack.drop 36).take 6
private def muBlkOr : List (BitVec 32) := (VF_CODE_mix_unpack.drop 42).take 4
private def muBlkBeq : List (BitVec 32) := (VF_CODE_mix_unpack.drop 46).take 1
private def muBlkRej : List (BitVec 32) := (VF_CODE_mix_unpack.drop 47).take 1
/-- `mix_unpack[48..64]`: salt limbs 0..4 → `ADDR_SALT[0..2]`, then `j unpack_sig[112]`. -/
private def muBlkOk : List (BitVec 32) := (VF_CODE_mix_unpack.drop 48).take 27
/-- `mix_unpack[12 + 6j .. 13 + 6j]`: `a0 = M_j`; `[15 + 6j .. 17 + 6j]`: `t0 = ADDR_DSCR + 8j`, `sd a0, 0(t0)`. -/
private def mdBlkM0 : List (BitVec 32) := (VF_CODE_mix_unpack.drop 12).take 2
private def mdBlkM1 : List (BitVec 32) := (VF_CODE_mix_unpack.drop 18).take 2
private def mdBlkM2 : List (BitVec 32) := (VF_CODE_mix_unpack.drop 24).take 2
private def mdBlkM3 : List (BitVec 32) := (VF_CODE_mix_unpack.drop 30).take 2
private def mdBlkS0 : List (BitVec 32) := (VF_CODE_mix_unpack.drop 15).take 3
private def mdBlkS1 : List (BitVec 32) := (VF_CODE_mix_unpack.drop 21).take 3
private def mdBlkS2 : List (BitVec 32) := (VF_CODE_mix_unpack.drop 27).take 3
private def mdBlkS3 : List (BitVec 32) := (VF_CODE_mix_unpack.drop 33).take 3
/-- `unpack_sig[51..52]`: `remu s4, a0, t2` (dead, `a0 = 0`) + `j mix_unpack`. -/
private def usBlkMuJ : List (BitVec 32) := (VF_CODE_unpack_sig.drop 51).take 2

shrincs_block muSymInit := symRun {} muBlkInit 0x1000#64 9
shrincs_block muSymLd := symRun {} muBlkLd 0x1000#64 5
shrincs_block muSymPost := symRun {} muBlkPost 0x1000#64 9
shrincs_block muSymChkI := symRun {} muBlkChkI 0x1000#64 10
shrincs_block muSymOr := symRun {} muBlkOr 0x1000#64 8
shrincs_block muSymBeq := symRun {} muBlkBeq 0x1000#64 5
shrincs_block muSymRej := symRun {} muBlkRej 0x1000#64 5
shrincs_block muSymOk := symRun {} muBlkOk 0x1000#64 30
shrincs_block mdSymM0 := symRun {} mdBlkM0 0x1000#64 4
shrincs_block mdSymM1 := symRun {} mdBlkM1 0x1000#64 4
shrincs_block mdSymM2 := symRun {} mdBlkM2 0x1000#64 4
shrincs_block mdSymM3 := symRun {} mdBlkM3 0x1000#64 4
shrincs_block mdSymS0 := symRun {} mdBlkS0 0x1000#64 5
shrincs_block mdSymS1 := symRun {} mdBlkS1 0x1000#64 5
shrincs_block mdSymS2 := symRun {} mdBlkS2 0x1000#64 5
shrincs_block mdSymS3 := symRun {} mdBlkS3 0x1000#64 5
shrincs_block usSymMuJ := symRun {} usBlkMuJ 0x1000#64 6

private theorem muIndepInit : allPcIndep muBlkInit = true := by decide
private theorem muIndepLd : allPcIndep muBlkLd = true := by decide
private theorem muIndepPost : allPcIndep muBlkPost = true := by decide
private theorem muIndepChkI : allPcIndep muBlkChkI = true := by decide
private theorem muIndepOr : allPcIndep muBlkOr = true := by decide
private theorem muIndepBeq : allPcIndep muBlkBeq = true := by decide
private theorem muIndepRej : allPcIndep muBlkRej = true := by decide
private theorem muIndepOk : allPcIndep muBlkOk = true := by decide
private theorem mdIndepM0 : allPcIndep mdBlkM0 = true := by decide
private theorem mdIndepM1 : allPcIndep mdBlkM1 = true := by decide
private theorem mdIndepM2 : allPcIndep mdBlkM2 = true := by decide
private theorem mdIndepM3 : allPcIndep mdBlkM3 = true := by decide
private theorem mdIndepS0 : allPcIndep mdBlkS0 = true := by decide
private theorem mdIndepS1 : allPcIndep mdBlkS1 = true := by decide
private theorem mdIndepS2 : allPcIndep mdBlkS2 = true := by decide
private theorem mdIndepS3 : allPcIndep mdBlkS3 = true := by decide
private theorem mdMemNilM0 : mdSymM0.res.st.mem = [] := rfl
private theorem mdMemNilM1 : mdSymM1.res.st.mem = [] := rfl
private theorem mdMemNilM2 : mdSymM2.res.st.mem = [] := rfl
private theorem mdMemNilM3 : mdSymM3.res.st.mem = [] := rfl
private theorem usIndepMuJ : allPcIndep usBlkMuJ = true := by decide
private theorem muMemNilInit : muSymInit.res.st.mem = [] := rfl
private theorem muMemNilLd : muSymLd.res.st.mem = [] := rfl
private theorem muMemNilChkI : muSymChkI.res.st.mem = [] := rfl
private theorem muMemNilOr : muSymOr.res.st.mem = [] := rfl
private theorem muMemNilBeq : muSymBeq.res.st.mem = [] := rfl
private theorem muMemNilRej : muSymRej.res.st.mem = [] := rfl
private theorem usMemNilMuJ : usSymMuJ.res.st.mem = [] := rfl

theorem muSub (idx len : Nat) (blk : List (BitVec 32))
    (h : (VF_CODE_mix_unpack.drop idx).take len = blk) (hb : idx + len ≤ 75) :
    CodeAt verifyImage (VF_PC_mix_unpack + BitVec.ofNat 64 (4 * idx)) blk := by
  rw [← h]
  exact CodeAt.sub codeAt_VF_mix_unpack idx len (by have : VF_CODE_mix_unpack.length = 75 := rfl; omega)

shrincs_block usSymPro := symRun {} usBlkPro 0x1000#64 18
shrincs_block usSymTLPre := symRun {} usBlkTLPre 0x1000#64 4
shrincs_block usSymTLPost := symRun {} usBlkTLPost 0x1000#64 8
shrincs_block usSymQInit := symRun {} usBlkQInit 0x1000#64 5
shrincs_block usSymQ13Pre := symRun {} usBlkQ13Pre 0x1000#64 4
shrincs_block usSymQ13Mid := symRun {} usBlkQ13Mid 0x1000#64 5
shrincs_block usSymQInner := symRun {} usBlkQInner 0x1000#64 8
shrincs_block usSymQ13Post := symRun {} usBlkQ13Post 0x1000#64 4
shrincs_block usSymQ10Pre := symRun {} usBlkQ10Pre 0x1000#64 4
shrincs_block usSymQ10Mid := symRun {} usBlkQ10Mid 0x1000#64 5

shrincs_block usSymMZInit := symRun {} usBlkMZInit 0x1000#64 6
shrincs_block usSymMZLoop := symRun {} usBlkMZLoop 0x1000#64 5
shrincs_block usSymMCInit := symRun {} usBlkMCInit 0x1000#64 8
shrincs_block usSymMCAddr1 := symRun {} usBlkMCAddr1 0x1000#64 3
shrincs_block usSymMCAddr2 := symRun {} usBlkMCAddr2 0x1000#64 3
shrincs_block usSymMCPost := symRun {} usBlkMCPost 0x1000#64 4
shrincs_block usSymChainInit := symRun {} usBlkChainInit 0x1000#64 8

shrincs_block usSymInv := symRun {} usBlkInv 0x1000#64 3
shrincs_block usSymEp := symRun {} usBlkEp 0x1000#64 12

private theorem usIndepPro : allPcIndep usBlkPro = true := by decide
private theorem usIndepTLPre : allPcIndep usBlkTLPre = true := by decide
private theorem usIndepTLPost : allPcIndep usBlkTLPost = true := by decide
private theorem usIndepQInit : allPcIndep usBlkQInit = true := by decide
private theorem usIndepQ13Pre : allPcIndep usBlkQ13Pre = true := by decide
private theorem usIndepQ13Mid : allPcIndep usBlkQ13Mid = true := by decide
private theorem usIndepQInner : allPcIndep usBlkQInner = true := by decide
private theorem usIndepQ13Post : allPcIndep usBlkQ13Post = true := by decide
private theorem usIndepQ10Pre : allPcIndep usBlkQ10Pre = true := by decide
private theorem usIndepQ10Mid : allPcIndep usBlkQ10Mid = true := by decide
private theorem usIndepMZInit : allPcIndep usBlkMZInit = true := by decide
private theorem usIndepMZLoop : allPcIndep usBlkMZLoop = true := by decide
private theorem usIndepMCInit : allPcIndep usBlkMCInit = true := by decide
private theorem usIndepMCAddr1 : allPcIndep usBlkMCAddr1 = true := by decide
private theorem usIndepMCAddr2 : allPcIndep usBlkMCAddr2 = true := by decide
private theorem usIndepMCPost : allPcIndep usBlkMCPost = true := by decide
private theorem usIndepChainInit : allPcIndep usBlkChainInit = true := by decide
private theorem usIndepInv : allPcIndep usBlkInv = true := by decide
private theorem usIndepEp : allPcIndep usBlkEp = true := by decide

private theorem usMemNilTLPre : usSymTLPre.res.st.mem = [] := rfl
private theorem usMemNilQInit : usSymQInit.res.st.mem = [] := rfl
private theorem usMemNilQ13Pre : usSymQ13Pre.res.st.mem = [] := rfl
private theorem usMemNilQ13Mid : usSymQ13Mid.res.st.mem = [] := rfl
private theorem usMemNilQ13Post : usSymQ13Post.res.st.mem = [] := rfl
private theorem usMemNilQ10Pre : usSymQ10Pre.res.st.mem = [] := rfl
private theorem usMemNilQ10Mid : usSymQ10Mid.res.st.mem = [] := rfl
private theorem usMemNilMZInit : usSymMZInit.res.st.mem = [] := rfl
private theorem usMemNilMCInit : usSymMCInit.res.st.mem = [] := rfl
private theorem usMemNilMCAddr1 : usSymMCAddr1.res.st.mem = [] := rfl
private theorem usMemNilMCAddr2 : usSymMCAddr2.res.st.mem = [] := rfl
private theorem usMemNilMCPost : usSymMCPost.res.st.mem = [] := rfl
private theorem usMemNilChainInit : usSymChainInit.res.st.mem = [] := rfl
private theorem usMemNilInv : usSymInv.res.st.mem = [] := rfl
private theorem usMemNilEp : usSymEp.res.st.mem = [] := rfl

private theorem usQ10InnerCodeEq : (VF_CODE_unpack_sig.drop 45).take 6 = usBlkQInner := by decide

theorem usSub (idx len : Nat) (blk : List (BitVec 32))
    (h : (VF_CODE_unpack_sig.drop idx).take len = blk) (hb : idx + len ≤ 237) :
    CodeAt verifyImage (VF_US_BASE + BitVec.ofNat 64 (4 * idx)) blk := by
  rw [← h]
  exact CodeAt.sub codeAt_VF_unpack_sig idx len (by have : VF_CODE_unpack_sig.length = 237 := rfl; omega)

private theorem getReg_setByte (s : MachineState) (a : Word) (v : BitVec 8) (r : Reg) :
    (s.setByte a v).getReg r = s.getReg r := rfl

private theorem bv_mask_getLsbD_false (m k b : Nat) (hm : m < 2 ^ k) (hkb : k ≤ b) :
    (BitVec.ofNat 64 m).getLsbD b = false := by
  rw [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hlt : m % 2 ^ 64 < 2 ^ b := lt_of_le_of_lt (Nat.mod_le _ _)
    (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hkb))
  rw [Nat.div_eq_of_lt hlt]; rfl

/-- Epilogue of `unpack_sig` (`[228..236]`): restores `ra, s0..s5`, `sp = DATA_BASE`, returns. -/
theorem us_epilogue (s : MachineState) (hpc : s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 228))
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
  have hst := symRun_reloc usSymEp usIndepEp (usSub 228 8 usBlkEp rfl (by decide)) s hpc hobl
  set s1 := usSymEp.res.st.toState s (usSymEp.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 228)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 236) := by
    rw [hs1, SymState.toState_pc]; simp only [usSymEp.res, E.eval]; decide
  have hreg : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21] s s1 := SymState.regsPreserved (by decide) s _
  have hmem : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemNilEp s _
  have hret := Steps.of_ret codeAt_VF_unpack_sig 236 rfl s1 hs1_pc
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

/-! ### Phase 1 Loop Helpers (`us_tail_load`, `us_q_inner`, `us_q13_grp`, `us_chk_top`) -/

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
      s.getReg .x8 = BitVec.ofNat 64 (80 + 2722 + 4 * i) →
      s.getReg .x9 = ADDR_TAIL + BitVec.ofNat 64 (8 * i) →
      s.getReg .x18 = BitVec.ofNat 64 i →
      s.getReg .x19 = 32#64 →
      ∃ t,
        Steps verifyImage s (41 * rem) (41 * rem) t ∧
        t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 22) ∧
        t.getReg .x8 = BitVec.ofNat 64 (80 + 2722 + 128) ∧
        t.getReg .x9 = ADDR_TAIL + BitVec.ofNat 64 (8 * 32) ∧
        (∀ k : Fin 32, i ≤ k.val →
          t.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * k.val)) =
            BitVec.ofNat 64 (((raw.extractLsb' 21776 1024).toNat / 2 ^ (32 * k.val)) % 2 ^ 32)) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x28, .x29] s t ∧
        MemEqOutside [(ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 256)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc hraw h8 h9 h18 h19
    have hi_lt : i < 32 := by omega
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
    have hs2_pc : s2.pc = 0x167c#64 := by change s1.pc + _ = _; rw [hs1_pc]; decide
    have hs2_ra : s2.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 17) := by rw [hs2, jal_getReg_x1, hs1_pc]; decide
    obtain ⟨s3, hstLLB, hs3_pc, hs3_10, hregLLB, hmemLLB⟩ :=
      loadLeBytes_spec codeAt_VF_load_le_bytes s2 hs2_pc (BitVec.ofNat 64 (80 + 2722 + 4 * i)) 4
        (by decide) (by decide) (by simp only [MEMORY_BYTES, BitVec.toNat_ofNat]; omega)
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
            simp [usSymTLPre.res, RegFile.get, E.eval, BinOp.eval, h8])
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
            simp [usSymTLPre.res, RegFile.get, E.eval])
    rw [hs2_ra] at hs3_pc
    have hs3_pc' : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 17) := by
      rw [hs3_pc]; decide
    have hmem03 : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [hmemLLB, hs2, jal_getMem, hmemPre]
    have hs3_val : s3.getReg .x10 = BitVec.ofNat 64 (((raw.extractLsb' 21776 1024).toNat / 2 ^ (32 * i)) % 2 ^ 32) := by
      rw [hs3_10]
      have hrb2 : readBuffer s2 (BitVec.ofNat 64 (80 + 2722 + 4 * i)).toNat 4 = readBuffer s (80 + (2722 + 4 * i)) 4 := by
        have haddr : (BitVec.ofNat 64 (80 + 2722 + 4 * i)).toNat = 80 + (2722 + 4 * i) := by
          rw [bv_ofNat_toNat_of_lt (by omega)]; omega
        rw [haddr]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hb : s2.getByte (BitVec.ofNat 64 (80 + (2722 + 4 * i) + k)) = s.getByte (BitVec.ofNat 64 (80 + (2722 + 4 * i) + k)) := by
          unfold MachineState.getByte; rw [hs2, jal_getMem, hmemPre]
        rw [hb]
      rw [hrb2, readBuffer_slice_eq s 80 (2722 + 4 * i) 4 SIG_BYTES (by unfold SIG_BYTES; omega), hraw]
      congr 1
      have hex : (raw.extractLsb' (8 * (2722 + 4 * i)) (8 * 4)) =
          (raw.extractLsb' 21776 1024).extractLsb' (32 * i) 32 := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
          show 32 * i + b < 1024 by omega, show 21776 + (32 * i + b) = 8 * (2722 + 4 * i) + b by omega]
      rw [hex, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    -- [17..21]: store + increment + branch
    have hsubPost := CodeAt.sub codeAt_VF_unpack_sig 17 5 (by decide)
    have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 (80 + 2722 + 4 * i) := by
      rw [hregLLB .x8 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hregPre .x8 (by decide), h8]
    have hs3_9 : s3.getReg .x9 = ADDR_TAIL + BitVec.ofNat 64 (8 * i) := by
      rw [hregLLB .x9 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hregPre .x9 (by decide), h9]
    have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 i := by
      rw [hregLLB .x18 (by decide), hs2, jal_getReg_ne _ _ _ (by decide), hregPre .x18 (by decide), h18]
    have hs3_19 : s3.getReg .x19 = 32#64 := by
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
        BitVec.ofNat 64 (((raw.extractLsb' 21776 1024).toNat / 2 ^ (32 * i)) % 2 ^ 32) := by
      rw [hs4, SymState.toState_getMem]; simp only [usSymTLPost.res, memEval, Addr.eval, E.eval,
        hs3_9, BitVec.add_zero, ↓reduceIte, hs3_val]
    have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 (80 + 2722 + 4 * (i + 1)) := by
      rw [hs4, SymState.toState_getReg]; simp only [usSymTLPost.res, RegFile.get, E.eval, BinOp.eval, hs3_8,
        show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hs4_9 : s4.getReg .x9 = ADDR_TAIL + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [hs4, SymState.toState_getReg]; simp only [usSymTLPost.res, RegFile.get, E.eval, BinOp.eval, hs3_9]
      apply BitVec.eq_of_toNat_eq; simp only [ADDR_TAIL, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hcmp : (BitVec.ofNat 64 i + 1#64).ult 32#64 = decide (i + 1 < 32) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; rfl
    have hst04 : Steps verifyImage s 41 41 s4 :=
      Steps.of_eq (((hstPre.trans hstJal).trans hstLLB).trans hstPost)
        (by simp [usSymTLPre.res, usSymTLPost.res]) (by simp [usSymTLPre.res, usSymTLPost.res])
    cases m with
    | zero =>
      have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 22) := by
        rw [hs4, SymState.toState_pc]; simp only [usSymTLPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs3_18, hs3_19, hcmp, show ¬ (i + 1 < 32) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      refine ⟨s4, by simpa using hst04, hs4_pc,
        by rw [hs4_8]; exact congrArg (BitVec.ofNat 64) (by omega),
        by rw [hs4_9]; exact congrArg (ADDR_TAIL + BitVec.ofNat 64 ·) (by omega), ?_, hreg04, ?_⟩
      · intro k hk
        have hkeq : k.val = i := by omega
        rw [hkeq]; exact hs4_slot
      · exact hmem04.mono (fun a ha rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 256) (by simp); omega)
    | succ m' =>
      have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 14) := by
        rw [hs4, SymState.toState_pc]; simp only [usSymTLPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs3_18, hs3_19, hcmp, show i + 1 < 32 by omega, decide_true, ↓reduceIte]
        decide
      have hraw4 : readBuffer s4 80 SIG_BYTES = raw := by
        rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        have hb : s4.getByte (BitVec.ofNat 64 (80 + k)) = s.getByte (BitVec.ofNat 64 (80 + k)) :=
          hmem04.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_TAIL, BitVec.toNat_ofNat]; omega)
            (BitVec.ofNat 64 (80 + k)) (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng; left
              rw [bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
              simp only [ADDR_TAIL, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega)
        rw [hb]
      obtain ⟨t, hstT, htpc, ht8, ht9, htmem, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) s4 hs4_pc hraw4 hs4_8 hs4_9
          (by rw [hs4, SymState.toState_getReg]; simp only [usSymTLPost.res, RegFile.get, E.eval, BinOp.eval, hs3_18, bv_ofNat_add])
          (by rw [hregPost .x19 (by decide), hs3_19])
      refine ⟨t, Steps.of_eq (hst04.trans hstT) (by omega) (by omega), htpc, ht8, ht9, ?_,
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
          have h0 := ha (ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 256) (by simp); omega
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_TAIL.toNat + 8 * i, ADDR_TAIL.toNat + 256) (by simp); omega

private theorem us_q_inner_loop (loopIdx : Nat) (hcodeEq : (VF_CODE_unpack_sig.drop loopIdx).take 6 = usBlkQInner)
    (hidxBound : loopIdx + 6 ≤ 237) (baseIdx cnt : Nat) (hcnt : cnt ≤ 13) (hbase : baseIdx + cnt ≤ N_NODES) :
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
        (∀ k, k < rem →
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
      rw [← hcodeEq]; exact CodeAt.sub codeAt_VF_unpack_sig loopIdx 6 (by have : VF_CODE_unpack_sig.length = 237 := rfl; omega)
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
    have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (val / 19) := by
      rw [hs1, SymState.toState_getReg]; simp only [usSymQInner.res, RegFile.get, E.eval, BinOp.eval, h10, h7]
      exact rv64_divu_ofNat val 19 hval (by decide) (by decide)
    have hs1_18 : s1.getReg .x18 = ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + (j + 1))) := by
      rw [hs1, SymState.toState_getReg]; simp only [usSymQInner.res, RegFile.get, E.eval, BinOp.eval, h18]
      apply BitVec.eq_of_toNat_eq; simp only [ADDR_NARR, N_NODES, BitVec.toNat_add, BitVec.toNat_ofNat] at hbase ⊢; omega
    have hs1_slot : s1.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + j) + 16)) = BitVec.ofNat 64 (val % 19) := by
      rw [hs1, SymState.toState_getMem]; simp only [usSymQInner.res, memEval, Addr.eval, E.eval, BinOp.eval, h18, h10, h7]
      have ha : ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + j) + 16) = ADDR_NARR + BitVec.ofNat 64 (32 * (baseIdx + j)) + 16#64 := by
        apply BitVec.eq_of_toNat_eq; simp only [ADDR_NARR, N_NODES, BitVec.toNat_add, BitVec.toNat_ofNat] at hbase ⊢; omega
      rw [ha, if_pos rfl]
      exact rv64_remu_ofNat val 19 hval (by decide) (by decide)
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

private theorem us_q13_grp_loop (tailNat : Nat) (htail : tailNat < 2 ^ 1024) :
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
    -- [25..26]: `li a0, POW19_7`
    have hstPre := symRun_reloc usSymQ13Pre usIndepQ13Pre (usSub 25 2 usBlkQ13Pre rfl (by decide)) s hpc
      (by simp [Result.obligs, usSymQ13Pre.res, Oblig.all])
    set s1 := usSymQ13Pre.res.st.toState s (usSymQ13Pre.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 25)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 27) := by
      rw [hs1, SymState.toState_pc]; simp only [usSymQ13Pre.res, E.eval]; decide
    have hregPre : RegsPreserved [.x10] s s1 := SymState.regsPreserved (by decide) s _
    have hmemPre : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemNilQ13Pre s _
    -- [27]: `jal x1, divmod_u32` (`0xed5ff0ef`, simm = -300)
    have hfJal : fetch verifyImage s1 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 300)))) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig 27 0xed5ff0ef#32 rfl s1 hs1_pc]; rfl
    have hstJal := Steps.of_jal_ra hfJal
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 300))) with hs2
    have hs2_pc : s2.pc = 0x15ec#64 := by change s1.pc + _ = _; rw [hs1_pc]; decide
    have hs2_ra : s2.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 28) := by rw [hs2, jal_getReg_x1, hs1_pc]; decide
    obtain ⟨s3, hstDM, hs3_pc, hs3_10, hs3_tl, hregDM, hmemDM⟩ :=
      divmodU32_spec codeAt_VF_divmod_u32 s2 hs2_pc (tailNat / 19 ^ (7 * g)) (19 ^ 7)
        (lt_of_le_of_lt (Nat.div_le_self _ _) htail) (by decide) (by decide)
        (by rw [hs2, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
            simp only [usSymQ13Pre.res, RegFile.get, E.eval, BinOp.eval]; decide)
        (fun k => by rw [hs2, jal_getMem, hmemPre]; exact htl k)
    rw [hs2_ra] at hs3_pc
    have hs3_pc' : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 28) := by rw [hs3_pc]; decide
    -- [28..30]: `li t0, 0; li t1, 7; li t2, 19`
    have hstMid := symRun_reloc usSymQ13Mid usIndepQ13Mid (usSub 28 3 usBlkQ13Mid rfl (by decide)) s3 hs3_pc'
      (by simp [Result.obligs, usSymQ13Mid.res, Oblig.all])
    set s4 := usSymQ13Mid.res.st.toState s3 (usSymQ13Mid.res.pc.eval s3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)) with hs4
    have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 31) := by
      rw [hs4, SymState.toState_pc]; simp only [usSymQ13Mid.res, E.eval]; decide
    have hregMid : RegsPreserved [.x5, .x6, .x7] s3 s4 := SymState.regsPreserved (by decide) s3 _
    have hmemMid : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil usMemNilQ13Mid s3 _
    -- [31..36]: inner loop (`cnt = 7`)
    set grpVal := (tailNat / 19 ^ (7 * g)) % 19 ^ 7
    have hgrp_lt : grpVal < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    obtain ⟨s5, hstIn, hs5_pc, _, hs5_18, hs5_q, hregIn, hmemIn⟩ :=
      us_q_inner_loop 31 rfl (by decide) (7 * g) 7 (by decide) (by unfold N_NODES; omega)
        7 0 grpVal (by decide) (by decide) hgrp_lt s4 hs4_pc
        (by rw [hregMid .x10 (by decide), hs3_10])
        (by rw [hregMid .x18 (by decide), hregDM .x18 (by decide), hs2, jal_getReg_ne _ _ _ (by decide),
              hregPre .x18 (by decide), h18]; simp)
        (by rw [hs4, SymState.toState_getReg]; simp [usSymQ13Mid.res, RegFile.get, E.eval])
        (by rw [hs4, SymState.toState_getReg]; simp [usSymQ13Mid.res, RegFile.get, E.eval])
        (by rw [hs4, SymState.toState_getReg]; simp [usSymQ13Mid.res, RegFile.get, E.eval])
    -- [37..38]: `addi s0, s0, 1; bltu s0, s1, -52`
    have hstPost := symRun_reloc usSymQ13Post usIndepQ13Post (usSub 37 2 usBlkQ13Post rfl (by decide)) s5 hs5_pc
      (by simp [Result.obligs, usSymQ13Post.res, Oblig.all])
    set s6 := usSymQ13Post.res.st.toState s5 (usSymQ13Post.res.pc.eval s5 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 37)) - 0x1000#64)) with hs6
    have hregPost : RegsPreserved [.x8] s5 s6 := SymState.regsPreserved (by decide) s5 _
    have hmemPost : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil usMemNilQ13Post s5 _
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
      rw [hmemPost, hmemIn a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
        hmemMid, hmemDM a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
        hs2, jal_getMem, hmemPre]
    have hs6_tl : TailLimbsHold s6 (tailNat / 19 ^ (7 * (g + 1))) := fun k => by
      rw [hmemPost, hmemIn _ (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; left
        have := k.isLt; simp only [ADDR_TAIL, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega), hmemMid]
      have hdiv : tailNat / 19 ^ (7 * g) / 19 ^ 7 = tailNat / 19 ^ (7 * (g + 1)) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, show 7 * g + 7 = 7 * (g + 1) by omega]
      rw [← hdiv]; exact hs3_tl k
    have hs6_q : ∀ k, k < 7 →
        s6.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * (7 * g + k) + 16)) =
          BitVec.ofNat 64 ((tailNat / 19 ^ (7 * g + k)) % 19) := fun k hk => by
      rw [hmemPost]
      have h1 := hs5_q k hk
      simp only [Nat.add_zero] at h1; rw [h1]; congr 1
      have hpow : 19 ^ 7 = 19 ^ k * (19 * 19 ^ (7 - k - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      set X := tailNat / 19 ^ (7 * g)
      have hdiv : (X % 19 ^ 7) / 19 ^ k % 19 = (X / 19 ^ k) % 19 := by
        have hd := Nat.div_add_mod X (19 ^ 7)
        have hX : X = 19 ^ k * (19 * (19 ^ (7 - k - 1) * (X / 19 ^ 7))) + X % 19 ^ 7 := by
          have h1' : 19 ^ 7 * (X / 19 ^ 7) = 19 ^ k * (19 * (19 ^ (7 - k - 1) * (X / 19 ^ 7))) := by
            rw [hpow]; ring
          omega
        conv_rhs => rw [hX, Nat.mul_add_div (by positivity : 0 < 19 ^ k), Nat.mul_add_mod_self_left]
      rw [hdiv, Nat.div_div_eq_div_mul, ← pow_add]
    have hcmp : (BitVec.ofNat 64 g + 1#64).ult 25#64 = decide (g + 1 < 25) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; rfl
    have hst06 : Steps verifyImage s 313 547 s6 :=
      Steps.of_eq (((((hstPre.trans hstJal).trans hstDM).trans hstMid).trans hstIn).trans hstPost)
        (by simp [usSymQ13Pre.res, usSymQ13Mid.res, usSymQ13Post.res])
        (by simp [usSymQ13Pre.res, usSymQ13Mid.res, usSymQ13Post.res])
    cases m with
    | zero =>
      have hs6_pc : s6.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 39) := by
        rw [hs6, SymState.toState_pc]; simp only [usSymQ13Post.res, E.eval, BinOp.eval, CmpOp.eval,
          hs5_8, hs5_9, hcmp, show ¬ (g + 1 < 25) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      have hg12 : 7 * (g + 1) = 175 := by omega
      refine ⟨s6, by simpa using hst06, hs6_pc,
        by rw [hregPost .x18 (by decide), hs5_18, show 7 * g + 7 = 175 by omega],
        by simpa [hg12] using hs6_tl, ?_, hreg06, by simpa [hg12] using hmem06⟩
      · intro k hk1 hk2; have h1 := hs6_q (k - 7 * g) (by omega)
        simpa [show 7 * g + (k - 7 * g) = k by omega] using h1
    | succ m' =>
      have hs6_pc : s6.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 25) := by
        rw [hs6, SymState.toState_pc]; simp only [usSymQ13Post.res, E.eval, BinOp.eval, CmpOp.eval,
          hs5_8, hs5_9, hcmp, show g + 1 < 25 by omega, decide_true, ↓reduceIte]
        decide
      obtain ⟨t, hstT, htpc, ht18, httl, htq, hregT, hmemT⟩ :=
        ih (g + 1) (by omega) (by omega) s6 hs6_pc
          (by rw [hs6, SymState.toState_getReg]; simp only [usSymQ13Post.res, RegFile.get, E.eval, BinOp.eval, hs5_8, bv_ofNat_add])
          (by rw [hregPost .x9 (by decide), hs5_9])
          (by rw [hregPost .x18 (by decide), hs5_18]; exact congrArg (ADDR_NARR + BitVec.ofNat 64 ·) (by omega))
          hs6_tl
      refine ⟨t, Steps.of_eq (hst06.trans hstT) (by omega) (by omega), htpc, ht18, httl, ?_,
        hreg06.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk1 hk2
        by_cases hhi : 7 * (g + 1) ≤ k
        · exact htq k hhi hk2
        · rw [hmemT _ (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl
            · right; simp only [ADDR_TAIL, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            · left; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
          have h1 := hs6_q (k - 7 * g) (by omega)
          simpa [show 7 * g + (k - 7 * g) = k by omega] using h1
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

/-- `validTail` in the n2851 tail: `top = tail / 19^177 / CTR_PROD / RANK_PROD < 2^135`. -/
private theorem tailNat_lt_limit_iff (tailNat : Nat) :
    tailNat / 19 ^ N_QUINTS / CTR_PROD / RANK_PROD < 2 ^ 135 ↔ tailNat < TAIL_LIMIT := by
  have hlim : TAIL_LIMIT = 2 ^ 135 * (19 ^ N_QUINTS * CTR_PROD * RANK_PROD) := by unfold TAIL_LIMIT TOP_BITS; ring
  rw [hlim, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
    Nat.div_lt_iff_lt_mul (Nat.mul_pos (by positivity) (Nat.mul_pos (by decide) (by decide)) :
      0 < 19 ^ N_QUINTS * (CTR_PROD * RANK_PROD)), Nat.mul_assoc (19 ^ N_QUINTS)]

/-! ### n2851 `mix_unpack`: counter caps, rank digits, `top < 2^135` check, remMid + salt write -/

private theorem htCtrCap_le_pow24' (l : Fin 4) : htCtrCap l ≤ 2 ^ 24 := by fin_cases l <;> decide

private theorem capN_lt_pow32 (k : Nat) : capN k < 2 ^ 32 := by
  unfold capN; split
  · exact lt_of_le_of_lt (htCtrCap_le_pow24' _) (by decide)
  · decide

private theorem mu_succ_add_neg1 (n : Nat) :
    BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 n := by
  rw [show BitVec.ofNat 64 (n + 1) = BitVec.ofNat 64 n + 1#64 from (bv_ofNat_add n 1).symm,
    BitVec.add_assoc, show (1#64 : Word) + 0xffffffffffffffff#64 = 0#64 from rfl, BitVec.add_zero]

private theorem us_mu_stepA (top : Nat) (htop : top < 2 ^ 1024) (k : Nat) (hk4 : k < 4)
    (s : MachineState) (hpc : s.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 5)) (hro : RodataAt s)
    (h9 : s.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * k))
    (htl : TailLimbsHold s (top / capProd k)) :
    ∃ st cyc s2,
      st ≤ 273 ∧ cyc ≤ 471 ∧
      Steps verifyImage s st cyc s2 ∧
      s2.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 7) ∧
      s2.getReg .x10 = BitVec.ofNat 64 (top / capProd k % capN k) ∧
      TailLimbsHold s2 (top / capProd (k + 1)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x28, .x29, .x30] s s2 ∧
      MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256)] s s2 := by
    -- `[5]`: `ld a0, 104(s1)` (`HT_PARAMS[k].ctrCap`)
    have hoblLd : muSymLd.res.obligs s := by
      simp only [Result.obligs, muSymLd.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9]
      apply accessValid_of_nat <;> (simp only [DATA_BASE, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hstLd := symRun_reloc muSymLd muIndepLd (muSub 5 1 muBlkLd rfl (by decide)) s hpc hoblLd
    set s1 := muSymLd.res.st.toState s (muSymLd.res.pc.eval s + ((VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 5)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 6) := by
      rw [hs1, SymState.toState_pc]; simp only [muSymLd.res, E.eval]; decide
    have hregLd : RegsPreserved [.x10] s s1 := SymState.regsPreserved (by decide) s _
    have hmemLd : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil muMemNilLd s _
    have haddr : DATA_BASE + BitVec.ofNat 64 (128 * k) + 104#64 =
        DATA_BASE + BitVec.ofNat 64 (128 * (⟨k, hk4⟩ : Fin 4).val + 8 * (⟨13, by decide⟩ : Fin 16).val) := by
      apply BitVec.eq_of_toNat_eq; simp only [DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hcap : capN k = htCtrCap ⟨k, hk4⟩ := capN_fin ⟨k, hk4⟩
    have hget : ∀ a : Word,
        a = DATA_BASE + BitVec.ofNat 64 (128 * (⟨k, hk4⟩ : Fin 4).val + 8 * (⟨13, by decide⟩ : Fin 16).val) →
        s.getMem a = BitVec.ofNat 64 (capN k) := fun a ha => by
      rw [ha, hro.htParam ⟨k, hk4⟩ ⟨13, by decide⟩]; exact congrArg (BitVec.ofNat 64) hcap.symm
    have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (capN k) := by
      rw [hs1, SymState.toState_getReg]
      simp only [muSymLd.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h9]
      rw [hget]
      exact haddr
    -- `[6]`: `jal ra, divmod_u32` (`0xd91fe0ef`, simm = -4720)
    have hfJal : fetch verifyImage s1 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 3340)))) := by
      rw [CodeAt.fetch_at codeAt_VF_mix_unpack 6 0xaf4ff0ef#32 rfl s1 hs1_pc]; rfl
    have hstJal := Steps.of_jal_ra hfJal
    set s1b := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 3340))) with hs1b
    have hs1b_pc : s1b.pc = 0x15ec#64 := by change s1.pc + _ = _; rw [hs1_pc]; decide
    have hs1b_ra : s1b.getReg .x1 = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 7) := by
      rw [hs1b, jal_getReg_x1, hs1_pc]; decide
    obtain ⟨s2, hstDM, hs2_pc, hs2_10, hs2_tl, hregDM, hmemDM⟩ :=
      divmodU32_spec codeAt_VF_divmod_u32 s1b hs1b_pc (top / capProd k) (capN k)
        (lt_of_le_of_lt (Nat.div_le_self _ _) htop) (capN_pos k) (capN_lt_pow32 k)
        (by rw [hs1b, jal_getReg_ne _ _ _ (by decide), hs1_10])
        (fun i => by rw [hs1b, jal_getMem, hmemLd]; exact htl i)
    rw [hs1b_ra] at hs2_pc
    have hs2_pc' : s2.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 7) := by rw [hs2_pc]; decide
    rw [div_capProd_succ] at hs2_tl
    refine ⟨_, _, s2, ?_, ?_, (hstLd.trans hstJal).trans hstDM, hs2_pc', hs2_10, hs2_tl, ?_, ?_⟩
    · simp only [muSymLd.res]; omega
    · simp only [muSymLd.res]; omega
    · intro r hr
      have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      rw [hregDM r (fun hm => hr (reg_mem_of_subset rfl hm)), hs1b, jal_getReg_ne _ _ _ hr1,
        hregLd r (fun hm => hr (reg_mem_of_subset rfl hm))]
    · intro a ha
      rw [hmemDM a ha, hs1b, jal_getMem, hmemLd]

private theorem us_mu_step (top : Nat) (htop : top < 2 ^ 1024) (k r : Nat) (hk4 : k < 4) (hr : r < 4)
    (s : MachineState) (hpc : s.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 5)) (hro : RodataAt s)
    (h9 : s.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * k))
    (h18 : s.getReg .x18 = ADDR_CTRS + BitVec.ofNat 64 (8 * k))
    (h19 : s.getReg .x19 = BitVec.ofNat 64 (r + 1))
    (htl : TailLimbsHold s (top / capProd k)) :
    ∃ st cyc t,
      st ≤ 278 ∧ cyc ≤ 476 ∧
      Steps verifyImage s st cyc t ∧
      t.pc = (if r = 0 then VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 12)
              else VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 5)) ∧
      RodataAt t ∧
      TailLimbsHold t (top / capProd (k + 1)) ∧
      t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 (top / capProd k % capN k) ∧
      t.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * (k + 1)) ∧
      t.getReg .x18 = ADDR_CTRS + BitVec.ofNat 64 (8 * (k + 1)) ∧
      t.getReg .x19 = BitVec.ofNat 64 r ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x18, .x19, .x28, .x29, .x30] s t ∧
      MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256),
                    (ADDR_CTRS.toNat + 8 * k, ADDR_CTRS.toNat + 8 * (k + 1))] s t := by
    obtain ⟨stA, cycA, s2, hstA_le, hcycA_le, hstA, hs2_pc', hs2_10, hs2_tl, hregA, hmemA⟩ :=
      us_mu_stepA top htop k hk4 s hpc hro h9 htl
    have hs2_9 : s2.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * k) := by rw [hregA .x9 (by decide), h9]
    have hs2_18 : s2.getReg .x18 = ADDR_CTRS + BitVec.ofNat 64 (8 * k) := by rw [hregA .x18 (by decide), h18]
    have hs2_19 : s2.getReg .x19 = BitVec.ofNat 64 (r + 1) := by rw [hregA .x19 (by decide), h19]
    -- `[7..11]`: `sd a0, 0(s2)`; `s1 += 128`; `s2 += 8`; `s3 -= 1`; `bne s3, zero, mu_loop`
    have hoblPost : muSymPost.res.obligs s2 := by
      simp only [Result.obligs, muSymPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_18, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_CTRS, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hstPost := symRun_reloc muSymPost muIndepPost (muSub 7 5 muBlkPost rfl (by decide)) s2 hs2_pc' hoblPost
    set s3 := muSymPost.res.st.toState s2 (muSymPost.res.pc.eval s2 + ((VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 7)) - 0x1000#64)) with hs3
    have hregPost : RegsPreserved [.x9, .x18, .x19] s2 s3 := SymState.regsPreserved (by decide) s2 _
    have hmemPost : MemEqOutside [(ADDR_CTRS.toNat + 8 * k, ADDR_CTRS.toNat + 8 * (k + 1))] s2 s3 := by
      rw [hs3]; apply SymState.memEqOutside s2 _
      intro kv hkv a ha
      have h0 := ha (ADDR_CTRS.toNat + 8 * k, ADDR_CTRS.toNat + 8 * (k + 1)) (by simp)
      simp only [muSymPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, hs2_18, BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_CTRS, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hs3_slot : s3.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * k)) =
        BitVec.ofNat 64 (top / capProd k % capN k) := by
      rw [hs3, SymState.toState_getMem]
      simp only [muSymPost.res, memEval, Addr.eval, E.eval, hs2_18, BitVec.add_zero, ↓reduceIte, hs2_10]
    have hs3_9 : s3.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * (k + 1)) := by
      rw [hs3, SymState.toState_getReg]; simp only [muSymPost.res, RegFile.get, E.eval, BinOp.eval, hs2_9]
      apply BitVec.eq_of_toNat_eq; simp only [DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hs3_18 : s3.getReg .x18 = ADDR_CTRS + BitVec.ofNat 64 (8 * (k + 1)) := by
      rw [hs3, SymState.toState_getReg]; simp only [muSymPost.res, RegFile.get, E.eval, BinOp.eval, hs2_18]
      apply BitVec.eq_of_toNat_eq; simp only [ADDR_CTRS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hs3_19 : s3.getReg .x19 = BitVec.ofNat 64 r := by
      rw [hs3, SymState.toState_getReg]; simp only [muSymPost.res, RegFile.get, E.eval, BinOp.eval, hs2_19]
      exact mu_succ_add_neg1 r
    have hro3 : RodataAt s3 := hro.of_getMem_eq (fun a ha => by
      rw [hmemPost a (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; right
            simp only [ADDR_CTRS, RODATA_LO, BitVec.toNat_ofNat] at ha ⊢; omega),
        hmemA a (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; right
            simp only [ADDR_TAIL, RODATA_LO, BitVec.toNat_ofNat] at ha ⊢; omega)])
    have htl3 : TailLimbsHold s3 (top / capProd (k + 1)) := fun i => by
      rw [hmemPost _ (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; right
        have := i.isLt; simp only [ADDR_CTRS, ADDR_TAIL, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
      exact hs2_tl i
    have hreg03 : RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x18, .x19, .x28, .x29, .x30] s s3 :=
      hregA.trans hregPost (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm)
    have hmem03 : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256),
        (ADDR_CTRS.toNat + 8 * k, ADDR_CTRS.toNat + 8 * (k + 1))] s s3 := fun a ha => by
      have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256) (by simp)
      have h1 := ha (ADDR_CTRS.toNat + 8 * k, ADDR_CTRS.toNat + 8 * (k + 1)) (by simp)
      rw [hmemPost a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1),
        hmemA a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0)]
    have hs3_pc : s3.pc = (if r = 0 then VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 12)
        else VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 5)) := by
      rw [hs3, SymState.toState_pc]
      simp only [muSymPost.res, E.eval, BinOp.eval, CmpOp.eval, hs2_19, mu_succ_add_neg1]
      by_cases hr0 : r = 0
      · subst hr0; decide
      · have hne : (BitVec.ofNat 64 r != 0#64) = true := bne_iff_ne.mpr (fun h => hr0 (by
          have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact this))
        simp only [hne, ↓reduceIte, if_neg hr0]
        decide
    exact ⟨_, _, s3, by simp only [muSymPost.res]; omega, by simp only [muSymPost.res]; omega,
      hstA.trans hstPost, hs3_pc, hro3, htl3, hs3_slot, hs3_9, hs3_18, hs3_19,
      hreg03, hmem03⟩

private theorem us_mu_loop (top : Nat) (htop : top < 2 ^ 1024) :
    ∀ (rem k : Nat) (_hk : k + rem = 4) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 5) →
      RodataAt s →
      s.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * k) →
      s.getReg .x18 = ADDR_CTRS + BitVec.ofNat 64 (8 * k) →
      s.getReg .x19 = BitVec.ofNat 64 rem →
      TailLimbsHold s (top / capProd k) →
      ∃ st cyc t,
        st ≤ 278 * rem ∧ cyc ≤ 476 * rem ∧
        Steps verifyImage s st cyc t ∧
        t.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 12) ∧
        RodataAt t ∧
        TailLimbsHold t (top / capProd 4) ∧
        (∀ i : Nat, k ≤ i → i < 4 → t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * i)) =
            BitVec.ofNat 64 (top / capProd i % capN i)) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x18, .x19, .x28, .x29, .x30] s t ∧
        MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256),
                      (ADDR_CTRS.toNat + 8 * k, ADDR_CTRS.toNat + 32)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro k hk _ s hpc hro h9 h18 h19 htl
    obtain ⟨st1, cyc1, s3, hst1_le, hcyc1_le, hst03, hs3_pc, hro3, htl3, hs3_slot, hs3_9, hs3_18, hs3_19,
      hreg03, hmem03⟩ := us_mu_step top htop k m (by omega) (by omega) s hpc hro h9 h18 h19 htl
    cases m with
    | zero =>
      have hk3 : k + 1 = 4 := by omega
      rw [if_pos rfl] at hs3_pc
      refine ⟨_, _, s3, by omega, by omega, hst03, hs3_pc, hro3, by rw [← hk3]; exact htl3, ?_, hreg03, ?_⟩
      · intro i hi hi4
        have hieq : i = k := by omega
        subst hieq; exact hs3_slot
      · exact hmem03.mono (fun a ha rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl
          · exact ha _ (by simp)
          · have h1 := ha (ADDR_CTRS.toNat + 8 * k, ADDR_CTRS.toNat + 32) (by simp); omega)
    | succ m' =>
      rw [if_neg (by omega)] at hs3_pc
      obtain ⟨st', cyc', t, hst'_le, hcyc'_le, hstT, htpc, hroT, htlT, hslotT, hregT, hmemT⟩ :=
        ih (k + 1) (by omega) (by omega) s3 hs3_pc hro3 hs3_9 hs3_18 hs3_19 htl3
      refine ⟨_, _, t, by omega, by omega, hst03.trans hstT, htpc, hroT, htlT, ?_,
        hreg03.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro i hi hi4
        by_cases hgt : k + 1 ≤ i
        · exact hslotT i hgt hi4
        · have hieq : i = k := by omega
          subst hieq
          rw [hmemT _ (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl
            · left; simp [ADDR_TAIL, ADDR_CTRS, BitVec.toNat_add]; omega
            · left; simp [ADDR_CTRS, BitVec.toNat_add]; omega)]
          exact hs3_slot
      · refine (hmem03.mono ?_).trans (hmemT.mono ?_)
        · intro a ha rng hrng
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl
          · exact ha _ (by simp)
          · have h1 := ha (ADDR_CTRS.toNat + 8 * k, ADDR_CTRS.toNat + 32) (by simp); omega
        · intro a ha rng hrng
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl
          · exact ha _ (by simp)
          · have h1 := ha (ADDR_CTRS.toNat + 8 * k, ADDR_CTRS.toNat + 32) (by simp); omega

private theorem us_mu_or_loop (N : Nat) :
    ∀ (rem i : Nat) (_hi : i + rem = 32) (_hpos : 0 < rem) (acc : Word) (s : MachineState),
      s.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 42) →
      s.getReg .x5 = ADDR_TAIL + BitVec.ofNat 64 (8 * i) →
      s.getReg .x6 = ADDR_TAIL + 256#64 →
      s.getReg .x7 = acc →
      TailLimbsHold s N →
      ∃ t,
        Steps verifyImage s (4 * rem) (4 * rem) t ∧
        t.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 46) ∧
        (t.getReg .x7 = 0#64 ↔ (acc = 0#64 ∧ ∀ k : Fin 32, i ≤ k.val → (N / 2 ^ (32 * k.val)) % 2 ^ 32 = 0)) ∧
        RegsPreserved [.x5, .x7, .x28] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ acc s hpc h5 h6 h7 htl
    have hi_lt : i < 32 := by omega
    have hobl : muSymOr.res.obligs s := by
      simp only [Result.obligs, muSymOr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_TAIL, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst := symRun_reloc muSymOr muIndepOr (muSub 42 4 muBlkOr rfl (by decide)) s hpc hobl
    set s1 := muSymOr.res.st.toState s (muSymOr.res.pc.eval s + ((VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 42)) - 0x1000#64)) with hs1
    have hreg : RegsPreserved [.x5, .x7, .x28] s s1 := SymState.regsPreserved (by decide) s _
    have hmem : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil muMemNilOr s _
    set limb := (N / 2 ^ (32 * i)) % 2 ^ 32
    have hlimb_lt : limb < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    have hs1_7 : s1.getReg .x7 = acc ||| BitVec.ofNat 64 limb := by
      rw [hs1, SymState.toState_getReg]; simp only [muSymOr.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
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
    have hcmp : (ADDR_TAIL + BitVec.ofNat 64 (8 * i) + 8#64).ult (ADDR_TAIL + 256#64) = decide (i + 1 < 32) := by
      rw [hptr_next, bv_ult_eq]; simp only [ADDR_TAIL, BitVec.toNat_add, BitVec.toNat_ofNat]
      by_cases hlt : i + 1 < 32 <;> (simp [hlt]; omega)
    cases m with
    | zero =>
      have hs1_pc : s1.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 46) := by
        rw [hs1, SymState.toState_pc]; simp only [muSymOr.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show ¬ (i + 1 < 32) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      refine ⟨s1, Steps.of_eq hst (by simp [muSymOr.res]) (by simp [muSymOr.res]), hs1_pc, ?_, hreg, hmem⟩
      rw [hs1_7, hor0]; constructor
      · rintro ⟨ha, hl⟩; refine ⟨ha, fun k hk => ?_⟩
        have hkeq : k.val = i := by omega
        rw [hkeq]; exact hl
      · rintro ⟨ha, hall⟩; exact ⟨ha, hall ⟨i, hi_lt⟩ le_rfl⟩
    | succ m' =>
      have hs1_pc : s1.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 42) := by
        rw [hs1, SymState.toState_pc]; simp only [muSymOr.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show i + 1 < 32 by omega, decide_true, ↓reduceIte]
        decide
      obtain ⟨t, hstT, htpc, ht7, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) (by omega) (acc ||| BitVec.ofNat 64 limb) s1 hs1_pc
          (by rw [hs1, SymState.toState_getReg]; simp only [muSymOr.res, RegFile.get, E.eval, BinOp.eval, h5, hptr_next])
          (by rw [hreg .x6 (by decide), h6]) hs1_7 (fun k => by rw [hmem]; exact htl k)
      refine ⟨t, Steps.of_eq (hst.trans hstT) (by simp [muSymOr.res]; omega) (by simp [muSymOr.res]; omega),
        htpc, ?_, hreg.trans hregT (fun _ h => h) (fun _ h => h), fun a => (hmemT a).trans (hmem a)⟩
      rw [ht7, hor0]; constructor
      · rintro ⟨⟨ha, hl⟩, hall⟩; refine ⟨ha, fun k hk => ?_⟩
        by_cases hgt : i + 1 ≤ k.val
        · exact hall k hgt
        · have hkeq : k.val = i := by omega
          rw [hkeq]; exact hl
      · rintro ⟨ha, hall⟩; exact ⟨⟨ha, hall ⟨i, hi_lt⟩ le_rfl⟩, fun k hk => hall k (by omega)⟩

private theorem us_md0 (U : Nat) (hU : U < 2 ^ 1024) (s : MachineState)
    (hpc : s.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 12)) (htl : TailLimbsHold s (U / rankProd 0)) :
    ∃ t,
      Steps verifyImage s 269 461 t ∧
      t.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 18) ∧
      TailLimbsHold t (U / rankProd 1) ∧
      t.getMem (ADDR_DSCR + BitVec.ofNat 64 (8 * 0)) = BitVec.ofNat 64 (U / rankProd 0 % rankN 0) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x28, .x29, .x30] s t ∧
      MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256),
                    (ADDR_DSCR.toNat + 8 * 0, ADDR_DSCR.toNat + 8 * 1)] s t := by
  -- `[12..13]`: `a0 = M_0`
  have hstM := symRun_reloc mdSymM0 mdIndepM0 (muSub 12 2 mdBlkM0 rfl (by decide)) s hpc
    (by simp [Result.obligs, mdSymM0.res, Oblig.all])
  set s1 := mdSymM0.res.st.toState s (mdSymM0.res.pc.eval s + ((VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 12)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 14) := by
    rw [hs1, SymState.toState_pc]; simp only [mdSymM0.res, E.eval]; decide
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (rankN 0) := by
    rw [hs1, SymState.toState_getReg]; simp only [mdSymM0.res, RegFile.get, E.eval, BinOp.eval]; decide
  have hregM : RegsPreserved [.x10] s s1 := SymState.regsPreserved (by decide) s _
  have hmemM : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil mdMemNilM0 s _
  -- `[14]`: `jal ra, divmod_u32` (`0xd71fe0ef`, simm = -4752)
  have hfJal : fetch verifyImage s1 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 3372)))) := by
    rw [CodeAt.fetch_at codeAt_VF_mix_unpack 14 0xad4ff0ef#32 rfl s1 hs1_pc]; rfl
  have hstJal := Steps.of_jal_ra hfJal
  set s1b := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 3372))) with hs1b
  have hs1b_pc : s1b.pc = 0x15ec#64 := by change s1.pc + _ = _; rw [hs1_pc]; decide
  have hs1b_ra : s1b.getReg .x1 = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 15) := by
    rw [hs1b, jal_getReg_x1, hs1_pc]; decide
  obtain ⟨s2, hstDM, hs2_pc, hs2_10, hs2_tl, hregDM, hmemDM⟩ :=
    divmodU32_spec codeAt_VF_divmod_u32 s1b hs1b_pc (U / rankProd 0) (rankN 0)
      (lt_of_le_of_lt (Nat.div_le_self _ _) hU) (rankN_pos 0) (by decide)
      (by rw [hs1b, jal_getReg_ne _ _ _ (by decide), hs1_10])
      (fun i => by rw [hs1b, jal_getMem, hmemM]; exact htl i)
  rw [hs1b_ra] at hs2_pc
  have hs2_pc' : s2.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 15) := by rw [hs2_pc]; decide
  rw [div_rankProd_succ] at hs2_tl
  -- `[15..17]`: `t0 = ADDR_DSCR + 0`; `sd a0, 0(t0)`
  have hstS := symRun_reloc mdSymS0 mdIndepS0 (muSub 15 3 mdBlkS0 rfl (by decide)) s2 hs2_pc'
    (by simp only [Result.obligs, mdSymS0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval] <;> decide)
  set t := mdSymS0.res.st.toState s2 (mdSymS0.res.pc.eval s2 + ((VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 15)) - 0x1000#64)) with ht
  have hregS : RegsPreserved [.x5] s2 t := SymState.regsPreserved (by decide) s2 _
  have hmemS : MemEqOutside [(ADDR_DSCR.toNat + 8 * 0, ADDR_DSCR.toNat + 8 * 1)] s2 t := by
    rw [ht]; apply SymState.memEqOutside s2 _
    intro kv hkv a ha
    have h0 := ha (ADDR_DSCR.toNat + 8 * 0, ADDR_DSCR.toNat + 8 * 1) (by simp)
    simp only [mdSymS0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, BinOp.eval] at heq
    have := congrArg BitVec.toNat heq; simp only [ADDR_DSCR, BitVec.toNat_ofNat] at h0 this; omega
  refine ⟨t, Steps.of_eq (((hstM.trans hstJal).trans hstDM).trans hstS)
      (by simp [mdSymM0.res, mdSymS0.res]) (by simp [mdSymM0.res, mdSymS0.res]),
    by rw [ht, SymState.toState_pc]; simp only [mdSymS0.res, E.eval]; decide,
    fun i => by
      rw [hmemS _ (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; right
        simp only [ADDR_TAIL, ADDR_DSCR, BitVec.toNat_add, BitVec.toNat_ofNat]; have := i.isLt; omega)]
      exact hs2_tl i,
    ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_getMem, show (ADDR_DSCR + BitVec.ofNat 64 (8 * 0) : Word) = 0x10e0#64 by decide]
    simp only [mdSymS0.res, memEval, Addr.eval, E.eval, BinOp.eval, hs2_10]
    simp
  · intro r hr
    have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    rw [hregS r (fun hm => hr (reg_mem_of_subset rfl hm)), hregDM r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hs1b, jal_getReg_ne _ _ _ hr1, hregM r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a ha
    have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256) (by simp)
    have h1 := ha (ADDR_DSCR.toNat + 8 * 0, ADDR_DSCR.toNat + 8 * 1) (by simp)
    rw [hmemS a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1),
      hmemDM a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0),
      hs1b, jal_getMem, hmemM]

private theorem us_md1 (U : Nat) (hU : U < 2 ^ 1024) (s : MachineState)
    (hpc : s.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 18)) (htl : TailLimbsHold s (U / rankProd 1)) :
    ∃ t,
      Steps verifyImage s 269 461 t ∧
      t.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 24) ∧
      TailLimbsHold t (U / rankProd 2) ∧
      t.getMem (ADDR_DSCR + BitVec.ofNat 64 (8 * 1)) = BitVec.ofNat 64 (U / rankProd 1 % rankN 1) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x28, .x29, .x30] s t ∧
      MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256),
                    (ADDR_DSCR.toNat + 8 * 1, ADDR_DSCR.toNat + 8 * 2)] s t := by
  -- `[18..19]`: `a0 = M_1`
  have hstM := symRun_reloc mdSymM1 mdIndepM1 (muSub 18 2 mdBlkM1 rfl (by decide)) s hpc
    (by simp [Result.obligs, mdSymM1.res, Oblig.all])
  set s1 := mdSymM1.res.st.toState s (mdSymM1.res.pc.eval s + ((VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 18)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 20) := by
    rw [hs1, SymState.toState_pc]; simp only [mdSymM1.res, E.eval]; decide
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (rankN 1) := by
    rw [hs1, SymState.toState_getReg]; simp only [mdSymM1.res, RegFile.get, E.eval, BinOp.eval]; decide
  have hregM : RegsPreserved [.x10] s s1 := SymState.regsPreserved (by decide) s _
  have hmemM : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil mdMemNilM1 s _
  -- `[20]`: `jal ra, divmod_u32` (`0xd59fe0ef`, simm = -4776)
  have hfJal : fetch verifyImage s1 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 3396)))) := by
    rw [CodeAt.fetch_at codeAt_VF_mix_unpack 20 0xabcff0ef#32 rfl s1 hs1_pc]; rfl
  have hstJal := Steps.of_jal_ra hfJal
  set s1b := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 3396))) with hs1b
  have hs1b_pc : s1b.pc = 0x15ec#64 := by change s1.pc + _ = _; rw [hs1_pc]; decide
  have hs1b_ra : s1b.getReg .x1 = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 21) := by
    rw [hs1b, jal_getReg_x1, hs1_pc]; decide
  obtain ⟨s2, hstDM, hs2_pc, hs2_10, hs2_tl, hregDM, hmemDM⟩ :=
    divmodU32_spec codeAt_VF_divmod_u32 s1b hs1b_pc (U / rankProd 1) (rankN 1)
      (lt_of_le_of_lt (Nat.div_le_self _ _) hU) (rankN_pos 1) (by decide)
      (by rw [hs1b, jal_getReg_ne _ _ _ (by decide), hs1_10])
      (fun i => by rw [hs1b, jal_getMem, hmemM]; exact htl i)
  rw [hs1b_ra] at hs2_pc
  have hs2_pc' : s2.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 21) := by rw [hs2_pc]; decide
  rw [div_rankProd_succ] at hs2_tl
  -- `[21..23]`: `t0 = ADDR_DSCR + 8`; `sd a0, 0(t0)`
  have hstS := symRun_reloc mdSymS1 mdIndepS1 (muSub 21 3 mdBlkS1 rfl (by decide)) s2 hs2_pc'
    (by simp only [Result.obligs, mdSymS1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval] <;> decide)
  set t := mdSymS1.res.st.toState s2 (mdSymS1.res.pc.eval s2 + ((VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 21)) - 0x1000#64)) with ht
  have hregS : RegsPreserved [.x5] s2 t := SymState.regsPreserved (by decide) s2 _
  have hmemS : MemEqOutside [(ADDR_DSCR.toNat + 8 * 1, ADDR_DSCR.toNat + 8 * 2)] s2 t := by
    rw [ht]; apply SymState.memEqOutside s2 _
    intro kv hkv a ha
    have h0 := ha (ADDR_DSCR.toNat + 8 * 1, ADDR_DSCR.toNat + 8 * 2) (by simp)
    simp only [mdSymS1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, BinOp.eval] at heq
    have := congrArg BitVec.toNat heq; simp only [ADDR_DSCR, BitVec.toNat_ofNat] at h0 this; omega
  refine ⟨t, Steps.of_eq (((hstM.trans hstJal).trans hstDM).trans hstS)
      (by simp [mdSymM1.res, mdSymS1.res]) (by simp [mdSymM1.res, mdSymS1.res]),
    by rw [ht, SymState.toState_pc]; simp only [mdSymS1.res, E.eval]; decide,
    fun i => by
      rw [hmemS _ (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; right
        simp only [ADDR_TAIL, ADDR_DSCR, BitVec.toNat_add, BitVec.toNat_ofNat]; have := i.isLt; omega)]
      exact hs2_tl i,
    ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_getMem, show (ADDR_DSCR + BitVec.ofNat 64 (8 * 1) : Word) = 0x10e8#64 by decide]
    simp only [mdSymS1.res, memEval, Addr.eval, E.eval, BinOp.eval, hs2_10]
    simp
  · intro r hr
    have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    rw [hregS r (fun hm => hr (reg_mem_of_subset rfl hm)), hregDM r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hs1b, jal_getReg_ne _ _ _ hr1, hregM r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a ha
    have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256) (by simp)
    have h1 := ha (ADDR_DSCR.toNat + 8 * 1, ADDR_DSCR.toNat + 8 * 2) (by simp)
    rw [hmemS a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1),
      hmemDM a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0),
      hs1b, jal_getMem, hmemM]

private theorem us_md2 (U : Nat) (hU : U < 2 ^ 1024) (s : MachineState)
    (hpc : s.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 24)) (htl : TailLimbsHold s (U / rankProd 2)) :
    ∃ t,
      Steps verifyImage s 269 461 t ∧
      t.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 30) ∧
      TailLimbsHold t (U / rankProd 3) ∧
      t.getMem (ADDR_DSCR + BitVec.ofNat 64 (8 * 2)) = BitVec.ofNat 64 (U / rankProd 2 % rankN 2) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x28, .x29, .x30] s t ∧
      MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256),
                    (ADDR_DSCR.toNat + 8 * 2, ADDR_DSCR.toNat + 8 * 3)] s t := by
  -- `[24..25]`: `a0 = M_2`
  have hstM := symRun_reloc mdSymM2 mdIndepM2 (muSub 24 2 mdBlkM2 rfl (by decide)) s hpc
    (by simp [Result.obligs, mdSymM2.res, Oblig.all])
  set s1 := mdSymM2.res.st.toState s (mdSymM2.res.pc.eval s + ((VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 24)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 26) := by
    rw [hs1, SymState.toState_pc]; simp only [mdSymM2.res, E.eval]; decide
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (rankN 2) := by
    rw [hs1, SymState.toState_getReg]; simp only [mdSymM2.res, RegFile.get, E.eval, BinOp.eval]; decide
  have hregM : RegsPreserved [.x10] s s1 := SymState.regsPreserved (by decide) s _
  have hmemM : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil mdMemNilM2 s _
  -- `[26]`: `jal ra, divmod_u32` (`0xd41fe0ef`, simm = -4800)
  have hfJal : fetch verifyImage s1 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 3420)))) := by
    rw [CodeAt.fetch_at codeAt_VF_mix_unpack 26 0xaa4ff0ef#32 rfl s1 hs1_pc]; rfl
  have hstJal := Steps.of_jal_ra hfJal
  set s1b := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 3420))) with hs1b
  have hs1b_pc : s1b.pc = 0x15ec#64 := by change s1.pc + _ = _; rw [hs1_pc]; decide
  have hs1b_ra : s1b.getReg .x1 = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 27) := by
    rw [hs1b, jal_getReg_x1, hs1_pc]; decide
  obtain ⟨s2, hstDM, hs2_pc, hs2_10, hs2_tl, hregDM, hmemDM⟩ :=
    divmodU32_spec codeAt_VF_divmod_u32 s1b hs1b_pc (U / rankProd 2) (rankN 2)
      (lt_of_le_of_lt (Nat.div_le_self _ _) hU) (rankN_pos 2) (by decide)
      (by rw [hs1b, jal_getReg_ne _ _ _ (by decide), hs1_10])
      (fun i => by rw [hs1b, jal_getMem, hmemM]; exact htl i)
  rw [hs1b_ra] at hs2_pc
  have hs2_pc' : s2.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 27) := by rw [hs2_pc]; decide
  rw [div_rankProd_succ] at hs2_tl
  -- `[27..29]`: `t0 = ADDR_DSCR + 16`; `sd a0, 0(t0)`
  have hstS := symRun_reloc mdSymS2 mdIndepS2 (muSub 27 3 mdBlkS2 rfl (by decide)) s2 hs2_pc'
    (by simp only [Result.obligs, mdSymS2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval] <;> decide)
  set t := mdSymS2.res.st.toState s2 (mdSymS2.res.pc.eval s2 + ((VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 27)) - 0x1000#64)) with ht
  have hregS : RegsPreserved [.x5] s2 t := SymState.regsPreserved (by decide) s2 _
  have hmemS : MemEqOutside [(ADDR_DSCR.toNat + 8 * 2, ADDR_DSCR.toNat + 8 * 3)] s2 t := by
    rw [ht]; apply SymState.memEqOutside s2 _
    intro kv hkv a ha
    have h0 := ha (ADDR_DSCR.toNat + 8 * 2, ADDR_DSCR.toNat + 8 * 3) (by simp)
    simp only [mdSymS2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, BinOp.eval] at heq
    have := congrArg BitVec.toNat heq; simp only [ADDR_DSCR, BitVec.toNat_ofNat] at h0 this; omega
  refine ⟨t, Steps.of_eq (((hstM.trans hstJal).trans hstDM).trans hstS)
      (by simp [mdSymM2.res, mdSymS2.res]) (by simp [mdSymM2.res, mdSymS2.res]),
    by rw [ht, SymState.toState_pc]; simp only [mdSymS2.res, E.eval]; decide,
    fun i => by
      rw [hmemS _ (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; right
        simp only [ADDR_TAIL, ADDR_DSCR, BitVec.toNat_add, BitVec.toNat_ofNat]; have := i.isLt; omega)]
      exact hs2_tl i,
    ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_getMem, show (ADDR_DSCR + BitVec.ofNat 64 (8 * 2) : Word) = 0x10f0#64 by decide]
    simp only [mdSymS2.res, memEval, Addr.eval, E.eval, BinOp.eval, hs2_10]
    simp
  · intro r hr
    have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    rw [hregS r (fun hm => hr (reg_mem_of_subset rfl hm)), hregDM r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hs1b, jal_getReg_ne _ _ _ hr1, hregM r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a ha
    have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256) (by simp)
    have h1 := ha (ADDR_DSCR.toNat + 8 * 2, ADDR_DSCR.toNat + 8 * 3) (by simp)
    rw [hmemS a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1),
      hmemDM a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0),
      hs1b, jal_getMem, hmemM]

private theorem us_md3 (U : Nat) (hU : U < 2 ^ 1024) (s : MachineState)
    (hpc : s.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 30)) (htl : TailLimbsHold s (U / rankProd 3)) :
    ∃ t,
      Steps verifyImage s 269 461 t ∧
      t.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 36) ∧
      TailLimbsHold t (U / rankProd 4) ∧
      t.getMem (ADDR_DSCR + BitVec.ofNat 64 (8 * 3)) = BitVec.ofNat 64 (U / rankProd 3 % rankN 3) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x28, .x29, .x30] s t ∧
      MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256),
                    (ADDR_DSCR.toNat + 8 * 3, ADDR_DSCR.toNat + 8 * 4)] s t := by
  -- `[30..31]`: `a0 = M_3`
  have hstM := symRun_reloc mdSymM3 mdIndepM3 (muSub 30 2 mdBlkM3 rfl (by decide)) s hpc
    (by simp [Result.obligs, mdSymM3.res, Oblig.all])
  set s1 := mdSymM3.res.st.toState s (mdSymM3.res.pc.eval s + ((VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 30)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 32) := by
    rw [hs1, SymState.toState_pc]; simp only [mdSymM3.res, E.eval]; decide
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (rankN 3) := by
    rw [hs1, SymState.toState_getReg]; simp only [mdSymM3.res, RegFile.get, E.eval, BinOp.eval]; decide
  have hregM : RegsPreserved [.x10] s s1 := SymState.regsPreserved (by decide) s _
  have hmemM : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil mdMemNilM3 s _
  -- `[32]`: `jal ra, divmod_u32` (`0xd29fe0ef`, simm = -4824)
  have hfJal : fetch verifyImage s1 = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 3444)))) := by
    rw [CodeAt.fetch_at codeAt_VF_mix_unpack 32 0xa8cff0ef#32 rfl s1 hs1_pc]; rfl
  have hstJal := Steps.of_jal_ra hfJal
  set s1b := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 3444))) with hs1b
  have hs1b_pc : s1b.pc = 0x15ec#64 := by change s1.pc + _ = _; rw [hs1_pc]; decide
  have hs1b_ra : s1b.getReg .x1 = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 33) := by
    rw [hs1b, jal_getReg_x1, hs1_pc]; decide
  obtain ⟨s2, hstDM, hs2_pc, hs2_10, hs2_tl, hregDM, hmemDM⟩ :=
    divmodU32_spec codeAt_VF_divmod_u32 s1b hs1b_pc (U / rankProd 3) (rankN 3)
      (lt_of_le_of_lt (Nat.div_le_self _ _) hU) (rankN_pos 3) (by decide)
      (by rw [hs1b, jal_getReg_ne _ _ _ (by decide), hs1_10])
      (fun i => by rw [hs1b, jal_getMem, hmemM]; exact htl i)
  rw [hs1b_ra] at hs2_pc
  have hs2_pc' : s2.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 33) := by rw [hs2_pc]; decide
  rw [div_rankProd_succ] at hs2_tl
  -- `[33..35]`: `t0 = ADDR_DSCR + 24`; `sd a0, 0(t0)`
  have hstS := symRun_reloc mdSymS3 mdIndepS3 (muSub 33 3 mdBlkS3 rfl (by decide)) s2 hs2_pc'
    (by simp only [Result.obligs, mdSymS3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval] <;> decide)
  set t := mdSymS3.res.st.toState s2 (mdSymS3.res.pc.eval s2 + ((VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 33)) - 0x1000#64)) with ht
  have hregS : RegsPreserved [.x5] s2 t := SymState.regsPreserved (by decide) s2 _
  have hmemS : MemEqOutside [(ADDR_DSCR.toNat + 8 * 3, ADDR_DSCR.toNat + 8 * 4)] s2 t := by
    rw [ht]; apply SymState.memEqOutside s2 _
    intro kv hkv a ha
    have h0 := ha (ADDR_DSCR.toNat + 8 * 3, ADDR_DSCR.toNat + 8 * 4) (by simp)
    simp only [mdSymS3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl; intro heq; simp only [Addr.eval, E.eval, BinOp.eval] at heq
    have := congrArg BitVec.toNat heq; simp only [ADDR_DSCR, BitVec.toNat_ofNat] at h0 this; omega
  refine ⟨t, Steps.of_eq (((hstM.trans hstJal).trans hstDM).trans hstS)
      (by simp [mdSymM3.res, mdSymS3.res]) (by simp [mdSymM3.res, mdSymS3.res]),
    by rw [ht, SymState.toState_pc]; simp only [mdSymS3.res, E.eval]; decide,
    fun i => by
      rw [hmemS _ (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; right
        simp only [ADDR_TAIL, ADDR_DSCR, BitVec.toNat_add, BitVec.toNat_ofNat]; have := i.isLt; omega)]
      exact hs2_tl i,
    ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_getMem, show (ADDR_DSCR + BitVec.ofNat 64 (8 * 3) : Word) = 0x10f8#64 by decide]
    simp only [mdSymS3.res, memEval, Addr.eval, E.eval, BinOp.eval, hs2_10]
    simp
  · intro r hr
    have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    rw [hregS r (fun hm => hr (reg_mem_of_subset rfl hm)), hregDM r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hs1b, jal_getReg_ne _ _ _ hr1, hregM r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a ha
    have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256) (by simp)
    have h1 := ha (ADDR_DSCR.toNat + 8 * 3, ADDR_DSCR.toNat + 8 * 4) (by simp)
    rw [hmemS a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1),
      hmemDM a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0),
      hs1b, jal_getMem, hmemM]

/-- All four rank digits: `d_l = U / rankProd l % rankN l` into `ADDR_DSCR + 8l`, tail limbs `U → U / RANK_PROD`. -/
private theorem us_md_all (U : Nat) (hU : U < 2 ^ 1024) (s : MachineState)
    (hpc : s.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 12)) (htl : TailLimbsHold s U) :
    ∃ t,
      Steps verifyImage s (4 * 269) (4 * 461) t ∧
      t.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 36) ∧
      TailLimbsHold t (U / RANK_PROD) ∧
      (∀ l : Fin 4, t.getMem (ADDR_DSCR + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (rankUnpack U l)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x28, .x29, .x30] s t ∧
      MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256), (ADDR_DSCR.toNat, ADDR_DSCR.toNat + 32)] s t := by
  obtain ⟨t0, hst0, ht0_pc, ht0_tl, ht0_d, hreg0, hmem0⟩ :=
    us_md0 U hU s hpc (fun i => by simp only [rankProd, Nat.div_one]; exact htl i)
  obtain ⟨t1, hst1, ht1_pc, ht1_tl, ht1_d, hreg1, hmem1⟩ := us_md1 U hU t0 ht0_pc ht0_tl
  obtain ⟨t2, hst2, ht2_pc, ht2_tl, ht2_d, hreg2, hmem2⟩ := us_md2 U hU t1 ht1_pc ht1_tl
  obtain ⟨t3, hst3, ht3_pc, ht3_tl, ht3_d, hreg3, hmem3⟩ := us_md3 U hU t2 ht2_pc ht2_tl
  have hD : ∀ (j k : Nat), j < 4 → k < 4 → j ≠ k →
      ∀ rng ∈ [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256), (ADDR_DSCR.toNat + 8 * k, ADDR_DSCR.toNat + 8 * (k + 1))],
        (ADDR_DSCR + BitVec.ofNat 64 (8 * j)).toNat < rng.1 ∨ rng.2 ≤ (ADDR_DSCR + BitVec.ofNat 64 (8 * j)).toNat := by
    intro j k hj hk hjk rng hrng
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl <;>
      (simp only [ADDR_TAIL, ADDR_DSCR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  refine ⟨t3, Steps.of_eq (((hst0.trans hst1).trans hst2).trans hst3) (by omega) (by omega), ht3_pc,
    by rw [rankProd_four] at ht3_tl; exact ht3_tl, ?_,
    (((hreg0.trans hreg1 (fun _ h => h) (fun _ h => h)).trans hreg2 (fun _ h => h) (fun _ h => h)).trans hreg3
      (fun _ h => h) (fun _ h => h)), ?_⟩
  · intro l
    rw [← rankChainDigit_eq U l]
    fin_cases l
    · show t3.getMem (ADDR_DSCR + BitVec.ofNat 64 (8 * 0)) = BitVec.ofNat 64 (U / rankProd 0 % rankN 0)
      rw [hmem3 _ (hD 0 3 (by decide) (by decide) (by decide)), hmem2 _ (hD 0 2 (by decide) (by decide) (by decide)),
        hmem1 _ (hD 0 1 (by decide) (by decide) (by decide))]
      exact ht0_d
    · show t3.getMem (ADDR_DSCR + BitVec.ofNat 64 (8 * 1)) = BitVec.ofNat 64 (U / rankProd 1 % rankN 1)
      rw [hmem3 _ (hD 1 3 (by decide) (by decide) (by decide)), hmem2 _ (hD 1 2 (by decide) (by decide) (by decide))]
      exact ht1_d
    · show t3.getMem (ADDR_DSCR + BitVec.ofNat 64 (8 * 2)) = BitVec.ofNat 64 (U / rankProd 2 % rankN 2)
      rw [hmem3 _ (hD 2 3 (by decide) (by decide) (by decide))]
      exact ht2_d
    · show t3.getMem (ADDR_DSCR + BitVec.ofNat 64 (8 * 3)) = BitVec.ofNat 64 (U / rankProd 3 % rankN 3)
      exact ht3_d
  · intro a ha
    have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256) (by simp)
    have h1 := ha (ADDR_DSCR.toNat, ADDR_DSCR.toNat + 32) (by simp)
    have hk : ∀ k, k < 4 → ∀ rng ∈ [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256),
        (ADDR_DSCR.toNat + 8 * k, ADDR_DSCR.toNat + 8 * (k + 1))], a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
      intro k hk4 rng hrng
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl
      · exact h0
      · simp only at h1 ⊢; omega
    rw [hmem3 a (hk 3 (by decide)), hmem2 a (hk 2 (by decide)), hmem1 a (hk 1 (by decide)), hmem0 a (hk 0 (by decide))]

/-- Limbs `j..21` of `N < 2^704` vanish iff `N < 2^(32 j)`. -/
private theorem limbs_zero_from_iff (N : Nat) (hN : N < 2 ^ 1024) (j : Nat) (hj : j ≤ 32) :
    (∀ k : Fin 32, j ≤ k.val → (N / 2 ^ (32 * k.val)) % 2 ^ 32 = 0) ↔ N < 2 ^ (32 * j) := by
  constructor
  · intro hall
    have hge : ∀ m, m ≤ 32 - j → N / 2 ^ (32 * (32 - m)) = 0 := by
      intro m; induction m with
      | zero => intro _; exact Nat.div_eq_of_lt hN
      | succ m' ih =>
        intro hm
        have hprev := ih (by omega)
        set k := 32 - (m' + 1)
        have hkj : j ≤ k := by omega
        have hk33 : k < 32 := by omega
        have hmod0 : (N / 2 ^ (32 * k)) % 2 ^ 32 = 0 := hall ⟨k, hk33⟩ hkj
        have hdiv0 : (N / 2 ^ (32 * k)) / 2 ^ 32 = 0 := by
          rw [Nat.div_div_eq_div_mul, ← pow_add, show 32 * k + 32 = 32 * (32 - m') by omega]; exact hprev
        have hd := Nat.div_add_mod (N / 2 ^ (32 * k)) (2 ^ 32)
        rw [hdiv0, hmod0] at hd; omega
    have hj0 := hge (32 - j) le_rfl
    rw [show 32 - (32 - j) = j by omega] at hj0
    by_contra h
    have hge1 : 1 ≤ N / 2 ^ (32 * j) := Nat.div_pos (by omega) (by positivity)
    omega
  · intro hlt k hk
    have hpow : 2 ^ (32 * j) ≤ 2 ^ (32 * k.val) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt hpow)]; simp

/-- The `mix_unpack` salt test: `(limb4 >>> 1) | limb5 | … | limb21 = 0` iff `salt < 2^129`. -/
private theorem raw_lt_pow135_iff (N : Nat) (hN : N < 2 ^ 1024) :
    ((BitVec.ofNat 64 ((N / 2 ^ (32 * 4)) % 2 ^ 32) >>> 7 = 0#64) ∧
      ∀ k : Fin 32, 5 ≤ k.val → (N / 2 ^ (32 * k.val)) % 2 ^ 32 = 0) ↔ N < 2 ^ 135 := by
  rw [limbs_zero_from_iff N hN 5 (by decide)]
  have hL : (N / 2 ^ (32 * 4)) % 2 ^ 32 < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have hshift : (BitVec.ofNat 64 ((N / 2 ^ (32 * 4)) % 2 ^ 32) >>> 7 = 0#64) ↔
      (N / 2 ^ (32 * 4)) % 2 ^ 32 < 2 ^ 7 := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hL, Nat.shiftRight_eq_div_pow] at this
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
      by_contra hc; have : 1 ≤ (N / 2 ^ (32 * 4)) % 2 ^ 32 / 2 ^ 7 := Nat.div_pos (by omega) (by positivity); omega
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hL, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]; rfl
  rw [hshift]
  constructor
  · rintro ⟨h4, h160⟩
    have hd := Nat.div_add_mod N (2 ^ 128)
    have hq : N / 2 ^ 128 < 2 ^ 32 := by
      apply Nat.div_lt_of_lt_mul; rw [← pow_add]; exact h160
    rw [show 32 * 4 = 128 by decide, Nat.mod_eq_of_lt hq] at h4
    have hm := Nat.mod_lt N (show 0 < 2 ^ 128 by positivity)
    have : 2 ^ 128 * (N / 2 ^ 128) ≤ 2 ^ 128 * (2 ^ 7 - 1) := Nat.mul_le_mul_left _ (by omega)
    calc N = 2 ^ 128 * (N / 2 ^ 128) + N % 2 ^ 128 := hd.symm
      _ < 2 ^ 135 := by omega
  · intro h
    refine ⟨?_, lt_trans h (by decide)⟩
    have hq : N / 2 ^ 128 < 2 ^ 7 := by apply Nat.div_lt_of_lt_mul; rw [← pow_add]; exact h
    rw [show 32 * 4 = 128 by decide, Nat.mod_eq_of_lt (lt_trans hq (by decide))]; exact hq

/-- Two 32-bit limbs of `N` as one 64-bit word. -/
private theorem bv_limbs_pair (N w : Nat) :
    let lo := (N / 2 ^ (32 * (2 * w))) % 2 ^ 32
    let hi := (N / 2 ^ (32 * (2 * w + 1))) % 2 ^ 32
    (BitVec.ofNat 64 lo ||| (BitVec.ofNat 64 hi <<< 32)) = BitVec.ofNat 64 ((N / 2 ^ (64 * w)) % 2 ^ 64) := by
  intro lo hi
  have hlo : lo < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hhi : hi < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hprod : hi * 2 ^ 32 < 2 ^ 64 := by
    have : hi * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hhi (by decide)
    exact lt_of_lt_of_le this (by decide)
  rw [bv_or_shift_eq_add hlo (by decide) hprod]
  apply BitVec.eq_of_toNat_eq
  rw [bv_ofNat_toNat_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_mod]
  set X := N / 2 ^ (64 * w)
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
      omega
    have hlt : X % 2 ^ 64 / 2 ^ 32 < 2 ^ 32 := by
      apply Nat.div_lt_of_lt_mul; rw [← h64]; exact Nat.mod_lt _ (by decide)
    conv_rhs => rw [hX', Nat.mul_add_div (by decide : 0 < 2 ^ 32), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hm1, hd1] at hd; rw [mul_comm _ (2 ^ 32), add_comm]; exact hd

/-- `(w_k >>> 6) ||| (w_{k+1} <<< 58)` for the 64-bit words `w_k = (N / 2^(64k)) mod 2^64` is word `k` of `N / 2^6`. -/
private theorem bv_join6 (N k : Nat) :
    (BitVec.ofNat 64 ((N / 2 ^ (64 * k)) % 2 ^ 64) >>> 6) ||| (BitVec.ofNat 64 ((N / 2 ^ (64 * (k + 1))) % 2 ^ 64) <<< 58) =
      BitVec.ofNat 64 ((N / 2 ^ 6 / 2 ^ (64 * k)) % 2 ^ 64) := by
  set X := N / 2 ^ (64 * k) with hX
  have hB : N / 2 ^ (64 * (k + 1)) = X / 2 ^ 64 := by
    rw [hX, Nat.div_div_eq_div_mul, ← pow_add, show 64 * k + 64 = 64 * (k + 1) by ring]
  have hR : N / 2 ^ 6 / 2 ^ (64 * k) = X / 2 ^ 6 := by
    rw [hX, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [hB, hR]
  have hA : X % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hshr : BitVec.ofNat 64 (X % 2 ^ 64) >>> 6 = BitVec.ofNat 64 (X % 2 ^ 64 / 2 ^ 6) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hA)]
  have hshl : BitVec.ofNat 64 ((X / 2 ^ 64) % 2 ^ 64) <<< 58 = BitVec.ofNat 64 ((X / 2 ^ 64) % 2 ^ 6) <<< 58 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  have hlo : X % 2 ^ 64 / 2 ^ 6 < 2 ^ 58 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hA)
  have hhi : (X / 2 ^ 64) % 2 ^ 6 * 2 ^ 58 < 2 ^ 64 := by
    have := Nat.mod_lt (X / 2 ^ 64) (show 0 < 2 ^ 6 by decide); omega
  rw [hshr, hshl, bv_or_shift_eq_add hlo (by decide) hhi]
  congr 1
  omega

/-- The top salt word: `(limb4 >>> 6) = (N / 2^6 / 2^128) mod 2^32` when `N < 2^135`. -/
private theorem bv_salt_top (N : Nat) (hN : N < 2 ^ 135) :
    BitVec.ofNat 64 ((N / 2 ^ (32 * 4)) % 2 ^ 32) >>> 6 = BitVec.ofNat 64 ((N / 2 ^ 6 / 2 ^ (32 * 4)) % 2 ^ 32) := by
  have hq : N / 2 ^ (32 * 4) < 2 ^ 7 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hN)
  have h1 : (N / 2 ^ (32 * 4)) % 2 ^ 32 = N / 2 ^ (32 * 4) := Nat.mod_eq_of_lt (lt_trans hq (by decide))
  have h2 : N / 2 ^ 6 / 2 ^ (32 * 4) = N / 2 ^ (32 * 4) / 2 ^ 6 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  have h3 : N / 2 ^ (32 * 4) / 2 ^ 6 < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hq (by decide))
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1, h2, Nat.mod_eq_of_lt h3,
    Nat.mod_eq_of_lt (lt_trans hq (by decide)), Nat.mod_eq_of_lt (lt_trans h3 (by decide)), Nat.shiftRight_eq_div_pow]

/-- `andi s5, raw, 63`: the low 6 bits (`remMid`). -/
private theorem bv_and63 (N : Nat) :
    BitVec.ofNat 64 ((N / 2 ^ (64 * 0)) % 2 ^ 64) &&& 63#64 = BitVec.ofNat 64 (N % 2 ^ 6) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have h63 : (63#64 : Word).toNat = 2 ^ 6 - 1 := rfl
  rw [h63, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Nat.mul_zero, pow_zero, Nat.div_one]
  omega

/-- n2851 `mix_unpack` (`0x2844`, `[0..74]`): counters `top mod cap_l` → `ADDR_CTRS`, rank digits of
    `U = top / CTR_PROD` → `ADDR_DSCR`, then `salt = U / RANK_PROD < 2^129` check; on success the salt limbs are
    written to `ADDR_SALT[0..2]` and control goes to `unpack_sig[112]`, else to `[227]`. -/
theorem us_mix_unpack (s : MachineState) (hpc : s.pc = VF_PC_mix_unpack) (hro : RodataAt s)
    (top : Nat) (htop : top < 2 ^ 1024) (htl : TailLimbsHold s top) :
    ∃ st cyc t,
      st ≤ 2500 ∧ cyc ≤ 4100 ∧
      Steps verifyImage s st cyc t ∧
      t.pc = (if top / CTR_PROD / RANK_PROD < 2 ^ 135 then VF_US_BASE + BitVec.ofNat 64 (4 * 112)
              else VF_US_BASE + BitVec.ofNat 64 (4 * 227)) ∧
      (∀ l : Fin 4, t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (ctrUnpack top l)) ∧
      (∀ l : Fin 4, t.getMem (ADDR_DSCR + BitVec.ofNat 64 (8 * l.val)) =
        BitVec.ofNat 64 (rankUnpack (top / CTR_PROD) l)) ∧
      (top / CTR_PROD / RANK_PROD < 2 ^ 135 →
        t.getMem ADDR_SALT = BitVec.ofNat 64 ((top / CTR_PROD / RANK_PROD / 2 ^ 6 / 2 ^ (64 * 0)) % 2 ^ 64) ∧
        t.getMem (ADDR_SALT + 8#64) = BitVec.ofNat 64 ((top / CTR_PROD / RANK_PROD / 2 ^ 6 / 2 ^ (64 * 1)) % 2 ^ 64) ∧
        t.getMem (ADDR_SALT + 16#64) = BitVec.ofNat 64 ((top / CTR_PROD / RANK_PROD / 2 ^ 6 / 2 ^ (32 * 4)) % 2 ^ 32) ∧
        t.getReg .x21 = BitVec.ofNat 64 (top / CTR_PROD / RANK_PROD % 2 ^ 6)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x18, .x19, .x21, .x28, .x29, .x30] s t ∧
      MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256), (ADDR_SALT.toNat, ADDR_DSCR.toNat + 32)] s t := by
  -- `[0..4]`: `s1 = DATA_BASE`, `s2 = ADDR_CTRS`, `s3 = 4`
  have hstI := symRun_reloc muSymInit muIndepInit (muSub 0 5 muBlkInit rfl (by decide)) s (by rw [hpc]; decide)
    (by simp [Result.obligs, muSymInit.res, Oblig.all])
  set s1 := muSymInit.res.st.toState s (muSymInit.res.pc.eval s + ((VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 5) := by
    rw [hs1, SymState.toState_pc]; simp only [muSymInit.res, E.eval]; decide
  have hregI : RegsPreserved [.x9, .x18, .x19] s s1 := SymState.regsPreserved (by decide) s _
  have hmemI : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil muMemNilInit s _
  -- `[5..11]`: the four counters
  obtain ⟨stL, cycL, s2, hstL_le, hcycL_le, hstL, hs2_pc, hro2, hs2_tl, hs2_slots, hregL, hmemL⟩ :=
    us_mu_loop top htop 4 0 (by decide) (by decide) s1 hs1_pc (hro.of_getMem_eq fun a _ => hmemI a)
      (by rw [hs1, SymState.toState_getReg]; simp [muSymInit.res, RegFile.get, E.eval, BinOp.eval, DATA_BASE])
      (by rw [hs1, SymState.toState_getReg]; simp [muSymInit.res, RegFile.get, E.eval, BinOp.eval, ADDR_CTRS])
      (by rw [hs1, SymState.toState_getReg]; simp [muSymInit.res, RegFile.get, E.eval, BinOp.eval])
      (fun i => by rw [hmemI]; simp only [capProd, Nat.div_one]; exact htl i)
  rw [capProd_four] at hs2_tl
  set U := top / CTR_PROD with hU_def
  have hU_lt : U < 2 ^ 1024 := lt_of_le_of_lt (Nat.div_le_self _ _) htop
  -- `[12..35]`: the four rank digits
  obtain ⟨s2d, hstD, hs2d_pc, hs2d_tl, hs2d_d, hregD, hmemD⟩ := us_md_all U hU_lt s2 hs2_pc hs2_tl
  set salt := U / RANK_PROD with hsalt_def
  have hsalt_lt : salt < 2 ^ 1024 := lt_of_le_of_lt (Nat.div_le_self _ _) hU_lt
  -- `[36..41]`: `t0 = ADDR_TAIL + 40`, `t1 = ADDR_TAIL + 176`, `t2 = limb4 >>> 1`
  have hstC := symRun_reloc muSymChkI muIndepChkI (muSub 36 6 muBlkChkI rfl (by decide)) s2d hs2d_pc
    (by simp only [Result.obligs, muSymChkI.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval] <;> decide)
  set s3 := muSymChkI.res.st.toState s2d (muSymChkI.res.pc.eval s2d + ((VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 36)) - 0x1000#64)) with hs3
  have hs3_pc : s3.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 42) := by
    rw [hs3, SymState.toState_pc]; simp only [muSymChkI.res, E.eval]; decide
  have hregC : RegsPreserved [.x5, .x6, .x7] s2d s3 := SymState.regsPreserved (by decide) s2d _
  have hmemC : ∀ a, s3.getMem a = s2d.getMem a := SymState.memEq_of_nil muMemNilChkI s2d _
  have hget4 : ∀ a : Word, a = ADDR_TAIL + BitVec.ofNat 64 (8 * (⟨4, by decide⟩ : Fin 32).val) →
      s2d.getMem a = BitVec.ofNat 64 ((salt / 2 ^ (32 * (⟨4, by decide⟩ : Fin 32).val)) % 2 ^ 32) :=
    fun a ha => by rw [ha]; exact hs2d_tl ⟨4, by decide⟩
  have hs3_7 : s3.getReg .x7 = BitVec.ofNat 64 ((salt / 2 ^ (32 * 4)) % 2 ^ 32) >>> 7 := by
    rw [hs3, SymState.toState_getReg]
    simp only [muSymChkI.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, show (7#64 : Word).toNat % 64 = 7 from rfl]
    rw [hget4]
    decide
  -- `[42..45]`: OR in limbs 5..31
  obtain ⟨s4, hstO, hs4_pc, hs4_7, hregO, hmemO⟩ :=
    us_mu_or_loop salt 27 5 (by decide) (by decide) _ s3 hs3_pc
      (by rw [hs3, SymState.toState_getReg]; simp only [muSymChkI.res, RegFile.get, E.eval, BinOp.eval]; decide)
      (by rw [hs3, SymState.toState_getReg]; simp only [muSymChkI.res, RegFile.get, E.eval, BinOp.eval]; decide)
      hs3_7 (fun i => by rw [hmemC]; exact hs2d_tl i)
  have hvalid : s4.getReg .x7 = 0#64 ↔ salt < 2 ^ 135 := by
    rw [hs4_7, raw_lt_pow135_iff salt hsalt_lt]
  -- `[46]`: `beq t2, zero, mu_ok`
  have hstB := symRun_reloc muSymBeq muIndepBeq (muSub 46 1 muBlkBeq rfl (by decide)) s4 hs4_pc
    (by simp [Result.obligs, muSymBeq.res, Oblig.all])
  set s5 := muSymBeq.res.st.toState s4 (muSymBeq.res.pc.eval s4 + ((VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 46)) - 0x1000#64)) with hs5
  have hregB : RegsPreserved [] s4 s5 := SymState.regsPreserved (by decide) s4 _
  have hmemB : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil muMemNilBeq s4 _
  have hmem05 : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256), (ADDR_SALT.toNat, ADDR_DSCR.toNat + 32)] s s5 :=
    fun a ha => by
      have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256) (by simp)
      have h1 := ha (ADDR_SALT.toNat, ADDR_DSCR.toNat + 32) (by simp)
      rw [hmemB, hmemO, hmemC,
        hmemD a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl
          · exact h0
          · simp only [ADDR_SALT, ADDR_DSCR, BitVec.toNat_ofNat] at h1 ⊢; omega),
        hmemL a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl
          · exact h0
          · simp only [ADDR_SALT, ADDR_CTRS, ADDR_DSCR, BitVec.toNat_ofNat] at h1 ⊢; omega),
        hmemI]
  have hreg05 : RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x18, .x19, .x21, .x28, .x29, .x30] s s5 := fun r hr => by
    rw [hregB r (by simp), hregO r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregC r (fun hm => hr (reg_mem_of_subset rfl hm)), hregD r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregL r (fun hm => hr (reg_mem_of_subset rfl hm)), hregI r (fun hm => hr (reg_mem_of_subset rfl hm))]
  have hslots5 : ∀ l : Fin 4, s5.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) =
      BitVec.ofNat 64 (ctrUnpack top l) := fun l => by
    rw [hmemB, hmemO, hmemC, hmemD _ (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        have := l.isLt
        rcases hrng with rfl | rfl <;>
          (left; simp only [ADDR_TAIL, ADDR_CTRS, ADDR_DSCR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
      hs2_slots l.val (Nat.zero_le _) l.isLt, chainDigit_eq]
  have hdig5 : ∀ l : Fin 4, s5.getMem (ADDR_DSCR + BitVec.ofNat 64 (8 * l.val)) =
      BitVec.ofNat 64 (rankUnpack U l) := fun l => by
    rw [hmemB, hmemO, hmemC]; exact hs2d_d l
  by_cases hv : salt < 2 ^ 135
  · have h0 : s4.getReg .x7 = 0#64 := hvalid.mpr hv
    have hs5_pc : s5.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 48) := by
      rw [hs5, SymState.toState_pc]; simp only [muSymBeq.res, E.eval, CmpOp.eval, h0]; decide
    -- `[48..74]`: `s5 = raw & 63` (remMid), salt `= raw >> 6` → `ADDR_SALT[0..2]`, `j unpack_sig[112]`
    have hstK := symRun_reloc muSymOk muIndepOk (muSub 48 27 muBlkOk rfl (by decide)) s5 hs5_pc
      (by simp only [Result.obligs, muSymOk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval] <;> decide)
    set t := muSymOk.res.st.toState s5 (muSymOk.res.pc.eval s5 + ((VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 48)) - 0x1000#64)) with ht
    have hregK : RegsPreserved [.x5, .x6, .x7, .x21, .x28, .x29, .x30] s5 t := SymState.regsPreserved (by decide) s5 _
    have hmemK : MemEqOutside [(ADDR_SALT.toNat, ADDR_SALT.toNat + 24)] s5 t := by
      rw [ht]; apply SymState.memEqOutside s5 _
      intro kv hkv a ha
      have h0 := ha (ADDR_SALT.toNat, ADDR_SALT.toNat + 24) (by simp)
      simp only [muSymOk.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;>
        (intro heq; simp only [Addr.eval, E.eval, BinOp.eval] at heq
         have := congrArg BitVec.toNat heq; simp only [ADDR_SALT, BitVec.toNat_ofNat] at h0 this; omega)
    have htl5 : ∀ i : Fin 32, s5.getMem (ADDR_TAIL + BitVec.ofNat 64 (8 * i.val)) =
        BitVec.ofNat 64 ((salt / 2 ^ (32 * i.val)) % 2 ^ 32) := fun i => by
      rw [hmemB, hmemO, hmemC]; exact hs2d_tl i
    have htl0 : s5.getMem 0x18f8#64 = BitVec.ofNat 64 ((salt / 2 ^ (32 * 0)) % 2 ^ 32) := htl5 ⟨0, by decide⟩
    have htl1 : s5.getMem 0x1900#64 = BitVec.ofNat 64 ((salt / 2 ^ (32 * 1)) % 2 ^ 32) := htl5 ⟨1, by decide⟩
    have htl2 : s5.getMem 0x1908#64 = BitVec.ofNat 64 ((salt / 2 ^ (32 * 2)) % 2 ^ 32) := htl5 ⟨2, by decide⟩
    have htl3 : s5.getMem 0x1910#64 = BitVec.ofNat 64 ((salt / 2 ^ (32 * 3)) % 2 ^ 32) := htl5 ⟨3, by decide⟩
    have htl4 : s5.getMem 0x1918#64 = BitVec.ofNat 64 ((salt / 2 ^ (32 * 4)) % 2 ^ 32) := htl5 ⟨4, by decide⟩
    have hr0 : (BitVec.ofNat 64 ((salt / 2 ^ (32 * 0)) % 2 ^ 32) ||| (BitVec.ofNat 64 ((salt / 2 ^ (32 * 1)) % 2 ^ 32) <<< 32)) =
        BitVec.ofNat 64 ((salt / 2 ^ (64 * 0)) % 2 ^ 64) := bv_limbs_pair salt 0
    have hr1 : (BitVec.ofNat 64 ((salt / 2 ^ (32 * 2)) % 2 ^ 32) ||| (BitVec.ofNat 64 ((salt / 2 ^ (32 * 3)) % 2 ^ 32) <<< 32)) =
        BitVec.ofNat 64 ((salt / 2 ^ (64 * 1)) % 2 ^ 64) := bv_limbs_pair salt 1
    have hr2 : BitVec.ofNat 64 ((salt / 2 ^ (32 * 4)) % 2 ^ 32) = BitVec.ofNat 64 ((salt / 2 ^ (64 * (1 + 1))) % 2 ^ 64) := by
      have hq : salt / 2 ^ (32 * 4) < 2 ^ 7 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hv)
      rw [show 64 * (1 + 1) = 32 * 4 by rfl, Nat.mod_eq_of_lt (lt_trans hq (by decide)), Nat.mod_eq_of_lt (lt_trans hq (by decide))]
    refine ⟨_, _, t, ?_, ?_, ((((hstI.trans hstL).trans hstD).trans hstC).trans hstO).trans (hstB.trans hstK), ?_,
      fun l => by
        rw [hmemK _ (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; right; have := l.isLt
          simp only [ADDR_SALT, ADDR_CTRS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
        exact hslots5 l,
      fun l => by
        rw [hmemK _ (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; right; have := l.isLt
          simp only [ADDR_SALT, ADDR_DSCR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
        exact hdig5 l,
      fun _ => ⟨?_, ?_, ?_, ?_⟩,
      fun r hr => by rw [hregK r (fun hm => hr (reg_mem_of_subset rfl hm))]; exact hreg05 r hr,
      fun a ha => by
        rw [hmemK a (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          have h1 := ha (ADDR_SALT.toNat, ADDR_DSCR.toNat + 32) (by simp)
          simp only [ADDR_SALT, ADDR_DSCR, BitVec.toNat_ofNat] at h1 ⊢; omega)]
        exact hmem05 a ha⟩
    · simp only [muSymInit.res, muSymChkI.res, muSymBeq.res, muSymOk.res] at hstL_le ⊢; omega
    · simp only [muSymInit.res, muSymChkI.res, muSymBeq.res, muSymOk.res] at hcycL_le ⊢; omega
    · rw [if_pos hv, ht, SymState.toState_pc]; simp only [muSymOk.res, E.eval] <;> decide
    · rw [ht, SymState.toState_getMem]
      simp only [muSymOk.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_SALT, htl0, htl1, htl2, htl3,
        show (32#64 : Word).toNat % 64 = 32 from rfl, show (6#64 : Word).toNat % 64 = 6 from rfl,
        show (58#64 : Word).toNat % 64 = 58 from rfl,
        show (0x10a0#64 : Word) ≠ 0x10b0#64 by decide, show (0x10a0#64 : Word) ≠ 0x10a8#64 by decide, ↓reduceIte]
      rw [hr0, hr1]; exact bv_join6 salt 0
    · rw [ht, SymState.toState_getMem]
      simp only [muSymOk.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_SALT, htl2, htl3, htl4,
        show (32#64 : Word).toNat % 64 = 32 from rfl, show (6#64 : Word).toNat % 64 = 6 from rfl,
        show (58#64 : Word).toNat % 64 = 58 from rfl,
        show (0x10a0#64 + 8#64 : Word) ≠ 0x10b0#64 by decide, show (0x10a0#64 + 8#64 : Word) = 0x10a8#64 by decide, ↓reduceIte]
      rw [hr1, hr2]; exact bv_join6 salt 1
    · rw [ht, SymState.toState_getMem]
      simp only [muSymOk.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_SALT, htl4,
        show (6#64 : Word).toNat % 64 = 6 from rfl,
        show (0x10a0#64 + 16#64 : Word) = 0x10b0#64 by decide, ↓reduceIte]
      exact bv_salt_top salt hv
    · rw [ht, SymState.toState_getReg]
      simp only [muSymOk.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, htl0, htl1,
        show (32#64 : Word).toNat % 64 = 32 from rfl]
      rw [hr0]; exact bv_and63 salt
  · have hne : s4.getReg .x7 ≠ 0#64 := fun h => hv (hvalid.mp h)
    have hs5_pc : s5.pc = VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 47) := by
      have hbeq : (s4.getReg .x7 == 0#64) = false := beq_eq_false_iff_ne.mpr hne
      rw [hs5, SymState.toState_pc]; simp only [muSymBeq.res, E.eval, CmpOp.eval, hbeq, Bool.false_eq_true, ↓reduceIte]
      decide
    have hstR := symRun_reloc muSymRej muIndepRej (muSub 47 1 muBlkRej rfl (by decide)) s5 hs5_pc
      (by simp [Result.obligs, muSymRej.res, Oblig.all])
    set t := muSymRej.res.st.toState s5 (muSymRej.res.pc.eval s5 + ((VF_PC_mix_unpack + BitVec.ofNat 64 (4 * 47)) - 0x1000#64)) with ht
    have hregR : RegsPreserved [] s5 t := SymState.regsPreserved (by decide) s5 _
    have hmemR : ∀ a, t.getMem a = s5.getMem a := SymState.memEq_of_nil muMemNilRej s5 _
    refine ⟨_, _, t, ?_, ?_, ((((hstI.trans hstL).trans hstD).trans hstC).trans hstO).trans (hstB.trans hstR), ?_,
      fun l => by rw [hmemR]; exact hslots5 l, fun l => by rw [hmemR]; exact hdig5 l,
      fun h => absurd h hv,
      fun r hr => by rw [hregR r (by simp)]; exact hreg05 r hr,
      fun a ha => by rw [hmemR]; exact hmem05 a ha⟩
    · simp only [muSymInit.res, muSymChkI.res, muSymBeq.res, muSymRej.res] at hstL_le ⊢; omega
    · simp only [muSymInit.res, muSymChkI.res, muSymBeq.res, muSymRej.res] at hcycL_le ⊢; omega
    · rw [if_neg hv, ht, SymState.toState_pc]; simp only [muSymRej.res, E.eval] <;> decide


/-- Phase 1 of `unpack_sig` (n2850, `[0..52]` + `mix_unpack`): loads `tail1024` (32 four-byte limbs), extracts all 177 node quints into `ADDR_NARR[0..176].q`, the four counters into `ADDR_CTRS`, the
    four rank digits into `ADDR_DSCR`, checks `validTail` and writes the salt to `ADDR_SALT[0..2]`; goes to
    `[112]` (valid) or `[227]`. -/
theorem us_phase1_tail (s : MachineState) (hpc : s.pc = VF_US_BASE)
    (hsp : s.getReg .x2 = DATA_BASE) (raw : Bytes SIG_BYTES)
    (hraw : readBuffer s 80 SIG_BYTES = raw) (hro : RodataAt s) :
    let tailNat := (raw.extractLsb' 21776 1024).toNat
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
      t.pc = (if tailNat < TAIL_LIMIT then VF_US_BASE + BitVec.ofNat 64 (4 * 112)
              else VF_US_BASE + BitVec.ofNat 64 (4 * 227)) ∧
      (tailNat < TAIL_LIMIT →
        (∀ l : Fin 4, t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) =
          BitVec.ofNat 64 (ctrUnpack (tailNat / 19 ^ N_QUINTS) l)) ∧
        (∀ l : Fin 4, t.getMem (ADDR_DSCR + BitVec.ofNat 64 (8 * l.val)) =
          BitVec.ofNat 64 (rankUnpack (tailNat / 19 ^ N_QUINTS / CTR_PROD) l)) ∧
        t.getMem ADDR_SALT = BitVec.ofNat 64 ((tailNat / 19 ^ N_QUINTS / CTR_PROD / RANK_PROD / 2 ^ 6 / 2 ^ (64 * 0)) % 2 ^ 64) ∧
        t.getMem (ADDR_SALT + 8#64) = BitVec.ofNat 64 ((tailNat / 19 ^ N_QUINTS / CTR_PROD / RANK_PROD / 2 ^ 6 / 2 ^ (64 * 1)) % 2 ^ 64) ∧
        t.getMem (ADDR_SALT + 16#64) = BitVec.ofNat 64 ((tailNat / 19 ^ N_QUINTS / CTR_PROD / RANK_PROD / 2 ^ 6 / 2 ^ (32 * 4)) % 2 ^ 32) ∧
        t.getReg .x21 = BitVec.ofNat 64 (tailNat / 19 ^ N_QUINTS / CTR_PROD / RANK_PROD % 2 ^ 6) ∧
        (∀ k : Fin N_NODES,
          t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) =
            BitVec.ofNat 64 (((tailNat % 19 ^ N_QUINTS) / 19 ^ k.val) % 19))) ∧
      RegsPreserved [.x1, .x2, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x19, .x20, .x21, .x28, .x29, .x30] s t ∧
      MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256),
                    (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES),
                    (US_SP_FRAME.toNat, DATA_BASE.toNat),
                    (ADDR_SALT.toNat, ADDR_DSCR.toNat + 32)] s t := by
  set tailNat := (raw.extractLsb' 21776 1024).toNat
  have htail_lt : tailNat < 2 ^ 1024 :=
    lt_of_lt_of_le (raw.extractLsb' 21776 1024).isLt (Nat.pow_le_pow_right (by decide) (by decide))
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
    have hb : s1.getByte (BitVec.ofNat 64 (80 + k)) = s.getByte (BitVec.ofNat 64 (80 + k)) :=
      hmemPro.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
        (BitVec.ofNat 64 (80 + k)) (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; left
          rw [bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
          simp only [US_SP_FRAME, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega)
    rw [hb]
  -- `us_tail_load` `[14..21]` (limbs 0..31)
  obtain ⟨s2, hstTL, hs2_pc, hs2_8, hs2_9, hs2_tl, hregTL, hmemTL⟩ :=
    us_tail_load_loop raw 32 0 (by decide) (by decide) s1 hs1_pc hraw1
      (by rw [hs1, SymState.toState_getReg]; simp [usSymPro.res, RegFile.get, E.eval, BinOp.eval])
      (by rw [hs1, SymState.toState_getReg]; simp [usSymPro.res, RegFile.get, E.eval, BinOp.eval, ADDR_TAIL])
      (by rw [hs1, SymState.toState_getReg]; simp [usSymPro.res, RegFile.get, E.eval])
      (by rw [hs1, SymState.toState_getReg]; simp [usSymPro.res, RegFile.get, E.eval])
  -- `[22..24]` (`s0 = 0` in place, n2850) + init + `us_q13_grp` `[25..38]`
  have hstQI := symRun_reloc usSymQInit usIndepQInit (usSub 22 3 usBlkQInit rfl (by decide)) s2 hs2_pc
    (by simp [Result.obligs, usSymQInit.res, Oblig.all])
  set s3 := usSymQInit.res.st.toState s2 (usSymQInit.res.pc.eval s2 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 22)) - 0x1000#64)) with hs3
  have hs3_pc : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 25) := by
    rw [hs3, SymState.toState_pc]; simp only [usSymQInit.res, E.eval]; decide
  have hregQI : RegsPreserved [.x8, .x9, .x18] s2 s3 := SymState.regsPreserved (by decide) s2 _
  have hmemQI : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil usMemNilQInit s2 _
  have hs3_tl : TailLimbsHold s3 tailNat := fun k => by
    rw [hmemQI]
    exact hs2_tl k (Nat.zero_le _)
  obtain ⟨s4, hstQ13, hs4_pc, hs4_18, hs4_tl, hs4_q, hregQ13, hmemQ13⟩ :=
    us_q13_grp_loop tailNat htail_lt 25 0 (by decide) (by decide) s3 hs3_pc
      (by rw [hs3, SymState.toState_getReg]; simp [usSymQInit.res, RegFile.get, E.eval])
      (by rw [hs3, SymState.toState_getReg]; simp [usSymQInit.res, RegFile.get, E.eval])
      (by rw [hs3, SymState.toState_getReg]; simp [usSymQInit.res, RegFile.get, E.eval, ADDR_NARR])
      (fun k => by rw [show tailNat / 19 ^ (7 * 0) = tailNat by simp]; exact hs3_tl k)
  -- `[39..40]` (`a0 = 19^2`) + `divmod(19^2)` `[41]` + `[42..44]` + `us_q_inner` `[45..50]` (2 digits)
  have hstQ10P := symRun_reloc usSymQ10Pre usIndepQ10Pre (usSub 39 2 usBlkQ10Pre rfl (by decide)) s4 hs4_pc
    (by simp [Result.obligs, usSymQ10Pre.res, Oblig.all])
  set s4a := usSymQ10Pre.res.st.toState s4 (usSymQ10Pre.res.pc.eval s4 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 39)) - 0x1000#64)) with hs4a
  have hs4a_pc : s4a.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 41) := by
    rw [hs4a, SymState.toState_pc]; simp only [usSymQ10Pre.res, E.eval]; decide
  have hregQ10P : RegsPreserved [.x10] s4 s4a := SymState.regsPreserved (by decide) s4 _
  have hmemQ10P : ∀ a, s4a.getMem a = s4.getMem a := SymState.memEq_of_nil usMemNilQ10Pre s4 _
  have hfJal10 : fetch verifyImage s4a = some (.base (.JAL .x1 (BitVec.ofNat 21 (2 ^ 21 - 356)))) := by
    rw [CodeAt.fetch_at codeAt_VF_unpack_sig 41 0xe9dff0ef#32 rfl s4a hs4a_pc]; rfl
  have hstJal10 := Steps.of_jal_ra hfJal10
  set s4b := (s4a.setReg .x1 (s4a.pc + 4#64)).setPC (s4a.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 356))) with hs4b
  have hs4b_pc : s4b.pc = 0x15ec#64 := by change s4a.pc + _ = _; rw [hs4a_pc]; decide
  have hs4b_ra : s4b.getReg .x1 = VF_US_BASE + BitVec.ofNat 64 (4 * 42) := by rw [hs4b, jal_getReg_x1, hs4a_pc]; decide
  obtain ⟨s5, hstDM10, hs5_pc, hs5_10, hs5_tl, hregDM10, hmemDM10⟩ :=
    divmodU32_spec codeAt_VF_divmod_u32 s4b hs4b_pc (tailNat / 19 ^ 175) (19 ^ 2)
      (lt_of_le_of_lt (Nat.div_le_self _ _) htail_lt) (by decide) (by decide)
      (by rw [hs4b, jal_getReg_ne _ _ _ (by decide), hs4a, SymState.toState_getReg]
          simp only [usSymQ10Pre.res, RegFile.get, E.eval, BinOp.eval]; decide)
      (fun k => by rw [hs4b, jal_getMem, hmemQ10P]; exact hs4_tl k)
  rw [hs4b_ra] at hs5_pc
  have hs5_pc' : s5.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 42) := by rw [hs5_pc]; decide
  have hstQ10M := symRun_reloc usSymQ10Mid usIndepQ10Mid (usSub 42 3 usBlkQ10Mid rfl (by decide)) s5 hs5_pc'
    (by simp [Result.obligs, usSymQ10Mid.res, Oblig.all])
  set s5a := usSymQ10Mid.res.st.toState s5 (usSymQ10Mid.res.pc.eval s5 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 42)) - 0x1000#64)) with hs5a
  have hs5a_pc : s5a.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 45) := by
    rw [hs5a, SymState.toState_pc]; simp only [usSymQ10Mid.res, E.eval]; decide
  have hregQ10M : RegsPreserved [.x5, .x6, .x7] s5 s5a := SymState.regsPreserved (by decide) s5 _
  have hmemQ10M : ∀ a, s5a.getMem a = s5.getMem a := SymState.memEq_of_nil usMemNilQ10Mid s5 _
  set q8Val := (tailNat / 19 ^ 175) % 19 ^ 2
  have hq8_lt : q8Val < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨s6, hstQ10, hs6_pc, _, _, hs6_q, hregQ10, hmemQ10⟩ :=
    us_q_inner_loop 45 usQ10InnerCodeEq (by decide) 175 2 (by decide) (by decide)
      2 0 q8Val (by decide) (by decide) hq8_lt s5a hs5a_pc
      (by rw [hregQ10M .x10 (by decide), hs5_10])
      (by rw [hregQ10M .x18 (by decide), hregDM10 .x18 (by decide), hs4b, jal_getReg_ne _ _ _ (by decide),
            hregQ10P .x18 (by decide), hs4_18])
      (by rw [hs5a, SymState.toState_getReg]; simp [usSymQ10Mid.res, RegFile.get, E.eval])
      (by rw [hs5a, SymState.toState_getReg]; simp [usSymQ10Mid.res, RegFile.get, E.eval])
      (by rw [hs5a, SymState.toState_getReg]; simp [usSymQ10Mid.res, RegFile.get, E.eval])
  -- `[51..52]`: dead `remu s4` + `j mix_unpack`
  have hstMJ := symRun_reloc usSymMuJ usIndepMuJ (usSub 51 2 usBlkMuJ rfl (by decide)) s6 hs6_pc
    (by simp [Result.obligs, usSymMuJ.res, Oblig.all])
  set s7 := usSymMuJ.res.st.toState s6 (usSymMuJ.res.pc.eval s6 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 51)) - 0x1000#64)) with hs7
  have hs7_pc : s7.pc = VF_PC_mix_unpack := by
    rw [hs7, SymState.toState_pc]; simp only [usSymMuJ.res, E.eval]; decide
  have hregMJ : RegsPreserved [.x20] s6 s7 := SymState.regsPreserved (by decide) s6 _
  have hmemMJ : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil usMemNilMuJ s6 _
  have hdiv177 : tailNat / 19 ^ 175 / 19 ^ 2 = tailNat / 19 ^ N_QUINTS := by
    rw [Nat.div_div_eq_div_mul, ← pow_add]
  have hs7_tl : TailLimbsHold s7 (tailNat / 19 ^ N_QUINTS) := fun k => by
    rw [hmemMJ, hmemQ10 _ (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng; left
      have := k.isLt; simp only [ADDR_TAIL, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
      hmemQ10M, ← hdiv177]
    exact hs5_tl k
  have hmem17 : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256),
                              (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES)] s1 s7 := by
    intro a ha
    have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256) (by simp)
    have h1 := ha (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES) (by simp)
    rw [hmemMJ,
      hmemQ10 a (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng
        exact h1.imp (fun h => lt_of_lt_of_le h (Nat.le_add_right _ _))
          (fun h => le_trans (Nat.add_le_add_left (by decide) _) h)),
      hmemQ10M, hmemDM10 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0),
      hs4b, jal_getMem, hmemQ10P,
      hmemQ13 a (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl
        · exact h0
        · exact h1.imp (fun h => by simpa using h) (fun h => le_trans (Nat.add_le_add_left (by decide) _) h)),
      hmemQI,
      hmemTL a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simpa using h0)]
  have hro1 : RodataAt s1 := hro.of_memEqOutside hmemPro (fun rng hrng => by
    simp only [List.mem_singleton] at hrng; subst hrng; decide)
  have hro7 : RodataAt s7 := hro1.of_memEqOutside hmem17 (fun rng hrng => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl <;> decide)
  -- `mix_unpack`: counters → `ADDR_CTRS`, rank digits → `ADDR_DSCR`, `salt < 2^129` check, salt → `ADDR_SALT`
  obtain ⟨stM, cycM, s9, hstM_le, hcycM_le, hstM, hs9_pc, hs9_ctrs, hs9_dig, hs9_salt, hregM, hmemM⟩ :=
    us_mix_unpack s7 hs7_pc hro7 (tailNat / 19 ^ N_QUINTS) (lt_of_le_of_lt (Nat.div_le_self _ _) htail_lt) hs7_tl
  have hs9_pc' : s9.pc = if tailNat < TAIL_LIMIT then VF_US_BASE + BitVec.ofNat 64 (4 * 112)
                        else VF_US_BASE + BitVec.ofNat 64 (4 * 227) := by
    rw [hs9_pc]
    by_cases hv : tailNat < TAIL_LIMIT
    · rw [if_pos ((tailNat_lt_limit_iff tailNat).mpr hv), if_pos hv]
    · rw [if_neg (fun h => hv ((tailNat_lt_limit_iff tailNat).mp h)), if_neg hv]
  have hmem19 : MemEqOutside [(ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256),
                              (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES),
                              (ADDR_SALT.toNat, ADDR_DSCR.toNat + 32)] s1 s9 := by
    intro a ha
    have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256) (by simp)
    have h1 := ha (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES) (by simp)
    have h2 := ha (ADDR_SALT.toNat, ADDR_DSCR.toNat + 32) (by simp)
    rw [hmemM a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl
          · exact h0
          · exact h2),
      hmem17 a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl
          · exact h0
          · exact h1)]
  have hmem19_sp : ∀ off : Nat, off ≤ 48 → s9.getMem (US_SP_FRAME + BitVec.ofNat 64 off) = s1.getMem (US_SP_FRAME + BitVec.ofNat 64 off) :=
    fun off hoff => hmem19 _ (fun rng hrng => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl | rfl <;>
        (right; simp only [US_SP_FRAME, ADDR_TAIL, ADDR_NARR, ADDR_SALT, ADDR_DSCR, N_NODES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  have hreg19 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x19, .x20, .x21, .x28, .x29, .x30] s1 s9 := fun r hr => by
    have hr1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    rw [hregM r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregMJ r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregQ10 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregQ10M r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregDM10 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hs4b, jal_getReg_ne _ _ _ hr1,
      hregQ10P r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregQ13 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregQI r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregTL r (fun hm => hr (reg_mem_of_subset rfl hm))]
  have hmod177_digit : ∀ k : Nat, k < 177 →
      (tailNat / 19 ^ k) % 19 = ((tailNat % 19 ^ N_QUINTS) / 19 ^ k) % 19 := fun k hk => by
    have hpow : 19 ^ N_QUINTS = 19 ^ k * (19 * 19 ^ (177 - k - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; unfold N_QUINTS; omega
    have hd := Nat.div_add_mod tailNat (19 ^ N_QUINTS)
    have hX : tailNat = 19 ^ k * (19 * (19 ^ (177 - k - 1) * (tailNat / 19 ^ N_QUINTS))) + tailNat % 19 ^ N_QUINTS := by
      have h1' : 19 ^ N_QUINTS * (tailNat / 19 ^ N_QUINTS) = 19 ^ k * (19 * (19 ^ (177 - k - 1) * (tailNat / 19 ^ N_QUINTS))) := by
        rw [hpow]; ring
      omega
    conv_lhs => rw [hX, Nat.mul_add_div (by positivity : 0 < 19 ^ k), Nat.mul_add_mod_self_left]
  refine ⟨_, _, s9,
    by simp only [usSymPro.res, usSymQInit.res, usSymQ10Pre.res, usSymQ10Mid.res, usSymMuJ.res]; omega,
    by simp only [usSymPro.res, usSymQInit.res, usSymQ10Pre.res, usSymQ10Mid.res, usSymMuJ.res]; omega,
    ((((((((((hstPro.trans hstTL).trans hstQI).trans hstQ13).trans hstQ10P).trans hstJal10).trans hstDM10).trans hstQ10M).trans hstQ10).trans hstMJ).trans hstM),
    by rw [hreg19 .x2 (by decide), hs1_2],
    by have := hmem19_sp 0 (by decide); simp only [BitVec.add_zero] at this; rw [this, hs1_sp.1],
    by rw [hmem19_sp 8 (by decide), hs1_sp.2.1],
    by rw [hmem19_sp 16 (by decide), hs1_sp.2.2.1],
    by rw [hmem19_sp 24 (by decide), hs1_sp.2.2.2.1],
    by rw [hmem19_sp 32 (by decide), hs1_sp.2.2.2.2.1],
    by rw [hmem19_sp 40 (by decide), hs1_sp.2.2.2.2.2.1],
    by rw [hmem19_sp 48 (by decide), hs1_sp.2.2.2.2.2.2],
    hs9_pc', ?_, ?_, ?_⟩
  · intro hv
    have hvs : tailNat / 19 ^ N_QUINTS / CTR_PROD / RANK_PROD < 2 ^ 135 := (tailNat_lt_limit_iff tailNat).mpr hv
    obtain ⟨hsa0, hsa1, hsa2, hsa21⟩ := hs9_salt hvs
    refine ⟨hs9_ctrs, hs9_dig, hsa0, hsa1, hsa2, hsa21, ?_⟩
    · intro k
      rw [hmemM _ (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl <;>
              (right; have hk := k.isLt; unfold N_NODES at hk
               simp only [ADDR_TAIL, ADDR_SALT, ADDR_DSCR, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ),
        hmemMJ]
      by_cases h175 : k.val < 175
      · rw [hmemQ10 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_NARR, BitVec.toNat_add]; omega),
          hmemQ10M, hmemDM10 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; simp [ADDR_TAIL, ADDR_NARR, BitVec.toNat_add]; omega),
          hs4b, jal_getMem, hmemQ10P, hs4_q k.val (Nat.zero_le _) h175, hmod177_digit k.val (by omega)]
      · have h1 := hs6_q (k.val - 175) (by have := k.isLt; unfold N_NODES at this; omega)
        simp only [Nat.add_zero, show 175 + (k.val - 175) = k.val by omega] at h1
        rw [h1]; congr 1; rw [← hmod177_digit k.val (by have := k.isLt; unfold N_NODES at this; omega)]
        set X := tailNat / 19 ^ 175
        set j := k.val - 175
        have hj : j < 2 := by have := k.isLt; unfold N_NODES at this; omega
        have hpow : 19 ^ 2 = 19 ^ j * (19 * 19 ^ (2 - j - 1)) := by rw [← pow_succ', ← pow_add]; congr 1; omega
        have hd := Nat.div_add_mod X (19 ^ 2)
        have hX : X = 19 ^ j * (19 * (19 ^ (2 - j - 1) * (X / 19 ^ 2))) + X % 19 ^ 2 := by
          have h1' : 19 ^ 2 * (X / 19 ^ 2) = 19 ^ j * (19 * (19 ^ (2 - j - 1) * (X / 19 ^ 2))) := by rw [hpow]; ring
          omega
        have h2 : (X / 19 ^ j) % 19 = (X % 19 ^ 2 / 19 ^ j) % 19 := by
          conv_lhs => rw [hX, Nat.mul_add_div (by positivity : 0 < 19 ^ j), Nat.mul_add_mod_self_left]
        rw [← h2, Nat.div_div_eq_div_mul, ← pow_add, show 175 + j = k.val by omega]
  · intro r hr
    rw [hreg19 r (fun hm => hr (reg_mem_of_subset rfl hm)), hregPro r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a ha
    have h0 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 256) (by simp)
    have h1 := ha (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES) (by simp)
    have h2 := ha (US_SP_FRAME.toNat, DATA_BASE.toNat) (by simp)
    have h3 := ha (ADDR_SALT.toNat, ADDR_DSCR.toNat + 32) (by simp)
    rw [hmem19 a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl <;> omega),
      hmemPro a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega)]

/-! ### Phase 2 Loop Helpers (`us_mid_zero`, `us_mid_copy`) and `us_phase2_top_mid` -/

private theorem us_mid_zero_loop :
    ∀ (rem i : Nat) (_hi : i + rem = 24) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 116) →
      s.getReg .x5 = ADDR_MIDBUF + BitVec.ofNat 64 (8 * i) →
      s.getReg .x6 = ADDR_MIDBUF + 192#64 →
      ∃ t,
        Steps verifyImage s (3 * rem) (3 * rem) t ∧
        t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 119) ∧
        (∀ k, i ≤ k → k < 24 → t.getMem (ADDR_MIDBUF + BitVec.ofNat 64 (8 * k)) = 0#64) ∧
        RegsPreserved [.x5] s t ∧
        MemEqOutside [(ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 192)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc h5 h6
    have hi_lt : i < 24 := by omega
    have hobl : usSymMZLoop.res.obligs s := by
      simp only [Result.obligs, usSymMZLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, BitVec.add_zero]
      apply accessValid_of_nat <;> (simp only [ADDR_MIDBUF, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst := symRun_reloc usSymMZLoop usIndepMZLoop (usSub 116 3 usBlkMZLoop rfl (by decide)) s hpc hobl
    set s1 := usSymMZLoop.res.st.toState s (usSymMZLoop.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 116)) - 0x1000#64)) with hs1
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
    have hcmp : (ADDR_MIDBUF + BitVec.ofNat 64 (8 * i) + 8#64).ult (ADDR_MIDBUF + 192#64) = decide (i + 1 < 24) := by
      rw [hptr, bv_ult_eq]; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat]
      by_cases hlt : i + 1 < 24 <;> (simp [hlt]; omega)
    cases m with
    | zero =>
      have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 119) := by
        rw [hs1, SymState.toState_pc]; simp only [usSymMZLoop.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show ¬ (i + 1 < 24) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      refine ⟨s1, Steps.of_eq hst (by simp [usSymMZLoop.res]) (by simp [usSymMZLoop.res]), hs1_pc, ?_, hreg,
        by simpa [show 8 * (i + 1) = 192 by omega] using hmem⟩
      · intro k hk1 hk2
        have hkeq : k = i := by omega
        rw [hkeq]; exact hs1_i
    | succ m' =>
      have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 116) := by
        rw [hs1, SymState.toState_pc]; simp only [usSymMZLoop.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h6, hcmp, show i + 1 < 24 by omega, decide_true, ↓reduceIte]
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
          have h0 := ha (ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 192) (by simp); omega
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_MIDBUF.toNat + 8 * i, ADDR_MIDBUF.toNat + 192) (by simp); omega

private theorem us_mid_copy_loop (raw : Bytes SIG_BYTES) :
    ∀ (rem i : Nat) (_hi : i + rem = 119) (_hpos : 0 < rem) (s : MachineState),
      s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 125) →
      readBuffer s 80 SIG_BYTES = raw →
      s.getReg .x5 = BitVec.ofNat 64 (80 + 2603) →
      s.getReg .x6 = ADDR_MIDBUF →
      s.getReg .x7 = BitVec.ofNat 64 i →
      s.getReg .x28 = 119#64 →
      ∃ t,
        Steps verifyImage s (6 * rem) (6 * rem) t ∧
        t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 131) ∧
        (∀ j, i ≤ j → j < 119 → t.getByte (ADDR_MIDBUF + BitVec.ofNat 64 j) = raw.extractLsb' (20824 + 8 * j) 8) ∧
        (∀ a : Word, (a.toNat < ADDR_MIDBUF.toNat + i ∨ ADDR_MIDBUF.toNat + 119 ≤ a.toNat) → t.getByte a = s.getByte a) ∧
        RegsPreserved [.x7, .x29, .x30] s t ∧
        MemEqOutside [(ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro i hi _ s hpc hraw h5 h6 h7 h28
    have hi_lt : i < 119 := by omega
    have hst1 := symRun_reloc usSymMCAddr1 usIndepMCAddr1 (usSub 125 1 usBlkMCAddr1 rfl (by decide)) s hpc
      (by simp [Result.obligs, usSymMCAddr1.res, Oblig.all])
    set s1 := usSymMCAddr1.res.st.toState s (usSymMCAddr1.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 125)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 126) := by
      rw [hs1, SymState.toState_pc]; simp only [usSymMCAddr1.res, E.eval]; decide
    have hreg1 : RegsPreserved [.x29] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemNilMCAddr1 s _
    have hs1_29 : s1.getReg .x29 = BitVec.ofNat 64 (80 + (2603 + i)) := by
      rw [hs1, SymState.toState_getReg]; simp only [usSymMCAddr1.res, RegFile.get, E.eval, BinOp.eval, h5, h7, bv_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    -- [126]: `lbu x30, 0(x29)`
    have hfL : fetch verifyImage s1 = some (.base (.LBU .x30 .x29 0#12)) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig 126 0x000ecf03#32 rfl s1 hs1_pc]; rfl
    have hstL := Steps.of_lbu hfL (by
      rw [hs1_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega) (by omega))
    set s2 := (s1.setReg .x30 ((s1.getByte (s1.getReg .x29 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64) with hs2
    have hs2_pc : s2.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 127) := by change s1.pc + 4#64 = _; rw [hs1_pc]; decide
    -- [127]: `add x29, x6, x7`
    have hst2 := symRun_reloc usSymMCAddr2 usIndepMCAddr2 (usSub 127 1 usBlkMCAddr2 rfl (by decide)) s2 hs2_pc
      (by simp [Result.obligs, usSymMCAddr2.res, Oblig.all])
    set s3 := usSymMCAddr2.res.st.toState s2 (usSymMCAddr2.res.pc.eval s2 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 127)) - 0x1000#64)) with hs3
    have hs3_pc : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 128) := by
      rw [hs3, SymState.toState_pc]; simp only [usSymMCAddr2.res, E.eval]; decide
    have hreg2 : RegsPreserved [.x29] s2 s3 := SymState.regsPreserved (by decide) s2 _
    have hmem2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil usMemNilMCAddr2 s2 _
    have hs3_29 : s3.getReg .x29 = ADDR_MIDBUF + BitVec.ofNat 64 i := by
      rw [hs3, SymState.toState_getReg]; simp only [usSymMCAddr2.res, RegFile.get, E.eval, BinOp.eval,
        hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x30 .x6 _ (by decide),
        MachineState.getReg_setReg_ne s1 .x30 .x7 _ (by decide), hreg1 .x6 (by decide), hreg1 .x7 (by decide), h6, h7]
    have hs3_30 : s3.getReg .x30 = (raw.extractLsb' (20824 + 8 * i) 8).zeroExtend 64 := by
      rw [hreg2 .x30 (by decide), hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x30) (by decide)]
      have hb : s1.getByte (s1.getReg .x29 + signExtend12 0#12) = raw.extractLsb' (20824 + 8 * i) 8 := by
        have h1 : s1.getByte (BitVec.ofNat 64 (80 + (2603 + i))) = s.getByte (BitVec.ofNat 64 (80 + (2603 + i))) := by
          unfold MachineState.getByte; rw [hmem1]
        rw [hs1_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, h1, ← hraw,
          ← readBuffer_extractByte s 80 SIG_BYTES (2603 + i) (by unfold SIG_BYTES; omega)]
        congr 1; omega
      rw [hb]
    -- [128]: `sb x30, 0(x29)`
    have hfS : fetch verifyImage s3 = some (.base (.SB .x29 .x30 0#12)) := by
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig 128 0x01ee8023#32 rfl s3 hs3_pc]; rfl
    have hstS := Steps.of_sb hfS (by
      rw [hs3_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 1 (by simp [ADDR_MIDBUF, MEMORY_BYTES, BitVec.toNat_add]; omega) (by omega))
    set s4 := (s3.setByte (s3.getReg .x29 + signExtend12 0#12) (BitVec.truncate 8 (s3.getReg .x30))).setPC (s3.pc + 4#64) with hs4
    have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 129) := by change s3.pc + 4#64 = _; rw [hs3_pc]; decide
    -- [129..130]: `addi x7, x7, 1; bltu x7, x28, -20`
    have hstP := symRun_reloc usSymMCPost usIndepMCPost (usSub 129 2 usBlkMCPost rfl (by decide)) s4 hs4_pc
      (by simp [Result.obligs, usSymMCPost.res, Oblig.all])
    set s5 := usSymMCPost.res.st.toState s4 (usSymMCPost.res.pc.eval s4 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 129)) - 0x1000#64)) with hs5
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
    have hs4_28 : s4.getReg .x28 = 119#64 := by
      rw [hs4, MachineState.getReg_setPC, getReg_setByte, hreg2 .x28 (by decide), hs2, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (by decide), hreg1 .x28 (by decide), h28]
    have hs5_bi : s5.getByte (ADDR_MIDBUF + BitVec.ofNat 64 i) = raw.extractLsb' (20824 + 8 * i) 8 := by
      unfold MachineState.getByte; rw [hmemP, hs4, MachineState.getMem_setPC]
      change (s3.setByte _ _).getByte _ = _
      rw [hs3_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, getByte_setByte_eq, hs3_30]
      apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hb, show b < 64 by omega]
    have hs5_bne : ∀ a, a ≠ ADDR_MIDBUF + BitVec.ofNat 64 i → s5.getByte a = s.getByte a := fun a hne => by
      unfold MachineState.getByte; rw [hmemP, hs4, MachineState.getMem_setPC]
      change (s3.setByte _ _).getByte a = _
      rw [hs3_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, getByte_setByte_ne _ _ _ _ hne]
      unfold MachineState.getByte; rw [hmem2, hs2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hmem05 : MemEqOutside [(ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192)] s s5 := fun a ha => by
      have h0 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192) (by simp)
      rw [hmemP, hs4, MachineState.getMem_setPC]
      rw [hs3_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, getMem_setByte_ne _ _ _ _
        (fun heq => by have := congrArg BitVec.toNat heq; rw [alignToDword_toNat] at this; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega),
        hmem2, hs2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hcmp : (BitVec.ofNat 64 i + 1#64).ult 119#64 = decide (i + 1 < 119) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; rfl
    have hst05 : Steps verifyImage s 6 6 s5 :=
      Steps.of_eq ((((hst1.trans hstL).trans hst2).trans hstS).trans hstP)
        (by simp [usSymMCAddr1.res, usSymMCAddr2.res, usSymMCPost.res])
        (by simp [usSymMCAddr1.res, usSymMCAddr2.res, usSymMCPost.res])
    cases m with
    | zero =>
      have hs5_pc : s5.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 131) := by
        rw [hs5, SymState.toState_pc]; simp only [usSymMCPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs4_7, hs4_28, hcmp, show ¬ (i + 1 < 119) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        decide
      refine ⟨s5, by simpa using hst05, hs5_pc, ?_, ?_, hreg05, hmem05⟩
      · intro j hj1 hj2
        have hjeq : j = i := by omega
        rw [hjeq]; exact hs5_bi
      · intro a ha; apply hs5_bne; intro heq
        have := congrArg BitVec.toNat heq; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at ha this; omega
    | succ m' =>
      have hs5_pc : s5.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 125) := by
        rw [hs5, SymState.toState_pc]; simp only [usSymMCPost.res, E.eval, BinOp.eval, CmpOp.eval,
          hs4_7, hs4_28, hcmp, show i + 1 < 119 by omega, decide_true, ↓reduceIte]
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

/-- The remMid byte: `sb s5, 119(t1)` with `s5 = rm < 2^6` is byte 119 of `(rm₆ ++ midLo952).zeroExtend 1536`. -/
private theorem midByte_remMid (rm : Nat) (hrm : rm < 2 ^ 6) (m : BitVec 952) :
    BitVec.truncate 8 (BitVec.ofNat 64 rm) = ((BitVec.ofNat 6 rm ++ m).zeroExtend 1536).extractLsb' (8 * 119) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and]
  by_cases hb6 : b < 6
  · simp [hb6, show b < 64 by omega, show 8 * 119 + b < 1536 by omega, show ¬ (8 * 119 + b < 952) by omega,
      show 8 * 119 + b - 952 = b by omega]
  · have hf : rm.testBit b = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (lt_of_lt_of_le hrm (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl
    simp [hb6, hf, show 8 * 119 + b < 1536 by omega, show ¬ (8 * 119 + b < 952) by omega,
      show ¬ (8 * 119 + b - 952 < 6) by omega]

/-- Phase 2 of `unpack_sig` (n2851, `[112..136]`): zeroes `ADDR_MIDBUF[0..192)`, copies `midLo` (`raw[2603..2721]`,
    119 bytes), `[131]` `sb s5, 119(t1)` splices `remMid = top mod 2^6` (left in `s5` by `mix_unpack`), and sets up the
    chain loop. (`ADDR_SALT`, `ADDR_CTRS`, `ADDR_DSCR` were filled by `mix_unpack` in phase 1.) -/
theorem us_phase2_mid (s : MachineState) (hpc : s.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 112))
    (raw : Bytes SIG_BYTES) (hraw : readBuffer s 80 SIG_BYTES = raw)
    (h21 : s.getReg .x21 =
      BitVec.ofNat 64 ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD / RANK_PROD % 2 ^ 6)) :
    let allMid : BitVec 958 := BitVec.ofNat 6 ((raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD / RANK_PROD % 2 ^ 6) ++
      raw.extractLsb' 20824 952
    ∃ st cyc t,
      st ≤ 1300 ∧ cyc ≤ 1300 ∧
      Steps verifyImage s st cyc t ∧
      t.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 137) ∧
      MidBufHolds t (allMid.zeroExtend 1536) ∧
      t.getReg .x8 = 80#64 ∧
      t.getReg .x9 = ADDR_NARR ∧
      t.getReg .x18 = 0#64 ∧
      t.getReg .x19 = BitVec.ofNat 64 N_CHAIN ∧
      t.getReg .x20 = 0#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x18, .x19, .x20, .x28, .x29, .x30] s t ∧
      MemEqOutside [(ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192)] s t := by
  intro allMid
  set rm := (raw.extractLsb' 21776 1024).toNat / 19 ^ N_QUINTS / CTR_PROD / RANK_PROD % 2 ^ 6 with hrm
  have hrm_lt : rm < 2 ^ 6 := Nat.mod_lt _ (by decide)
  -- `[112..118]` zero `ADDR_MIDBUF`
  have hstMZI := symRun_reloc usSymMZInit usIndepMZInit (usSub 112 4 usBlkMZInit rfl (by decide)) s hpc
    (by simp [Result.obligs, usSymMZInit.res, Oblig.all])
  set s4 := usSymMZInit.res.st.toState s (usSymMZInit.res.pc.eval s + ((VF_US_BASE + BitVec.ofNat 64 (4 * 112)) - 0x1000#64)) with hs4
  have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 116) := by
    rw [hs4, SymState.toState_pc]; simp only [usSymMZInit.res, E.eval]; decide
  have hregMZI : RegsPreserved [.x5, .x6] s s4 := SymState.regsPreserved (by decide) s _
  have hmemMZI : ∀ a, s4.getMem a = s.getMem a := SymState.memEq_of_nil usMemNilMZInit s _
  obtain ⟨s5, hstMZ, hs5_pc, hs5_zero, hregMZ, hmemMZ⟩ :=
    us_mid_zero_loop 24 0 (by decide) (by decide) s4 hs4_pc
      (by rw [hs4, SymState.toState_getReg]; simp [usSymMZInit.res, RegFile.get, E.eval, BinOp.eval, ADDR_MIDBUF])
      (by rw [hs4, SymState.toState_getReg]; simp [usSymMZInit.res, RegFile.get, E.eval, BinOp.eval, ADDR_MIDBUF])
  -- `[119..130]` copy `midLo`
  have hstMCI := symRun_reloc usSymMCInit usIndepMCInit (usSub 119 6 usBlkMCInit rfl (by decide)) s5 hs5_pc
    (by simp [Result.obligs, usSymMCInit.res, Oblig.all])
  set s6 := usSymMCInit.res.st.toState s5 (usSymMCInit.res.pc.eval s5 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 119)) - 0x1000#64)) with hs6
  have hs6_pc : s6.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 125) := by
    rw [hs6, SymState.toState_pc]; simp only [usSymMCInit.res, E.eval]; decide
  have hregMCI : RegsPreserved [.x5, .x6, .x7, .x28] s5 s6 := SymState.regsPreserved (by decide) s5 _
  have hmemMCI : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil usMemNilMCInit s5 _
  have hmem06 : MemEqOutside [(ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192)] s s6 := by
    intro a ha
    have h1 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192) (by simp)
    rw [hmemMCI, hmemMZ a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega), hmemMZI]
  have hraw6 : readBuffer s6 80 SIG_BYTES = raw := by
    rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have hb : s6.getByte (BitVec.ofNat 64 (80 + k)) = s.getByte (BitVec.ofNat 64 (80 + k)) :=
      hmem06.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
        (BitVec.ofNat 64 (80 + k)) (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; left
          rw [bv_ofNat_toNat_of_lt (by unfold SIG_BYTES at hk'; omega)]
          simp only [ADDR_MIDBUF, SIG_BYTES, BitVec.toNat_ofNat] at hk' ⊢; omega)
    rw [hb]
  obtain ⟨s7, hstMC, hs7_pc, hs7_bytes, hs7_bout, hregMC, hmemMC⟩ :=
    us_mid_copy_loop raw 119 0 (by decide) (by decide) s6 hs6_pc hraw6
      (by rw [hs6, SymState.toState_getReg]; simp [usSymMCInit.res, RegFile.get, E.eval, BinOp.eval])
      (by rw [hs6, SymState.toState_getReg]; simp [usSymMCInit.res, RegFile.get, E.eval, BinOp.eval, ADDR_MIDBUF])
      (by rw [hs6, SymState.toState_getReg]; simp [usSymMCInit.res, RegFile.get, E.eval])
      (by rw [hs6, SymState.toState_getReg]; simp [usSymMCInit.res, RegFile.get, E.eval])
  -- `[131]`: `sb s5, 119(t1)` (remMid)
  have hs7_6 : s7.getReg .x6 = ADDR_MIDBUF := by
    rw [hregMC .x6 (by decide), hs6, SymState.toState_getReg]; simp [usSymMCInit.res, RegFile.get, E.eval, BinOp.eval, ADDR_MIDBUF]
  have hs7_21 : s7.getReg .x21 = BitVec.ofNat 64 rm := by
    rw [hregMC .x21 (by decide), hregMCI .x21 (by decide), hregMZ .x21 (by decide), hregMZI .x21 (by decide), h21]
  have hfSb : fetch verifyImage s7 = some (.base (.SB .x6 .x21 119#12)) := by
    rw [CodeAt.fetch_at codeAt_VF_unpack_sig 131 0x07530ba3#32 rfl s7 hs7_pc]; rfl
  have hstSb := Steps.of_sb hfSb (by rw [hs7_6, show signExtend12 119#12 = 119#64 from rfl]; decide)
  set s8 := (s7.setByte (s7.getReg .x6 + signExtend12 119#12) (BitVec.truncate 8 (s7.getReg .x21))).setPC (s7.pc + 4#64) with hs8
  have hs8_pc : s8.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 132) := by change s7.pc + 4#64 = _; rw [hs7_pc]; decide
  -- `[132..136]`: chain init
  have hstCI := symRun_reloc usSymChainInit usIndepChainInit (usSub 132 5 usBlkChainInit rfl (by decide)) s8 hs8_pc
    (by simp [Result.obligs, usSymChainInit.res, Oblig.all])
  set s9 := usSymChainInit.res.st.toState s8 (usSymChainInit.res.pc.eval s8 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 132)) - 0x1000#64)) with hs9
  have hs9_pc : s9.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 137) := by
    rw [hs9, SymState.toState_pc]; simp only [usSymChainInit.res, E.eval]; decide
  have hregCI : RegsPreserved [.x8, .x9, .x18, .x19, .x20] s8 s9 := SymState.regsPreserved (by decide) s8 _
  have hmemCI : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil usMemNilChainInit s8 _
  refine ⟨_, _, s9,
    by simp only [usSymMZInit.res, usSymMCInit.res, usSymChainInit.res]; omega,
    by simp only [usSymMZInit.res, usSymMCInit.res, usSymChainInit.res]; omega,
    (((((hstMZI.trans hstMZ).trans hstMCI).trans hstMC).trans hstSb).trans hstCI),
    hs9_pc, ?_,
    by rw [hs9, SymState.toState_getReg]; simp [usSymChainInit.res, RegFile.get, E.eval],
    by rw [hs9, SymState.toState_getReg]; simp [usSymChainInit.res, RegFile.get, E.eval, ADDR_NARR],
    by rw [hs9, SymState.toState_getReg]; simp [usSymChainInit.res, RegFile.get, E.eval],
    by rw [hs9, SymState.toState_getReg]; simp [usSymChainInit.res, RegFile.get, E.eval, N_CHAIN],
    by rw [hs9, SymState.toState_getReg]; simp [usSymChainInit.res, RegFile.get, E.eval],
    ?_, ?_⟩
  · -- `MidBufHolds s9 (allMid.zeroExtend 1536)`
    intro i hi
    unfold MachineState.getByte; rw [hmemCI, hs8, MachineState.getMem_setPC]
    change (s7.setByte _ _).getByte _ = _
    rw [hs7_6, show signExtend12 119#12 = 119#64 from rfl]
    by_cases h119 : i < 119
    · rw [getByte_setByte_ne _ _ _ _ (fun heq => by have := congrArg BitVec.toNat heq; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega),
        hs7_bytes i (Nat.zero_le _) h119]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [allMid, BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
        hb, decide_true, Bool.true_and, show 8 * i + b < 1536 by omega, show 8 * i + b < 958 by omega,
        show 8 * i + b < 952 by omega, ↓reduceIte, show 20824 + 8 * i + b = 20824 + (8 * i + b) by omega]
    · by_cases heq119 : i = 119
      · subst heq119
        rw [getByte_setByte_eq, hs7_21]
        exact midByte_remMid rm hrm_lt _
      · rw [getByte_setByte_ne _ _ _ _ (fun heq => by have := congrArg BitVec.toNat heq; simp only [ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega),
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
          decide_true, Bool.true_and, show 8 * i + b < 1536 by omega, BitVec.getLsbD_zero]
        have hge : 958 ≤ 8 * i + b := by omega
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (lt_of_lt_of_le allMid.isLt (Nat.pow_le_pow_right (by decide) hge))]; rfl
  · intro r hr
    rw [hregCI r (fun hm => hr (reg_mem_of_subset rfl hm)), hs8, MachineState.getReg_setPC, getReg_setByte,
      hregMC r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregMCI r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregMZ r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregMZI r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a ha
    have h0 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 192) (by simp)
    rw [hmemCI, hs8, MachineState.getMem_setPC, hs7_6, show signExtend12 119#12 = 119#64 from rfl, getMem_setByte_ne _ _ _ _
      (fun heq => by have := congrArg BitVec.toNat heq; simp only [ADDR_MIDBUF, alignToDword_toNat, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega),
      hmemMC a ha, hmem06 a ha]

end ShrincsGolfCandidate.F5_2871.Machine.SigCodec
