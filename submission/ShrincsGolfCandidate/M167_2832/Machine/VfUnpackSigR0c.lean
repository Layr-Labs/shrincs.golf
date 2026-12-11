import ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigR2

/-!
# `M167_2832` Unpack Signature Region 0c Loop (`VfUnpackSigR0c.lean`)
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigR0c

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

private def usR0cPre    : List (BitVec 32) := sliceCode CODE_unpack_sig 138 1
private def usR0cStore0 : List (BitVec 32) := sliceCode CODE_unpack_sig 140 4
private def usR0cB0     : List (BitVec 32) := sliceCode CODE_unpack_sig 144 2
private def usR0cB1Chk  : List (BitVec 32) := sliceCode CODE_unpack_sig 146 2
private def usR0cB1Body : List (BitVec 32) := sliceCode CODE_unpack_sig 148 3
private def usR0cB2Body : List (BitVec 32) := sliceCode CODE_unpack_sig 151 2
private def usR0cMid    : List (BitVec 32) := sliceCode CODE_unpack_sig 153 17
private def usR0cJump5  : List (BitVec 32) := sliceCode CODE_unpack_sig 170 2
private def usR0cChk9   : List (BitVec 32) := sliceCode CODE_unpack_sig 172 2
private def usR0cJump9  : List (BitVec 32) := sliceCode CODE_unpack_sig 174 2
private def usR0cLoopBr : List (BitVec 32) := sliceCode CODE_unpack_sig 176 1

shrincs_block usSymR0cPre    := symRun {} usR0cPre    0x1000#64 4
shrincs_block usSymR0cStore0 := symRun {} usR0cStore0 0x1000#64 8
shrincs_block usSymR0cB0     := symRun {} usR0cB0     0x1000#64 4
shrincs_block usSymR0cB1Chk  := symRun {} usR0cB1Chk  0x1000#64 4
shrincs_block usSymR0cB1Body := symRun {} usR0cB1Body 0x1000#64 6
shrincs_block usSymR0cB2Body := symRun {} usR0cB2Body 0x1000#64 4
shrincs_block usSymR0cMid    := symRun {} usR0cMid    0x1000#64 20
shrincs_block usSymR0cJump5  := symRun {} usR0cJump5  0x1000#64 4
shrincs_block usSymR0cChk9   := symRun {} usR0cChk9   0x1000#64 4
shrincs_block usSymR0cJump9  := symRun {} usR0cJump9  0x1000#64 4
shrincs_block usSymR0cLoopBr := symRun {} usR0cLoopBr 0x1000#64 4

private theorem usIndepR0cPre    : allPcIndep usR0cPre    = true := rfl
private theorem usIndepR0cStore0 : allPcIndep usR0cStore0 = true := rfl
private theorem usIndepR0cB0     : allPcIndep usR0cB0     = true := rfl
private theorem usIndepR0cB1Chk  : allPcIndep usR0cB1Chk  = true := rfl
private theorem usIndepR0cB1Body : allPcIndep usR0cB1Body = true := rfl
private theorem usIndepR0cB2Body : allPcIndep usR0cB2Body = true := rfl
private theorem usIndepR0cMid    : allPcIndep usR0cMid    = true := rfl
private theorem usIndepR0cJump5  : allPcIndep usR0cJump5  = true := rfl
private theorem usIndepR0cChk9   : allPcIndep usR0cChk9   = true := rfl
private theorem usIndepR0cJump9  : allPcIndep usR0cJump9  = true := rfl
private theorem usIndepR0cLoopBr : allPcIndep usR0cLoopBr = true := rfl

private theorem usMemR0cPre    : usSymR0cPre.res.st.mem    = [] := rfl
private theorem usMemR0cB0     : usSymR0cB0.res.st.mem     = [] := rfl
private theorem usMemR0cB1Chk  : usSymR0cB1Chk.res.st.mem  = [] := rfl
private theorem usMemR0cB1Body : usSymR0cB1Body.res.st.mem = [] := rfl
private theorem usMemR0cB2Body : usSymR0cB2Body.res.st.mem = [] := rfl
private theorem usMemR0cJump5  : usSymR0cJump5.res.st.mem  = [] := rfl
private theorem usMemR0cChk9   : usSymR0cChk9.res.st.mem   = [] := rfl
private theorem usMemR0cJump9  : usSymR0cJump9.res.st.mem  = [] := rfl
private theorem usMemR0cLoopBr : usSymR0cLoopBr.res.st.mem = [] := rfl

private theorem us_jal_139  : CODE_unpack_sig[139]? = some 0xce9ff0ef#32 := by decide
private theorem dec_jal_139 : decodeInstruction 0xce9ff0ef#32 = some (.base (.JAL .x1 0x1ffce8#21)) := rfl

/-! ### Region 0c NARR Slot Map (`r0cNarrIdx`) & Loop (`[138..176]`) -/

/-- NARR slot index written at iteration `i` of `r0c_loop`:
    `0..4 ↦ 0..4` (`step1[0..4]`), `5..8 ↦ 130..133` (`step1[5..8]`),
    `9..133 ↦ 5..129` (`chains[0..124]`), and exit `134 ↦ 130`. -/
def r0cNarrIdx (i : Nat) : Nat :=
  if i < 5 then i else if i < 9 then 125 + i else i - 4

theorem r0cNarrIdx_lt {i : Nat} (hi : i < 134) : r0cNarrIdx i < 134 := by
  unfold r0cNarrIdx; split_ifs <;> omega

theorem r0cNarrIdx_inj {i j : Nat} (hi : i < 134) (hj : j < 134) (hne : i ≠ j) :
    r0cNarrIdx i ≠ r0cNarrIdx j := by
  unfold r0cNarrIdx; split_ifs <;> omega

def usR0cClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x20, .x28, .x29]

theorem us_r0c_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unpack_sig)
    (hll15 : CodeAt image (base - 0xec#64) CODE_load_le_15)
    (hbase4 : base.toNat % 4 = 0)
    (raw : Sig) (digs : List Nat) (hdig_lt : ∀ i < 134, digs.getD (10 + i) 0 < 256) :
    let p := mkDecodedSig raw digs
    ∀ (rem i : Nat) (_hir : i + (rem + 1) = 134) (s : MachineState),
      readBuffer s 80 S_BYTES = raw →
      SmallDigsInMem s digs 181 →
      s.pc = base + BitVec.ofNat 64 (4 * 138) →
      s.getReg .x8 = BitVec.ofNat 64 (80 + 15 * i) →
      s.getReg .x9 = BitVec.ofNat 64 i →
      s.getReg .x18 = 134#64 →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      s.getReg .x20 = ADDR_NARR + BitVec.ofNat 64 (32 * r0cNarrIdx i) →
      s.getReg .x21 = BitVec.ofNat 64 (digs.getD 9 0) →
      s.getReg .x22 = raw.extractLsb' BIT_OFF_MID 64 →
      s.getReg .x23 = raw.extractLsb' (BIT_OFF_MID + 64) 64 →
      (∀ k (hk : k < i), NodeAt s (ADDR_NARR + BitVec.ofNat 64 (32 * r0cNarrIdx k)) (p.chainLike ⟨k, by unfold N_CHAIN_LIKE; omega⟩)) →
      ∃ t : MachineState, ∃ st : Nat,
        st ≤ 76 * (rem + 1) ∧
        Steps image s st st t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 177) ∧
        t.getReg .x8 = BitVec.ofNat 64 (80 + 15 * 134) ∧
        t.getReg .x20 = ADDR_NARR + BitVec.ofNat 64 (32 * 130) ∧
        (∀ k (hk : k < 134), NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * r0cNarrIdx k)) (p.chainLike ⟨k, by unfold N_CHAIN_LIKE; omega⟩)) ∧
        RegsPreserved usR0cClob s t ∧
        MemEqOutside [(0x2000, 0x2000 + 32 * 134)] s t := by
  intro p
  have hchain_eq : ∀ (k : Nat) (hk : k < 134),
      p.chainLike ⟨k, by unfold N_CHAIN_LIKE; omega⟩ =
        mkChainNode (raw.extractLsb' (120 * k) 120)
          (if k < 128 then raw.getLsbD (BIT_OFF_MID + k) else (digs.getD 9 0).testBit (k - 128))
          (digs.getD (10 + k) 0) := fun k hk => by
    unfold ParsedSig.chainLike p mkDecodedSig; dsimp only
    by_cases h9 : k < N_STEP1
    · rw [dif_pos h9]
    · rw [dif_neg h9, show N_STEP1 + (k - N_STEP1) = k by omega]
  have hstep1 : ∀ (i : Nat) (hi : i < 134) (s : MachineState),
      readBuffer s 80 S_BYTES = raw → SmallDigsInMem s digs 181 →
      s.pc = base + BitVec.ofNat 64 (4 * 138) →
      s.getReg .x8 = BitVec.ofNat 64 (80 + 15 * i) →
      s.getReg .x9 = BitVec.ofNat 64 i →
      s.getReg .x18 = 134#64 →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      s.getReg .x20 = ADDR_NARR + BitVec.ofNat 64 (32 * r0cNarrIdx i) →
      s.getReg .x21 = BitVec.ofNat 64 (digs.getD 9 0) →
      s.getReg .x22 = raw.extractLsb' BIT_OFF_MID 64 →
      s.getReg .x23 = raw.extractLsb' (BIT_OFF_MID + 64) 64 →
      ∃ u : MachineState, ∃ st1 : Nat,
        st1 ≤ 76 ∧ Steps image s st1 st1 u ∧
        u.pc = base + BitVec.ofNat 64 (4 * (if i + 1 < 134 then 138 else 177)) ∧
        u.getReg .x8 = BitVec.ofNat 64 (80 + 15 * (i + 1)) ∧
        u.getReg .x9 = BitVec.ofNat 64 (i + 1) ∧
        u.getReg .x20 = ADDR_NARR + BitVec.ofNat 64 (32 * r0cNarrIdx (i + 1)) ∧
        NodeAt u (ADDR_NARR + BitVec.ofNat 64 (32 * r0cNarrIdx i)) (p.chainLike ⟨i, by unfold N_CHAIN_LIKE; omega⟩) ∧
        RegsPreserved usR0cClob s u ∧
        MemEqOutside [(0x2000 + 32 * r0cNarrIdx i, 0x2000 + 32 * (r0cNarrIdx i + 1))] s u := by
    intro i hi s hraw hdigs hpc hx8 hx9 hx18 hx19 hx20 hx21 hx22 hx23
    have hidx_lt : r0cNarrIdx i < 134 := r0cNarrIdx_lt hi
    have hsubP : CodeAt image (base + BitVec.ofNat 64 (4 * 138)) usR0cPre := by
      simpa [usR0cPre] using CodeAt.sub hcode 138 1 (by decide)
    have hstP := symRun_reloc usSymR0cPre usIndepR0cPre hsubP s hpc
      (by simp [Result.obligs, usSymR0cPre.res, Oblig.all])
    set u1 := usSymR0cPre.res.st.toState s _ with hu1
    have hregP : RegsPreserved [.x10] s u1 := SymState.regsPreserved (by decide) s _
    have hmemP : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil usMemR0cPre s _
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 139) := by
      simp only [hu1, SymState.toState_pc, usSymR0cPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hf139 : fetch image u1 = some (.base (.JAL .x1 0x1ffce8#21)) := by
      rw [CodeAt.fetch_at hcode 139 _ us_jal_139 u1 hu1pc, dec_jal_139]
    have hj139 := Steps.of_jal_ra hf139
    set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1ffce8#21) with hu2
    have hu2pc : u2.pc = base - 0xec#64 := by
      change u1.pc + signExtend21 0x1ffce8#21 = base - 0xec#64
      rw [hu1pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 139) + signExtend21 0x1ffce8#21 = -0xec#64 by decide,
        ← sub_eq_add_neg]
    have hptr_toNat : (BitVec.ofNat 64 (80 + 15 * i)).toNat = 80 + 15 * i := bv_ofNat_toNat_of_lt (by omega)
    obtain ⟨u3, hstL, hu3pc, hu3_10, hu3_11, hregL, hmemL⟩ :=
      loadLe15_spec hll15 u2 hu2pc (BitVec.ofNat 64 (80 + 15 * i)) (by rw [hptr_toNat]; omega)
        (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
            simp only [hu1, SymState.toState_getReg, usSymR0cPre.res, RegFile.get, E.eval, BinOp.eval, hx8, BitVec.add_zero])
    have hu3pc' : u3.pc = base + BitVec.ofNat 64 (4 * 140) := by
      rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]
      exact jal_ret_pc_eq hbase4 139 (by decide)
    have hmem3_s : ∀ a, u3.getMem a = s.getMem a := fun a => by
      rw [hmemL, hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemP]
    have hbuf15 : readBuffer u2 (BitVec.ofNat 64 (80 + 15 * i)).toNat 15 = raw.extractLsb' (120 * i) 120 := by
      rw [hptr_toNat]
      have hraw2 : readBuffer u2 80 S_BYTES = raw :=
        readBuffer_of_memEq hraw (fun a => by rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemP])
      have hsub := readBuffer_sub_raw hraw2 (15 * i) 15 (by unfold S_BYTES; omega)
      simpa only [show 8 * (15 * i) = 120 * i by omega] using hsub
    rw [hbuf15] at hu3_10 hu3_11
    have hreg_s3 : ∀ r, r ∉ ([.x1, .x5, .x6, .x10, .x11] : List Reg) → u3.getReg r = s.getReg r := fun r hr => by
      rw [hregL r (by intro h; apply hr; simp [loadLe15Clob] at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> decide),
          hu2, MachineState.getReg_setPC,
          MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide),
          hregP r (by intro h; apply hr; simp at h; subst h; decide)]
    have hna_toNat : (ADDR_NARR + BitVec.ofNat 64 (32 * r0cNarrIdx i)).toNat = 0x2000 + 32 * r0cNarrIdx i := by
      rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hna8_toNat : (ADDR_NARR + BitVec.ofNat 64 (32 * r0cNarrIdx i) + 8#64).toNat = 0x2000 + 32 * r0cNarrIdx i + 8 := by
      rw [BitVec.toNat_add, hna_toNat, show (8#64 : Word).toNat = 8 from rfl]; omega
    have hna16_toNat : (ADDR_NARR + BitVec.ofNat 64 (32 * r0cNarrIdx i) + 16#64).toNat = 0x2000 + 32 * r0cNarrIdx i + 16 := by
      rw [BitVec.toNat_add, hna_toNat, show (16#64 : Word).toNat = 16 from rfl]; omega
    have hsubS0 : CodeAt image (base + BitVec.ofNat 64 (4 * 140)) usR0cStore0 := by
      simpa [usR0cStore0] using CodeAt.sub hcode 140 4 (by decide)
    have hstS0 := symRun_reloc usSymR0cStore0 usIndepR0cStore0 hsubS0 u3 hu3pc'
      (by simp only [Result.obligs, usSymR0cStore0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hreg_s3 .x20 (by decide), hx20, BitVec.add_zero, and_true]
          exact accessValid_of_nat _ 8 (by rw [hna_toNat]; unfold MEMORY_BYTES; omega) (by rw [hna_toNat]; omega))
    set u4 := usSymR0cStore0.res.st.toState u3 _ with hu4
    have hregS0 : RegsPreserved [.x5, .x10] u3 u4 := SymState.regsPreserved (by decide) u3 _
    have hmemS0 : MemEqOutside [(0x2000 + 32 * r0cNarrIdx i, 0x2000 + 32 * r0cNarrIdx i + 8)] u3 u4 := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu4, SymState.toState_getMem, memEval_eq_of_ne u3 _ a (by
        intro kv hkv; simp only [usSymR0cStore0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hreg_s3 .x20 (by decide), hx20, BitVec.add_zero] at h1
        rw [hna_toNat] at h1; omega)]
    have hu4_lo0 : u4.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * r0cNarrIdx i)) =
        (raw.extractLsb' (120 * i) 120).extractLsb' 0 64 := by
      simp only [hu4, SymState.toState_getMem, usSymR0cStore0.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hreg_s3 .x20 (by decide), hx20, hu3_10, BitVec.add_zero, ↓reduceIte]
    have hu4_10 : u4.getReg .x10 = ((raw.extractLsb' (120 * i) 120).extractLsb' 64 56).zeroExtend 64 := by
      simp only [hu4, SymState.toState_getReg, usSymR0cStore0.res, RegFile.get, E.eval, BinOp.eval, hu3_11, BitVec.add_zero]
    have hreg_s4 : ∀ r, r ∉ ([.x1, .x5, .x6, .x10, .x11] : List Reg) → u4.getReg r = s.getReg r := fun r hr => by
      rw [hregS0 r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl <;> decide), hreg_s3 r hr]
    -- Bit 120 extraction (`[144..152]`), landing at `[153]` with `(u5.getReg .x6 &&& 1#64)` equal to bit 120
    set b120 := if i < 128 then raw.getLsbD (BIT_OFF_MID + i) else (digs.getD 9 0).testBit (i - 128)
    have hbit120 : ∃ u5 : MachineState, ∃ stB : Nat,
        stB ≤ 5 ∧ Steps image u4 stB stB u5 ∧
        u5.pc = base + BitVec.ofNat 64 (4 * 153) ∧
        u5.getReg .x6 &&& 1#64 = BitVec.ofNat 64 (if b120 then 1 else 0) ∧
        RegsPreserved [.x5, .x6, .x7] u4 u5 ∧
        (∀ a, u5.getMem a = u4.getMem a) := by
      have hge64 : (!((BitVec.ofNat 64 i).ult 64#64)) = decide (64 ≤ i) := by
        simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : i < 2 ^ 64), show (64#64 : Word).toNat = 64 from rfl]
        by_cases h : i < 64 <;> simp [h, show 64 ≤ i ↔ ¬(i < 64) by omega]
      by_cases h64 : i < 64
      · have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 144) := by
          simp only [hu4, SymState.toState_pc, usSymR0cStore0.res, E.eval, CmpOp.eval,
            hreg_s3 .x9 (by decide), hx9, hge64, show ¬(64 ≤ i) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubB0 : CodeAt image (base + BitVec.ofNat 64 (4 * 144)) usR0cB0 := by
          simpa [usR0cB0] using CodeAt.sub hcode 144 2 (by decide)
        have hstB0 := symRun_reloc usSymR0cB0 usIndepR0cB0 hsubB0 u4 hu4pc
          (by simp [Result.obligs, usSymR0cB0.res, Oblig.all])
        set u5 := usSymR0cB0.res.st.toState u4 _ with hu5
        refine ⟨u5, 2, by decide, Steps.of_eq hstB0 (by rw [show usSymR0cB0.res.steps = 2 from rfl])
            (by rw [show usSymR0cB0.res.cycles = 2 from rfl]),
          by simp only [hu5, SymState.toState_pc, usSymR0cB0.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
          ?_, (SymState.regsPreserved (clob := [.x6]) (by decide) u4 _).mono (by decide),
          SymState.memEq_of_nil usMemR0cB0 u4 _⟩
        simp only [hu5, SymState.toState_getReg, usSymR0cB0.res, RegFile.get, E.eval, BinOp.eval,
          hreg_s4 .x22 (by decide), hreg_s4 .x9 (by decide), hx22, hx9,
          bv_ofNat_toNat_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt h64]
        have hb_eq : b120 = raw.getLsbD (BIT_OFF_MID + i) := by dsimp only [b120]; rw [if_pos (by omega)]
        rw [hb_eq]; apply BitVec.eq_of_getLsbD_eq; intro b hb
        rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
          BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
        by_cases hb0 : b = 0
        · subst hb0; simp only [show (0 : Nat) < 64 by decide, show i + 0 < 64 by omega, show i < 64 by omega,
            show Nat.testBit 1 0 = true from rfl, decide_true, Bool.true_and, Bool.and_true, Nat.add_zero]
          cases raw.getLsbD (BIT_OFF_MID + i) <;> simp
        · have h1_0 : Nat.testBit 1 b = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)))
          have h0b : (if raw.getLsbD (BIT_OFF_MID + i) then 1 else 0).testBit b = false := by
            apply Nat.testBit_lt_two_pow
            exact lt_of_lt_of_le (by split_ifs <;> decide : (if raw.getLsbD (BIT_OFF_MID + i) then 1 else 0) < 2 ^ 1)
              (Nat.pow_le_pow_right (by decide) (by omega))
          simp only [hb, h1_0, h0b, decide_true, Bool.and_false, Bool.true_and]
      · have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 146) := by
          simp only [hu4, SymState.toState_pc, usSymR0cStore0.res, E.eval, CmpOp.eval,
            hreg_s3 .x9 (by decide), hx9, hge64, show 64 ≤ i by omega, decide_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubChk : CodeAt image (base + BitVec.ofNat 64 (4 * 146)) usR0cB1Chk := by
          simpa [usR0cB1Chk] using CodeAt.sub hcode 146 2 (by decide)
        have hstChk := symRun_reloc usSymR0cB1Chk usIndepR0cB1Chk hsubChk u4 hu4pc
          (by simp [Result.obligs, usSymR0cB1Chk.res, Oblig.all])
        set u4c := usSymR0cB1Chk.res.st.toState u4 _ with hu4c
        have hregChk : RegsPreserved [.x5] u4 u4c := SymState.regsPreserved (by decide) u4 _
        have hmemChk : ∀ a, u4c.getMem a = u4.getMem a := SymState.memEq_of_nil usMemR0cB1Chk u4 _
        have hge128 : (!((BitVec.ofNat 64 i).ult 128#64)) = decide (128 ≤ i) := by
          simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : i < 2 ^ 64), show (128#64 : Word).toNat = 128 from rfl]
          by_cases h : i < 128 <;> simp [h, show 128 ≤ i ↔ ¬(i < 128) by omega]
        by_cases h128 : i < 128
        · have hu4cpc : u4c.pc = base + BitVec.ofNat 64 (4 * 148) := by
            simp only [hu4c, SymState.toState_pc, usSymR0cB1Chk.res, E.eval, CmpOp.eval,
              hreg_s4 .x9 (by decide), hx9, hge128, show ¬(128 ≤ i) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          have hsubB1 : CodeAt image (base + BitVec.ofNat 64 (4 * 148)) usR0cB1Body := by
            simpa [usR0cB1Body] using CodeAt.sub hcode 148 3 (by decide)
          have hstB1 := symRun_reloc usSymR0cB1Body usIndepR0cB1Body hsubB1 u4c hu4cpc
            (by simp [Result.obligs, usSymR0cB1Body.res, Oblig.all])
          set u5 := usSymR0cB1Body.res.st.toState u4c _ with hu5
          have hsh64 : (BitVec.ofNat 64 i + 18446744073709551552#64).toNat % 64 = i - 64 := by
            rw [show (18446744073709551552#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 64) from rfl,
              bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
              bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          refine ⟨u5, 5, le_rfl, Steps.of_eq (hstChk.trans hstB1)
              (by rw [show usSymR0cB1Chk.res.steps = 2 from rfl, show usSymR0cB1Body.res.steps = 3 from rfl])
              (by rw [show usSymR0cB1Chk.res.cycles = 2 from rfl, show usSymR0cB1Body.res.cycles = 3 from rfl]),
            by simp only [hu5, SymState.toState_pc, usSymR0cB1Body.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
            ?_, (hregChk.mono (by decide)).trans ((SymState.regsPreserved (clob := [.x6, .x7]) (by decide) u4c _).mono (by decide))
              (fun _ h => h) (fun _ h => h),
            fun a => by rw [SymState.memEq_of_nil usMemR0cB1Body, hmemChk]⟩
          simp only [hu5, SymState.toState_getReg, usSymR0cB1Body.res, RegFile.get, E.eval, BinOp.eval,
            hregChk .x23 (by decide), hregChk .x9 (by decide), hreg_s4 .x23 (by decide), hreg_s4 .x9 (by decide),
            hx23, hx9, hsh64]
          have hb_eq : b120 = raw.getLsbD (BIT_OFF_MID + i) := by dsimp only [b120]; rw [if_pos h128]
          rw [hb_eq]; apply BitVec.eq_of_getLsbD_eq; intro b hb
          rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
            BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
          by_cases hb0 : b = 0
          · subst hb0; simp only [show (0 : Nat) < 64 by decide, show i - 64 + 0 < 64 by omega,
              show i - 64 < 64 by omega,
              show Nat.testBit 1 0 = true from rfl, decide_true, Bool.true_and, Bool.and_true, Nat.add_zero,
              show BIT_OFF_MID + 64 + (i - 64) = BIT_OFF_MID + i by omega]
            cases raw.getLsbD (BIT_OFF_MID + i) <;> simp
          · have h1_0 : Nat.testBit 1 b = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)))
            have h0b : (if raw.getLsbD (BIT_OFF_MID + i) then 1 else 0).testBit b = false := by
              apply Nat.testBit_lt_two_pow
              exact lt_of_lt_of_le (by split_ifs <;> decide : (if raw.getLsbD (BIT_OFF_MID + i) then 1 else 0) < 2 ^ 1)
                (Nat.pow_le_pow_right (by decide) (by omega))
            simp only [hb, h1_0, h0b, decide_true, Bool.and_false, Bool.true_and]
        · have hu4cpc : u4c.pc = base + BitVec.ofNat 64 (4 * 151) := by
            simp only [hu4c, SymState.toState_pc, usSymR0cB1Chk.res, E.eval, CmpOp.eval,
              hreg_s4 .x9 (by decide), hx9, hge128, show 128 ≤ i by omega, decide_true, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          have hsubB2 : CodeAt image (base + BitVec.ofNat 64 (4 * 151)) usR0cB2Body := by
            simpa [usR0cB2Body] using CodeAt.sub hcode 151 2 (by decide)
          have hstB2 := symRun_reloc usSymR0cB2Body usIndepR0cB2Body hsubB2 u4c hu4cpc
            (by simp [Result.obligs, usSymR0cB2Body.res, Oblig.all])
          set u5 := usSymR0cB2Body.res.st.toState u4c _ with hu5
          have hsh128 : (BitVec.ofNat 64 i + 18446744073709551488#64).toNat % 64 = i - 128 := by
            rw [show (18446744073709551488#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 128) from rfl,
              bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
              bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          refine ⟨u5, 4, by decide, Steps.of_eq (hstChk.trans hstB2)
              (by rw [show usSymR0cB1Chk.res.steps = 2 from rfl, show usSymR0cB2Body.res.steps = 2 from rfl])
              (by rw [show usSymR0cB1Chk.res.cycles = 2 from rfl, show usSymR0cB2Body.res.cycles = 2 from rfl]),
            by simp only [hu5, SymState.toState_pc, usSymR0cB2Body.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
            ?_, (hregChk.mono (by decide)).trans ((SymState.regsPreserved (clob := [.x6, .x7]) (by decide) u4c _).mono (by decide))
              (fun _ h => h) (fun _ h => h),
            fun a => by rw [SymState.memEq_of_nil usMemR0cB2Body, hmemChk]⟩
          simp only [hu5, SymState.toState_getReg, usSymR0cB2Body.res, RegFile.get, E.eval, BinOp.eval,
            hregChk .x21 (by decide), hregChk .x9 (by decide), hreg_s4 .x21 (by decide), hreg_s4 .x9 (by decide),
            hx21, hx9, hsh128]
          have hb_eq : b120 = (digs.getD 9 0).testBit (i - 128) := by dsimp only [b120]; rw [if_neg h128]
          rw [hb_eq]; apply BitVec.eq_of_getLsbD_eq; intro b hb
          rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
            BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
          by_cases hb0 : b = 0
          · subst hb0; simp only [show (0 : Nat) < 64 by decide, show i - 128 + 0 < 64 by omega,
              show i - 128 < 64 by omega,
              show Nat.testBit 1 0 = true from rfl, decide_true, Bool.true_and, Bool.and_true, Nat.add_zero]
            cases (digs.getD 9 0).testBit (i - 128) <;> simp
          · have h1_0 : Nat.testBit 1 b = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)))
            have h0b : (if (digs.getD 9 0).testBit (i - 128) then 1 else 0).testBit b = false := by
              apply Nat.testBit_lt_two_pow
              exact lt_of_lt_of_le (by split_ifs <;> decide : (if (digs.getD 9 0).testBit (i - 128) then 1 else 0) < 2 ^ 1)
                (Nat.pow_le_pow_right (by decide) (by omega))
            simp only [hb, h1_0, h0b, decide_true, Bool.and_false, Bool.true_and]
    obtain ⟨u5, stB, hstB_le, hstB, hu5pc, hu5_6b, hregB, hmemB⟩ := hbit120
    have hreg_s5 : ∀ r, r ∉ ([.x1, .x5, .x6, .x7, .x10, .x11] : List Reg) → u5.getReg r = s.getReg r := fun r hr => by
      rw [hregB r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl <;> decide),
          hreg_s4 r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide)]
    have hdig_addr : ADDR_SMALL_DIGS + ((BitVec.ofNat 64 i + 10#64) <<< 3) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (10 + i)) := by
      rw [show (10#64 : Word) = BitVec.ofNat 64 10 from rfl, bv_ofNat_add,
        bv_shl_ofNat_eq (i + 10) 3 (by decide) (by omega), show (i + 10) * 2 ^ 3 = 8 * (10 + i) by omega]
    have hdig_toNat : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (10 + i))).toNat = 0x1a00 + 8 * (10 + i) := by
      rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hdig_val : u5.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (10 + i))) = BitVec.ofNat 64 (digs.getD (10 + i) 0) := by
      rw [hmemB, hmemS0 _ (by intro r hr; simp at hr; subst hr; omega), hmem3_s]; exact hdigs (10 + i) (by omega)
    -- `[153..169]` pack & store words 1 & 2, advance `s0, s4, s1`, check `s1 == 5`
    have hsubM : CodeAt image (base + BitVec.ofNat 64 (4 * 153)) usR0cMid := by
      simpa [usR0cMid] using CodeAt.sub hcode 153 17 (by decide)
    have hstM := symRun_reloc usSymR0cMid usIndepR0cMid hsubM u5 hu5pc
      (by simp only [Result.obligs, usSymR0cMid.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hreg_s5 .x9 (by decide), hreg_s5 .x19 (by decide), hreg_s5 .x20 (by decide), hx9, hx19, hx20,
            show (3#64 : Word).toNat % 64 = 3 from rfl, hdig_addr, BitVec.add_zero, and_true]
          exact ⟨accessValid_of_nat _ 8 (by rw [hna16_toNat]; unfold MEMORY_BYTES; omega) (by rw [hna16_toNat]; omega),
            accessValid_of_nat _ 8 (by rw [hna8_toNat]; unfold MEMORY_BYTES; omega) (by rw [hna8_toNat]; omega),
            accessValid_of_nat _ 8 (by rw [hdig_toNat]; unfold MEMORY_BYTES; omega) (by rw [hdig_toNat]; omega)⟩)
    set u6 := usSymR0cMid.res.st.toState u5 _ with hu6
    have hregM : RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x10, .x20, .x28, .x29] u5 u6 :=
      SymState.regsPreserved (by decide) u5 _
    have hmemM : MemEqOutside [(0x2000 + 32 * r0cNarrIdx i + 8, 0x2000 + 32 * r0cNarrIdx i + 24)] u5 u6 := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu6, SymState.toState_getMem, memEval_eq_of_ne u5 _ a (by
        intro kv hkv; simp only [usSymR0cMid.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl <;> (
          intro heq; have h1 := congrArg BitVec.toNat heq
          simp only [Addr.eval, E.eval, BinOp.eval, hreg_s5 .x20 (by decide), hx20] at h1
          first | rw [hna8_toNat] at h1 | rw [hna16_toNat] at h1
          omega))]
    have hadd1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    have hu6_8 : u6.getReg .x8 = BitVec.ofNat 64 (80 + 15 * (i + 1)) := by
      simp only [hu6, SymState.toState_getReg, usSymR0cMid.res, RegFile.get, E.eval, BinOp.eval,
        hreg_s5 .x8 (by decide), hx8, show (15#64 : Word) = BitVec.ofNat 64 15 from rfl, bv_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hu6_9 : u6.getReg .x9 = BitVec.ofNat 64 (i + 1) := by
      simp only [hu6, SymState.toState_getReg, usSymR0cMid.res, RegFile.get, E.eval, BinOp.eval,
        hreg_s5 .x9 (by decide), hx9, hadd1]
    have hu6_18 : u6.getReg .x18 = 134#64 := by
      rw [hregM .x18 (by decide), hreg_s5 .x18 (by decide), hx18]
    have hu6_20 : u6.getReg .x20 = ADDR_NARR + BitVec.ofNat 64 (32 * (r0cNarrIdx i + 1)) := by
      simp only [hu6, SymState.toState_getReg, usSymR0cMid.res, RegFile.get, E.eval, BinOp.eval,
        hreg_s5 .x20 (by decide), hx20, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, BitVec.add_assoc, bv_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    -- `[170..175]` NARR pointer jumps at `i + 1 = 5` (`0x3040`) and `i + 1 = 9` (`0x20a0`)
    have hne_bv : ∀ (a b : Nat), a < 2 ^ 64 → b < 2 ^ 64 →
        (BitVec.ofNat 64 a != BitVec.ofNat 64 b) = decide (a ≠ b) := fun a b ha hb => by
      by_cases h : a = b
      · subst h; simp
      · simp only [bne_iff_ne, ne_eq, decide_eq_true h]
        intro heq; have h1 := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at h1; exact h h1
    have hjump : ∃ u7 : MachineState, ∃ stJ : Nat,
        stJ ≤ 4 ∧ Steps image u6 stJ stJ u7 ∧
        u7.pc = base + BitVec.ofNat 64 (4 * 176) ∧
        u7.getReg .x20 = ADDR_NARR + BitVec.ofNat 64 (32 * r0cNarrIdx (i + 1)) ∧
        RegsPreserved [.x5, .x20] u6 u7 ∧
        (∀ a, u7.getMem a = u6.getMem a) := by
      have hne5 : (BitVec.ofNat 64 (i + 1) != 5#64) = decide (i + 1 ≠ 5) :=
        hne_bv (i + 1) 5 (by omega) (by decide)
      have hne9 : (BitVec.ofNat 64 (i + 1) != 9#64) = decide (i + 1 ≠ 9) :=
        hne_bv (i + 1) 9 (by omega) (by decide)
      by_cases hi4 : i = 4
      · subst hi4
        have hu6pc : u6.pc = base + BitVec.ofNat 64 (4 * 170) := by
          simp only [hu6, SymState.toState_pc, usSymR0cMid.res, E.eval, BinOp.eval, CmpOp.eval,
            hreg_s5 .x9 (by decide), hx9, hadd1, hne5]
          simp only [show ¬(4 + 1 ≠ 5) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubJ5 : CodeAt image (base + BitVec.ofNat 64 (4 * 170)) usR0cJump5 := by
          simpa [usR0cJump5] using CodeAt.sub hcode 170 2 (by decide)
        have hstJ5 := symRun_reloc usSymR0cJump5 usIndepR0cJump5 hsubJ5 u6 hu6pc
          (by simp [Result.obligs, usSymR0cJump5.res, Oblig.all])
        set u6a := usSymR0cJump5.res.st.toState u6 _ with hu6a
        have hregJ5 : RegsPreserved [.x20] u6 u6a := SymState.regsPreserved (by decide) u6 _
        have hmemJ5 : ∀ a, u6a.getMem a = u6.getMem a := SymState.memEq_of_nil usMemR0cJump5 u6 _
        have hu6a_pc : u6a.pc = base + BitVec.ofNat 64 (4 * 172) := by
          simp only [hu6a, SymState.toState_pc, usSymR0cJump5.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
        have hsubC9 : CodeAt image (base + BitVec.ofNat 64 (4 * 172)) usR0cChk9 := by
          simpa [usR0cChk9] using CodeAt.sub hcode 172 2 (by decide)
        have hstC9 := symRun_reloc usSymR0cChk9 usIndepR0cChk9 hsubC9 u6a hu6a_pc
          (by simp [Result.obligs, usSymR0cChk9.res, Oblig.all])
        set u7 := usSymR0cChk9.res.st.toState u6a _ with hu7
        have hregC9 : RegsPreserved [.x5] u6a u7 := SymState.regsPreserved (by decide) u6a _
        refine ⟨u7, 4, le_rfl,
          Steps.of_eq (hstJ5.trans hstC9)
            (by rw [show usSymR0cJump5.res.steps = 2 from rfl, show usSymR0cChk9.res.steps = 2 from rfl])
            (by rw [show usSymR0cJump5.res.cycles = 2 from rfl, show usSymR0cChk9.res.cycles = 2 from rfl]),
          by simp only [hu7, SymState.toState_pc, usSymR0cChk9.res, E.eval, CmpOp.eval,
               hregJ5 .x9 (by decide), hu6_9, hne9, show 4 + 1 ≠ 9 by decide, decide_true, ↓reduceIte]
             exact bv_reloc_off base _ _ _ rfl,
          by rw [hregC9 .x20 (by decide)]
             simp only [hu6a, SymState.toState_getReg, usSymR0cJump5.res, RegFile.get, E.eval, BinOp.eval]; decide,
          (hregJ5.mono (by decide)).trans (hregC9.mono (by decide)) (fun _ h => h) (fun _ h => h),
          fun a => by rw [SymState.memEq_of_nil usMemR0cChk9, hmemJ5]⟩
      · have hu6pc : u6.pc = base + BitVec.ofNat 64 (4 * 172) := by
          simp only [hu6, SymState.toState_pc, usSymR0cMid.res, E.eval, BinOp.eval, CmpOp.eval,
            hreg_s5 .x9 (by decide), hx9, hadd1, hne5, decide_eq_true (show i + 1 ≠ 5 by omega), ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubC9 : CodeAt image (base + BitVec.ofNat 64 (4 * 172)) usR0cChk9 := by
          simpa [usR0cChk9] using CodeAt.sub hcode 172 2 (by decide)
        have hstC9 := symRun_reloc usSymR0cChk9 usIndepR0cChk9 hsubC9 u6 hu6pc
          (by simp [Result.obligs, usSymR0cChk9.res, Oblig.all])
        set u6b := usSymR0cChk9.res.st.toState u6 _ with hu6b
        have hregC9 : RegsPreserved [.x5] u6 u6b := SymState.regsPreserved (by decide) u6 _
        have hmemC9 : ∀ a, u6b.getMem a = u6.getMem a := SymState.memEq_of_nil usMemR0cChk9 u6 _
        by_cases hi8 : i = 8
        · subst hi8
          have hu6b_pc : u6b.pc = base + BitVec.ofNat 64 (4 * 174) := by
            simp only [hu6b, SymState.toState_pc, usSymR0cChk9.res, E.eval, CmpOp.eval,
              hu6_9, hne9, show ¬(8 + 1 ≠ 9) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          have hsubJ9 : CodeAt image (base + BitVec.ofNat 64 (4 * 174)) usR0cJump9 := by
            simpa [usR0cJump9] using CodeAt.sub hcode 174 2 (by decide)
          have hstJ9 := symRun_reloc usSymR0cJump9 usIndepR0cJump9 hsubJ9 u6b hu6b_pc
            (by simp [Result.obligs, usSymR0cJump9.res, Oblig.all])
          set u7 := usSymR0cJump9.res.st.toState u6b _ with hu7
          have hregJ9 : RegsPreserved [.x20] u6b u7 := SymState.regsPreserved (by decide) u6b _
          refine ⟨u7, 4, le_rfl,
            Steps.of_eq (hstC9.trans hstJ9)
              (by rw [show usSymR0cChk9.res.steps = 2 from rfl, show usSymR0cJump9.res.steps = 2 from rfl])
              (by rw [show usSymR0cChk9.res.cycles = 2 from rfl, show usSymR0cJump9.res.cycles = 2 from rfl]),
            by simp only [hu7, SymState.toState_pc, usSymR0cJump9.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
            by simp only [hu7, SymState.toState_getReg, usSymR0cJump9.res, RegFile.get, E.eval, BinOp.eval]; decide,
            (hregC9.mono (by decide)).trans (hregJ9.mono (by decide)) (fun _ h => h) (fun _ h => h),
            fun a => by rw [SymState.memEq_of_nil usMemR0cJump9, hmemC9]⟩
        · have hidx_step : r0cNarrIdx i + 1 = r0cNarrIdx (i + 1) := by
            unfold r0cNarrIdx; split_ifs <;> omega
          refine ⟨u6b, 2, by decide,
            Steps.of_eq hstC9 (by rw [show usSymR0cChk9.res.steps = 2 from rfl])
              (by rw [show usSymR0cChk9.res.cycles = 2 from rfl]),
            by simp only [hu6b, SymState.toState_pc, usSymR0cChk9.res, E.eval, CmpOp.eval,
                 hu6_9, hne9, decide_eq_true (show i + 1 ≠ 9 by omega), ↓reduceIte]
               exact bv_reloc_off base _ _ _ rfl,
            by rw [hregC9 .x20 (by decide), hu6_20, hidx_step],
            hregC9.mono (by decide), hmemC9⟩
    obtain ⟨u7, stJ, hstJ_le, hstJ, hu7pc, hu7_20, hregJ, hmemJ⟩ := hjump
    -- `[176]` `bltu s1, s2, [138]`
    have hsubBr : CodeAt image (base + BitVec.ofNat 64 (4 * 176)) usR0cLoopBr := by
      simpa [usR0cLoopBr] using CodeAt.sub hcode 176 1 (by decide)
    have hstBr := symRun_reloc usSymR0cLoopBr usIndepR0cLoopBr hsubBr u7 hu7pc
      (by simp [Result.obligs, usSymR0cLoopBr.res, Oblig.all])
    set u8 := usSymR0cLoopBr.res.st.toState u7 _ with hu8
    have hregBr : RegsPreserved [] u7 u8 := SymState.regsPreserved (by decide) u7 _
    have hmemBr : ∀ a, u8.getMem a = u7.getMem a := SymState.memEq_of_nil usMemR0cLoopBr u7 _
    have hparts := mkChainNode_parts (raw.extractLsb' (120 * i) 120) b120 (digs.getD (10 + i) 0) (hdig_lt i hi)
    have hult_eq : (BitVec.ofNat 64 (i + 1)).ult 134#64 = decide (i + 1 < 134) := by
      simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : i + 1 < 2 ^ 64), show (134#64 : Word).toNat = 134 from rfl]
    have hne8_16 : ADDR_NARR + BitVec.ofNat 64 (32 * r0cNarrIdx i) + 8#64 ≠
        ADDR_NARR + BitVec.ofNat 64 (32 * r0cNarrIdx i) + 16#64 := fun h => by
      have h1 := congrArg BitVec.toNat h; rw [hna8_toNat, hna16_toNat] at h1; omega
    refine ⟨u8, 1 + 1 + 43 + 4 + stB + 17 + stJ + 1, by omega,
      Steps.of_eq (hstP.trans (hj139.trans (hstL.trans (hstS0.trans (hstB.trans (hstM.trans (hstJ.trans hstBr)))))))
        (by rw [show usSymR0cPre.res.steps = 1 from rfl, show usSymR0cStore0.res.steps = 4 from rfl,
                show usSymR0cMid.res.steps = 17 from rfl, show usSymR0cLoopBr.res.steps = 1 from rfl]; clear * -; omega)
        (by rw [show usSymR0cPre.res.cycles = 1 from rfl, show usSymR0cStore0.res.cycles = 4 from rfl,
                show usSymR0cMid.res.cycles = 17 from rfl, show usSymR0cLoopBr.res.cycles = 1 from rfl]; clear * -; omega),
      by simp only [hu8, SymState.toState_pc, usSymR0cLoopBr.res, E.eval, CmpOp.eval,
           hregJ .x9 (by decide), hregJ .x18 (by decide), hu6_9, hu6_18, hult_eq]
         by_cases hn : i + 1 < 134
         · simp only [hn, decide_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
         · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl,
      by rw [hregBr .x8 (by decide), hregJ .x8 (by decide), hu6_8],
      by rw [hregBr .x9 (by decide), hregJ .x9 (by decide), hu6_9],
      by rw [hregBr .x20 (by decide), hu7_20],
      by rw [hchain_eq i hi]
         refine ⟨?_, ?_, ?_⟩
         · rw [hmemBr, hmemJ, hmemM _ (by intro r hr; simp at hr; subst hr; omega), hmemB, hu4_lo0]; exact hparts.1
         · rw [hmemBr, hmemJ]
           simp only [hu6, SymState.toState_getMem, usSymR0cMid.res, memEval, Addr.eval, E.eval, BinOp.eval,
             hreg_s5 .x9 (by decide), hreg_s5 .x19 (by decide), hreg_s5 .x20 (by decide), hx9, hx19, hx20,
             hregB .x10 (by decide), hu4_10, hu5_6b,
             show (3#64 : Word).toNat % 64 = 3 from rfl, show (56#64 : Word).toNat % 64 = 56 from rfl,
             show (57#64 : Word).toNat % 64 = 57 from rfl, hdig_addr, BitVec.add_zero, hdig_val]
           rw [if_neg hne8_16, if_pos trivial]; exact hparts.2.1
         · rw [hmemBr, hmemJ]
           simp only [hu6, SymState.toState_getMem, usSymR0cMid.res, memEval, Addr.eval, E.eval, BinOp.eval,
             hreg_s5 .x9 (by decide), hreg_s5 .x19 (by decide), hreg_s5 .x20 (by decide), hx9, hx19, hx20,
             show (3#64 : Word).toNat % 64 = 3 from rfl, show (7#64 : Word).toNat % 64 = 7 from rfl,
             hdig_addr, BitVec.add_zero, hdig_val]
           rw [if_pos trivial]; exact hparts.2.2,
      fun r hr => by
        rw [hregBr r (by simp),
            hregJ r (by intro h; apply hr; simp [usR0cClob] at h ⊢; rcases h with rfl | rfl <;> decide),
            hregM r (by intro h; apply hr; simp [usR0cClob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
            hreg_s5 r (by intro h; apply hr; simp [usR0cClob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)],
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [hmemBr, hmemJ, hmemM a (by intro r hr; simp at hr; subst hr; omega), hmemB,
            hmemS0 a (by intro r hr; simp at hr; subst hr; omega), hmem3_s]⟩
  intro rem
  induction rem with
  | zero =>
    intro i hir s hraw hdigs hpc hx8 hx9 hx18 hx19 hx20 hx21 hx22 hx23 hprev
    have hi : i = 133 := by omega
    subst hi
    obtain ⟨u, st1, hst1_le, hst1, hupc, hu8, _, hu20, hnd, hreg1, hmem1⟩ :=
      hstep1 133 (by decide) s hraw hdigs hpc hx8 hx9 hx18 hx19 hx20 hx21 hx22 hx23
    refine ⟨u, st1, by omega, hst1, by simpa using hupc, hu8, hu20, fun k hk => ?_, hreg1,
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        exact hmem1 a (by intro r hr; simp at hr; subst hr; have := r0cNarrIdx_lt (i := 133) (by decide); omega)⟩
    by_cases hk133 : k = 133
    · subst hk133; exact hnd
    · have hne : r0cNarrIdx k ≠ r0cNarrIdx 133 := r0cNarrIdx_inj hk (by decide) hk133
      have hkl : r0cNarrIdx k < 134 := r0cNarrIdx_lt hk
      have ha0 : (ADDR_NARR + BitVec.ofNat 64 (32 * r0cNarrIdx k)).toNat = 0x2000 + 32 * r0cNarrIdx k := by
        rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      have ha8 : (ADDR_NARR + BitVec.ofNat 64 (32 * r0cNarrIdx k) + 8#64).toNat = 0x2000 + 32 * r0cNarrIdx k + 8 := by
        rw [BitVec.toNat_add, ha0, show (8#64 : Word).toNat = 8 from rfl]; omega
      have ha16 : (ADDR_NARR + BitVec.ofNat 64 (32 * r0cNarrIdx k) + 16#64).toNat = 0x2000 + 32 * r0cNarrIdx k + 16 := by
        rw [BitVec.toNat_add, ha0, show (16#64 : Word).toNat = 16 from rfl]; omega
      exact (hprev k (by omega)).of_memEqOutside hmem1
        (by intro r hr; simp at hr; subst hr; omega)
        (by intro r hr; simp at hr; subst hr; omega)
        (by intro r hr; simp at hr; subst hr; omega)
  | succ rem ih =>
    intro i hir s hraw hdigs hpc hx8 hx9 hx18 hx19 hx20 hx21 hx22 hx23 hprev
    have hi : i < 134 := by omega
    have hil : r0cNarrIdx i < 134 := r0cNarrIdx_lt hi
    obtain ⟨u, st1, hst1_le, hst1, hupc, hu8, hu9, hu20, hnd, hreg1, hmem1⟩ :=
      hstep1 i hi s hraw hdigs hpc hx8 hx9 hx18 hx19 hx20 hx21 hx22 hx23
    have hrawU : readBuffer u 80 S_BYTES = raw :=
      readBuffer_of_memEqOutside hraw hmem1 (by intro r hr; simp at hr; subst hr; right; unfold S_BYTES; omega)
    have hdigsU : SmallDigsInMem u digs 181 := fun k hk => by
      have ha : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * k)).toNat = 0x1a00 + 8 * k := by
        rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hmem1 _ (by intro r hr; simp at hr; subst hr; omega)]; exact hdigs k hk
    have hprevU : ∀ k (hk : k < i + 1), NodeAt u (ADDR_NARR + BitVec.ofNat 64 (32 * r0cNarrIdx k)) (p.chainLike ⟨k, by unfold N_CHAIN_LIKE; omega⟩) := by
      intro k hk
      by_cases hki : k = i
      · subst hki; exact hnd
      · have hne : r0cNarrIdx k ≠ r0cNarrIdx i := r0cNarrIdx_inj (by omega) hi hki
        have hkl : r0cNarrIdx k < 134 := r0cNarrIdx_lt (by omega)
        have ha0 : (ADDR_NARR + BitVec.ofNat 64 (32 * r0cNarrIdx k)).toNat = 0x2000 + 32 * r0cNarrIdx k := by
          rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
        have ha8 : (ADDR_NARR + BitVec.ofNat 64 (32 * r0cNarrIdx k) + 8#64).toNat = 0x2000 + 32 * r0cNarrIdx k + 8 := by
          rw [BitVec.toNat_add, ha0, show (8#64 : Word).toNat = 8 from rfl]; omega
        have ha16 : (ADDR_NARR + BitVec.ofNat 64 (32 * r0cNarrIdx k) + 16#64).toNat = 0x2000 + 32 * r0cNarrIdx k + 16 := by
          rw [BitVec.toNat_add, ha0, show (16#64 : Word).toNat = 16 from rfl]; omega
        exact (hprev k (by omega)).of_memEqOutside hmem1
          (by intro r hr; simp at hr; subst hr; omega)
          (by intro r hr; simp at hr; subst hr; omega)
          (by intro r hr; simp at hr; subst hr; omega)
    obtain ⟨t, stT, hstT_le, hstT, htpc, ht8, ht20, htNds, hregT, hmemT⟩ :=
      ih (i + 1) (by omega) u hrawU hdigsU (by simpa [show i + 1 < 134 by omega] using hupc)
        hu8 hu9 (by rw [hreg1 .x18 (by decide), hx18]) (by rw [hreg1 .x19 (by decide), hx19]) hu20
        (by rw [hreg1 .x21 (by decide), hx21]) (by rw [hreg1 .x22 (by decide), hx22])
        (by rw [hreg1 .x23 (by decide), hx23]) hprevU
    exact ⟨t, st1 + stT, by omega, hst1.trans hstT, htpc, ht8, ht20, htNds,
      hreg1.trans hregT (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [hmemT a (by intro r hr; simp at hr; subst hr; omega),
            hmem1 a (by intro r hr; simp at hr; subst hr; omega)]⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigR0c
