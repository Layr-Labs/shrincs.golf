import ShrincsGolfCandidate.M167_2832.Machine.VfDivmodLimbsProof

/-!
# `M167_2832` `CODE_unpack_sig` `SMALL` Loop Specifications (`VfUnpackSigLoops.lean`)

1. `us_fast_load_loop` (`CODE_VF_us_fast_load[0..7]`): loads 40 × 4 B LE limbs via `lhu+lhu+slli+or+sd`
   into `ADDR_SMALL_LIMBS[0..39]` (`8 * 40 = 320` cycles).
2. `us_head_loop` (`CODE_unpack_sig[33..42]`): extracts 11 head digits via `RO_SMALL_HEAD[0..10]` at `n = 40`.
3. `us_step1_loop` (`CODE_VF_us_small_body[5..21]`): extracts `2 × 4 = 8` base-143 step-1 digits (`11..18`)
   at `n = 37`.
4. `us_chain_loop` (`CODE_VF_us_small_body[26..46]`): extracts `31 × 4 = 124` base-135 chain digits
   (`19..142`) with dynamic limb count `nlChain k = 35 - k + (k + 4) / 8`, leaving 7 limbs.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigLoops

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafByteSpecs
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfDivmodLimbsProof

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private abbrev sliceCode (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len

private def usFastLoadPost : List (BitVec 32) := sliceCode CODE_VF_us_fast_load 2 6
private def usHeadPre      : List (BitVec 32) := sliceCode CODE_unpack_sig 33 4
private def usHeadPost     : List (BitVec 32) := sliceCode CODE_unpack_sig 38 5
private def usStep1Pre     : List (BitVec 32) := sliceCode CODE_VF_us_small_body 5 2
private def usStep1Post    : List (BitVec 32) := sliceCode CODE_VF_us_small_body 8 14
private def usChainPre     : List (BitVec 32) := sliceCode CODE_VF_us_small_body 26 6
private def usChainPost    : List (BitVec 32) := sliceCode CODE_VF_us_small_body 33 14

shrincs_block usSymFastLoadPost := symRun {} usFastLoadPost 0x1000#64 8
shrincs_block usSymHeadPre      := symRun {} usHeadPre      0x1000#64 6
shrincs_block usSymHeadPost     := symRun {} usHeadPost     0x1000#64 8
shrincs_block usSymStep1Pre     := symRun {} usStep1Pre     0x1000#64 4
shrincs_block usSymStep1Post    := symRun {} usStep1Post    0x1000#64 18
shrincs_block usSymChainPre     := symRun {} usChainPre     0x1000#64 8
shrincs_block usSymChainPost    := symRun {} usChainPost    0x1000#64 18

private theorem usIndepFastLoadPost : allPcIndep usFastLoadPost = true := rfl
private theorem usIndepHeadPre      : allPcIndep usHeadPre      = true := rfl
private theorem usIndepHeadPost     : allPcIndep usHeadPost     = true := rfl
private theorem usIndepStep1Pre     : allPcIndep usStep1Pre     = true := rfl
private theorem usIndepStep1Post    : allPcIndep usStep1Post    = true := rfl
private theorem usIndepChainPre     : allPcIndep usChainPre     = true := rfl
private theorem usIndepChainPost    : allPcIndep usChainPost    = true := rfl

private theorem usMemHeadPre  : usSymHeadPre.res.st.mem  = [] := rfl
private theorem usMemStep1Pre : usSymStep1Pre.res.st.mem = [] := rfl
private theorem usMemChainPre : usSymChainPre.res.st.mem = [] := rfl

private theorem fl_lhu_0 : CODE_VF_us_fast_load[0]? = some 0x00045283#32 := by decide
private theorem fl_lhu_1 : CODE_VF_us_fast_load[1]? = some 0x00245303#32 := by decide
private theorem dec_lhu_0 : decodeInstruction 0x00045283#32 = some (.base (.LHU .x5 .x8 0#12)) := rfl
private theorem dec_lhu_1 : decodeInstruction 0x00245303#32 = some (.base (.LHU .x6 .x8 2#12)) := rfl

private theorem us_jal_37 : CODE_unpack_sig[37]? = some 0xf2dff0ef#32 := by decide
private theorem sb_jal_7  : CODE_VF_us_small_body[7]?  = some 0xc21fe0ef#32 := by decide
private theorem sb_jal_32 : CODE_VF_us_small_body[32]? = some 0xbbdfe0ef#32 := by decide

private theorem dec_jal_37   : decodeInstruction 0xf2dff0ef#32 = some (.base (.JAL .x1 0x1fff2c#21)) := rfl
private theorem dec_sb_jal_7 : decodeInstruction 0xc21fe0ef#32 = some (.base (.JAL .x1 0x1fec20#21)) := rfl
private theorem dec_sb_jal_32 : decodeInstruction 0xbbdfe0ef#32 = some (.base (.JAL .x1 0x1febbc#21)) := rfl

private theorem Steps.of_lhu {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LHU rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 2 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getHalfword (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LHU rd rs1 off)) =
      some ((s.setReg rd ((s.getHalfword (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

/-- Fast loop `CODE_VF_us_fast_load[0..7]` loading 40 × 4 B LE limbs into `ADDR_SMALL_LIMBS[0..39]`. -/
theorem us_fast_load_loop {image : Image} {flBase : Word}
    (hfl : CodeAt image flBase CODE_VF_us_fast_load)
    (raw : Sig) :
    ∀ (rem k : Nat) (_hkr : k + (rem + 1) = 40) (s : MachineState),
      readBuffer s 80 S_BYTES = raw →
      s.pc = flBase →
      s.getReg .x8 = BitVec.ofNat 64 (0xaa2 + 4 * k) →
      s.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k) →
      s.getReg .x18 = BitVec.ofNat 64 0x1940 →
      (∀ i < k, s.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)) =
        BitVec.ofNat 64 (((raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat / 2 ^ (32 * i)) % 2 ^ 32)) →
      ∃ t : MachineState,
        Steps image s (8 * (rem + 1)) (8 * (rem + 1)) t ∧
        t.pc = flBase + BitVec.ofNat 64 (4 * 8) ∧
        t.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * 40) ∧
        (∀ i < 40, t.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)) =
          BitVec.ofNat 64 (((raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat / 2 ^ (32 * i)) % 2 ^ 32)) ∧
        RegsPreserved [.x5, .x6, .x8, .x9] s t ∧
        MemEqOutside [(0x1800 + 8 * k, 0x1940)] s t := by
  have hstep1 : ∀ (k : Nat) (hk : k < 40) (s : MachineState)
      (hraw : readBuffer s 80 S_BYTES = raw)
      (hpc : s.pc = flBase)
      (hx8 : s.getReg .x8 = BitVec.ofNat 64 (0xaa2 + 4 * k))
      (hx9 : s.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k))
      (hx18 : s.getReg .x18 = BitVec.ofNat 64 0x1940)
      (hpre : ∀ i < k, s.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)) =
        BitVec.ofNat 64 (((raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat / 2 ^ (32 * i)) % 2 ^ 32)),
      ∃ u : MachineState,
        Steps image s 8 8 u ∧
        u.pc = flBase + BitVec.ofNat 64 (4 * (if k + 1 < 40 then 0 else 8)) ∧
        u.getReg .x8 = BitVec.ofNat 64 (0xaa2 + 4 * (k + 1)) ∧
        u.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (k + 1)) ∧
        (∀ i < k + 1, u.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)) =
          BitVec.ofNat 64 (((raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat / 2 ^ (32 * i)) % 2 ^ 32)) ∧
        RegsPreserved [.x5, .x6, .x8, .x9] s u ∧
        MemEqOutside [(0x1800 + 8 * k, 0x1800 + 8 * (k + 1))] s u := by
    intro k hk s hraw hpc hx8 hx9 hx18 hpre
    have ha0_toNat : (BitVec.ofNat 64 (0xaa2 + 4 * k)).toNat = 0xaa2 + 4 * k := bv_ofNat_toNat_of_lt (by omega)
    have ha0_add : s.getReg .x8 + signExtend12 0#12 = BitVec.ofNat 64 (0xaa2 + 4 * k) := by
      rw [hx8]; simp [signExtend12]
    have hv0 : accessValid (s.getReg .x8 + signExtend12 0#12) 2 = true := by
      rw [ha0_add]; exact accessValid_of_nat _ 2 (by rw [ha0_toNat]; unfold MEMORY_BYTES; omega) (by rw [ha0_toNat]; omega)
    have hf0 : fetch image s = some (.base (.LHU .x5 .x8 0#12)) := by
      rw [CodeAt.fetch_at hfl 0 _ fl_lhu_0 s (by simpa using hpc), dec_lhu_0]
    have hst0 := Steps.of_lhu hf0 hv0
    set u1 := (s.setReg .x5 ((s.getHalfword (s.getReg .x8 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64) with hu1
    have hu1pc : u1.pc = flBase + BitVec.ofNat 64 (4 * 1) := by change s.pc + 4#64 = _; rw [hpc]
    have hu1_8 : u1.getReg .x8 = BitVec.ofNat 64 (0xaa2 + 4 * k) := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx8]
    have ha2_eq : u1.getReg .x8 + signExtend12 2#12 = BitVec.ofNat 64 (0xaa2 + 4 * k) + 2#64 := by
      rw [hu1_8]; rfl
    have ha2_toNat : (BitVec.ofNat 64 (0xaa2 + 4 * k) + 2#64).toNat = 0xaa2 + 4 * k + 2 := by
      rw [BitVec.toNat_add, ha0_toNat, show (2#64 : Word).toNat = 2 from rfl]; omega
    have hv1 : accessValid (u1.getReg .x8 + signExtend12 2#12) 2 = true := by
      rw [ha2_eq]; exact accessValid_of_nat _ 2 (by rw [ha2_toNat]; unfold MEMORY_BYTES; omega) (by rw [ha2_toNat]; omega)
    have hf1 : fetch image u1 = some (.base (.LHU .x6 .x8 2#12)) := by
      rw [CodeAt.fetch_at hfl 1 _ fl_lhu_1 u1 hu1pc, dec_lhu_1]
    have hst1 := Steps.of_lhu hf1 hv1
    set u2 := (u1.setReg .x6 ((u1.getHalfword (u1.getReg .x8 + signExtend12 2#12)).zeroExtend 64)).setPC (u1.pc + 4#64) with hu2
    have hu2pc : u2.pc = flBase + BitVec.ofNat 64 (4 * 2) := by
      change u1.pc + 4#64 = _; rw [hu1pc, BitVec.add_assoc]; rfl
    have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by
      rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hreg2_s : ∀ r, r ∉ ([.x5, .x6] : List Reg) → u2.getReg r = s.getReg r := fun r hr => by
      rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide),
          hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide)]
    have hu2_5 : u2.getReg .x5 = (s.getHalfword (BitVec.ofNat 64 (0xaa2 + 4 * k))).zeroExtend 64 := by
      rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), ha0_add]
    have hu2_6 : u2.getReg .x6 = (s.getHalfword (BitVec.ofNat 64 (0xaa2 + 4 * k) + 2#64)).zeroExtend 64 := by
      rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), ha2_eq]
      unfold MachineState.getHalfword
      rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have haddrK_toNat : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k)).toNat = 0x1800 + 8 * k := by
      rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsubP : CodeAt image (flBase + BitVec.ofNat 64 (4 * 2)) usFastLoadPost := by
      simpa [usFastLoadPost, sliceCode] using CodeAt.sub hfl 2 6 (by decide)
    have hoblP : usSymFastLoadPost.res.obligs u2 := by
      simp only [Result.obligs, usSymFastLoadPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hreg2_s .x9 (by decide), hx9, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [haddrK_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddrK_toNat]; omega)
    have hstP := symRun_reloc usSymFastLoadPost usIndepFastLoadPost hsubP u2 hu2pc hoblP
    set u3 := usSymFastLoadPost.res.st.toState u2 _ with hu3
    have hregP : RegsPreserved [.x5, .x6, .x8, .x9] u2 u3 := SymState.regsPreserved (by decide) u2 _
    have hnext9 : ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k) + 8#64 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (k + 1)) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add]
      exact congrArg (ADDR_SMALL_LIMBS + BitVec.ofNat 64 ·) (by omega)
    have hult_eq : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (k + 1))).ult (BitVec.ofNat 64 0x1940) = decide (k + 1 < 40) := by
      have ha : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (k + 1))).toNat = 0x1800 + 8 * (k + 1) := by
        rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      simp only [BitVec.ult, ha, bv_ofNat_toNat_of_lt (by decide : 0x1940 < 2 ^ 64)]
      by_cases h : k + 1 < 40
      · rw [decide_eq_true (by omega), decide_eq_true h]
      · rw [decide_eq_false (by omega), decide_eq_false h]
    have hmem_s3 : MemEqOutside [(0x1800 + 8 * k, 0x1800 + 8 * (k + 1))] s u3 := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu3, SymState.toState_getMem, memEval_eq_of_ne u2 _ a (by
        intro kv hkv; simp only [usSymFastLoadPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hreg2_s .x9 (by decide), hx9, BitVec.add_zero] at h1
        rw [haddrK_toNat] at h1; omega), hmem2]
    have hlimb_val : (s.getHalfword (BitVec.ofNat 64 (0xaa2 + 4 * k))).zeroExtend 64 |||
        ((s.getHalfword (BitVec.ofNat 64 (0xaa2 + 4 * k) + 2#64)).zeroExtend 64 <<< 16) =
        BitVec.ofNat 64 (((raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat / 2 ^ (32 * k)) % 2 ^ 32) := by
      rw [lhu_pair_eq_readBuffer4 (by rw [ha0_toNat]; omega) (by rw [ha0_toNat]; omega), ha0_toNat,
        small_limb4_of_readBuffer hraw k hk]
    refine ⟨u3, Steps.of_eq (hst0.trans (hst1.trans hstP))
        (by rw [show usSymFastLoadPost.res.steps = 6 from rfl])
        (by rw [show usSymFastLoadPost.res.cycles = 6 from rfl]),
      by simp only [hu3, SymState.toState_pc, usSymFastLoadPost.res, E.eval, BinOp.eval, CmpOp.eval,
           hreg2_s .x9 (by decide), hreg2_s .x18 (by decide), hx9, hx18, hnext9, hult_eq]
         by_cases h : k + 1 < 40
         · simp only [h, decide_true, ↓reduceIte]; exact bv_reloc_off flBase _ _ _ rfl
         · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off flBase _ _ _ rfl,
      by simp only [hu3, SymState.toState_getReg, usSymFastLoadPost.res, RegFile.get, E.eval, BinOp.eval,
           hreg2_s .x8 (by decide), hx8, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]
         exact congrArg (BitVec.ofNat 64) (by omega),
      by simp only [hu3, SymState.toState_getReg, usSymFastLoadPost.res, RegFile.get, E.eval, BinOp.eval,
           hreg2_s .x9 (by decide), hx9, hnext9],
      fun i hi => by
        by_cases hik : i = k
        · subst hik
          simp only [hu3, SymState.toState_getMem, usSymFastLoadPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
            hreg2_s .x9 (by decide), hx9, hu2_5, hu2_6, BitVec.add_zero,
            show (16#64 : Word).toNat % 64 = 16 from rfl, ↓reduceIte, hlimb_val]
        · have ha : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)).toNat = 0x1800 + 8 * i := by
            rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
          rw [hmem_s3 _ (by intro r hr; simp at hr; subst hr; omega)]
          exact hpre i (by omega),
      fun r hr => by
        rw [hregP r hr, hreg2_s r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl <;> decide)],
      hmem_s3⟩
  intro rem
  induction rem with
  | zero =>
    intro k hkr s hraw hpc hx8 hx9 hx18 hpre
    have hk39 : k = 39 := by omega
    subst hk39
    obtain ⟨u, hst, hupc, _, hu9, hlim, hreg, hmem⟩ := hstep1 39 (by decide) s hraw hpc hx8 hx9 hx18 hpre
    exact ⟨u, hst, by simpa using hupc, hu9, hlim, hreg, hmem⟩
  | succ rem ih =>
    intro k hkr s hraw hpc hx8 hx9 hx18 hpre
    obtain ⟨u, hst1, hupc, hu8, hu9, hlim1, hreg1, hmem1⟩ := hstep1 k (by omega) s hraw hpc hx8 hx9 hx18 hpre
    have hrawU : readBuffer u 80 S_BYTES = raw := by
      rw [← hraw]; apply BitVec.eq_of_getLsbD_eq; intro b hb
      rw [readBuffer_getLsbD u 80 S_BYTES b hb, readBuffer_getLsbD s 80 S_BYTES b hb]
      unfold MachineState.getByte
      rw [hmem1 _ (by intro r hr; simp at hr; subst hr; left
                      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold S_BYTES at hb; omega)]
                      unfold S_BYTES at hb; omega)]
    obtain ⟨t, hstT, htpc, ht9, htLim, hregT, hmemT⟩ :=
      ih (k + 1) (by omega) u hrawU (by simpa [show k + 1 < 40 by omega] using hupc) hu8 hu9
        (by rw [hreg1 .x18 (by decide), hx18]) hlim1
    refine ⟨t, Steps.of_eq (hst1.trans hstT) (by omega) (by omega), htpc, ht9, htLim,
      hreg1.trans hregT (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [hmemT a (by intro r hr; simp at hr; subst hr; omega),
            hmem1 a (by intro r hr; simp at hr; subst hr; omega)]⟩

/-- Loop `CODE_unpack_sig[33..42]` extracting the 11 head digits via `RO_SMALL_HEAD[0..10]` at `n = 40`. -/
theorem us_head_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unpack_sig)
    (hdml : CodeAt image (base - 0x40#64) CODE_divmod_limbs32)
    (hbase4 : base.toNat % 4 = 0) (v0 : Nat) :
    ∀ (rem k : Nat) (_hkr : k + (rem + 1) = 11) (s : MachineState),
      RodataAt s →
      LimbsInMem s 40 (v0 / (smallHeadList.take k).prod) →
      SmallDigsInMem s (FracCodec.decode smallRadList v0) k →
      s.pc = base + BitVec.ofNat 64 (4 * 33) →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x9 = 11#64 →
      s.getReg .x18 = DATA_BASE + RO_SMALL_HEAD →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      ∃ t : MachineState,
        Steps image s (338 * (rem + 1)) (578 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 43) ∧
        LimbsInMem t 40 (v0 / smallHeadList.prod) ∧
        SmallDigsInMem t (FracCodec.decode smallRadList v0) 11 ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x28, .x29] s t ∧
        MemEqOutside [(0x1800, 0x1960), (0x1a00 + 8 * k, 0x1a58)] s t := by
  have hstep1 : ∀ (k : Nat) (hk : k < 11) (s : MachineState)
      (hro : RodataAt s)
      (hlimbs : LimbsInMem s 40 (v0 / (smallHeadList.take k).prod))
      (hdigs : SmallDigsInMem s (FracCodec.decode smallRadList v0) k)
      (hpc : s.pc = base + BitVec.ofNat 64 (4 * 33))
      (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
      (hx9 : s.getReg .x9 = 11#64)
      (hx18 : s.getReg .x18 = DATA_BASE + RO_SMALL_HEAD)
      (hx19 : s.getReg .x19 = ADDR_SMALL_DIGS),
      ∃ u : MachineState,
        Steps image s 338 578 u ∧
        u.pc = base + BitVec.ofNat 64 (4 * (if k + 1 < 11 then 33 else 43)) ∧
        u.getReg .x8 = BitVec.ofNat 64 (k + 1) ∧
        LimbsInMem u 40 (v0 / (smallHeadList.take (k + 1)).prod) ∧
        SmallDigsInMem u (FracCodec.decode smallRadList v0) (k + 1) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x28, .x29] s u ∧
        MemEqOutside [(0x1800, 0x1960), (0x1a00 + 8 * k, 0x1a00 + 8 * (k + 1))] s u := by
    intro k hk s hro hlimbs hdigs hpc hx8 hx9 hx18 hx19
    have hk8 : BitVec.ofNat 64 k <<< 3 = BitVec.ofNat 64 (8 * k) := by
      rw [bv_shl_ofNat_eq k 3 (by decide) (by omega), show k * 2 ^ 3 = 8 * k by omega]
    have hro_addr_toNat : (DATA_BASE + RO_SMALL_HEAD + BitVec.ofNat 64 (8 * k)).toNat = 0xfffac0 + 8 * k := by
      rw [BitVec.toNat_add, show (DATA_BASE + RO_SMALL_HEAD).toNat = 0xfffac0 from rfl,
        bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsubP : CodeAt image (base + BitVec.ofNat 64 (4 * 33)) usHeadPre := by
      simpa [usHeadPre, sliceCode] using CodeAt.sub hcode 33 4 (by decide)
    have hoblP : usSymHeadPre.res.obligs s := by
      simp only [Result.obligs, usSymHeadPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx8, hx18, show (3#64 : Word).toNat % 64 = 3 from rfl, hk8, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [hro_addr_toNat]; unfold MEMORY_BYTES; omega) (by rw [hro_addr_toNat]; omega)
    have hstP := symRun_reloc usSymHeadPre usIndepHeadPre hsubP s hpc hoblP
    set u1 := usSymHeadPre.res.st.toState s _ with hu1
    have hregP : RegsPreserved [.x5, .x6, .x10, .x11] s u1 := SymState.regsPreserved (by decide) s _
    have hmemP : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil usMemHeadPre s _
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 37) := by
      simp only [hu1, SymState.toState_pc, usSymHeadPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hf_jal : fetch image u1 = some (.base (.JAL .x1 0x1fff2c#21)) := by
      rw [CodeAt.fetch_at hcode 37 _ us_jal_37 u1 hu1pc, dec_jal_37]
    have hjal := Steps.of_jal_ra hf_jal
    set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1fff2c#21) with hu2
    have hu2pc : u2.pc = base - 0x40#64 := by
      change u1.pc + signExtend21 0x1fff2c#21 = base - 0x40#64
      rw [hu1pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 37) + signExtend21 0x1fff2c#21 = -0x40#64 by decide,
        ← sub_eq_add_neg]
    have hradB := smallHeadRad_bounds k hk
    obtain ⟨u3, hstD, hu3pc, hu3_10, hlimbs3, hregD, hmemD⟩ :=
      divmodLimbs32_spec hdml 40 (v0 / (smallHeadList.take k).prod) (smallHeadRad k) (by decide) (by decide)
        hradB.1 hradB.2 u2 hu2pc
        ⟨hlimbs.1, fun i hi => by rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemP]; exact hlimbs.2 i hi⟩
        (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
            simp only [hu1, SymState.toState_getReg, usSymHeadPre.res, RegFile.get, E.eval, BinOp.eval,
              hx8, hx18, show (3#64 : Word).toNat % 64 = 3 from rfl, hk8, BitVec.add_zero, hro.smallHead k hk])
        (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
            simp [hu1, usSymHeadPre.res, RegFile.get, E.eval])
    have hu3pc' : u3.pc = base + BitVec.ofNat 64 (4 * 38) := by
      rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]
      exact jal_ret_pc_eq hbase4 37 (by decide)
    have hu3_8 : u3.getReg .x8 = BitVec.ofNat 64 k := by
      rw [hregD .x8 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregP .x8 (by decide), hx8]
    have hu3_9 : u3.getReg .x9 = 11#64 := by
      rw [hregD .x9 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregP .x9 (by decide), hx9]
    have hu3_19 : u3.getReg .x19 = ADDR_SMALL_DIGS := by
      rw [hregD .x19 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregP .x19 (by decide), hx19]
    have hdigAddr_toNat : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * k)).toNat = 0x1a00 + 8 * k := by
      rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsubQ : CodeAt image (base + BitVec.ofNat 64 (4 * 38)) usHeadPost := by
      simpa [usHeadPost, sliceCode] using CodeAt.sub hcode 38 5 (by decide)
    have hoblQ : usSymHeadPost.res.obligs u3 := by
      simp only [Result.obligs, usSymHeadPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu3_8, hu3_19, show (3#64 : Word).toNat % 64 = 3 from rfl, hk8, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [hdigAddr_toNat]; unfold MEMORY_BYTES; omega) (by rw [hdigAddr_toNat]; omega)
    have hstQ := symRun_reloc usSymHeadPost usIndepHeadPost hsubQ u3 hu3pc' hoblQ
    set u4 := usSymHeadPost.res.st.toState u3 _ with hu4
    have hregQ : RegsPreserved [.x5, .x6, .x8] u3 u4 := SymState.regsPreserved (by decide) u3 _
    have hmemQ : MemEqOutside [(0x1a00 + 8 * k, 0x1a00 + 8 * (k + 1))] u3 u4 := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu4, SymState.toState_getMem, memEval_eq_of_ne u3 _ a (by
        intro kv hkv; simp only [usSymHeadPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hu3_8, hu3_19, show (3#64 : Word).toNat % 64 = 3 from rfl,
          hk8, BitVec.add_zero] at h1
        rw [hdigAddr_toNat] at h1; omega)]
    have hmem_s4 : MemEqOutside [(0x1800, 0x1960), (0x1a00 + 8 * k, 0x1a00 + 8 * (k + 1))] s u4 := by
      intro a ha
      have h0 := ha _ List.mem_cons_self
      have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hmemQ a (by intro r hr; simp at hr; subst hr; omega),
          hmemD a (by intro r hr; simp at hr; subst hr; omega),
          hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemP]
    have hprod_step : (smallHeadList.take k).prod * smallHeadRad k = (smallHeadList.take (k + 1)).prod := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by rw [smallHeadList_len]; exact hk), Option.toList_some,
        List.prod_append, List.prod_singleton, smallHeadRad_eq k hk,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [smallHeadList_len]; exact hk), Option.getD_some]
    have hdig_k : (v0 / (smallHeadList.take k).prod) % smallHeadRad k =
        (FracCodec.decode smallRadList v0).getD k 0 := by
      have hdrop : smallHeadList.drop k = smallHeadList[k]'(by rw [smallHeadList_len]; exact hk) :: smallHeadList.drop (k + 1) :=
        List.drop_eq_getElem_cons (by rw [smallHeadList_len]; exact hk)
      have hrad_k : smallHeadRad k = smallHeadList[k]'(by rw [smallHeadList_len]; exact hk) := by
        rw [smallHeadRad_eq k hk, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [smallHeadList_len]; exact hk), Option.getD_some]
      have hsplit : smallHeadList = smallHeadList.take k ++ (smallHeadRad k :: smallHeadList.drop (k + 1)) := by
        rw [hrad_k, ← hdrop, List.take_append_drop]
      have hrad_split : smallRadList = smallHeadList.take k ++
          (smallHeadRad k :: (smallHeadList.drop (k + 1) ++ List.replicate 8 143 ++ smallTailList)) := by
        conv_lhs => rw [smallRadList_eq_split, hsplit]
        simp only [List.append_assoc, List.cons_append]
      have hlen : (FracCodec.decode (smallHeadList.take k) v0).length = k := by
        rw [FracCodec.length_decode, List.length_take]; simp [smallHeadList_len]; omega
      conv_rhs => rw [hrad_split, decode_append, FracCodec.decode_cons]
      have hget := decode_getD_append_right (FracCodec.decode (smallHeadList.take k) v0)
        ((v0 / (smallHeadList.take k).prod) % smallHeadRad k ::
          FracCodec.decode (smallHeadList.drop (k + 1) ++ List.replicate 8 143 ++ smallTailList)
            (v0 / (smallHeadList.take k).prod / smallHeadRad k)) 0
      rw [hlen, Nat.add_zero] at hget
      exact hget.symm
    have hadd1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    have hult_eq : (BitVec.ofNat 64 (k + 1)).ult 11#64 = decide (k + 1 < 11) := by
      simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : k + 1 < 2 ^ 64), show (11#64 : Word).toNat = 11 from rfl]
    refine ⟨u4, Steps.of_eq (hstP.trans (hjal.trans (hstD.trans hstQ)))
        (by rw [show usSymHeadPre.res.steps = 4 from rfl, show usSymHeadPost.res.steps = 5 from rfl])
        (by rw [show usSymHeadPre.res.cycles = 4 from rfl, show usSymHeadPost.res.cycles = 5 from rfl]),
      by simp only [hu4, SymState.toState_pc, usSymHeadPost.res, E.eval, BinOp.eval, CmpOp.eval,
           hu3_8, hu3_9, hadd1, hult_eq]
         by_cases h : k + 1 < 11
         · simp only [h, decide_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
         · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl,
      by simp only [hu4, SymState.toState_getReg, usSymHeadPost.res, RegFile.get, E.eval, BinOp.eval, hu3_8, hadd1],
      by rw [Nat.div_div_eq_div_mul, hprod_step] at hlimbs3
         exact hlimbs3.of_memEqOutside (by decide) hmemQ (by intro r hr; simp at hr; subst hr; omega),
      fun i hi => by
        by_cases hik : i = k
        · subst hik
          simp only [hu4, SymState.toState_getMem, usSymHeadPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
            hu3_8, hu3_19, hu3_10, show (3#64 : Word).toNat % 64 = 3 from rfl, hk8, BitVec.add_zero, ↓reduceIte, hdig_k]
        · have ha : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1a00 + 8 * i := by
            rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
          rw [hmem_s4 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]
          exact hdigs i (by omega),
      fun r hr => by
        have h1 : u4.getReg r = u3.getReg r := hregQ r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl <;> decide)
        have h2 : u3.getReg r = u2.getReg r := hregD r (by intro h; apply hr; simp [divmodLimbs32Clob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        have h3 : u2.getReg r = u1.getReg r := by
          rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide)]
        have h4 : u1.getReg r = s.getReg r := hregP r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> decide)
        exact h1.trans (h2.trans (h3.trans h4)),
      hmem_s4⟩
  intro rem
  induction rem with
  | zero =>
    intro k hkr s hro hlimbs hdigs hpc hx8 hx9 hx18 hx19
    have hk10 : k = 10 := by omega
    subst hk10
    obtain ⟨u, hst, hupc, _, hlim, hdg, hreg, hmem⟩ := hstep1 10 (by decide) s hro hlimbs hdigs hpc hx8 hx9 hx18 hx19
    exact ⟨u, hst, by simpa using hupc, by simpa [show smallHeadList.take 11 = smallHeadList from rfl] using hlim,
      hdg, hreg, hmem⟩
  | succ rem ih =>
    intro k hkr s hro hlimbs hdigs hpc hx8 hx9 hx18 hx19
    obtain ⟨u, hst1, hupc, hu8, hlim1, hdg1, hreg1, hmem1⟩ :=
      hstep1 k (by omega) s hro hlimbs hdigs hpc hx8 hx9 hx18 hx19
    have hroU : RodataAt u := hro.of_memEqOutside hmem1
      (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> unfold RODATA_LO <;> omega)
    obtain ⟨t, hstT, htpc, htLim, htDg, hregT, hmemT⟩ :=
      ih (k + 1) (by omega) u hroU hlim1 hdg1 (by simpa [show k + 1 < 11 by omega] using hupc) hu8
        (by rw [hreg1 .x9 (by decide), hx9]) (by rw [hreg1 .x18 (by decide), hx18])
        (by rw [hreg1 .x19 (by decide), hx19])
    refine ⟨t, Steps.of_eq (hst1.trans hstT) (by omega) (by omega), htpc, htLim, htDg,
      hreg1.trans hregT (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hmemT a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
            hmem1 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]⟩

/-- Loop `CODE_VF_us_small_body[5..21]` extracting `2 × 4 = 8` base-143 step-1 digits (`11..18`) at `n = 37`. -/
theorem us_step1_loop {image : Image} {sbBase : Word}
    (hsb : CodeAt image sbBase CODE_VF_us_small_body)
    (hdml : CodeAt image (sbBase - 0x13c4#64) CODE_divmod_limbs32)
    (hsb4 : sbBase.toNat % 4 = 0) (v0 : Nat) :
    ∀ (rem k : Nat) (_hkr : k + (rem + 1) = 2) (s : MachineState),
      LimbsInMem s 37 (v0 / (smallHeadList.prod * 143 ^ (4 * k))) →
      SmallDigsInMem s (FracCodec.decode smallRadList v0) (11 + 4 * k) →
      s.pc = sbBase + BitVec.ofNat 64 (4 * 5) →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x9 = 2#64 →
      s.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (11 + 4 * k)) →
      s.getReg .x20 = BitVec.ofNat 64 (143 ^ 4) →
      ∃ t : MachineState,
        Steps image s (321 * (rem + 1)) (561 * (rem + 1)) t ∧
        t.pc = sbBase + BitVec.ofNat 64 (4 * 22) ∧
        t.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 19) ∧
        LimbsInMem t 37 (v0 / (smallHeadList.prod * 143 ^ 8)) ∧
        SmallDigsInMem t (FracCodec.decode smallRadList v0) 19 ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x18, .x28, .x29] s t ∧
        MemEqOutside [(0x1800, 0x1960), (0x1a00 + 8 * (11 + 4 * k), 0x1a00 + 8 * 19)] s t := by
  have h143_4_lt : (143 : Nat) ^ 4 < 2 ^ 32 := by decide
  have h143_4_pos : (0 : Nat) < 143 ^ 4 := by decide
  have hstep1 : ∀ (k : Nat) (hk : k < 2) (s : MachineState)
      (hlimbs : LimbsInMem s 37 (v0 / (smallHeadList.prod * 143 ^ (4 * k))))
      (hdigs : SmallDigsInMem s (FracCodec.decode smallRadList v0) (11 + 4 * k))
      (hpc : s.pc = sbBase + BitVec.ofNat 64 (4 * 5))
      (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
      (hx9 : s.getReg .x9 = 2#64)
      (hx18 : s.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (11 + 4 * k)))
      (hx20 : s.getReg .x20 = BitVec.ofNat 64 (143 ^ 4)),
      ∃ u : MachineState,
        Steps image s 321 561 u ∧
        u.pc = sbBase + BitVec.ofNat 64 (4 * (if k + 1 < 2 then 5 else 22)) ∧
        u.getReg .x8 = BitVec.ofNat 64 (k + 1) ∧
        u.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (11 + 4 * (k + 1))) ∧
        LimbsInMem u 37 (v0 / (smallHeadList.prod * 143 ^ (4 * (k + 1)))) ∧
        SmallDigsInMem u (FracCodec.decode smallRadList v0) (11 + 4 * (k + 1)) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x18, .x28, .x29] s u ∧
        MemEqOutside [(0x1800, 0x1960), (0x1a00 + 8 * (11 + 4 * k), 0x1a00 + 8 * (11 + 4 * (k + 1)))] s u := by
    intro k hk s hlimbs hdigs hpc hx8 hx9 hx18 hx20
    have hsubP : CodeAt image (sbBase + BitVec.ofNat 64 (4 * 5)) usStep1Pre := by
      simpa [usStep1Pre, sliceCode] using CodeAt.sub hsb 5 2 (by decide)
    have hstP := symRun_reloc usSymStep1Pre usIndepStep1Pre hsubP s hpc
      (by simp [Result.obligs, usSymStep1Pre.res, Oblig.all])
    set u1 := usSymStep1Pre.res.st.toState s _ with hu1
    have hregP : RegsPreserved [.x10, .x11] s u1 := SymState.regsPreserved (by decide) s _
    have hmemP : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil usMemStep1Pre s _
    have hu1pc : u1.pc = sbBase + BitVec.ofNat 64 (4 * 7) := by
      simp only [hu1, SymState.toState_pc, usSymStep1Pre.res, E.eval]; exact bv_reloc_off sbBase _ _ _ rfl
    have hf_jal : fetch image u1 = some (.base (.JAL .x1 0x1fec20#21)) := by
      rw [CodeAt.fetch_at hsb 7 _ sb_jal_7 u1 hu1pc, dec_sb_jal_7]
    have hjal := Steps.of_jal_ra hf_jal
    set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1fec20#21) with hu2
    have hu2pc : u2.pc = sbBase - 0x13c4#64 := by
      change u1.pc + signExtend21 0x1fec20#21 = sbBase - 0x13c4#64
      rw [hu1pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 7) + signExtend21 0x1fec20#21 = -0x13c4#64 by decide,
        ← sub_eq_add_neg]
    set curV := v0 / (smallHeadList.prod * 143 ^ (4 * k))
    obtain ⟨u3, hstD, hu3pc, hu3_10, hlimbs3, hregD, hmemD⟩ :=
      divmodLimbs32_spec hdml 37 curV (143 ^ 4) (by decide) (by decide) h143_4_pos h143_4_lt u2 hu2pc
        ⟨hlimbs.1, fun i hi => by rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemP]; exact hlimbs.2 i hi⟩
        (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
            simp only [hu1, SymState.toState_getReg, usSymStep1Pre.res, RegFile.get, E.eval, BinOp.eval, hx20, BitVec.add_zero])
        (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
            simp [hu1, usSymStep1Pre.res, RegFile.get, E.eval])
    have hu3pc' : u3.pc = sbBase + BitVec.ofNat 64 (4 * 8) := by
      rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]
      exact jal_ret_pc_eq hsb4 7 (by decide)
    have hu3_8 : u3.getReg .x8 = BitVec.ofNat 64 k := by
      rw [hregD .x8 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregP .x8 (by decide), hx8]
    have hu3_9 : u3.getReg .x9 = 2#64 := by
      rw [hregD .x9 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregP .x9 (by decide), hx9]
    have hu3_18 : u3.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (11 + 4 * k)) := by
      rw [hregD .x18 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregP .x18 (by decide), hx18]
    have hda_off : ∀ j < 4, ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (11 + 4 * k)) + BitVec.ofNat 64 (8 * j) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (11 + 4 * k + j)) := fun j _ => by
      rw [BitVec.add_assoc, bv_ofNat_add]; congr 2; omega
    have hda_toNat : ∀ j < 4, (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (11 + 4 * k + j))).toNat =
        0x1a00 + 8 * (11 + 4 * k + j) := fun j hj => by
      rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hda_ne : ∀ j1 j2, j1 < 4 → j2 < 4 → j1 ≠ j2 →
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (11 + 4 * k + j1)) ≠
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (11 + 4 * k + j2)) := fun j1 j2 h1 h2 hne heq => by
      have h := congrArg BitVec.toNat heq; rw [hda_toNat j1 h1, hda_toNat j2 h2] at h; omega
    have hda_valid : ∀ j < 4, accessValid (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (11 + 4 * k + j))) 8 = true := fun j hj =>
      accessValid_of_nat _ 8 (by rw [hda_toNat j hj]; unfold MEMORY_BYTES; omega) (by rw [hda_toNat j hj]; omega)
    have hsubQ : CodeAt image (sbBase + BitVec.ofNat 64 (4 * 8)) usStep1Post := by
      simpa [usStep1Post, sliceCode] using CodeAt.sub hsb 8 14 (by decide)
    have hoblQ : usSymStep1Post.res.obligs u3 := by
      simp only [Result.obligs, usSymStep1Post.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu3_18, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
        show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
        show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl,
        hda_off 1 (by decide), hda_off 2 (by decide), hda_off 3 (by decide), and_true]
      exact ⟨hda_valid 3 (by decide), hda_valid 2 (by decide), hda_valid 1 (by decide),
             by simpa only [Nat.add_zero] using hda_valid 0 (by decide)⟩
    have hstQ := symRun_reloc usSymStep1Post usIndepStep1Post hsubQ u3 hu3pc' hoblQ
    set u4 := usSymStep1Post.res.st.toState u3 _ with hu4
    have hregQ : RegsPreserved [.x5, .x6, .x8, .x10, .x18] u3 u4 := SymState.regsPreserved (by decide) u3 _
    have hmemQ : MemEqOutside [(0x1a00 + 8 * (11 + 4 * k), 0x1a00 + 8 * (11 + 4 * (k + 1)))] u3 u4 := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu4, SymState.toState_getMem, memEval_eq_of_ne u3 _ a (by
        intro kv hkv; simp only [usSymStep1Post.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl <;> (
          intro heq; have h1 := congrArg BitVec.toNat heq
          simp only [Addr.eval, E.eval, BinOp.eval, hu3_18, BitVec.add_zero,
            show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
            show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
            show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl,
            hda_off 1 (by decide), hda_off 2 (by decide), hda_off 3 (by decide)] at h1
          try rw [show 8 * (11 + 4 * k) = 8 * (11 + 4 * k + 0) by omega] at h1
          rw [hda_toNat _ (by decide)] at h1; omega))]
    have hmem_s4 : MemEqOutside [(0x1800, 0x1960), (0x1a00 + 8 * (11 + 4 * k), 0x1a00 + 8 * (11 + 4 * (k + 1)))] s u4 := by
      intro a ha
      have h0 := ha _ List.mem_cons_self
      have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hmemQ a (by intro r hr; simp at hr; subst hr; omega),
          hmemD a (by intro r hr; simp at hr; subst hr; omega),
          hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemP]
    have hq_lt64 : curV % 143 ^ 4 < 2 ^ 64 := lt_trans (Nat.mod_lt _ h143_4_pos) (by decide)
    have hq1_lt64 : (curV % 143 ^ 4) / 143 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hq_lt64
    have hq2_lt64 : ((curV % 143 ^ 4) / 143) / 143 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hq1_lt64
    have hdm4 := div_mod_pow4 curV 143 (by decide)
    have hrad_split : smallRadList = (smallHeadList ++ List.replicate (4 * k) 143) ++
        (143 :: 143 :: 143 :: 143 :: (List.replicate (8 - 4 * (k + 1)) 143 ++ smallTailList)) := by
      rw [smallRadList_eq_split]
      have hrep : List.replicate 8 143 =
          List.replicate (4 * k) 143 ++ (143 :: 143 :: 143 :: 143 :: List.replicate (8 - 4 * (k + 1)) 143) := by
        conv_lhs => rw [show (8 : Nat) = 4 * k + (4 + (8 - 4 * (k + 1))) by omega, List.replicate_add, List.replicate_add]
        simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append]
      rw [hrep]; simp only [List.append_assoc, List.cons_append]
    have hpref_len : (smallHeadList ++ List.replicate (4 * k) 143).length = 11 + 4 * k := by
      simp only [List.length_append, List.length_replicate, smallHeadList_len]
    have hpref_prod : (smallHeadList ++ List.replicate (4 * k) 143).prod =
        smallHeadList.prod * 143 ^ (4 * k) := by
      simp only [List.prod_append, List.prod_replicate]
    have hdig_at : ∀ j < 4, (FracCodec.decode smallRadList v0).getD (11 + 4 * k + j) 0 =
        match j with
        | 0 => curV % 143
        | 1 => (curV / 143) % 143
        | 2 => (curV / 143 ^ 2) % 143
        | _ => (curV / 143 ^ 3) % 143 := fun j hj => by
      conv_lhs => rw [hrad_split, decode_append, hpref_prod]
      have hlen : (FracCodec.decode (smallHeadList ++ List.replicate (4 * k) 143) v0).length = 11 + 4 * k := by
        rw [FracCodec.length_decode]; exact hpref_len
      conv_lhs => arg 2; rw [← hlen]
      rw [decode_getD_append_right]
      simp only [FracCodec.decode_cons]
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · change ((curV / 143) / 143) % 143 = (curV / 143 ^ 2) % 143
        rw [Nat.div_div_eq_div_mul]; rfl
      · change (((curV / 143) / 143) / 143) % 143 = (curV / 143 ^ 3) % 143
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; rfl
    have hadd1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    have hnext18 : ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (11 + 4 * k)) + 32#64 =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (11 + 4 * (k + 1))) := by
      rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, BitVec.add_assoc, bv_ofNat_add]
      exact congrArg (ADDR_SMALL_DIGS + BitVec.ofNat 64 ·) (by omega)
    have hlimbs_eq : curV / 143 ^ 4 = v0 / (smallHeadList.prod * 143 ^ (4 * (k + 1))) := by
      dsimp only [curV]; rw [Nat.div_div_eq_div_mul, Nat.mul_assoc, ← pow_add, show 4 * k + 4 = 4 * (k + 1) by omega]
    have hlimbs4 : LimbsInMem u4 37 (v0 / (smallHeadList.prod * 143 ^ (4 * (k + 1)))) := by
      rw [hlimbs_eq] at hlimbs3
      exact hlimbs3.of_memEqOutside (by decide) hmemQ (by intro r hr; simp at hr; subst hr; omega)
    have hult_eq : (BitVec.ofNat 64 (k + 1)).ult 2#64 = decide (k + 1 < 2) := by
      simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : k + 1 < 2 ^ 64), show (2#64 : Word).toNat = 2 from rfl]
    have h143_bv : (143#64 : Word) = BitVec.ofNat 64 143 := rfl
    have hda0 : ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (11 + 4 * k)) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (11 + 4 * k + 0)) := by simp
    refine ⟨u4, Steps.of_eq (hstP.trans (hjal.trans (hstD.trans hstQ)))
        (by rw [show usSymStep1Pre.res.steps = 2 from rfl, show usSymStep1Post.res.steps = 14 from rfl])
        (by rw [show usSymStep1Pre.res.cycles = 2 from rfl, show usSymStep1Post.res.cycles = 32 from rfl]),
      by simp only [hu4, SymState.toState_pc, usSymStep1Post.res, E.eval, BinOp.eval, CmpOp.eval,
           hu3_8, hu3_9, hadd1, hult_eq]
         by_cases hkn : k + 1 < 2
         · simp only [hkn, decide_true, ↓reduceIte]; exact bv_reloc_off sbBase _ _ _ rfl
         · simp only [hkn, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off sbBase _ _ _ rfl,
      by simp only [hu4, SymState.toState_getReg, usSymStep1Post.res, RegFile.get, E.eval, BinOp.eval, hu3_8, hadd1],
      by simp only [hu4, SymState.toState_getReg, usSymStep1Post.res, RegFile.get, E.eval, BinOp.eval, hu3_18, hnext18],
      hlimbs4,
      fun i hi => by
        by_cases hiold : i < 11 + 4 * k
        · have ha : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1a00 + 8 * i := by
            rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
          rw [hmem_s4 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]
          exact hdigs i hiold
        · rcases (show i = 11 + 4 * k + 0 ∨ i = 11 + 4 * k + 1 ∨ i = 11 + 4 * k + 2 ∨ i = 11 + 4 * k + 3 by omega) with
            rfl | rfl | rfl | rfl
          · rw [hdig_at 0 (by decide)]
            simp only [hu4, SymState.toState_getMem, usSymStep1Post.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hu3_18, hu3_10, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
              show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
              show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl,
              hda_off 1 (by decide), hda_off 2 (by decide), hda_off 3 (by decide)]
            rw [hda0, if_neg (hda_ne 0 3 (by decide) (by decide) (by decide)),
                if_neg (hda_ne 0 2 (by decide) (by decide) (by decide)),
                if_neg (hda_ne 0 1 (by decide) (by decide) (by decide)), if_pos rfl,
                h143_bv, rv64_remu_ofNat _ 143 hq_lt64 (by decide) (by decide), hdm4.1]
          · rw [hdig_at 1 (by decide)]
            simp only [hu4, SymState.toState_getMem, usSymStep1Post.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hu3_18, hu3_10, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
              show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
              show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl,
              hda_off 1 (by decide), hda_off 2 (by decide), hda_off 3 (by decide)]
            rw [if_neg (hda_ne 1 3 (by decide) (by decide) (by decide)),
                if_neg (hda_ne 1 2 (by decide) (by decide) (by decide)), if_pos trivial,
                h143_bv, rv64_divu_ofNat _ 143 hq_lt64 (by decide) (by decide),
                rv64_remu_ofNat _ 143 hq1_lt64 (by decide) (by decide), hdm4.2.1]
          · rw [hdig_at 2 (by decide)]
            simp only [hu4, SymState.toState_getMem, usSymStep1Post.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hu3_18, hu3_10, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
              show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
              show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl,
              hda_off 1 (by decide), hda_off 2 (by decide), hda_off 3 (by decide)]
            rw [if_neg (hda_ne 2 3 (by decide) (by decide) (by decide)), if_pos trivial,
                h143_bv, rv64_divu_ofNat _ 143 hq_lt64 (by decide) (by decide),
                rv64_divu_ofNat _ 143 hq1_lt64 (by decide) (by decide),
                rv64_remu_ofNat _ 143 hq2_lt64 (by decide) (by decide), hdm4.2.2.1]
          · rw [hdig_at 3 (by decide)]
            simp only [hu4, SymState.toState_getMem, usSymStep1Post.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hu3_18, hu3_10, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
              show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
              show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl,
              hda_off 1 (by decide), hda_off 2 (by decide), hda_off 3 (by decide), ↓reduceIte,
              h143_bv, rv64_divu_ofNat _ 143 hq_lt64 (by decide) (by decide),
              rv64_divu_ofNat _ 143 hq1_lt64 (by decide) (by decide),
              rv64_divu_ofNat _ 143 hq2_lt64 (by decide) (by decide), hdm4.2.2.2.1],
      fun r hr => by
        have h1 : u4.getReg r = u3.getReg r := hregQ r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide)
        have h2 : u3.getReg r = u2.getReg r := hregD r (by intro h; apply hr; simp [divmodLimbs32Clob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        have h3 : u2.getReg r = u1.getReg r := by
          rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide)]
        have h4 : u1.getReg r = s.getReg r := hregP r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl <;> decide)
        exact h1.trans (h2.trans (h3.trans h4)),
      hmem_s4⟩
  intro rem
  induction rem with
  | zero =>
    intro k hkr s hlimbs hdigs hpc hx8 hx9 hx18 hx20
    have hk1 : k = 1 := by omega
    subst hk1
    obtain ⟨u, hst1, hupc, _, hu18, hlimbsU, hdigsU, hregU, hmemU⟩ :=
      hstep1 1 (by decide) s hlimbs hdigs hpc hx8 hx9 hx18 hx20
    exact ⟨u, hst1, by simpa using hupc, hu18, hlimbsU, hdigsU, hregU, hmemU⟩
  | succ rem ih =>
    intro k hkr s hlimbs hdigs hpc hx8 hx9 hx18 hx20
    obtain ⟨u, hst1, hupc, hu8, hu18, hlimbsU, hdigsU, hregU, hmemU⟩ :=
      hstep1 k (by omega) s hlimbs hdigs hpc hx8 hx9 hx18 hx20
    obtain ⟨t, hstT, htpc, ht18, htLimbs, htDigs, hregT, hmemT⟩ :=
      ih (k + 1) (by omega) u hlimbsU hdigsU (by simpa [show k + 1 < 2 by omega] using hupc)
        hu8 (by rw [hregU .x9 (by decide), hx9]) hu18 (by rw [hregU .x20 (by decide), hx20])
    exact ⟨t, Steps.of_eq (hst1.trans hstT) (by omega) (by omega), htpc, ht18, htLimbs, htDigs,
      hregU.trans hregT (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hmemT a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
            hmemU a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]⟩

/-- Exact step and cycle count of group `k` of `us_chain_loop`. -/
def stChain (k : Nat) : Nat := 29 + 8 * nlChain k
def cycChain (k : Nat) : Nat := 47 + 14 * nlChain k

/-- Loop `CODE_VF_us_small_body[26..46]` extracting `31 × 4 = 124` base-135 chain digits (`19..142`)
    with dynamic limb count `nlChain k = 35 - k + (k + 4) / 8`, leaving 7 limbs. -/
theorem us_chain_loop {image : Image} {sbBase : Word}
    (hsb : CodeAt image sbBase CODE_VF_us_small_body)
    (hdml : CodeAt image (sbBase - 0x13c4#64) CODE_divmod_limbs32)
    (hsb4 : sbBase.toNat % 4 = 0) (v0 : Nat) (hv0 : v0 < 2 ^ 1280) :
    ∀ (rem k : Nat) (_hkr : k + (rem + 1) = 31) (s : MachineState),
      LimbsInMem s (nlChain k) (v0 / (smallHeadList.prod * 143 ^ 8 * 135 ^ (4 * k))) →
      SmallDigsInMem s (FracCodec.decode smallRadList v0) (19 + 4 * k) →
      s.pc = sbBase + BitVec.ofNat 64 (4 * 26) →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x9 = 31#64 →
      s.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (19 + 4 * k)) →
      s.getReg .x20 = BitVec.ofNat 64 (135 ^ 4) →
      ∃ t : MachineState,
        Steps image s ((List.range' k (rem + 1)).map stChain).sum
          ((List.range' k (rem + 1)).map cycChain).sum t ∧
        t.pc = sbBase + BitVec.ofNat 64 (4 * 47) ∧
        t.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 143) ∧
        LimbsInMem t 7 (v0 / (smallHeadList.prod * 143 ^ 8 * 135 ^ 124)) ∧
        SmallDigsInMem t (FracCodec.decode smallRadList v0) 143 ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x18, .x28, .x29] s t ∧
        MemEqOutside [(0x1800, 0x1960), (0x1a00 + 8 * (19 + 4 * k), 0x1a00 + 8 * 143)] s t := by
  have h135_4_lt : (135 : Nat) ^ 4 < 2 ^ 32 := by decide
  have h135_4_pos : (0 : Nat) < 135 ^ 4 := by decide
  have hstep1 : ∀ (k : Nat) (hk : k < 31) (s : MachineState)
      (hlimbs : LimbsInMem s (nlChain k) (v0 / (smallHeadList.prod * 143 ^ 8 * 135 ^ (4 * k))))
      (hdigs : SmallDigsInMem s (FracCodec.decode smallRadList v0) (19 + 4 * k))
      (hpc : s.pc = sbBase + BitVec.ofNat 64 (4 * 26))
      (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
      (hx9 : s.getReg .x9 = 31#64)
      (hx18 : s.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (19 + 4 * k)))
      (hx20 : s.getReg .x20 = BitVec.ofNat 64 (135 ^ 4)),
      ∃ u : MachineState,
        Steps image s (stChain k) (cycChain k) u ∧
        u.pc = sbBase + BitVec.ofNat 64 (4 * (if k + 1 < 31 then 26 else 47)) ∧
        u.getReg .x8 = BitVec.ofNat 64 (k + 1) ∧
        u.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (19 + 4 * (k + 1))) ∧
        LimbsInMem u (nlChain k) (v0 / (smallHeadList.prod * 143 ^ 8 * 135 ^ (4 * (k + 1)))) ∧
        SmallDigsInMem u (FracCodec.decode smallRadList v0) (19 + 4 * (k + 1)) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x18, .x28, .x29] s u ∧
        MemEqOutside [(0x1800, 0x1960), (0x1a00 + 8 * (19 + 4 * k), 0x1a00 + 8 * (19 + 4 * (k + 1)))] s u := by
    intro k hk s hlimbs hdigs hpc hx8 hx9 hx18 hx20
    have hsubP : CodeAt image (sbBase + BitVec.ofNat 64 (4 * 26)) usChainPre := by
      simpa [usChainPre, sliceCode] using CodeAt.sub hsb 26 6 (by decide)
    have hstP := symRun_reloc usSymChainPre usIndepChainPre hsubP s hpc
      (by simp [Result.obligs, usSymChainPre.res, Oblig.all])
    set u1 := usSymChainPre.res.st.toState s _ with hu1
    have hregP : RegsPreserved [.x5, .x10, .x11] s u1 := SymState.regsPreserved (by decide) s _
    have hmemP : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil usMemChainPre s _
    have hu1pc : u1.pc = sbBase + BitVec.ofNat 64 (4 * 32) := by
      simp only [hu1, SymState.toState_pc, usSymChainPre.res, E.eval]; exact bv_reloc_off sbBase _ _ _ rfl
    have hf_jal : fetch image u1 = some (.base (.JAL .x1 0x1febbc#21)) := by
      rw [CodeAt.fetch_at hsb 32 _ sb_jal_32 u1 hu1pc, dec_sb_jal_32]
    have hjal := Steps.of_jal_ra hf_jal
    set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1febbc#21) with hu2
    have hu2pc : u2.pc = sbBase - 0x13c4#64 := by
      change u1.pc + signExtend21 0x1febbc#21 = sbBase - 0x13c4#64
      rw [hu1pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 32) + signExtend21 0x1febbc#21 = -0x13c4#64 by decide,
        ← sub_eq_add_neg]
    have hnl_eq : (35#64 : Word) - BitVec.ofNat 64 k + ((BitVec.ofNat 64 k + 4#64) >>> 3) =
        BitVec.ofNat 64 (nlChain k) := by
      have hsub : (35#64 : Word) - BitVec.ofNat 64 k = BitVec.ofNat 64 (35 - k) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, show (35#64 : Word).toNat = 35 from rfl,
          bv_ofNat_toNat_of_lt (by omega : k < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : 35 - k < 2 ^ 64)]
        have h1 : 2 ^ 64 - k + 35 = (35 - k) + 2 ^ 64 := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hadd4 : BitVec.ofNat 64 k + 4#64 = BitVec.ofNat 64 (k + 4) := by
        rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]
      rw [hsub, hadd4, bv_shr_ofNat_eq (k + 4) 3 (by omega), bv_ofNat_add]; rfl
    have hnlB : 1 ≤ nlChain k ∧ nlChain k ≤ 44 := by unfold nlChain; omega
    set curV := v0 / (smallHeadList.prod * 143 ^ 8 * 135 ^ (4 * k))
    obtain ⟨u3, hstD, hu3pc, hu3_10, hlimbs3, hregD, hmemD⟩ :=
      divmodLimbs32_spec hdml (nlChain k) curV (135 ^ 4) hnlB.1 hnlB.2 h135_4_pos h135_4_lt u2 hu2pc
        ⟨hlimbs.1, fun i hi => by rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemP]; exact hlimbs.2 i hi⟩
        (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
            simp only [hu1, SymState.toState_getReg, usSymChainPre.res, RegFile.get, E.eval, BinOp.eval, hx20, BitVec.add_zero])
        (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
            simp only [hu1, SymState.toState_getReg, usSymChainPre.res, RegFile.get, E.eval, BinOp.eval, hx8,
              show (3#64 : Word).toNat % 64 = 3 from rfl, hnl_eq])
    have hu3pc' : u3.pc = sbBase + BitVec.ofNat 64 (4 * 33) := by
      rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]
      exact jal_ret_pc_eq hsb4 32 (by decide)
    have hu3_8 : u3.getReg .x8 = BitVec.ofNat 64 k := by
      rw [hregD .x8 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregP .x8 (by decide), hx8]
    have hu3_9 : u3.getReg .x9 = 31#64 := by
      rw [hregD .x9 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregP .x9 (by decide), hx9]
    have hu3_18 : u3.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (19 + 4 * k)) := by
      rw [hregD .x18 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregP .x18 (by decide), hx18]
    have hda_off : ∀ j < 4, ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (19 + 4 * k)) + BitVec.ofNat 64 (8 * j) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (19 + 4 * k + j)) := fun j _ => by
      rw [BitVec.add_assoc, bv_ofNat_add]; congr 2; omega
    have hda_toNat : ∀ j < 4, (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (19 + 4 * k + j))).toNat =
        0x1a00 + 8 * (19 + 4 * k + j) := fun j hj => by
      rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hda_ne : ∀ j1 j2, j1 < 4 → j2 < 4 → j1 ≠ j2 →
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (19 + 4 * k + j1)) ≠
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (19 + 4 * k + j2)) := fun j1 j2 h1 h2 hne heq => by
      have h := congrArg BitVec.toNat heq; rw [hda_toNat j1 h1, hda_toNat j2 h2] at h; omega
    have hda_valid : ∀ j < 4, accessValid (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (19 + 4 * k + j))) 8 = true := fun j hj =>
      accessValid_of_nat _ 8 (by rw [hda_toNat j hj]; unfold MEMORY_BYTES; omega) (by rw [hda_toNat j hj]; omega)
    have hsubQ : CodeAt image (sbBase + BitVec.ofNat 64 (4 * 33)) usChainPost := by
      simpa [usChainPost, sliceCode] using CodeAt.sub hsb 33 14 (by decide)
    have hoblQ : usSymChainPost.res.obligs u3 := by
      simp only [Result.obligs, usSymChainPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu3_18, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
        show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
        show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl,
        hda_off 1 (by decide), hda_off 2 (by decide), hda_off 3 (by decide), and_true]
      exact ⟨hda_valid 3 (by decide), hda_valid 2 (by decide), hda_valid 1 (by decide),
             by simpa only [Nat.add_zero] using hda_valid 0 (by decide)⟩
    have hstQ := symRun_reloc usSymChainPost usIndepChainPost hsubQ u3 hu3pc' hoblQ
    set u4 := usSymChainPost.res.st.toState u3 _ with hu4
    have hregQ : RegsPreserved [.x5, .x6, .x8, .x10, .x18] u3 u4 := SymState.regsPreserved (by decide) u3 _
    have hmemQ : MemEqOutside [(0x1a00 + 8 * (19 + 4 * k), 0x1a00 + 8 * (19 + 4 * (k + 1)))] u3 u4 := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu4, SymState.toState_getMem, memEval_eq_of_ne u3 _ a (by
        intro kv hkv; simp only [usSymChainPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl <;> (
          intro heq; have h1 := congrArg BitVec.toNat heq
          simp only [Addr.eval, E.eval, BinOp.eval, hu3_18, BitVec.add_zero,
            show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
            show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
            show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl,
            hda_off 1 (by decide), hda_off 2 (by decide), hda_off 3 (by decide)] at h1
          try rw [show 8 * (19 + 4 * k) = 8 * (19 + 4 * k + 0) by omega] at h1
          rw [hda_toNat _ (by decide)] at h1; omega))]
    have hmem_s4 : MemEqOutside [(0x1800, 0x1960), (0x1a00 + 8 * (19 + 4 * k), 0x1a00 + 8 * (19 + 4 * (k + 1)))] s u4 := by
      intro a ha
      have h0 := ha _ List.mem_cons_self
      have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hmemQ a (by intro r hr; simp at hr; subst hr; omega),
          hmemD a (by intro r hr; simp at hr; subst hr; omega),
          hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemP]
    have hq_lt64 : curV % 135 ^ 4 < 2 ^ 64 := lt_trans (Nat.mod_lt _ h135_4_pos) (by decide)
    have hq1_lt64 : (curV % 135 ^ 4) / 135 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hq_lt64
    have hq2_lt64 : ((curV % 135 ^ 4) / 135) / 135 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hq1_lt64
    have hdm4 := div_mod_pow4 curV 135 (by decide)
    have hrad_split : smallRadList = (smallHeadList ++ List.replicate 8 143 ++ List.replicate (4 * k) 135) ++
        (135 :: 135 :: 135 :: 135 :: (List.replicate (125 - 4 * (k + 1)) 135 ++ smallMerkleList)) := by
      rw [smallRadList_eq_split, smallTailList]
      have hrep : List.replicate 125 135 =
          List.replicate (4 * k) 135 ++ (135 :: 135 :: 135 :: 135 :: List.replicate (125 - 4 * (k + 1)) 135) := by
        conv_lhs => rw [show (125 : Nat) = 4 * k + (4 + (125 - 4 * (k + 1))) by omega, List.replicate_add, List.replicate_add]
        simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append]
      rw [hrep]; simp only [List.append_assoc, List.cons_append]
    have hpref_len : (smallHeadList ++ List.replicate 8 143 ++ List.replicate (4 * k) 135).length = 19 + 4 * k := by
      simp only [List.length_append, List.length_replicate, smallHeadList_len]
    have hpref_prod : (smallHeadList ++ List.replicate 8 143 ++ List.replicate (4 * k) 135).prod =
        smallHeadList.prod * 143 ^ 8 * 135 ^ (4 * k) := by
      simp only [List.prod_append, List.prod_replicate]
    have hdig_at : ∀ j < 4, (FracCodec.decode smallRadList v0).getD (19 + 4 * k + j) 0 =
        match j with
        | 0 => curV % 135
        | 1 => (curV / 135) % 135
        | 2 => (curV / 135 ^ 2) % 135
        | _ => (curV / 135 ^ 3) % 135 := fun j hj => by
      conv_lhs => rw [hrad_split, decode_append, hpref_prod]
      have hlen : (FracCodec.decode (smallHeadList ++ List.replicate 8 143 ++ List.replicate (4 * k) 135) v0).length = 19 + 4 * k := by
        rw [FracCodec.length_decode]; exact hpref_len
      conv_lhs => arg 2; rw [← hlen]
      rw [decode_getD_append_right]
      simp only [FracCodec.decode_cons]
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · change ((curV / 135) / 135) % 135 = (curV / 135 ^ 2) % 135
        rw [Nat.div_div_eq_div_mul]; rfl
      · change (((curV / 135) / 135) / 135) % 135 = (curV / 135 ^ 3) % 135
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; rfl
    have hadd1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    have hnext18 : ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (19 + 4 * k)) + 32#64 =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (19 + 4 * (k + 1))) := by
      rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, BitVec.add_assoc, bv_ofNat_add]
      exact congrArg (ADDR_SMALL_DIGS + BitVec.ofNat 64 ·) (by omega)
    have hlimbs_eq : curV / 135 ^ 4 = v0 / (smallHeadList.prod * 143 ^ 8 * 135 ^ (4 * (k + 1))) := by
      dsimp only [curV]; rw [Nat.div_div_eq_div_mul, Nat.mul_assoc, ← pow_add, show 4 * k + 4 = 4 * (k + 1) by omega]
    have hlimbs4 : LimbsInMem u4 (nlChain k) (v0 / (smallHeadList.prod * 143 ^ 8 * 135 ^ (4 * (k + 1)))) := by
      rw [hlimbs_eq] at hlimbs3
      exact hlimbs3.of_memEqOutside hnlB.2 hmemQ (by intro r hr; simp at hr; subst hr; omega)
    have hult_eq : (BitVec.ofNat 64 (k + 1)).ult 31#64 = decide (k + 1 < 31) := by
      simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : k + 1 < 2 ^ 64), show (31#64 : Word).toNat = 31 from rfl]
    have h135_bv : (135#64 : Word) = BitVec.ofNat 64 135 := rfl
    have hda0 : ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (19 + 4 * k)) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (19 + 4 * k + 0)) := by simp
    refine ⟨u4, Steps.of_eq (hstP.trans (hjal.trans (hstD.trans hstQ)))
        (by rw [show usSymChainPre.res.steps = 6 from rfl, show usSymChainPost.res.steps = 14 from rfl]; unfold stChain; omega)
        (by rw [show usSymChainPre.res.cycles = 6 from rfl, show usSymChainPost.res.cycles = 32 from rfl]; unfold cycChain; omega),
      by simp only [hu4, SymState.toState_pc, usSymChainPost.res, E.eval, BinOp.eval, CmpOp.eval,
           hu3_8, hu3_9, hadd1, hult_eq]
         by_cases hkn : k + 1 < 31
         · simp only [hkn, decide_true, ↓reduceIte]; exact bv_reloc_off sbBase _ _ _ rfl
         · simp only [hkn, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off sbBase _ _ _ rfl,
      by simp only [hu4, SymState.toState_getReg, usSymChainPost.res, RegFile.get, E.eval, BinOp.eval, hu3_8, hadd1],
      by simp only [hu4, SymState.toState_getReg, usSymChainPost.res, RegFile.get, E.eval, BinOp.eval, hu3_18, hnext18],
      hlimbs4,
      fun i hi => by
        by_cases hiold : i < 19 + 4 * k
        · have ha : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1a00 + 8 * i := by
            rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
          rw [hmem_s4 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]
          exact hdigs i hiold
        · rcases (show i = 19 + 4 * k + 0 ∨ i = 19 + 4 * k + 1 ∨ i = 19 + 4 * k + 2 ∨ i = 19 + 4 * k + 3 by omega) with
            rfl | rfl | rfl | rfl
          · rw [hdig_at 0 (by decide)]
            simp only [hu4, SymState.toState_getMem, usSymChainPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hu3_18, hu3_10, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
              show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
              show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl,
              hda_off 1 (by decide), hda_off 2 (by decide), hda_off 3 (by decide)]
            rw [hda0, if_neg (hda_ne 0 3 (by decide) (by decide) (by decide)),
                if_neg (hda_ne 0 2 (by decide) (by decide) (by decide)),
                if_neg (hda_ne 0 1 (by decide) (by decide) (by decide)), if_pos rfl,
                h135_bv, rv64_remu_ofNat _ 135 hq_lt64 (by decide) (by decide), hdm4.1]
          · rw [hdig_at 1 (by decide)]
            simp only [hu4, SymState.toState_getMem, usSymChainPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hu3_18, hu3_10, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
              show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
              show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl,
              hda_off 1 (by decide), hda_off 2 (by decide), hda_off 3 (by decide)]
            rw [if_neg (hda_ne 1 3 (by decide) (by decide) (by decide)),
                if_neg (hda_ne 1 2 (by decide) (by decide) (by decide)), if_pos trivial,
                h135_bv, rv64_divu_ofNat _ 135 hq_lt64 (by decide) (by decide),
                rv64_remu_ofNat _ 135 hq1_lt64 (by decide) (by decide), hdm4.2.1]
          · rw [hdig_at 2 (by decide)]
            simp only [hu4, SymState.toState_getMem, usSymChainPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hu3_18, hu3_10, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
              show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
              show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl,
              hda_off 1 (by decide), hda_off 2 (by decide), hda_off 3 (by decide)]
            rw [if_neg (hda_ne 2 3 (by decide) (by decide) (by decide)), if_pos trivial,
                h135_bv, rv64_divu_ofNat _ 135 hq_lt64 (by decide) (by decide),
                rv64_divu_ofNat _ 135 hq1_lt64 (by decide) (by decide),
                rv64_remu_ofNat _ 135 hq2_lt64 (by decide) (by decide), hdm4.2.2.1]
          · rw [hdig_at 3 (by decide)]
            simp only [hu4, SymState.toState_getMem, usSymChainPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hu3_18, hu3_10, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
              show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
              show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl,
              hda_off 1 (by decide), hda_off 2 (by decide), hda_off 3 (by decide), ↓reduceIte,
              h135_bv, rv64_divu_ofNat _ 135 hq_lt64 (by decide) (by decide),
              rv64_divu_ofNat _ 135 hq1_lt64 (by decide) (by decide),
              rv64_divu_ofNat _ 135 hq2_lt64 (by decide) (by decide), hdm4.2.2.2.1],
      fun r hr => by
        have h1 : u4.getReg r = u3.getReg r := hregQ r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide)
        have h2 : u3.getReg r = u2.getReg r := hregD r (by intro h; apply hr; simp [divmodLimbs32Clob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        have h3 : u2.getReg r = u1.getReg r := by
          rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide)]
        have h4 : u1.getReg r = s.getReg r := hregP r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl <;> decide)
        exact h1.trans (h2.trans (h3.trans h4)),
      hmem_s4⟩
  intro rem
  induction rem with
  | zero =>
    intro k hkr s hlimbs hdigs hpc hx8 hx9 hx18 hx20
    have hk30 : k = 30 := by omega
    subst hk30
    obtain ⟨u, hst1, hupc, _, hu18, hlimbsU, hdigsU, hregU, hmemU⟩ :=
      hstep1 30 (by decide) s hlimbs hdigs hpc hx8 hx9 hx18 hx20
    have hlimbs1 : LimbsInMem u 7 (v0 / (smallHeadList.prod * 143 ^ 8 * 135 ^ 124)) :=
      hlimbsU.shrink (by decide) (div_lt_of_lt_mul_le hv0 (by rw [smallHead_prod_val]; positivity) shrink_chain31)
    exact ⟨u, by simpa using hst1, by simpa using hupc, hu18, hlimbs1, hdigsU, hregU, hmemU⟩
  | succ rem ih =>
    intro k hkr s hlimbs hdigs hpc hx8 hx9 hx18 hx20
    obtain ⟨u, hst1, hupc, hu8, hu18, hlimbsU, hdigsU, hregU, hmemU⟩ :=
      hstep1 k (by omega) s hlimbs hdigs hpc hx8 hx9 hx18 hx20
    have hnl_le : nlChain (k + 1) ≤ nlChain k := by unfold nlChain; omega
    have hlimbsN : LimbsInMem u (nlChain (k + 1)) (v0 / (smallHeadList.prod * 143 ^ 8 * 135 ^ (4 * (k + 1)))) :=
      hlimbsU.shrink hnl_le (div_lt_of_lt_mul_le hv0 (by rw [smallHead_prod_val]; positivity) (shrink_chain (k + 1) (by omega)))
    obtain ⟨t, hstT, htpc, ht18, htLimbs, htDigs, hregT, hmemT⟩ :=
      ih (k + 1) (by omega) u hlimbsN hdigsU (by simpa [show k + 1 < 31 by omega] using hupc)
        hu8 (by rw [hregU .x9 (by decide), hx9]) hu18 (by rw [hregU .x20 (by decide), hx20])
    rw [List.range'_succ, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact ⟨t, hst1.trans hstT, htpc, ht18, htLimbs, htDigs,
      hregU.trans hregT (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hmemT a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
            hmemU a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigLoops
