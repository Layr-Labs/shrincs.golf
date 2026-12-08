import ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigR0m1

/-!
# `M167_2832` Complete `CODE_unpack_sig` Specification (`VfUnpackSigProof.lean`)

Composes `VfUnpackSigSmall`, `VfUnpackSigR2`, `VfUnpackSigR0c`, and `VfUnpackSigR0m1`
with stack save/restore to prove `unpackSig_spec` matching `Codec.decodeSig` bit-for-bit.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigProof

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
open ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigR0m1

private def usR0mInit  : List (BitVec 32) := sliceCode CODE_unpack_sig 174 2
private def usR1Init   : List (BitVec 32) := sliceCode CODE_unpack_sig 192 4

shrincs_block usSymR0mInit  := symRun {} usR0mInit  0x1000#64 4
shrincs_block usSymR1Init   := symRun {} usR1Init   0x1000#64 6

private theorem usIndepR0mInit  : allPcIndep usR0mInit  = true := rfl
private theorem usIndepR1Init   : allPcIndep usR1Init   = true := rfl

private theorem usMemR0mInit  : usSymR0mInit.res.st.mem  = [] := rfl
private theorem usMemR1Init   : usSymR1Init.res.st.mem   = [] := rfl

/-- One `jal zero, off` step. -/
private theorem us_steps_jal_zero {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x0 off))) :
    Steps image s 1 1 (s.setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]
  exact Steps.step hf hs (Steps.refl _)

/-- No instruction can be fetched at `base + 4 * k + 2`: the pc is not a multiple of 4. -/
private theorem us_fetch_none_at_fault {image : Image} {base : Word} {s : MachineState} (k : Nat)
    (hbase4 : base.toNat % 4 = 0) (hpc : s.pc = base + BitVec.ofNat 64 (4 * k + 2)) :
    fetch image s = none := by
  have hne : s.pc.toNat % 4 ≠ 0 := by
    rw [hpc, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold fetch; rw [if_neg (fun hc => hne hc.2)]

/-! ### Complete `unpackSig_spec` -/

/-- Complete specification of `CODE_unpack_sig`. The routine has one caller, `vf_start`, which reaches it through the
tail jump of `rodec` and keeps nothing in `s0..s7` across it: there is no prologue (the entry is index 2 of the code
list, whose first two words are the end of `divmod_limbs32`), no stack frame and no status. A signature that does not
decode ends on a fetch fault at the range check; otherwise the routine jumps to the instruction that follows
`jal rodec` in `vf_start`. -/
theorem unpackSig_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unpack_sig)
    (hllb : CodeAt image (base - 0x110#64) CODE_load_le_bytes)
    (hll15 : CodeAt image (base - 0xe4#64) CODE_load_le_15)
    (hdml : CodeAt image (base - 0x38#64) CODE_divmod_limbs32)
    (hbase4 : base.toNat % 4 = 0) (raw : Sig)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 2))
    (hro : RodataAt s) (hraw : readBuffer s 80 S_BYTES = raw) :
    ∃ t : MachineState, ∃ st cyc : Nat,
      st ≤ 28900 ∧ cyc ≤ 39400 ∧
      Steps image s st cyc t ∧
      (match decodeSig raw with
       | none => fetch image t = none
       | some p => t.pc = base + BitVec.ofNat 64 (4 * 214) + signExtend21 0x1ff0ec#21 ∧ SigInMem t p) ∧
      t.getReg .x2 = s.getReg .x2 ∧
      MemEqOutside [(0x1060, 0x10e0), (0x1800, 0x3540)] s t := by
  -- `[10..110]` `unpackSig_small_spec`
  obtain ⟨u2, stSm, cycSm, hstSm_le, hcycSm_le, hstSm, hu2pc, hu2_19, hdigs2, hregSm, hmemSm⟩ :=
    unpackSig_small_spec hcode hllb hdml hbase4 raw s hpc hro hraw
  set smallVal := (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat
  set digs := FracCodec.decode smallRadList smallVal
  by_cases hok : smallVal < smallRadList.prod
  · -- Valid signature: `decodeSig raw = some p`
    have hdec : decodeSig raw = some (mkDecodedSig raw digs) := by
      unfold decodeSig; dsimp only; unfold FracCodec.decodeChecked; rw [if_pos hok]
    set p := mkDecodedSig raw digs
    have hp_enc : Encodable p := decodeSig_encodable hdec
    have hmid7_lt : digs.getD 9 0 < 32 := smallDig_lt hok 9 (by decide)
    have hr0c_lt : ∀ i < 133, digs.getD (11 + i) 0 < 256 := fun i hi =>
      lt_trans (smallDig_lt hok (11 + i) (by omega)) (smallRadList_getD_lt_256 (11 + i) (by omega) (by omega))
    have hr0m_lt : ∀ j < 37, digs.getD (144 + j) 0 < 256 := fun j hj =>
      lt_trans (smallDig_lt hok (144 + j) (by omega)) (smallRadList_getD_lt_256 (144 + j) (by omega) (by omega))
    have hr1_lt : ∀ c < 5, digs.getD (4 + c) 0 < 2 ^ 24 := fun c hc =>
      lt_trans (smallDig_lt hok (4 + c) (by omega)) (smallRadList_getD_carry c hc)
    have hraw2 : readBuffer u2 80 S_BYTES = raw :=
      readBuffer_of_memEqOutside hraw hmemSm (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> (right; unfold S_BYTES; decide))
    -- `[111..151]` Region 2
    obtain ⟨u3, hstR2, hu3pc, hu3_8, hu3_9, hu3_18, hu3_19, hu3_20, hu3_21, hu3_22, hu3_23,
            hrLo3, hrHi3, hctrs3, hregR2, hmemR2⟩ :=
      us_region2_spec hcode hllb hbase4 raw digs hmid7_lt (smallDig_lt hok 10 (by decide)) u2
        (by simpa [hok] using hu2pc) hraw2 hdigs2 hu2_19
    have hraw3 : readBuffer u3 80 S_BYTES = raw :=
      readBuffer_of_memEqOutside hraw2 hmemR2 (by intro r hr; simp at hr; subst hr; right; unfold S_BYTES; decide)
    have hdigs3 : SmallDigsInMem u3 digs 181 := fun k hk => by
      have ha : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * k)).toNat = 0x1a00 + 8 * k := by
        rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hmemR2 _ (by intro r hr; simp at hr; subst hr; omega)]; exact hdigs2 k hk
    -- `[152..182]` Region 0c
    obtain ⟨u4, stR0c, hstR0c_le, hstR0c, hu4pc, hu4_8, hu4_20, hchain4, hregR0c, hmemR0c⟩ :=
      us_r0c_loop hcode hll15 hbase4 raw digs hr0c_lt 132 0 (by decide) u3 hraw3 hdigs3 hu3pc
        hu3_8 hu3_9 hu3_18 hu3_19 (by simpa using hu3_20) hu3_21 hu3_22 hu3_23 (fun k hk => by omega)
    have hraw4 : readBuffer u4 80 S_BYTES = raw :=
      readBuffer_of_memEqOutside hraw3 hmemR0c (by intro r hr; simp at hr; subst hr; right; unfold S_BYTES; decide)
    have hdigs4 : SmallDigsInMem u4 digs 181 := fun k hk => by
      have ha : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * k)).toNat = 0x1a00 + 8 * k := by
        rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hmemR0c _ (by intro r hr; simp at hr; subst hr; omega)]; exact hdigs3 k hk
    -- `[183..200]` Region 0m
    have hsub0mI : CodeAt image (base + BitVec.ofNat 64 (4 * 174)) usR0mInit := by
      simpa [usR0mInit] using CodeAt.sub hcode 174 2 (by decide)
    have hst0mI := symRun_reloc usSymR0mInit usIndepR0mInit hsub0mI u4 hu4pc
      (by simp [Result.obligs, usSymR0mInit.res, Oblig.all])
    set u4m := usSymR0mInit.res.st.toState u4 _ with hu4m
    have hreg0mI : RegsPreserved [.x9, .x18] u4 u4m := SymState.regsPreserved (by decide) u4 _
    have hmem0mI : ∀ a, u4m.getMem a = u4.getMem a := SymState.memEq_of_nil usMemR0mInit u4 _
    obtain ⟨u5, hstR0m, hu5pc, hu5_8, hmerkle5, hregR0m, hmemR0m⟩ :=
      us_r0m_loop hcode hll15 hbase4 raw digs hr0m_lt 36 0 (by decide) u4m
        (readBuffer_of_memEq hraw4 hmem0mI)
        (fun k hk => by rw [hmem0mI]; exact hdigs4 k hk)
        (by simp only [hu4m, SymState.toState_pc, usSymR0mInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by rw [hreg0mI .x8 (by decide), hu4_8])
        (by simp [hu4m, usSymR0mInit.res, RegFile.get, E.eval])
        (by simp [hu4m, usSymR0mInit.res, RegFile.get, E.eval])
        (by rw [hreg0mI .x19 (by decide), hregR0c .x19 (by decide), hu3_19])
        (by rw [hreg0mI .x20 (by decide), hu4_20]) (fun k hk => by omega)
    have hraw5 : readBuffer u5 80 S_BYTES = raw :=
      readBuffer_of_memEqOutside (ranges := [(0x2000 + 32 * (133 + 0), 0x3540)]) hraw4 (fun a ha => by rw [hmemR0m a ha, hmem0mI])
        (by intro r hr; simp at hr; subst hr; right; unfold S_BYTES; decide)
    have hdigs5 : SmallDigsInMem u5 digs 181 := fun k hk => by
      have ha : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * k)).toNat = 0x1a00 + 8 * k := by
        rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hmemR0m _ (by intro r hr; simp at hr; subst hr; omega), hmem0mI]; exact hdigs4 k hk
    -- `[201..222]` Region 1
    have hsub1I : CodeAt image (base + BitVec.ofNat 64 (4 * 192)) usR1Init := by
      simpa [usR1Init] using CodeAt.sub hcode 192 4 (by decide)
    have hst1I := symRun_reloc usSymR1Init usIndepR1Init hsub1I u5 hu5pc
      (by simp [Result.obligs, usSymR1Init.res, Oblig.all])
    set u5r := usSymR1Init.res.st.toState u5 _ with hu5r
    have hreg1I : RegsPreserved [.x9, .x18, .x20] u5 u5r := SymState.regsPreserved (by decide) u5 _
    have hmem1I : ∀ a, u5r.getMem a = u5.getMem a := SymState.memEq_of_nil usMemR1Init u5 _
    obtain ⟨u6, hstR1, hu6pc, hcar6, hregR1, hmemR1⟩ :=
      us_r1_loop hcode hllb hbase4 raw digs hr1_lt 4 0 (by decide) u5r
        (readBuffer_of_memEq hraw5 hmem1I)
        (fun k hk => by rw [hmem1I]; exact hdigs5 k hk)
        (by simp only [hu5r, SymState.toState_pc, usSymR1Init.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by rw [hreg1I .x8 (by decide), hu5_8])
        (by simp [hu5r, usSymR1Init.res, RegFile.get, E.eval])
        (by simp [hu5r, usSymR1Init.res, RegFile.get, E.eval])
        (by rw [hreg1I .x19 (by decide), hregR0m .x19 (by decide), hreg0mI .x19 (by decide), hregR0c .x19 (by decide), hu3_19])
        (by simp only [hu5r, SymState.toState_getReg, usSymR1Init.res, RegFile.get, E.eval, BinOp.eval]; decide)
        (fun k hk => by omega)
    -- `[214]` `j` to the instruction that follows `jal rodec` in `vf_start`
    have hfjRet : fetch image u6 = some (.base (.JAL .x0 0x1ff0ec#21)) := by
      rw [CodeAt.fetch_at hcode 214 0x8ecff06f#32 rfl u6 hu6pc]; rfl
    have hstRet := us_steps_jal_zero hfjRet
    set t := u6.setPC (u6.pc + signExtend21 0x1ff0ec#21) with ht
    have hmemRet : ∀ a, t.getMem a = u6.getMem a := fun a => by rw [ht, MachineState.getMem_setPC]
    have hregRet : ∀ r, t.getReg r = u6.getReg r := fun r => by rw [ht, MachineState.getReg_setPC]
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * 214) + signExtend21 0x1ff0ec#21 := by
      rw [← hu6pc]; rfl
    have hmem_st : MemEqOutside [(0x1060, 0x10e0), (0x1800, 0x3540)] s t := fun a ha => by
      have h0 := ha _ List.mem_cons_self
      have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hmemRet, hmemR1 a (by intro r hr; simp at hr; subst hr; omega), hmem1I,
          hmemR0m a (by intro r hr; simp at hr; subst hr; omega), hmem0mI,
          hmemR0c a (by intro r hr; simp at hr; subst hr; omega),
          hmemR2 a (by intro r hr; simp at hr; subst hr; omega),
          hmemSm a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]
    have hx2 : t.getReg .x2 = s.getReg .x2 := by
      have hm : ∀ (cl : List Reg), (.x2 : Reg) ∉ cl → ∀ {a b : MachineState}, RegsPreserved cl a b →
          b.getReg .x2 = a.getReg .x2 := fun cl hd _ _ hp => hp .x2 hd
      rw [hregRet, hm _ (by decide) hregR1, hm _ (by decide) hreg1I,
          hm _ (by decide) hregR0m, hm _ (by decide) hreg0mI, hm _ (by decide) hregR0c,
          hm _ (by decide) hregR2, hm _ (by decide) hregSm]
    have hsig : SigInMem t p := by
      have hmem_t3 : ∀ a : Word, 0x1060 ≤ a.toNat → a.toNat < 0x1090 → t.getMem a = u3.getMem a := fun a h1 h2 => by
        rw [hmemRet, hmemR1 a (by intro r hr; simp at hr; subst hr; omega), hmem1I,
            hmemR0m a (by intro r hr; simp at hr; subst hr; omega), hmem0mI,
            hmemR0c a (by intro r hr; simp at hr; subst hr; omega)]
      have hmem_t4 : ∀ a : Word, 0x2000 ≤ a.toNat → a.toNat < 0x2000 + 32 * 133 → t.getMem a = u4.getMem a := fun a h1 h2 => by
        rw [hmemRet, hmemR1 a (by intro r hr; simp at hr; subst hr; omega), hmem1I,
            hmemR0m a (by intro r hr; simp at hr; subst hr; omega), hmem0mI]
      have hmem_t5 : ∀ a : Word, 0x2000 + 32 * 133 ≤ a.toNat → a.toNat < 0x3540 → t.getMem a = u5.getMem a := fun a h1 h2 => by
        rw [hmemRet, hmemR1 a (by intro r hr; simp at hr; subst hr; omega), hmem1I]
      have hch_t : ∀ k (hk : k < 133), NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * k)) (p.chainLike ⟨k, by unfold N_CHAIN_LIKE; omega⟩) := by
        intro k hk
        have ha0 : (ADDR_NARR + BitVec.ofNat 64 (32 * k)).toNat = 0x2000 + 32 * k := by
          rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
        have ha8 : (ADDR_NARR + BitVec.ofNat 64 (32 * k) + 8#64).toNat = 0x2000 + 32 * k + 8 := by
          rw [BitVec.toNat_add, ha0, show (8#64 : Word).toNat = 8 from rfl]; omega
        have ha16 : (ADDR_NARR + BitVec.ofNat 64 (32 * k) + 16#64).toNat = 0x2000 + 32 * k + 16 := by
          rw [BitVec.toNat_add, ha0, show (16#64 : Word).toNat = 16 from rfl]; omega
        exact ⟨(hmem_t4 _ (by omega) (by omega)).trans (hchain4 k hk).1,
               (hmem_t4 _ (by omega) (by omega)).trans (hchain4 k hk).2.1,
               (hmem_t4 _ (by omega) (by omega)).trans (hchain4 k hk).2.2⟩
      refine ⟨hp_enc,
        (hmem_t3 _ (by decide) (by decide)).trans hrLo3,
        (hmem_t3 _ (by decide) (by decide)).trans hrHi3,
        fun l => (hmem_t3 _ (by rw [BitVec.toNat_add, show ADDR_CTRS.toNat = 0x1070 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega)
          (by rw [BitVec.toNat_add, show ADDR_CTRS.toNat = 0x1070 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hctrs3 l),
        by rw [hmemRet]; simpa [ParsedSig.carryRem] using (hcar6 0 (by decide)).1,
        by rw [hmemRet]; simpa [ParsedSig.carryRem] using (hcar6 0 (by decide)).2,
        fun l => by rw [hmemRet]; simpa [ParsedSig.carryRem] using (hcar6 (l.val + 1) (by omega)).1,
        fun l => by rw [hmemRet]; simpa [ParsedSig.carryRem] using (hcar6 (l.val + 1) (by omega)).2,
        fun i => by have := hch_t i.val (by have := i.isLt; unfold N_STEP1 at this; omega)
                    simpa [ParsedSig.chainLike, i.isLt] using this,
        fun i => by have := hch_t (5 + i.val) (by have := i.isLt; unfold N_CHAINS at this; omega)
                    simpa [ParsedSig.chainLike, N_STEP1] using this,
        fun j => by
          have hj : j.val < 37 := j.isLt
          have ha0 : (ADDR_NARR + BitVec.ofNat 64 (32 * (133 + j.val))).toNat = 0x2000 + 32 * (133 + j.val) := by
            rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
          have ha8 : (ADDR_NARR + BitVec.ofNat 64 (32 * (133 + j.val)) + 8#64).toNat = 0x2000 + 32 * (133 + j.val) + 8 := by
            rw [BitVec.toNat_add, ha0, show (8#64 : Word).toNat = 8 from rfl]; omega
          have ha16 : (ADDR_NARR + BitVec.ofNat 64 (32 * (133 + j.val)) + 16#64).toNat = 0x2000 + 32 * (133 + j.val) + 16 := by
            rw [BitVec.toNat_add, ha0, show (16#64 : Word).toNat = 16 from rfl]; omega
          exact ⟨(hmem_t5 _ (by omega) (by omega)).trans (hmerkle5 j.val hj).1,
                 (hmem_t5 _ (by omega) (by omega)).trans (hmerkle5 j.val hj).2.1,
                 (hmem_t5 _ (by omega) (by omega)).trans (hmerkle5 j.val hj).2.2⟩⟩
    have hstTot := hstSm.trans (hstR2.trans (hstR0c.trans (hst0mI.trans (hstR0m.trans
      (hst1I.trans (hstR1.trans hstRet))))))
    refine ⟨t, stSm + 223 + stR0c + 2 + 33 * 37 + 4 + 106 * 5 + 1,
      cycSm + 223 + stR0c + 2 + 33 * 37 + 4 + 106 * 5 + 1,
      by clear * - hstSm_le hstR0c_le; omega, by clear * - hcycSm_le hstR0c_le; omega,
      Steps.of_eq hstTot
        (by rw [show usSymR0mInit.res.steps = 2 from rfl, show usSymR1Init.res.steps = 4 from rfl]; clear * -; omega)
        (by rw [show usSymR0mInit.res.cycles = 2 from rfl, show usSymR1Init.res.cycles = 4 from rfl]; clear * -; omega),
      by rw [hdec]; exact ⟨htpc, hsig⟩,
      hx2,
      hmem_st⟩
  · -- Invalid signature: `decodeSig raw = none`; the range check branches to `pc + 2`, where nothing can be fetched
    have hdec : decodeSig raw = none := by
      unfold decodeSig; dsimp only; unfold FracCodec.decodeChecked; rw [if_neg hok]
    refine ⟨u2, stSm, cycSm, by clear * - hstSm_le; omega, by clear * - hcycSm_le; omega, hstSm,
      by rw [hdec]; exact us_fetch_none_at_fault 101 hbase4 (by simpa [hok] using hu2pc),
      hregSm .x2 (by decide),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
        exact hmemSm a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigProof
