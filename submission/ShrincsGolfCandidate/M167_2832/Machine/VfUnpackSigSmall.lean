import ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigLoops

/-!
# `M167_2832` `CODE_unpack_sig[10..101]` (`SMALL170` Decode + Range Check) (`VfUnpackSigSmall.lean`)

Composes `VfUnpackSigLoops` (`us_load_limbs_loop`, `us_head_loop`, `us_176_loop`, `us_148_loop`)
with the final `148^2` mixed-radix block and `limbs[0] == 0` canonical range check
to prove `unpackSig_small_spec`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigSmall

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

set_option maxRecDepth 8000
set_option exponentiation.threshold 2048
set_option linter.unusedSimpArgs false

private abbrev sliceCode (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len

private def usLoadInit     : List (BitVec 32) := sliceCode CODE_unpack_sig 10 5
private def usLoadLastPre  : List (BitVec 32) := sliceCode CODE_unpack_sig 22 2
private def usHeadInit     : List (BitVec 32) := sliceCode CODE_unpack_sig 25 7
private def us176Init      : List (BitVec 32) := sliceCode CODE_unpack_sig 42 4
private def us148Init      : List (BitVec 32) := sliceCode CODE_unpack_sig 60 4
private def us148TailPre   : List (BitVec 32) := sliceCode CODE_unpack_sig 90 3
private def us148TailStore : List (BitVec 32) := sliceCode CODE_unpack_sig 94 5
private def us148TailChk   : List (BitVec 32) := sliceCode CODE_unpack_sig 99 3

shrincs_block usSymLoadInit     := symRun {} usLoadInit     0x1000#64 10
shrincs_block usSymLoadLastPre  := symRun {} usLoadLastPre  0x1000#64 4
shrincs_block usSymHeadInit     := symRun {} usHeadInit     0x1000#64 10
shrincs_block usSym176Init      := symRun {} us176Init      0x1000#64 8
shrincs_block usSym148Init      := symRun {} us148Init      0x1000#64 8
shrincs_block usSym148TailPre   := symRun {} us148TailPre   0x1000#64 6
shrincs_block usSym148TailStore := symRun {} us148TailStore 0x1000#64 10
shrincs_block usSym148TailChk   := symRun {} us148TailChk   0x1000#64 8

private theorem usIndepLoadInit     : allPcIndep usLoadInit     = true := rfl
private theorem usIndepLoadLastPre  : allPcIndep usLoadLastPre  = true := rfl
private theorem usIndepHeadInit     : allPcIndep usHeadInit     = true := rfl
private theorem usIndep176Init      : allPcIndep us176Init      = true := rfl
private theorem usIndep148Init      : allPcIndep us148Init      = true := rfl
private theorem usIndep148TailPre   : allPcIndep us148TailPre   = true := rfl
private theorem usIndep148TailStore : allPcIndep us148TailStore = true := rfl
private theorem usIndep148TailChk   : allPcIndep us148TailChk   = true := rfl

private theorem usMemLoadInit    : usSymLoadInit.res.st.mem    = [] := rfl
private theorem usMemLoadLastPre : usSymLoadLastPre.res.st.mem = [] := rfl
private theorem usMem176Init     : usSym176Init.res.st.mem     = [] := rfl
private theorem usMem148Init     : usSym148Init.res.st.mem     = [] := rfl
private theorem usMem148TailPre  : usSym148TailPre.res.st.mem  = [] := rfl
private theorem usMem148TailChk  : usSym148TailChk.res.st.mem  = [] := rfl

private theorem us_jal_24 : CODE_unpack_sig[24]? = some 0xe89ff0ef#32 := by decide
private theorem us_jal_93 : CODE_unpack_sig[93]? = some 0xe4dff0ef#32 := by decide

private theorem dec_jal_24 : decodeInstruction 0xe89ff0ef#32 = some (.base (.JAL .x1 0x1ffe88#21)) := rfl
private theorem dec_jal_93 : decodeInstruction 0xe4dff0ef#32 = some (.base (.JAL .x1 0x1ffe4c#21)) := rfl

private theorem shrink_10_39 : 2 ^ 1360 ≤ smallHeadList.prod * 2 ^ (32 * 39) := by
  rw [smallHead_prod_val]; decide +kernel

private theorem sumSt148_39_0 : sumSt148 39 0 = 8760 := by decide
private theorem sumCyc148_39_0 : sumCyc148 39 0 = 15120 := by decide

def usSmallClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x19, .x20, .x28, .x29]

/-- Complete specification of `CODE_unpack_sig[10..101]` (`SMALL170` load + 181-digit mixed-radix
    decode + canonical range check `limbs[0] == 0 ↔ smallVal < smallRadList.prod`). -/
theorem unpackSig_small_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unpack_sig)
    (hllb : CodeAt image (base - 0x118#64) CODE_load_le_bytes)
    (hdml : CodeAt image (base - 0x40#64) CODE_divmod_limbs32)
    (hbase4 : base.toNat % 4 = 0) (raw : Sig)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 10))
    (hro : RodataAt s) (hraw : readBuffer s 80 S_BYTES = raw) :
    let smallVal := (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat
    let ok := decide (smallVal < smallRadList.prod)
    ∃ t : MachineState,
      Steps image s 14962 24652 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if ok then 102 else 220)) ∧
      t.getReg .x19 = ADDR_SMALL_DIGS ∧
      SmallDigsInMem t (FracCodec.decode smallRadList smallVal) 181 ∧
      RegsPreserved usSmallClob s t ∧
      MemEqOutside [(0x1800, 0x1960), (0x1a00, 0x1fa8)] s t := by
  intro smallVal ok
  have hv0 : smallVal < 2 ^ 1360 := (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).isLt
  -- Stage 1: `[10..24]` Load 170 B into 43 32-bit limbs (42 × 4 B + 2 B)
  have hsubLI : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) usLoadInit := by
    simpa [usLoadInit] using CodeAt.sub hcode 10 5 (by decide)
  have hstLI := symRun_reloc usSymLoadInit usIndepLoadInit hsubLI s hpc
    (by simp [Result.obligs, usSymLoadInit.res, Oblig.all])
  set u1 := usSymLoadInit.res.st.toState s _ with hu1
  have hregLI : RegsPreserved [.x8, .x9, .x18] s u1 := SymState.regsPreserved (by decide) s _
  have hmemLI : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil usMemLoadInit s _
  have hraw1 : readBuffer u1 80 S_BYTES = raw := by
    rw [← hraw]; apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [readBuffer_getLsbD u1 80 S_BYTES b hb, readBuffer_getLsbD s 80 S_BYTES b hb]
    unfold MachineState.getByte; rw [hmemLI]
  obtain ⟨u2, hstLL, hu2pc, hu2_8, hu2_9, hlimbs42, hregLL, hmemLL⟩ :=
    us_load_limbs_loop hcode hllb hbase4 raw 41 0 (by decide) u1 hraw1
      (by simp only [hu1, SymState.toState_pc, usSymLoadInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp only [hu1, SymState.toState_getReg, usSymLoadInit.res, RegFile.get, E.eval, BinOp.eval])
      (by simp only [hu1, SymState.toState_getReg, usSymLoadInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by simp only [hu1, SymState.toState_getReg, usSymLoadInit.res, RegFile.get, E.eval, BinOp.eval])
      (fun i hi => by omega)
  have hsubLP : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) usLoadLastPre := by
    simpa [usLoadLastPre] using CodeAt.sub hcode 22 2 (by decide)
  have hstLP := symRun_reloc usSymLoadLastPre usIndepLoadLastPre hsubLP u2 hu2pc
    (by simp [Result.obligs, usSymLoadLastPre.res, Oblig.all])
  set u3 := usSymLoadLastPre.res.st.toState u2 _ with hu3
  have hregLP : RegsPreserved [.x10, .x11] u2 u3 := SymState.regsPreserved (by decide) u2 _
  have hmemLP : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil usMemLoadLastPre u2 _
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 24) := by
    simp only [hu3, SymState.toState_pc, usSymLoadLastPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hf_jal24 : fetch image u3 = some (.base (.JAL .x1 0x1ffe88#21)) := by
    rw [CodeAt.fetch_at hcode 24 _ us_jal_24 u3 hu3pc, dec_jal_24]
  have hjal24 := Steps.of_jal_ra hf_jal24
  set u4 := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 0x1ffe88#21) with hu4
  have hu4pc : u4.pc = base - 0x118#64 := by
    change u3.pc + signExtend21 0x1ffe88#21 = base - 0x118#64
    rw [hu3pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 24) + signExtend21 0x1ffe88#21 = -0x118#64 by decide,
      ← sub_eq_add_neg]
  obtain ⟨u5, hstL2, hu5pc, hu5_10, hregL2, hmemL2⟩ :=
    loadLeBytes_spec hllb u4 hu4pc (BitVec.ofNat 64 0xb5a) 2 (by decide) (by decide) (by decide)
      (by rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp only [hu3, SymState.toState_getReg, usSymLoadLastPre.res, RegFile.get, E.eval, BinOp.eval, hu2_8, BitVec.add_zero])
      (by rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [hu3, usSymLoadLastPre.res, RegFile.get, E.eval])
  have hu5pc' : u5.pc = base + BitVec.ofNat 64 (4 * 25) := by
    rw [hu5pc, hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu3pc]
    exact jal_ret_pc_eq hbase4 24 (by decide)
  have hmem5_2 : ∀ a, u5.getMem a = u2.getMem a := fun a => by
    rw [hmemL2, hu4, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemLP]
  have hraw4 : readBuffer u4 80 S_BYTES = raw := by
    rw [← hraw1]; apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [readBuffer_getLsbD u4 80 S_BYTES b hb, readBuffer_getLsbD u1 80 S_BYTES b hb]
    unfold MachineState.getByte
    rw [hu4, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemLP,
      hmemLL _ (by intro r hr; simp at hr; subst hr; left
                   rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold S_BYTES at hb; omega)]
                   unfold S_BYTES at hb; omega)]
  have hu5_10' : u5.getReg .x10 = BitVec.ofNat 64 ((smallVal / 2 ^ (32 * 42)) % 2 ^ 32) := by
    rw [hu5_10, show (BitVec.ofNat 64 0xb5a).toNat = 0xb5a by decide, small_limb2_of_readBuffer hraw4]
  have hu5_9 : u5.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * 42) := by
    rw [hregL2 .x9 (by decide), hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hregLP .x9 (by decide), hu2_9]
  -- Stage 2: `[25..31]` store limb 42 + init head loop; `[32..41]` head loop
  have hsubHI : CodeAt image (base + BitVec.ofNat 64 (4 * 25)) usHeadInit := by
    simpa [usHeadInit] using CodeAt.sub hcode 25 7 (by decide)
  have hoblHI : usSymHeadInit.res.obligs u5 := by
    simp only [Result.obligs, usSymHeadInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu5_9, BitVec.add_zero, and_true]; decide
  have hstHI := symRun_reloc usSymHeadInit usIndepHeadInit hsubHI u5 hu5pc' hoblHI
  set u6 := usSymHeadInit.res.st.toState u5 _ with hu6
  have hregHI : RegsPreserved [.x8, .x9, .x18, .x19] u5 u6 := SymState.regsPreserved (by decide) u5 _
  have hmemHI : MemEqOutside [(0x1950, 0x1958)] u5 u6 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu6, SymState.toState_getMem, memEval_eq_of_ne u5 _ a (by
      intro kv hkv; simp only [usSymHeadInit.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, BinOp.eval, hu5_9, BitVec.add_zero] at h1
      rw [show (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * 42)).toNat = 0x1950 by decide] at h1; omega)]
  have hmem_s6 : MemEqOutside [(0x1800, 0x1960)] s u6 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hmemHI a (by intro r hr; simp at hr; subst hr; omega), hmem5_2,
        hmemLL a (by intro r hr; simp at hr; subst hr; omega), hmemLI]
  have hlimbs6 : LimbsInMem u6 43 (smallVal / (smallHeadList.take 0).prod) := by
    refine ⟨by simpa using lt_trans hv0 (by decide : 2 ^ 1360 < 2 ^ (32 * 43)), fun i hi => ?_⟩
    simp only [List.take_zero, List.prod_nil, Nat.div_one]
    by_cases hi42 : i = 42
    · subst hi42
      simp only [hu6, SymState.toState_getMem, usSymHeadInit.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hu5_9, hu5_10', BitVec.add_zero, ↓reduceIte]
    · have ha : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)).toNat = 0x1800 + 8 * i := by
        rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hmemHI _ (by intro r hr; simp at hr; subst hr; omega), hmem5_2]
      exact hlimbs42 i (by omega)
  have hro6 : RodataAt u6 := hro.of_memEqOutside hmem_s6 (by intro r hr; simp at hr; subst hr; unfold RODATA_LO; omega)
  obtain ⟨u7, hstHead, hu7pc, hlimbs7_43, hdigs7, hregHead, hmemHead⟩ :=
    us_head_loop hcode hdml hbase4 smallVal 9 0 (by decide) u6 hro6 hlimbs6 (fun i hi => by omega)
      (by simp only [hu6, SymState.toState_pc, usSymHeadInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp [hu6, usSymHeadInit.res, RegFile.get, E.eval])
      (by simp [hu6, usSymHeadInit.res, RegFile.get, E.eval])
      (by simp only [hu6, SymState.toState_getReg, usSymHeadInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by simp only [hu6, SymState.toState_getReg, usSymHeadInit.res, RegFile.get, E.eval, BinOp.eval])
  have hu7_19 : u7.getReg .x19 = ADDR_SMALL_DIGS := by
    rw [hregHead .x19 (by decide)]
    simp only [hu6, SymState.toState_getReg, usSymHeadInit.res, RegFile.get, E.eval, BinOp.eval]
  have hlimbs7 : LimbsInMem u7 39 (smallVal / (smallHeadList.prod * 176 ^ (3 * 0))) := by
    simpa only [Nat.mul_zero, pow_zero, Nat.mul_one] using
      hlimbs7_43.shrink (by decide) (div_lt_of_lt_mul_le hv0 (by rw [smallHead_prod_val]; positivity) shrink_10_39)
  -- Stage 3: `[42..45]` init 176 loop; `[46..59]` 3 × `176^3` loop (digits `10..18`)
  have hsub176I : CodeAt image (base + BitVec.ofNat 64 (4 * 42)) us176Init := by
    simpa [us176Init] using CodeAt.sub hcode 42 4 (by decide)
  have hst176I := symRun_reloc usSym176Init usIndep176Init hsub176I u7 hu7pc
    (by simp [Result.obligs, usSym176Init.res, Oblig.all])
  set u8 := usSym176Init.res.st.toState u7 _ with hu8
  have hreg176I : RegsPreserved [.x8, .x9, .x18, .x20] u7 u8 := SymState.regsPreserved (by decide) u7 _
  have hmem176I : ∀ a, u8.getMem a = u7.getMem a := SymState.memEq_of_nil usMem176Init u7 _
  have hu8_19 : u8.getReg .x19 = ADDR_SMALL_DIGS := by rw [hreg176I .x19 (by decide), hu7_19]
  obtain ⟨u9, hst176, hu9pc, hu9_18, hlimbs9_39, hdigs9, hreg176, hmem176⟩ :=
    us_176_loop hcode hdml hbase4 smallVal 2 0 (by decide) u8
      ⟨hlimbs7.1, fun i hi => by rw [hmem176I]; exact hlimbs7.2 i hi⟩
      (fun i hi => by rw [hmem176I]; exact hdigs7 i hi)
      (by simp only [hu8, SymState.toState_pc, usSym176Init.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp [hu8, usSym176Init.res, RegFile.get, E.eval])
      (by simp [hu8, usSym176Init.res, RegFile.get, E.eval])
      (by simp only [hu8, SymState.toState_getReg, usSym176Init.res, RegFile.get, E.eval, BinOp.eval, hu7_19])
      (by simp only [hu8, SymState.toState_getReg, usSym176Init.res, RegFile.get, E.eval, BinOp.eval]; rfl)
  -- Stage 4: `[60..63]` init 148 loop; `[64..89]` 40 × `148^4` loop (digits `19..178`)
  have hsub148I : CodeAt image (base + BitVec.ofNat 64 (4 * 60)) us148Init := by
    simpa [us148Init] using CodeAt.sub hcode 60 4 (by decide)
  have hst148I := symRun_reloc usSym148Init usIndep148Init hsub148I u9 hu9pc
    (by simp [Result.obligs, usSym148Init.res, Oblig.all])
  set u10 := usSym148Init.res.st.toState u9 _ with hu10
  have hreg148I : RegsPreserved [.x8, .x9, .x20] u9 u10 := SymState.regsPreserved (by decide) u9 _
  have hmem148I : ∀ a, u10.getMem a = u9.getMem a := SymState.memEq_of_nil usMem148Init u9 _
  have hu10_19 : u10.getReg .x19 = ADDR_SMALL_DIGS := by
    rw [hreg148I .x19 (by decide), hreg176 .x19 (by decide), hu8_19]
  have hlimbs10 : LimbsInMem u10 (nl148 0) (smallVal / (smallHeadList.prod * 176 ^ 9 * 148 ^ (4 * 0))) := by
    have hshr : LimbsInMem u9 (nl148 0) (smallVal / (smallHeadList.prod * 176 ^ 9 * 148 ^ (4 * 0))) := by
      simpa only [nl148, Nat.mul_zero, pow_zero, Nat.mul_one, show (0 : Nat) < 10 by decide, ↓reduceIte] using
        hlimbs9_39.shrink (by decide) (div_lt_of_lt_mul_le hv0 (by rw [smallHead_prod_val]; positivity) shrink_19)
    exact ⟨hshr.1, fun i hi => by rw [hmem148I]; exact hshr.2 i hi⟩
  obtain ⟨u11, hst148, hu11pc, hlimbs11, hdigs11, hreg148, hmem148⟩ :=
    us_148_loop hcode hdml hbase4 smallVal hv0 39 0 (by decide) u10 hlimbs10
      (fun i hi => by rw [hmem148I]; exact hdigs9 i hi)
      (by simp only [hu10, SymState.toState_pc, usSym148Init.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp [hu10, usSym148Init.res, RegFile.get, E.eval])
      (by simp [hu10, usSym148Init.res, RegFile.get, E.eval])
      (by rw [hreg148I .x18 (by decide), hu9_18])
      (by simp only [hu10, SymState.toState_getReg, usSym148Init.res, RegFile.get, E.eval, BinOp.eval]; rfl)
  -- Stage 5: `[90..101]` divide by `148^2`, store digits `179..180`, check `limbs[0] == 0`
  have hu11_19 : u11.getReg .x19 = ADDR_SMALL_DIGS := by
    rw [hreg148 .x19 (by decide), hu10_19]
  have hsubTP : CodeAt image (base + BitVec.ofNat 64 (4 * 90)) us148TailPre := by
    simpa [us148TailPre] using CodeAt.sub hcode 90 3 (by decide)
  have hstTP := symRun_reloc usSym148TailPre usIndep148TailPre hsubTP u11 hu11pc
    (by simp [Result.obligs, usSym148TailPre.res, Oblig.all])
  set u12 := usSym148TailPre.res.st.toState u11 _ with hu12
  have hregTP : RegsPreserved [.x10, .x11] u11 u12 := SymState.regsPreserved (by decide) u11 _
  have hmemTP : ∀ a, u12.getMem a = u11.getMem a := SymState.memEq_of_nil usMem148TailPre u11 _
  have hu12pc : u12.pc = base + BitVec.ofNat 64 (4 * 93) := by
    simp only [hu12, SymState.toState_pc, usSym148TailPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hf_jal93 : fetch image u12 = some (.base (.JAL .x1 0x1ffe4c#21)) := by
    rw [CodeAt.fetch_at hcode 93 _ us_jal_93 u12 hu12pc, dec_jal_93]
  have hjal93 := Steps.of_jal_ra hf_jal93
  set u13 := (u12.setReg .x1 (u12.pc + 4#64)).setPC (u12.pc + signExtend21 0x1ffe4c#21) with hu13
  have hu13pc : u13.pc = base - 0x40#64 := by
    change u12.pc + signExtend21 0x1ffe4c#21 = base - 0x40#64
    rw [hu12pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 93) + signExtend21 0x1ffe4c#21 = -0x40#64 by decide,
      ← sub_eq_add_neg]
  set v179 := smallVal / (smallHeadList.prod * 176 ^ 9 * 148 ^ 160)
  obtain ⟨u14, hstDT, hu14pc, hu14_10, hlimbs14, hregDT, hmemDT⟩ :=
    divmodLimbs32_spec hdml 1 v179 (148 ^ 2) le_rfl (by decide) (by decide) (by decide) u13 hu13pc
      ⟨hlimbs11.1, fun i hi => by rw [hu13, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemTP]; exact hlimbs11.2 i hi⟩
      (by rw [hu13, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp only [hu12, SymState.toState_getReg, usSym148TailPre.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by rw [hu13, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [hu12, usSym148TailPre.res, RegFile.get, E.eval])
  have hu14pc' : u14.pc = base + BitVec.ofNat 64 (4 * 94) := by
    rw [hu14pc, hu13, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu12pc]
    exact jal_ret_pc_eq hbase4 93 (by decide)
  have hu14_19 : u14.getReg .x19 = ADDR_SMALL_DIGS := by
    rw [hregDT .x19 (by decide), hu13, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hregTP .x19 (by decide), hu11_19]
  -- `[94..98]` store digits 179..180
  have hsubTS : CodeAt image (base + BitVec.ofNat 64 (4 * 94)) us148TailStore := by
    simpa [us148TailStore] using CodeAt.sub hcode 94 5 (by decide)
  have hoblTS : usSym148TailStore.res.obligs u14 := by
    simp only [Result.obligs, usSym148TailStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu14_19, and_true]; decide
  have hstTS := symRun_reloc usSym148TailStore usIndep148TailStore hsubTS u14 hu14pc' hoblTS
  set u15 := usSym148TailStore.res.st.toState u14 _ with hu15
  have hregTS : RegsPreserved [.x5, .x6, .x10] u14 u15 := SymState.regsPreserved (by decide) u14 _
  have hmemTS : MemEqOutside [(0x1f98, 0x1fa8)] u14 u15 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu15, SymState.toState_getMem, memEval_eq_of_ne u14 _ a (by
      intro kv hkv; simp only [usSym148TailStore.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;> (
        intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hu14_19] at h1
        first
        | rw [show (ADDR_SMALL_DIGS + 1432#64).toNat = 0x1f98 by decide] at h1
        | rw [show (ADDR_SMALL_DIGS + 1440#64).toNat = 0x1fa0 by decide] at h1
        omega))]
  -- `[99..101]` load `limbs[0]` and branch to `us_fail` (`[220]`) if nonzero
  have hu15pc : u15.pc = base + BitVec.ofNat 64 (4 * 99) := by
    simp only [hu15, SymState.toState_pc, usSym148TailStore.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hsubTC : CodeAt image (base + BitVec.ofNat 64 (4 * 99)) us148TailChk := by
    simpa [us148TailChk] using CodeAt.sub hcode 99 3 (by decide)
  have hoblTC : usSym148TailChk.res.obligs u15 := by
    simp only [Result.obligs, usSym148TailChk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_zero, and_true]
  have hstTC := symRun_reloc usSym148TailChk usIndep148TailChk hsubTC u15 hu15pc hoblTC
  set t := usSym148TailChk.res.st.toState u15 _ with ht
  have hregTC : RegsPreserved [.x5, .x6] u15 t := SymState.regsPreserved (by decide) u15 _
  have hmemTC : ∀ a, t.getMem a = u15.getMem a := SymState.memEq_of_nil usMem148TailChk u15 _
  have hprod_all : smallHeadList.prod * 176 ^ 9 * 148 ^ 160 * 148 ^ 2 = smallRadList.prod := by
    rw [smallRadList_prod_eq, smallHead_prod_val]; ring
  have hqFin_eq : v179 / 148 ^ 2 = smallVal / smallRadList.prod := by
    dsimp only [v179]; rw [Nat.div_div_eq_div_mul, hprod_all]
  have hqFin_lt32 : smallVal / smallRadList.prod < 2 ^ 32 :=
    div_lt_of_lt_mul_le hv0 (by rw [smallRadList_prod_eq]; positivity) shrink_final
  have hlimb0_val : u15.getMem ADDR_SMALL_LIMBS = BitVec.ofNat 64 (smallVal / smallRadList.prod) := by
    rw [hmemTS _ (by intro r hr; simp at hr; subst hr; decide)]
    have h0 := hlimbs14.2 0 (by decide)
    simp only [Nat.mul_zero, pow_zero, Nat.div_one, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    rw [h0, hqFin_eq, Nat.mod_eq_of_lt hqFin_lt32]
  have hne0_iff : (BitVec.ofNat 64 (smallVal / smallRadList.prod) != 0#64) = !ok := by
    have hPpos : 0 < smallRadList.prod := by rw [smallRadList_prod_eq]; positivity
    dsimp only [ok]
    by_cases hlt : smallVal < smallRadList.prod
    · rw [Nat.div_eq_of_lt hlt, decide_eq_true hlt]; rfl
    · have hpos : 0 < smallVal / smallRadList.prod := Nat.div_pos (by omega) hPpos
      rw [decide_eq_false hlt, Bool.not_false]
      simp only [bne_iff_ne, ne_eq]; intro h; have h1 := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (lt_trans hqFin_lt32 (by decide)), show (0#64 : Word).toNat = 0 from rfl] at h1
      clear * - h1 hpos; omega
  have hqT_lt64 : v179 % 148 ^ 2 < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have hdmT := div_mod_pow2 v179 148 (by decide)
  have h148_bv : (148#64 : Word) = BitVec.ofNat 64 148 := rfl
  have hdig179_180 : ∀ j < 2, (FracCodec.decode smallRadList smallVal).getD (179 + j) 0 =
      match j with | 0 => v179 % 148 | _ => (v179 / 148) % 148 := fun j hj => by
    have hsplit : smallRadList = (smallHeadList ++ List.replicate 9 176 ++ List.replicate 160 148) ++ [148, 148] := by
      rw [smallRadList_eq_split]
      have h162 : List.replicate 162 148 = List.replicate 160 148 ++ [148, 148] := by
        rw [show (162 : Nat) = 160 + 2 from rfl, List.replicate_add]
        simp only [List.replicate_succ, List.replicate_zero]
      rw [h162]; simp only [List.append_assoc]
    conv_lhs => rw [hsplit, decode_append]
    have hlen : (FracCodec.decode (smallHeadList ++ List.replicate 9 176 ++ List.replicate 160 148) smallVal).length = 179 := by
      rw [FracCodec.length_decode]; simp only [List.length_append, List.length_replicate, smallHeadList_len]
    have hprod : (smallHeadList ++ List.replicate 9 176 ++ List.replicate 160 148).prod =
        smallHeadList.prod * 176 ^ 9 * 148 ^ 160 := by
      simp only [List.prod_append, List.prod_replicate]
    conv_lhs => arg 2; rw [← hlen]
    rw [decode_getD_append_right, hprod]
    simp only [FracCodec.decode_cons]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> rfl
  have hdigs_t : SmallDigsInMem t (FracCodec.decode smallRadList smallVal) 181 := fun i hi => by
    rw [hmemTC]
    by_cases h179 : i < 179
    · have ha : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1a00 + 8 * i := by
        rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl,
          bv_ofNat_toNat_of_lt (by clear * - h179; omega)]
        clear * - h179; omega
      rw [hmemTS _ (by intro r hr; simp at hr; subst hr; clear * - ha h179; omega),
          hmemDT _ (by intro r hr; simp at hr; subst hr; clear * - ha h179; omega),
          hu13, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemTP]
      exact hdigs11 i h179
    · rcases (show i = 179 ∨ i = 180 by omega) with rfl | rfl
      · rw [show (179 : Nat) = 179 + 0 from rfl, hdig179_180 0 (by decide)]
        simp only [hu15, SymState.toState_getMem, usSym148TailStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hu14_19, hu14_10]
        rw [if_neg (by decide), if_pos (by decide), h148_bv,
          rv64_remu_ofNat _ 148 hqT_lt64 (by decide) (by decide), hdmT.1]
      · rw [show (180 : Nat) = 179 + 1 from rfl, hdig179_180 1 (by decide)]
        simp only [hu15, SymState.toState_getMem, usSym148TailStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hu14_19, hu14_10]
        rw [if_pos (by decide), h148_bv,
          rv64_divu_ofNat _ 148 hqT_lt64 (by decide) (by decide), hdmT.2.1]
  have hstTot := hstLI.trans (hstLL.trans (hstLP.trans (hjal24.trans (hstL2.trans (hstHI.trans (hstHead.trans
    (hst176I.trans (hst176.trans (hst148I.trans (hst148.trans
    (hstTP.trans (hjal93.trans (hstDT.trans (hstTS.trans hstTC))))))))))))))
  refine ⟨t,
    Steps.of_eq hstTot
      (by rw [show usSymLoadInit.res.steps = 5 from rfl, show usSymLoadLastPre.res.steps = 2 from rfl,
              show usSymHeadInit.res.steps = 7 from rfl, show usSym176Init.res.steps = 4 from rfl,
              show usSym148Init.res.steps = 4 from rfl, sumSt148_39_0,
              show usSym148TailPre.res.steps = 3 from rfl, show usSym148TailStore.res.steps = 5 from rfl,
              show usSym148TailChk.res.steps = 3 from rfl])
      (by rw [show usSymLoadInit.res.cycles = 5 from rfl, show usSymLoadLastPre.res.cycles = 2 from rfl,
              show usSymHeadInit.res.cycles = 7 from rfl, show usSym176Init.res.cycles = 4 from rfl,
              show usSym148Init.res.cycles = 4 from rfl, sumCyc148_39_0,
              show usSym148TailPre.res.cycles = 3 from rfl, show usSym148TailStore.res.cycles = 11 from rfl,
              show usSym148TailChk.res.cycles = 3 from rfl]),
    by simp only [ht, SymState.toState_pc, usSym148TailChk.res, E.eval, BinOp.eval, CmpOp.eval,
         show (BitVec.ofNat 64 0x1800 : Word) = ADDR_SMALL_LIMBS from rfl, BitVec.add_zero, hlimb0_val, hne0_iff]
       cases ok <;> (simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl),
    by rw [hregTC .x19 (by decide), hregTS .x19 (by decide), hu14_19],
    hdigs_t,
    fun r hr => by
      have h15 : t.getReg r = u15.getReg r := hregTC r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl <;> decide)
      have h14 : u15.getReg r = u14.getReg r := hregTS r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl <;> decide)
      have h13 : u14.getReg r = u13.getReg r := hregDT r (by intro h; apply hr; simp [divmodLimbs32Clob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have h12 : u13.getReg r = u12.getReg r := by rw [hu13, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide)]
      have h11 : u12.getReg r = u11.getReg r := hregTP r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl <;> decide)
      have h10 : u11.getReg r = u10.getReg r := hreg148 r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have h9  : u10.getReg r = u9.getReg r := hreg148I r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl <;> decide)
      have h8  : u9.getReg r = u8.getReg r := hreg176 r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have h7  : u8.getReg r = u7.getReg r := hreg176I r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> decide)
      have h6  : u7.getReg r = u6.getReg r := hregHead r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have h5  : u6.getReg r = u5.getReg r := hregHI r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> decide)
      have h4  : u5.getReg r = u4.getReg r := hregL2 r (by intro h; apply hr; simp [loadLeBytesClob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide)
      have h3  : u4.getReg r = u3.getReg r := by rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide)]
      have h2  : u3.getReg r = u2.getReg r := hregLP r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl <;> decide)
      have h1  : u2.getReg r = u1.getReg r := hregLL r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have h0  : u1.getReg r = s.getReg r := hregLI r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl <;> decide)
      exact h15.trans (h14.trans (h13.trans (h12.trans (h11.trans (h10.trans (h9.trans (h8.trans
        (h7.trans (h6.trans (h5.trans (h4.trans (h3.trans (h2.trans (h1.trans h0)))))))))))))),
    fun a ha => by
      have h0 := ha _ List.mem_cons_self
      have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hmemTC,
          hmemTS a (by intro r hr; simp at hr; subst hr; omega),
          hmemDT a (by intro r hr; simp at hr; subst hr; omega),
          hu13, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemTP,
          hmem148 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          hmem148I,
          hmem176 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          hmem176I,
          hmemHead a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          hmem_s6 a (by intro r hr; simp at hr; subst hr; omega)]⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigSmall
