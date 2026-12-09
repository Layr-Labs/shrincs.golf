import ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigTail

/-!
# `M167_2832` `CODE_unpack_sig[10..110]` (`SMALL166` Decode + Range Check) (`VfUnpackSigSmall.lean`)

Composes `VfUnpackSigLoops` (`us_load_limbs_loop`, `us_head_loop`, `us_167_loop`) and `VfUnpackSigTail`
(`us_mix_spec`) with the `141^3` and `141^2` mixed-radix blocks and final `limbs[0] == 0` canonical check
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
open ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigTail

set_option maxRecDepth 8000
set_option exponentiation.threshold 2048
set_option linter.unusedSimpArgs false

private abbrev sliceCode (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len

private def usLoadInit     : List (BitVec 32) := sliceCode CODE_unpack_sig 2 5
private def usLoadLastPre  : List (BitVec 32) := sliceCode CODE_unpack_sig 14 2
private def usHeadInit     : List (BitVec 32) := sliceCode CODE_unpack_sig 17 7
private def us241aPre      : List (BitVec 32) := sliceCode CODE_unpack_sig 34 3
private def us241aPost     : List (BitVec 32) := sliceCode CODE_unpack_sig 38 8
private def us241bPre      : List (BitVec 32) := sliceCode CODE_unpack_sig 46 3
private def us241bPost     : List (BitVec 32) := sliceCode CODE_unpack_sig 50 10
private def us167TailChk   : List (BitVec 32) := sliceCode CODE_unpack_sig 96 6

shrincs_block usSymLoadInit     := symRun {} usLoadInit     0x1000#64 10
shrincs_block usSymLoadLastPre  := symRun {} usLoadLastPre  0x1000#64 4
shrincs_block usSymHeadInit     := symRun {} usHeadInit     0x1000#64 10
shrincs_block usSym241aPre      := symRun {} us241aPre      0x1000#64 6
shrincs_block usSym241aPost     := symRun {} us241aPost     0x1000#64 12
shrincs_block usSym241bPre      := symRun {} us241bPre      0x1000#64 6
shrincs_block usSym241bPost     := symRun {} us241bPost     0x1000#64 14
shrincs_block usSym167TailChk   := symRun {} us167TailChk   0x1000#64 12

private theorem usIndepLoadInit     : allPcIndep usLoadInit     = true := rfl
private theorem usIndepLoadLastPre  : allPcIndep usLoadLastPre  = true := rfl
private theorem usIndepHeadInit     : allPcIndep usHeadInit     = true := rfl
private theorem usIndep241aPre      : allPcIndep us241aPre      = true := rfl
private theorem usIndep241aPost     : allPcIndep us241aPost     = true := rfl
private theorem usIndep241bPre      : allPcIndep us241bPre      = true := rfl
private theorem usIndep241bPost     : allPcIndep us241bPost     = true := rfl
private theorem usIndep167TailChk   : allPcIndep us167TailChk   = true := rfl

private theorem usMemLoadInit    : usSymLoadInit.res.st.mem    = [] := rfl
private theorem usMemLoadLastPre : usSymLoadLastPre.res.st.mem = [] := rfl
private theorem usMem241aPre     : usSym241aPre.res.st.mem     = [] := rfl
private theorem usMem241bPre     : usSym241bPre.res.st.mem     = [] := rfl
private theorem usMem167TailChk  : usSym167TailChk.res.st.mem  = [] := rfl

private theorem us_jal_25  : CODE_unpack_sig[16]?  = some 0xea9ff0ef#32 := by decide
private theorem us_jal_46  : CODE_unpack_sig[37]?  = some 0xf2dff0ef#32 := by decide
private theorem us_jal_58  : CODE_unpack_sig[49]?  = some 0xefdff0ef#32 := by decide

private theorem dec_jal_25  : decodeInstruction 0xea9ff0ef#32 = some (.base (.JAL .x1 0x1ffea8#21)) := rfl
private theorem dec_jal_46  : decodeInstruction 0xf2dff0ef#32 = some (.base (.JAL .x1 0x1fff2c#21)) := rfl
private theorem dec_jal_58  : decodeInstruction 0xefdff0ef#32 = some (.base (.JAL .x1 0x1ffefc#21)) := rfl

def usSmallClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x19, .x20, .x28, .x29]

/-- Complete specification of `CODE_unpack_sig[10..110]` (`SMALL166` load + 181-digit mixed-radix
    decode + canonical range check `limbs[0] + limbs[1] == 0 ↔ smallVal < smallRadList.prod`). -/
theorem unpackSig_small_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unpack_sig)
    (hllb : CodeAt image (base - 0x118#64) CODE_load_le_bytes)
    (hdml : CodeAt image (base - 0x40#64) CODE_divmod_limbs32)
    (hbase4 : base.toNat % 4 = 0) (raw : Sig)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 2))
    (hro : RodataAt s) (hraw : readBuffer s 80 S_BYTES = raw) :
    let smallVal := (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat
    let ok := decide (smallVal < smallRadList.prod)
    ∃ t : MachineState, ∃ st cyc : Nat,
      st ≤ 16614 ∧ cyc ≤ 27102 ∧
      Steps image s st cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if ok then 102 else 216)) ∧
      t.getReg .x19 = ADDR_SMALL_DIGS ∧
      SmallDigsInMem t (FracCodec.decode smallRadList smallVal) 181 ∧
      RegsPreserved usSmallClob s t ∧
      MemEqOutside [(0x1800, 0x1960), (0x1a00, 0x1fb0)] s t := by
  intro smallVal ok
  have hv0 : smallVal < 2 ^ 1288 := (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).isLt
  -- Stage 1: `[10..26]` Load 161 B into 41 32-bit limbs (40 full + limb 40 via the 1 B tail call)
  have hsubLI : CodeAt image (base + BitVec.ofNat 64 (4 * 2)) usLoadInit := by
    simpa [usLoadInit] using CodeAt.sub hcode 2 5 (by decide)
  have hstLI := symRun_reloc usSymLoadInit usIndepLoadInit hsubLI s hpc
    (by simp [Result.obligs, usSymLoadInit.res, Oblig.all])
  set u1 := usSymLoadInit.res.st.toState s _ with hu1
  have hregLI : RegsPreserved [.x8, .x9, .x18] s u1 := SymState.regsPreserved (by decide) s _
  have hmemLI : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil usMemLoadInit s _
  have hraw1 : readBuffer u1 80 S_BYTES = raw := by
    rw [← hraw]; apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [readBuffer_getLsbD u1 80 S_BYTES b hb, readBuffer_getLsbD s 80 S_BYTES b hb]
    unfold MachineState.getByte; rw [hmemLI]
  obtain ⟨u2, hstLL, hu2pc, hu2_8, hu2_9, hlimbs43, hregLL, hmemLL⟩ :=
    us_load_limbs_loop hcode hllb hbase4 raw 39 0 (by decide) u1 hraw1
      (by simp only [hu1, SymState.toState_pc, usSymLoadInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp only [hu1, SymState.toState_getReg, usSymLoadInit.res, RegFile.get, E.eval, BinOp.eval])
      (by simp only [hu1, SymState.toState_getReg, usSymLoadInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by simp only [hu1, SymState.toState_getReg, usSymLoadInit.res, RegFile.get, E.eval, BinOp.eval])
      (fun i hi => by omega)
  have hsubLP : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) usLoadLastPre := by
    simpa [usLoadLastPre] using CodeAt.sub hcode 14 2 (by decide)
  have hstLP := symRun_reloc usSymLoadLastPre usIndepLoadLastPre hsubLP u2 hu2pc
    (by simp [Result.obligs, usSymLoadLastPre.res, Oblig.all])
  set u3 := usSymLoadLastPre.res.st.toState u2 _ with hu3
  have hregLP : RegsPreserved [.x10, .x11] u2 u3 := SymState.regsPreserved (by decide) u2 _
  have hmemLP : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil usMemLoadLastPre u2 _
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 16) := by
    simp only [hu3, SymState.toState_pc, usSymLoadLastPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hf_jal25 : fetch image u3 = some (.base (.JAL .x1 0x1ffea8#21)) := by
    rw [CodeAt.fetch_at hcode 16 _ us_jal_25 u3 hu3pc, dec_jal_25]
  have hjal25 := Steps.of_jal_ra hf_jal25
  set u4 := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 0x1ffea8#21) with hu4
  have hu4pc : u4.pc = base - 0x118#64 := by
    change u3.pc + signExtend21 0x1ffea8#21 = base - 0x118#64
    rw [hu3pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 16) + signExtend21 0x1ffea8#21 = -0x118#64 by decide,
      ← sub_eq_add_neg]
  obtain ⟨u5, hstL2, hu5pc, hu5_10, hregL2, hmemL2⟩ :=
    loadLeBytes_spec hllb u4 hu4pc (BitVec.ofNat 64 0xb42) 1 (by decide) (by decide) (by decide)
      (by rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp only [hu3, SymState.toState_getReg, usSymLoadLastPre.res, RegFile.get, E.eval, BinOp.eval, hu2_8, BitVec.add_zero])
      (by rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [hu3, usSymLoadLastPre.res, RegFile.get, E.eval])
  have hu5pc' : u5.pc = base + BitVec.ofNat 64 (4 * 17) := by
    rw [hu5pc, hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu3pc]
    exact jal_ret_pc_eq hbase4 16 (by decide)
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
  have hu5_10' : u5.getReg .x10 = BitVec.ofNat 64 ((smallVal / 2 ^ (32 * 40)) % 2 ^ 32) := by
    rw [hu5_10, show (BitVec.ofNat 64 0xb42).toNat = 0xb42 by decide, small_limb3_of_readBuffer hraw4]
  have hu5_9 : u5.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * 40) := by
    rw [hregL2 .x9 (by decide), hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hregLP .x9 (by decide), hu2_9]
  -- Stage 2: `[26..32]` store limb 40 + init head loop; `[33..42]` head loop
  have hsubHI : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) usHeadInit := by
    simpa [usHeadInit] using CodeAt.sub hcode 17 7 (by decide)
  have hoblHI : usSymHeadInit.res.obligs u5 := by
    simp only [Result.obligs, usSymHeadInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu5_9, BitVec.add_zero, and_true]; decide
  have hstHI := symRun_reloc usSymHeadInit usIndepHeadInit hsubHI u5 hu5pc' hoblHI
  set u6 := usSymHeadInit.res.st.toState u5 _ with hu6
  have hregHI : RegsPreserved [.x8, .x9, .x18, .x19] u5 u6 := SymState.regsPreserved (by decide) u5 _
  have hmemHI : MemEqOutside [(0x1940, 0x1948)] u5 u6 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu6, SymState.toState_getMem, memEval_eq_of_ne u5 _ a (by
      intro kv hkv; simp only [usSymHeadInit.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, BinOp.eval, hu5_9, BitVec.add_zero] at h1
      rw [show (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * 40)).toNat = 0x1940 by decide] at h1; omega)]
  have hmem_s6 : MemEqOutside [(0x1800, 0x1960)] s u6 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hmemHI a (by intro r hr; simp at hr; subst hr; omega), hmem5_2,
        hmemLL a (by intro r hr; simp at hr; subst hr; omega), hmemLI]
  have hlimbs6 : LimbsInMem u6 41 (smallVal / (smallHeadList.take 0).prod) := by
    refine ⟨by simpa using lt_of_lt_of_le hv0 (by decide : 2 ^ 1288 ≤ 2 ^ (32 * 41)), fun i hi => ?_⟩
    simp only [List.take_zero, List.prod_nil, Nat.div_one]
    by_cases hiT : i = 40
    · subst hiT
      simp only [hu6, SymState.toState_getMem, usSymHeadInit.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hu5_9, hu5_10', BitVec.add_zero, ↓reduceIte]
    · have ha : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)).toNat = 0x1800 + 8 * i := by
        rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hmemHI _ (by intro r hr; simp at hr; subst hr; omega), hmem5_2]
      exact hlimbs43 i (by omega)
  have hro6 : RodataAt u6 := hro.of_memEqOutside hmem_s6 (by intro r hr; simp at hr; subst hr; unfold RODATA_LO; omega)
  obtain ⟨u7, hstHead, hu7pc, hlimbs7_44, hdigs7, hregHead, hmemHead⟩ :=
    us_head_loop hcode hdml hbase4 smallVal 10 0 (by decide) u6 hro6 hlimbs6 (fun i hi => by omega)
      (by simp only [hu6, SymState.toState_pc, usSymHeadInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp [hu6, usSymHeadInit.res, RegFile.get, E.eval])
      (by simp [hu6, usSymHeadInit.res, RegFile.get, E.eval])
      (by simp only [hu6, SymState.toState_getReg, usSymHeadInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by simp only [hu6, SymState.toState_getReg, usSymHeadInit.res, RegFile.get, E.eval, BinOp.eval])
  have hu7_19 : u7.getReg .x19 = ADDR_SMALL_DIGS := by
    rw [hregHead .x19 (by decide)]
    simp only [hu6, SymState.toState_getReg, usSymHeadInit.res, RegFile.get, E.eval, BinOp.eval]
  have hlimbs7 : LimbsInMem u7 37 (smallVal / smallHeadList.prod) :=
    hlimbs7_44.shrink (by decide) (div_lt_of_lt_mul_le hv0 (by rw [smallHead_prod_val]; positivity) shrink_10)
  -- Stage 3a: `[43..54]` divide by `141^3`, store digits `11..13`
  have hsub3aP : CodeAt image (base + BitVec.ofNat 64 (4 * 34)) us241aPre := by
    simpa [us241aPre] using CodeAt.sub hcode 34 3 (by decide)
  have hst3aP := symRun_reloc usSym241aPre usIndep241aPre hsub3aP u7 hu7pc
    (by simp [Result.obligs, usSym241aPre.res, Oblig.all])
  set u8 := usSym241aPre.res.st.toState u7 _ with hu8
  have hreg3aP : RegsPreserved [.x10, .x11] u7 u8 := SymState.regsPreserved (by decide) u7 _
  have hmem3aP : ∀ a, u8.getMem a = u7.getMem a := SymState.memEq_of_nil usMem241aPre u7 _
  have hu8pc : u8.pc = base + BitVec.ofNat 64 (4 * 37) := by
    simp only [hu8, SymState.toState_pc, usSym241aPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hf_jal46 : fetch image u8 = some (.base (.JAL .x1 0x1fff2c#21)) := by
    rw [CodeAt.fetch_at hcode 37 _ us_jal_46 u8 hu8pc, dec_jal_46]
  have hjal46 := Steps.of_jal_ra hf_jal46
  set u9 := (u8.setReg .x1 (u8.pc + 4#64)).setPC (u8.pc + signExtend21 0x1fff2c#21) with hu9
  have hu9pc : u9.pc = base - 0x40#64 := by
    change u8.pc + signExtend21 0x1fff2c#21 = base - 0x40#64
    rw [hu8pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 37) + signExtend21 0x1fff2c#21 = -0x40#64 by decide,
      ← sub_eq_add_neg]
  set v10 := smallVal / smallHeadList.prod
  obtain ⟨u10, hstD3a, hu10pc, hu10_10, hlimbs10, hregD3a, hmemD3a⟩ :=
    divmodLimbs32_spec hdml 37 v10 (141 ^ 3) (by decide) (by decide) (by decide) (by decide) u9 hu9pc
      ⟨hlimbs7.1, fun i hi => by rw [hu9, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3aP]; exact hlimbs7.2 i hi⟩
      (by rw [hu9, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp only [hu8, SymState.toState_getReg, usSym241aPre.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by rw [hu9, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [hu8, usSym241aPre.res, RegFile.get, E.eval])
  have hu10pc' : u10.pc = base + BitVec.ofNat 64 (4 * 38) := by
    rw [hu10pc, hu9, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu8pc]
    exact jal_ret_pc_eq hbase4 37 (by decide)
  have hu10_19 : u10.getReg .x19 = ADDR_SMALL_DIGS := by
    rw [hregD3a .x19 (by decide), hu9, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hreg3aP .x19 (by decide), hu7_19]
  have hsub3aQ : CodeAt image (base + BitVec.ofNat 64 (4 * 38)) us241aPost := by
    simpa [us241aPost] using CodeAt.sub hcode 38 8 (by decide)
  have hobl3aQ : usSym241aPost.res.obligs u10 := by
    simp only [Result.obligs, usSym241aPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu10_19, and_true]; decide
  have hst3aQ := symRun_reloc usSym241aPost usIndep241aPost hsub3aQ u10 hu10pc' hobl3aQ
  set u11 := usSym241aPost.res.st.toState u10 _ with hu11
  have hreg3aQ : RegsPreserved [.x5, .x6, .x10] u10 u11 := SymState.regsPreserved (by decide) u10 _
  have hmem3aQ : MemEqOutside [(0x1a58, 0x1a70)] u10 u11 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu11, SymState.toState_getMem, memEval_eq_of_ne u10 _ a (by
      intro kv hkv; simp only [usSym241aPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;> (
        intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hu10_19] at h1
        first
        | rw [show (ADDR_SMALL_DIGS + 88#64).toNat = 0x1a58 by decide] at h1
        | rw [show (ADDR_SMALL_DIGS + 96#64).toNat = 0x1a60 by decide] at h1
        | rw [show (ADDR_SMALL_DIGS + 104#64).toNat = 0x1a68 by decide] at h1
        omega))]
  have hq3_lt64 : v10 % 141 ^ 3 < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have hq3_1_lt64 : (v10 % 141 ^ 3) / 141 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hq3_lt64
  have hdm3 := div_mod_pow3 v10 141 (by decide)
  have h241_bv : (141#64 : Word) = BitVec.ofNat 64 141 := rfl
  have hdig10_12 : ∀ j < 3, (FracCodec.decode smallRadList smallVal).getD (11 + j) 0 =
      match j with | 0 => v10 % 141 | 1 => (v10 / 141) % 141 | _ => (v10 / 141 ^ 2) % 141 := fun j hj => by
    conv_lhs => rw [smallRadList_eq_split, List.append_assoc, decode_append]
    have hlen : (FracCodec.decode smallHeadList smallVal).length = 11 := by rw [FracCodec.length_decode]; rfl
    conv_lhs => arg 2; rw [← hlen]
    rw [decode_getD_append_right]
    change (FracCodec.decode (141 :: 141 :: 141 :: 141 :: 141 :: smallTailList) v10).getD j 0 = _
    simp only [FracCodec.decode_cons]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · rfl
    · rfl
    · change ((v10 / 141) / 141) % 141 = (v10 / 141 ^ 2) % 141; rw [Nat.div_div_eq_div_mul]; rfl
  have hdigs11 : SmallDigsInMem u11 (FracCodec.decode smallRadList smallVal) 14 := fun i hi => by
    by_cases h11 : i < 11
    · have ha : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1a00 + 8 * i := by
        rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hmem3aQ _ (by intro r hr; simp at hr; subst hr; omega),
          hmemD3a _ (by intro r hr; simp at hr; subst hr; omega),
          hu9, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3aP]
      exact hdigs7 i h11
    · rcases (show i = 11 ∨ i = 12 ∨ i = 13 by omega) with rfl | rfl | rfl
      · rw [show (11 : Nat) = 11 + 0 from rfl, hdig10_12 0 (by decide)]
        simp only [hu11, SymState.toState_getMem, usSym241aPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hu10_19, hu10_10]
        rw [if_neg (by decide), if_neg (by decide), if_pos (by decide), h241_bv,
          rv64_remu_ofNat _ 141 hq3_lt64 (by decide) (by decide), hdm3.1]
      · rw [show (12 : Nat) = 11 + 1 from rfl, hdig10_12 1 (by decide)]
        simp only [hu11, SymState.toState_getMem, usSym241aPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hu10_19, hu10_10]
        rw [if_neg (by decide), if_pos (by decide), h241_bv,
          rv64_divu_ofNat _ 141 hq3_lt64 (by decide) (by decide),
          rv64_remu_ofNat _ 141 hq3_1_lt64 (by decide) (by decide), hdm3.2.1]
      · rw [show (13 : Nat) = 11 + 2 from rfl, hdig10_12 2 (by decide)]
        simp only [hu11, SymState.toState_getMem, usSym241aPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hu10_19, hu10_10]
        rw [if_pos (by decide), h241_bv,
          rv64_divu_ofNat _ 141 hq3_lt64 (by decide) (by decide),
          rv64_divu_ofNat _ 141 hq3_1_lt64 (by decide) (by decide), hdm3.2.2.1]
  -- Stage 3b: `[55..68]` divide by `141^2`, store digits `14..15`, init 134 loop
  have hu11pc : u11.pc = base + BitVec.ofNat 64 (4 * 46) := by
    simp only [hu11, SymState.toState_pc, usSym241aPost.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hu11_19 : u11.getReg .x19 = ADDR_SMALL_DIGS := by rw [hreg3aQ .x19 (by decide), hu10_19]
  have hlimbs11 : LimbsInMem u11 37 (v10 / 141 ^ 3) :=
    hlimbs10.of_memEqOutside (by decide) hmem3aQ (by intro r hr; simp at hr; subst hr; omega)
  have hsub3bP : CodeAt image (base + BitVec.ofNat 64 (4 * 46)) us241bPre := by
    simpa [us241bPre] using CodeAt.sub hcode 46 3 (by decide)
  have hst3bP := symRun_reloc usSym241bPre usIndep241bPre hsub3bP u11 hu11pc
    (by simp [Result.obligs, usSym241bPre.res, Oblig.all])
  set u12 := usSym241bPre.res.st.toState u11 _ with hu12
  have hreg3bP : RegsPreserved [.x10, .x11] u11 u12 := SymState.regsPreserved (by decide) u11 _
  have hmem3bP : ∀ a, u12.getMem a = u11.getMem a := SymState.memEq_of_nil usMem241bPre u11 _
  have hu12pc : u12.pc = base + BitVec.ofNat 64 (4 * 49) := by
    simp only [hu12, SymState.toState_pc, usSym241bPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hf_jal58 : fetch image u12 = some (.base (.JAL .x1 0x1ffefc#21)) := by
    rw [CodeAt.fetch_at hcode 49 _ us_jal_58 u12 hu12pc, dec_jal_58]
  have hjal58 := Steps.of_jal_ra hf_jal58
  set u13 := (u12.setReg .x1 (u12.pc + 4#64)).setPC (u12.pc + signExtend21 0x1ffefc#21) with hu13
  have hu13pc : u13.pc = base - 0x40#64 := by
    change u12.pc + signExtend21 0x1ffefc#21 = base - 0x40#64
    rw [hu12pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 49) + signExtend21 0x1ffefc#21 = -0x40#64 by decide,
      ← sub_eq_add_neg]
  set v13 := v10 / 141 ^ 3
  obtain ⟨u14, hstD3b, hu14pc, hu14_10, hlimbs14, hregD3b, hmemD3b⟩ :=
    divmodLimbs32_spec hdml 37 v13 (141 ^ 2) (by decide) (by decide) (by decide) (by decide) u13 hu13pc
      ⟨hlimbs11.1, fun i hi => by rw [hu13, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3bP]; exact hlimbs11.2 i hi⟩
      (by rw [hu13, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp only [hu12, SymState.toState_getReg, usSym241bPre.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by rw [hu13, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [hu12, usSym241bPre.res, RegFile.get, E.eval])
  have hu14pc' : u14.pc = base + BitVec.ofNat 64 (4 * 50) := by
    rw [hu14pc, hu13, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu12pc]
    exact jal_ret_pc_eq hbase4 49 (by decide)
  have hu14_19 : u14.getReg .x19 = ADDR_SMALL_DIGS := by
    rw [hregD3b .x19 (by decide), hu13, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hreg3bP .x19 (by decide), hu11_19]
  have hsub3bQ : CodeAt image (base + BitVec.ofNat 64 (4 * 50)) us241bPost := by
    simpa [us241bPost] using CodeAt.sub hcode 50 10 (by decide)
  have hobl3bQ : usSym241bPost.res.obligs u14 := by
    simp only [Result.obligs, usSym241bPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu14_19, and_true]; decide
  have hst3bQ := symRun_reloc usSym241bPost usIndep241bPost hsub3bQ u14 hu14pc' hobl3bQ
  set u15 := usSym241bPost.res.st.toState u14 _ with hu15
  have hreg3bQ : RegsPreserved [.x5, .x6, .x8, .x9, .x10, .x18, .x20] u14 u15 := SymState.regsPreserved (by decide) u14 _
  have hmem3bQ : MemEqOutside [(0x1a70, 0x1a80)] u14 u15 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu15, SymState.toState_getMem, memEval_eq_of_ne u14 _ a (by
      intro kv hkv; simp only [usSym241bPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;> (
        intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hu14_19] at h1
        first
        | rw [show (ADDR_SMALL_DIGS + 112#64).toNat = 0x1a70 by decide] at h1
        | rw [show (ADDR_SMALL_DIGS + 120#64).toNat = 0x1a78 by decide] at h1
        omega))]
  have hq2_lt64 : v13 % 141 ^ 2 < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have hdm2 := div_mod_pow2 v13 141 (by decide)
  have hdig13_14 : ∀ j < 2, (FracCodec.decode smallRadList smallVal).getD (14 + j) 0 =
      match j with | 0 => v13 % 141 | _ => (v13 / 141) % 141 := fun j hj => by
    have hsplit : smallRadList = (smallHeadList ++ [141, 141, 141]) ++ (141 :: 141 :: smallTailList) := by
      rw [smallRadList_eq_split]; simp only [List.append_assoc, List.replicate_succ, List.replicate_zero,
        List.nil_append, List.cons_append]
    conv_lhs => rw [hsplit, decode_append]
    have hlen : (FracCodec.decode (smallHeadList ++ [141, 141, 141]) smallVal).length = 14 := by
      rw [FracCodec.length_decode]; simp [smallHeadList_len]
    have hprod : (smallHeadList ++ [141, 141, 141]).prod = smallHeadList.prod * 141 ^ 3 := by
      simp [List.prod_append]
    have hv13_eq : smallVal / (smallHeadList.prod * 141 ^ 3) = v13 := by
      dsimp only [v13, v10]; rw [Nat.div_div_eq_div_mul]
    conv_lhs => arg 2; rw [← hlen]
    rw [decode_getD_append_right, hprod, hv13_eq]
    simp only [FracCodec.decode_cons]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> rfl
  have hdigs15 : SmallDigsInMem u15 (FracCodec.decode smallRadList smallVal) 16 := fun i hi => by
    by_cases h14 : i < 14
    · have ha : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1a00 + 8 * i := by
        rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hmem3bQ _ (by intro r hr; simp at hr; subst hr; omega),
          hmemD3b _ (by intro r hr; simp at hr; subst hr; omega),
          hu13, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3bP]
      exact hdigs11 i h14
    · rcases (show i = 14 ∨ i = 15 by omega) with rfl | rfl
      · rw [show (14 : Nat) = 14 + 0 from rfl, hdig13_14 0 (by decide)]
        simp only [hu15, SymState.toState_getMem, usSym241bPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hu14_19, hu14_10]
        rw [if_neg (by decide), if_pos (by decide), h241_bv,
          rv64_remu_ofNat _ 141 hq2_lt64 (by decide) (by decide), hdm2.1]
      · rw [show (15 : Nat) = 14 + 1 from rfl, hdig13_14 1 (by decide)]
        simp only [hu15, SymState.toState_getMem, usSym241bPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hu14_19, hu14_10]
        rw [if_pos (by decide), h241_bv,
          rv64_divu_ofNat _ 141 hq2_lt64 (by decide) (by decide), hdm2.2.1]
  -- Stage 4: `[69..97]` 32 × `134^4` loop
  have hv15_eq : v13 / 141 ^ 2 = smallVal / (smallHeadList.prod * 141 ^ 5 * 134 ^ (4 * 0)) := by
    dsimp only [v13, v10]; rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_assoc]
    congr 1
  have hlimbs15 : LimbsInMem u15 (nl167 0) (smallVal / (smallHeadList.prod * 141 ^ 5 * 134 ^ (4 * 0))) := by
    rw [hv15_eq] at hlimbs14
    exact (hlimbs14.of_memEqOutside (by decide) hmem3bQ (by intro r hr; simp at hr; subst hr; omega)).shrink
      (by decide) (by
        rw [Nat.mul_zero, pow_zero, Nat.mul_one]
        exact div_lt_of_lt_mul_le hv0 (by rw [smallHead_prod_val]; positivity) shrink_15)
  obtain ⟨u16, st4, cyc4, hst167_le, hcyc167_le, hst167, hu16pc, hu16_18, hlimbs16, hdigs16, hreg167, hmem167⟩ :=
    us_167_loop hcode hdml hbase4 smallVal hv0 31 0 (by decide) u15 hlimbs15 hdigs15
      (by simp only [hu15, SymState.toState_pc, usSym241bPost.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp [hu15, usSym241bPost.res, RegFile.get, E.eval])
      (by simp [hu15, usSym241bPost.res, RegFile.get, E.eval])
      (by simp only [hu15, SymState.toState_getReg, usSym241bPost.res, RegFile.get, E.eval, BinOp.eval, hu14_19])
      (by simp only [hu15, SymState.toState_getReg, usSym241bPost.res, RegFile.get, E.eval, BinOp.eval]; rfl)
  rw [show ((List.range' 0 (31 + 1)).map st167).sum = 7808 by decide] at hst167_le
  rw [show ((List.range' 0 (31 + 1)).map cyc167).sum = 13352 by decide] at hcyc167_le
  have hu16_19 : u16.getReg .x19 = ADDR_SMALL_DIGS := by
    rw [hreg167 .x19 (by decide), hreg3bQ .x19 (by decide), hu14_19]
  -- Stage 5: `[98..104]`: digits `144..180`
  obtain ⟨u20, hstMix, hu20pc, hlimbs20, hdigs20, hregMix, hmemMix⟩ :=
    us_mix_spec hcode hdml hbase4 smallVal u16 hlimbs16 hdigs16 hu16pc hu16_18 hu16_19
  -- `[105..110]` t1 = limbs[0] + limbs[1] and branch to `us_fail` (`[225]`) if nonzero
  have hsubTC : CodeAt image (base + BitVec.ofNat 64 (4 * 96)) us167TailChk := by
    simpa [us167TailChk] using CodeAt.sub hcode 96 6 (by decide)
  have hoblTC : usSym167TailChk.res.obligs u20 := by
    simp only [Result.obligs, usSym167TailChk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_zero, and_true]
    all_goals decide
  have hstTC := symRun_reloc usSym167TailChk usIndep167TailChk hsubTC u20 hu20pc hoblTC
  set t := usSym167TailChk.res.st.toState u20 _ with ht
  have hregTC : RegsPreserved [.x5, .x6, .x7] u20 t := SymState.regsPreserved (by decide) u20 _
  have hmemTC : ∀ a, t.getMem a = u20.getMem a := SymState.memEq_of_nil usMem167TailChk u20 _
  have hqFin_lt64 : smallVal / smallRadList.prod < 2 ^ 64 :=
    div_lt_of_lt_mul_le hv0 (by rw [smallRadList_prod_eq]; positivity) shrink_final
  have hlimb0_val : u20.getMem ADDR_SMALL_LIMBS = BitVec.ofNat 64 (smallVal / smallRadList.prod % 4294967296) := by
    have h0 := hlimbs20.2 0 (by decide)
    simp only [Nat.mul_zero, pow_zero, Nat.div_one, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    rw [h0]
    all_goals (first | rfl | norm_num)
  have hlimb1_val : u20.getMem (ADDR_SMALL_LIMBS + 8#64) =
      BitVec.ofNat 64 (smallVal / smallRadList.prod / 4294967296 % 4294967296) := by
    have h1 := hlimbs20.2 1 (by decide)
    simp only [Nat.mul_one, show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl] at h1
    rw [h1]
    all_goals (first | rfl | norm_num)
  have hlimb1_val' : u20.getMem (BitVec.ofNat 64 0x1808) =
      BitVec.ofNat 64 (smallVal / smallRadList.prod / 4294967296 % 4294967296) := by
    rw [show (BitVec.ofNat 64 0x1808 : Word) = ADDR_SMALL_LIMBS + 8#64 from rfl]; exact hlimb1_val
  have hne0_iff : (BitVec.ofNat 64 (smallVal / smallRadList.prod % 4294967296) +
      BitVec.ofNat 64 (smallVal / smallRadList.prod / 4294967296 % 4294967296) != 0#64) = !ok := by
    have hPpos : 0 < smallRadList.prod := by rw [smallRadList_prod_eq]; positivity
    dsimp only [ok]
    by_cases hlt : smallVal < smallRadList.prod
    · rw [Nat.div_eq_of_lt hlt, decide_eq_true hlt]; first | rfl | decide
    · have hpos : 0 < smallVal / smallRadList.prod := Nat.div_pos (by omega) hPpos
      have hq := hqFin_lt64
      rw [decide_eq_false hlt, Bool.not_false]
      simp only [bne_iff_ne, ne_eq]; intro h; have h1 := congrArg BitVec.toNat h
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (0#64 : Word).toNat = 0 from rfl] at h1
      generalize smallVal / smallRadList.prod = q at h1 hpos hq
      simp only [show (2 : Nat) ^ 64 = 18446744073709551616 from rfl] at h1 hq
      have hx : q % 4294967296 < 4294967296 := Nat.mod_lt _ (by norm_num)
      have hy : q / 4294967296 % 4294967296 < 4294967296 := Nat.mod_lt _ (by norm_num)
      rw [Nat.mod_eq_of_lt (lt_trans hx (by norm_num)), Nat.mod_eq_of_lt (lt_trans hy (by norm_num)),
        Nat.mod_eq_of_lt (by clear * - hx hy; omega : q % 4294967296 + q / 4294967296 % 4294967296 < 18446744073709551616)] at h1
      have h1a : q % 4294967296 = 0 := by clear * - h1; omega
      have h1b : q / 4294967296 % 4294967296 = 0 := by clear * - h1; omega
      have hqd : q / 4294967296 < 4294967296 := by clear * - hq; omega
      rw [Nat.mod_eq_of_lt hqd] at h1b
      have hdm := Nat.div_add_mod q 4294967296
      rw [h1a, h1b] at hdm
      clear * - hdm hpos; omega
  have hdigs_t : SmallDigsInMem t (FracCodec.decode smallRadList smallVal) 181 := fun i hi => by
    rw [hmemTC]; exact hdigs20 i hi
  have hstTot := hstLI.trans (hstLL.trans (hstLP.trans (hjal25.trans (hstL2.trans (hstHI.trans (hstHead.trans
    (hst3aP.trans (hjal46.trans (hstD3a.trans (hst3aQ.trans (hst3bP.trans (hjal58.trans (hstD3b.trans
    (hst3bQ.trans (hst167.trans (hstMix.trans hstTC))))))))))))))))
  refine ⟨t, 5 + 36 * 40 + 2 + 1 + 11 + 7 + 346 * 11 + 3 + 1 + 304 + 8 + 3 + 1 + 304 + 10 + st4 + 2887 + 6,
    5 + 36 * 40 + 2 + 1 + 11 + 7 + 592 * 11 + 3 + 1 + 526 + 20 + 3 + 1 + 526 + 16 + cyc4 + 4663 + 6,
    by clear * - hst167_le; omega, by clear * - hcyc167_le; omega,
    Steps.of_eq hstTot
      (by rw [show usSymLoadInit.res.steps = 5 from rfl, show usSymLoadLastPre.res.steps = 2 from rfl,
              show usSymHeadInit.res.steps = 7 from rfl, show usSym241aPre.res.steps = 3 from rfl,
              show usSym241aPost.res.steps = 8 from rfl, show usSym241bPre.res.steps = 3 from rfl,
              show usSym241bPost.res.steps = 10 from rfl,
              show usSym167TailChk.res.steps = 6 from rfl]
          clear * -; omega)
      (by rw [show usSymLoadInit.res.cycles = 5 from rfl, show usSymLoadLastPre.res.cycles = 2 from rfl,
              show usSymHeadInit.res.cycles = 7 from rfl, show usSym241aPre.res.cycles = 3 from rfl,
              show usSym241aPost.res.cycles = 20 from rfl, show usSym241bPre.res.cycles = 3 from rfl,
              show usSym241bPost.res.cycles = 16 from rfl,
              show usSym167TailChk.res.cycles = 6 from rfl]
          clear * -; omega),
    by simp only [ht, SymState.toState_pc, usSym167TailChk.res, E.eval, BinOp.eval, CmpOp.eval,
         show (BitVec.ofNat 64 0x1800 : Word) = ADDR_SMALL_LIMBS from rfl, BitVec.add_zero, hlimb0_val, hlimb1_val, hlimb1_val', hne0_iff]
       cases ok <;> (simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl),
    by rw [hregTC .x19 (by decide), hregMix .x19 (by decide), hu16_19],
    hdigs_t,
    fun r hr => by
      have h20 : t.getReg r = u20.getReg r := hregTC r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl <;> decide)
      have h16 : u20.getReg r = u16.getReg r := hregMix r (by intro h; apply hr; simp [usTailClob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have h15 : u16.getReg r = u15.getReg r := hreg167 r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have h14 : u15.getReg r = u14.getReg r := hreg3bQ r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have h13 : u14.getReg r = u13.getReg r := hregD3b r (by intro h; apply hr; simp [divmodLimbs32Clob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have h12 : u13.getReg r = u12.getReg r := by rw [hu13, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide)]
      have h11 : u12.getReg r = u11.getReg r := hreg3bP r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl <;> decide)
      have h10 : u11.getReg r = u10.getReg r := hreg3aQ r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl <;> decide)
      have h9 : u10.getReg r = u9.getReg r := hregD3a r (by intro h; apply hr; simp [divmodLimbs32Clob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have h8 : u9.getReg r = u8.getReg r := by rw [hu9, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide)]
      have h7 : u8.getReg r = u7.getReg r := hreg3aP r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl <;> decide)
      have h6 : u7.getReg r = u6.getReg r := hregHead r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have h5 : u6.getReg r = u5.getReg r := hregHI r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> decide)
      have h4 : u5.getReg r = u4.getReg r := hregL2 r (by intro h; apply hr; simp [loadLeBytesClob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide)
      have h3 : u4.getReg r = u3.getReg r := by rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide)]
      have h2 : u3.getReg r = u2.getReg r := hregLP r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl <;> decide)
      have h1 : u2.getReg r = u1.getReg r := hregLL r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have h0 : u1.getReg r = s.getReg r := hregLI r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl <;> decide)
      exact h20.trans (h16.trans (h15.trans (h14.trans (h13.trans
        (h12.trans (h11.trans (h10.trans (h9.trans (h8.trans (h7.trans (h6.trans (h5.trans
        (h4.trans (h3.trans (h2.trans (h1.trans h0)))))))))))))))),
    fun a ha => by
      have h0 := ha _ List.mem_cons_self
      have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hmemTC,
          hmemMix a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          hmem167 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          hmem3bQ a (by intro r hr; simp at hr; subst hr; omega),
          hmemD3b a (by intro r hr; simp at hr; subst hr; omega),
          hu13, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3bP,
          hmem3aQ a (by intro r hr; simp at hr; subst hr; omega),
          hmemD3a a (by intro r hr; simp at hr; subst hr; omega),
          hu9, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3aP,
          hmemHead a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          hmem_s6 a (by intro r hr; simp at hr; subst hr; omega)]⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigSmall
