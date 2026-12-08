import ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigLoops

/-!
# `M167_2832` `CODE_unpack_sig[10..110]` (`SMALL168` Decode + Range Check) (`VfUnpackSigSmall.lean`)

Composes `VfUnpackSigLoops` (`us_load_limbs_loop`, `us_head_loop`, `us_s1_loop`, `us_167_loop`)
with the 1 leftover `HI_A = 140` digit and final `limbs[0] == 0` canonical check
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

private def usLoadInit     : List (BitVec 32) := sliceCode CODE_unpack_sig 10 6
private def usLoadLastPre  : List (BitVec 32) := sliceCode CODE_unpack_sig 23 2
private def usHeadInit     : List (BitVec 32) := sliceCode CODE_unpack_sig 26 7
private def usS1Init       : List (BitVec 32) := sliceCode CODE_unpack_sig 43 4
private def us167Init      : List (BitVec 32) := sliceCode CODE_unpack_sig 61 8
private def us167TailPre   : List (BitVec 32) := sliceCode CODE_unpack_sig 98 3
private def us167TailStore : List (BitVec 32) := sliceCode CODE_unpack_sig 102 1
private def us167TailChk   : List (BitVec 32) := sliceCode CODE_unpack_sig 103 8

shrincs_block usSymLoadInit     := symRun {} usLoadInit     0x1000#64 10
shrincs_block usSymLoadLastPre  := symRun {} usLoadLastPre  0x1000#64 4
shrincs_block usSymHeadInit     := symRun {} usHeadInit     0x1000#64 10
shrincs_block usSymS1Init       := symRun {} usS1Init       0x1000#64 8
shrincs_block usSym167Init      := symRun {} us167Init      0x1000#64 12
shrincs_block usSym167TailPre   := symRun {} us167TailPre   0x1000#64 6
shrincs_block usSym167TailStore := symRun {} us167TailStore 0x1000#64 3
shrincs_block usSym167TailChk   := symRun {} us167TailChk   0x1000#64 12

private theorem usIndepLoadInit     : allPcIndep usLoadInit     = true := rfl
private theorem usIndepLoadLastPre  : allPcIndep usLoadLastPre  = true := rfl
private theorem usIndepHeadInit     : allPcIndep usHeadInit     = true := rfl
private theorem usIndepS1Init       : allPcIndep usS1Init       = true := rfl
private theorem usIndep167Init      : allPcIndep us167Init      = true := rfl
private theorem usIndep167TailPre   : allPcIndep us167TailPre   = true := rfl
private theorem usIndep167TailStore : allPcIndep us167TailStore = true := rfl
private theorem usIndep167TailChk   : allPcIndep us167TailChk   = true := rfl

private theorem usMemLoadInit    : usSymLoadInit.res.st.mem    = [] := rfl
private theorem usMemLoadLastPre : usSymLoadLastPre.res.st.mem = [] := rfl
private theorem usMemS1Init      : usSymS1Init.res.st.mem      = [] := rfl
private theorem usMem167Init     : usSym167Init.res.st.mem     = [] := rfl
private theorem usMem167TailPre  : usSym167TailPre.res.st.mem  = [] := rfl
private theorem usMem167TailChk  : usSym167TailChk.res.st.mem  = [] := rfl

private theorem us_jal_25  : CODE_unpack_sig[25]?  = some 0xe85ff0ef#32 := by decide
private theorem us_jal_101 : CODE_unpack_sig[101]? = some 0xe2dff0ef#32 := by decide

private theorem dec_jal_25  : decodeInstruction 0xe85ff0ef#32 = some (.base (.JAL .x1 0x1ffe84#21)) := rfl
private theorem dec_jal_101 : decodeInstruction 0xe2dff0ef#32 = some (.base (.JAL .x1 0x1ffe2c#21)) := rfl

def usSmallClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x19, .x20, .x28, .x29]

/-- Complete specification of `CODE_unpack_sig[10..110]` (`SMALL168` load + 181-digit mixed-radix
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
    ∃ t : MachineState, ∃ st cyc : Nat,
      st ≤ 20000 ∧ cyc ≤ 33000 ∧
      Steps image s st cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if ok then 111 else 225)) ∧
      t.getReg .x19 = ADDR_SMALL_DIGS ∧
      SmallDigsInMem t (FracCodec.decode smallRadList smallVal) 181 ∧
      RegsPreserved usSmallClob s t ∧
      MemEqOutside [(0x1800, 0x1968), (0x1a00, 0x1fa8)] s t := by
  intro smallVal ok
  have hv0 : smallVal < 2 ^ 1344 := (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).isLt
  -- Stage 1: `[10..26]` Load 168 B into 42 32-bit limbs (41 full + 4 B)
  have hsubLI : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) usLoadInit := by
    simpa [usLoadInit] using CodeAt.sub hcode 10 6 (by decide)
  have hstLI := symRun_reloc usSymLoadInit usIndepLoadInit hsubLI s hpc
    (by simp [Result.obligs, usSymLoadInit.res, Oblig.all])
  set u1 := usSymLoadInit.res.st.toState s _ with hu1
  have hregLI : RegsPreserved [.x8, .x9, .x18] s u1 := SymState.regsPreserved (by decide) s _
  have hmemLI : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil usMemLoadInit s _
  have hraw1 : readBuffer u1 80 S_BYTES = raw := by
    rw [← hraw]; apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [readBuffer_getLsbD u1 80 S_BYTES b hb, readBuffer_getLsbD s 80 S_BYTES b hb]
    unfold MachineState.getByte; rw [hmemLI]
  obtain ⟨u2, hstLL, hu2pc, hu2_8, hu2_9, hlimbs41, hregLL, hmemLL⟩ :=
    us_load_limbs_loop hcode hllb hbase4 raw 40 0 (by decide) u1 hraw1
      (by simp only [hu1, SymState.toState_pc, usSymLoadInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp only [hu1, SymState.toState_getReg, usSymLoadInit.res, RegFile.get, E.eval, BinOp.eval])
      (by simp only [hu1, SymState.toState_getReg, usSymLoadInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by simp only [hu1, SymState.toState_getReg, usSymLoadInit.res, RegFile.get, E.eval, BinOp.eval])
      (fun i hi => by omega)
  have hsubLP : CodeAt image (base + BitVec.ofNat 64 (4 * 23)) usLoadLastPre := by
    simpa [usLoadLastPre] using CodeAt.sub hcode 23 2 (by decide)
  have hstLP := symRun_reloc usSymLoadLastPre usIndepLoadLastPre hsubLP u2 hu2pc
    (by simp [Result.obligs, usSymLoadLastPre.res, Oblig.all])
  set u3 := usSymLoadLastPre.res.st.toState u2 _ with hu3
  have hregLP : RegsPreserved [.x10, .x11] u2 u3 := SymState.regsPreserved (by decide) u2 _
  have hmemLP : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil usMemLoadLastPre u2 _
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 25) := by
    simp only [hu3, SymState.toState_pc, usSymLoadLastPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hf_jal25 : fetch image u3 = some (.base (.JAL .x1 0x1ffe84#21)) := by
    rw [CodeAt.fetch_at hcode 25 _ us_jal_25 u3 hu3pc, dec_jal_25]
  have hjal25 := Steps.of_jal_ra hf_jal25
  set u4 := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 0x1ffe84#21) with hu4
  have hu4pc : u4.pc = base - 0x118#64 := by
    change u3.pc + signExtend21 0x1ffe84#21 = base - 0x118#64
    rw [hu3pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 25) + signExtend21 0x1ffe84#21 = -0x118#64 by decide,
      ← sub_eq_add_neg]
  obtain ⟨u5, hstL2, hu5pc, hu5_10, hregL2, hmemL2⟩ :=
    loadLeBytes_spec hllb u4 hu4pc (BitVec.ofNat 64 0xb46) 4 (by decide) (by decide) (by decide)
      (by rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp only [hu3, SymState.toState_getReg, usSymLoadLastPre.res, RegFile.get, E.eval, BinOp.eval, hu2_8, BitVec.add_zero])
      (by rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [hu3, usSymLoadLastPre.res, RegFile.get, E.eval])
  have hu5pc' : u5.pc = base + BitVec.ofNat 64 (4 * 26) := by
    rw [hu5pc, hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu3pc]
    exact jal_ret_pc_eq hbase4 25 (by decide)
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
  have hu5_10' : u5.getReg .x10 = BitVec.ofNat 64 ((smallVal / 2 ^ (32 * 41)) % 2 ^ 32) := by
    rw [hu5_10, show (BitVec.ofNat 64 0xb46).toNat = 0xb46 by decide, small_limb3_of_readBuffer hraw4]
  have hu5_9 : u5.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * 41) := by
    rw [hregL2 .x9 (by decide), hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hregLP .x9 (by decide), hu2_9]
  -- Stage 2: `[26..32]` store limb 41 + init head loop; `[33..42]` head loop
  have hsubHI : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) usHeadInit := by
    simpa [usHeadInit] using CodeAt.sub hcode 26 7 (by decide)
  have hoblHI : usSymHeadInit.res.obligs u5 := by
    simp only [Result.obligs, usSymHeadInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu5_9, BitVec.add_zero, and_true]; decide
  have hstHI := symRun_reloc usSymHeadInit usIndepHeadInit hsubHI u5 hu5pc' hoblHI
  set u6 := usSymHeadInit.res.st.toState u5 _ with hu6
  have hregHI : RegsPreserved [.x8, .x9, .x18, .x19] u5 u6 := SymState.regsPreserved (by decide) u5 _
  have hmemHI : MemEqOutside [(0x1948, 0x1950)] u5 u6 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu6, SymState.toState_getMem, memEval_eq_of_ne u5 _ a (by
      intro kv hkv; simp only [usSymHeadInit.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, BinOp.eval, hu5_9, BitVec.add_zero] at h1
      rw [show (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * 41)).toNat = 0x1948 by decide] at h1; omega)]
  have hmem_s6 : MemEqOutside [(0x1800, 0x1968)] s u6 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hmemHI a (by intro r hr; simp at hr; subst hr; omega), hmem5_2,
        hmemLL a (by intro r hr; simp at hr; subst hr; omega), hmemLI]
  have hlimbs6 : LimbsInMem u6 42 (smallVal / (smallHeadList.take 0).prod) := by
    refine ⟨by simpa using hv0, fun i hi => ?_⟩
    simp only [List.take_zero, List.prod_nil, Nat.div_one]
    by_cases hi41 : i = 41
    · subst hi41
      simp only [hu6, SymState.toState_getMem, usSymHeadInit.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hu5_9, hu5_10', BitVec.add_zero, ↓reduceIte]
    · have ha : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)).toNat = 0x1800 + 8 * i := by
        rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hmemHI _ (by intro r hr; simp at hr; subst hr; omega), hmem5_2]
      exact hlimbs41 i (by omega)
  have hro6 : RodataAt u6 := hro.of_memEqOutside hmem_s6 (by intro r hr; simp at hr; subst hr; unfold RODATA_LO; omega)
  obtain ⟨u7, hstHead, hu7pc, hlimbs7_42, hdigs7, hregHead, hmemHead⟩ :=
    us_head_loop hcode hdml hbase4 smallVal 10 0 (by decide) u6 hro6 hlimbs6 (fun i hi => by omega)
      (by simp only [hu6, SymState.toState_pc, usSymHeadInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp [hu6, usSymHeadInit.res, RegFile.get, E.eval])
      (by simp [hu6, usSymHeadInit.res, RegFile.get, E.eval])
      (by simp only [hu6, SymState.toState_getReg, usSymHeadInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by simp only [hu6, SymState.toState_getReg, usSymHeadInit.res, RegFile.get, E.eval, BinOp.eval])
  have hu7_19 : u7.getReg .x19 = ADDR_SMALL_DIGS := by
    rw [hregHead .x19 (by decide)]
    simp only [hu6, SymState.toState_getReg, usSymHeadInit.res, RegFile.get, E.eval, BinOp.eval]
  have hlimbs7 : LimbsInMem u7 38 (smallVal / (smallHeadList.prod * 155 ^ (3 * 0))) := by
    rw [Nat.mul_zero, pow_zero, Nat.mul_one]
    exact hlimbs7_42.shrink (by decide) (div_lt_of_lt_mul_le hv0 (by rw [smallHead_prod_val]; positivity) shrink_11)
  -- Stage 3: `[43..46]` init step-1 loop; `[47..60]` 3 × `155^3` loop; `[61..68]` 3 NOPs + init 140^4 loop
  have hsubS1I : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) usS1Init := by
    simpa [usS1Init] using CodeAt.sub hcode 43 4 (by decide)
  have hstS1I := symRun_reloc usSymS1Init usIndepS1Init hsubS1I u7 hu7pc
    (by simp [Result.obligs, usSymS1Init.res, Oblig.all])
  set u8 := usSymS1Init.res.st.toState u7 _ with hu8
  have hregS1I : RegsPreserved [.x8, .x18, .x20] u7 u8 := SymState.regsPreserved (by decide) u7 _
  have hmemS1I : ∀ a, u8.getMem a = u7.getMem a := SymState.memEq_of_nil usMemS1Init u7 _
  have hu8_19 : u8.getReg .x19 = ADDR_SMALL_DIGS := by rw [hregS1I .x19 (by decide), hu7_19]
  obtain ⟨u9, hstS1, hu9pc, hlimbs9, hdigs9, hregS1, hmemS1⟩ :=
    us_s1_loop hcode hdml hbase4 smallVal 2 0 (by decide) u8
      ⟨hlimbs7.1, fun i hi => by rw [hmemS1I]; exact hlimbs7.2 i hi⟩
      (fun i hi => by rw [hmemS1I]; exact hdigs7 i hi)
      (by simp only [hu8, SymState.toState_pc, usSymS1Init.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp [hu8, usSymS1Init.res, RegFile.get, E.eval])
      (by simp only [hu8, SymState.toState_getReg, usSymS1Init.res, RegFile.get, E.eval, BinOp.eval, hu7_19])
      (by simp only [hu8, SymState.toState_getReg, usSymS1Init.res, RegFile.get, E.eval, BinOp.eval]; rfl)
  have hu9_19 : u9.getReg .x19 = ADDR_SMALL_DIGS := by rw [hregS1 .x19 (by decide), hu8_19]
  have hsub167I : CodeAt image (base + BitVec.ofNat 64 (4 * 61)) us167Init := by
    simpa [us167Init] using CodeAt.sub hcode 61 8 (by decide)
  have hst167I := symRun_reloc usSym167Init usIndep167Init hsub167I u9 hu9pc
    (by simp [Result.obligs, usSym167Init.res, Oblig.all])
  set u10 := usSym167Init.res.st.toState u9 _ with hu10
  have hreg167I : RegsPreserved [.x8, .x9, .x18, .x20] u9 u10 := SymState.regsPreserved (by decide) u9 _
  have hmem167I : ∀ a, u10.getMem a = u9.getMem a := SymState.memEq_of_nil usMem167Init u9 _
  have hu10_19 : u10.getReg .x19 = ADDR_SMALL_DIGS := by rw [hreg167I .x19 (by decide), hu9_19]
  -- Stage 4: `[69..97]` 40 × `140^4` loop
  have hlimbs10 : LimbsInMem u10 (nl167 0) (smallVal / (smallHeadList.prod * 155 ^ 9 * 140 ^ (4 * 0))) := by
    rw [Nat.mul_zero, pow_zero, Nat.mul_one]
    exact LimbsInMem.shrink (n := 38) ⟨hlimbs9.1, fun i hi => by rw [hmem167I]; exact hlimbs9.2 i hi⟩
      (by decide) (div_lt_of_lt_mul_le hv0 (by rw [smallHead_prod_val]; positivity) shrink_20)
  have hdigs10 : SmallDigsInMem u10 (FracCodec.decode smallRadList smallVal) 20 := fun i hi => by
    rw [hmem167I]; exact hdigs9 i hi
  obtain ⟨u11, st167, cyc167, hst167_le, hcyc167_le, hst167, hu11pc, hlimbs11, hdigs11, hreg167, hmem167⟩ :=
    us_167_loop hcode hdml hbase4 smallVal hv0 39 0 (by decide) u10 hlimbs10 hdigs10
      (by simp only [hu10, SymState.toState_pc, usSym167Init.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp [hu10, usSym167Init.res, RegFile.get, E.eval])
      (by simp [hu10, usSym167Init.res, RegFile.get, E.eval])
      (by simp only [hu10, SymState.toState_getReg, usSym167Init.res, RegFile.get, E.eval, BinOp.eval, hu9_19])
      (by simp only [hu10, SymState.toState_getReg, usSym167Init.res, RegFile.get, E.eval, BinOp.eval]; rfl)
  -- Stage 5: `[98..110]` divide by `140` (1 limb), store digit `180`, check `limbs[0] == 0`
  have hu11_19 : u11.getReg .x19 = ADDR_SMALL_DIGS := by
    rw [hreg167 .x19 (by decide), hu10_19]
  have hsubTP : CodeAt image (base + BitVec.ofNat 64 (4 * 98)) us167TailPre := by
    simpa [us167TailPre] using CodeAt.sub hcode 98 3 (by decide)
  have hstTP := symRun_reloc usSym167TailPre usIndep167TailPre hsubTP u11 hu11pc
    (by simp [Result.obligs, usSym167TailPre.res, Oblig.all])
  set u12 := usSym167TailPre.res.st.toState u11 _ with hu12
  have hregTP : RegsPreserved [.x10, .x11] u11 u12 := SymState.regsPreserved (by decide) u11 _
  have hmemTP : ∀ a, u12.getMem a = u11.getMem a := SymState.memEq_of_nil usMem167TailPre u11 _
  have hu12pc : u12.pc = base + BitVec.ofNat 64 (4 * 101) := by
    simp only [hu12, SymState.toState_pc, usSym167TailPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hf_jal101 : fetch image u12 = some (.base (.JAL .x1 0x1ffe2c#21)) := by
    rw [CodeAt.fetch_at hcode 101 _ us_jal_101 u12 hu12pc, dec_jal_101]
  have hjal101 := Steps.of_jal_ra hf_jal101
  set u13 := (u12.setReg .x1 (u12.pc + 4#64)).setPC (u12.pc + signExtend21 0x1ffe2c#21) with hu13
  have hu13pc : u13.pc = base - 0x40#64 := by
    change u12.pc + signExtend21 0x1ffe2c#21 = base - 0x40#64
    rw [hu12pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 101) + signExtend21 0x1ffe2c#21 = -0x40#64 by decide,
      ← sub_eq_add_neg]
  set v180 := smallVal / (smallHeadList.prod * 155 ^ 9 * 140 ^ 160)
  obtain ⟨u14, hstDT, hu14pc, hu14_10, hlimbs14, hregDT, hmemDT⟩ :=
    divmodLimbs32_spec hdml 1 v180 140 (by decide) (by decide) (by decide) (by decide) u13 hu13pc
      ⟨hlimbs11.1, fun i hi => by rw [hu13, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemTP]; exact hlimbs11.2 i hi⟩
      (by rw [hu13, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp only [hu12, SymState.toState_getReg, usSym167TailPre.res, RegFile.get, E.eval, BinOp.eval])
      (by rw [hu13, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [hu12, usSym167TailPre.res, RegFile.get, E.eval])
  have hu14pc' : u14.pc = base + BitVec.ofNat 64 (4 * 102) := by
    rw [hu14pc, hu13, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu12pc]
    exact jal_ret_pc_eq hbase4 101 (by decide)
  have hu14_19 : u14.getReg .x19 = ADDR_SMALL_DIGS := by
    rw [hregDT .x19 (by decide), hu13, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hregTP .x19 (by decide), hu11_19]
  -- `[102]` store digit 180
  have hsubTS : CodeAt image (base + BitVec.ofNat 64 (4 * 102)) us167TailStore := by
    simpa [us167TailStore] using CodeAt.sub hcode 102 1 (by decide)
  have hoblTS : usSym167TailStore.res.obligs u14 := by
    simp only [Result.obligs, usSym167TailStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu14_19, and_true]; decide
  have hstTS := symRun_reloc usSym167TailStore usIndep167TailStore hsubTS u14 hu14pc' hoblTS
  set u15 := usSym167TailStore.res.st.toState u14 _ with hu15
  have hregTS : RegsPreserved ([] : List Reg) u14 u15 := SymState.regsPreserved (by decide) u14 _
  have hmemTS : MemEqOutside [(0x1fa0, 0x1fa8)] u14 u15 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu15, SymState.toState_getMem, memEval_eq_of_ne u14 _ a (by
      intro kv hkv; simp only [usSym167TailStore.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, BinOp.eval, hu14_19] at h1
      rw [show (ADDR_SMALL_DIGS + 1440#64).toNat = 0x1fa0 by decide] at h1; omega)]
  -- `[103..110]` 4 NOPs, load `limbs[0]`, branch to `us_fail` (`[225]`) if nonzero
  have hu15pc : u15.pc = base + BitVec.ofNat 64 (4 * 103) := by
    simp only [hu15, SymState.toState_pc, usSym167TailStore.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hsubTC : CodeAt image (base + BitVec.ofNat 64 (4 * 103)) us167TailChk := by
    simpa [us167TailChk] using CodeAt.sub hcode 103 8 (by decide)
  have hoblTC : usSym167TailChk.res.obligs u15 := by
    simp only [Result.obligs, usSym167TailChk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_zero, and_true]
  have hstTC := symRun_reloc usSym167TailChk usIndep167TailChk hsubTC u15 hu15pc hoblTC
  set t := usSym167TailChk.res.st.toState u15 _ with ht
  have hregTC : RegsPreserved [.x5, .x6] u15 t := SymState.regsPreserved (by decide) u15 _
  have hmemTC : ∀ a, t.getMem a = u15.getMem a := SymState.memEq_of_nil usMem167TailChk u15 _
  have hprod_all : smallHeadList.prod * 155 ^ 9 * 140 ^ 160 * 140 = smallRadList.prod := by
    rw [smallRadList_prod_eq, smallHead_prod_val]; ring
  have hqFin_eq : v180 / 140 = smallVal / smallRadList.prod := by
    dsimp only [v180]; rw [Nat.div_div_eq_div_mul, hprod_all]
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
    · rw [Nat.div_eq_of_lt hlt, decide_eq_true hlt]; decide
    · have hpos : 0 < smallVal / smallRadList.prod := Nat.div_pos (by omega) hPpos
      rw [decide_eq_false hlt, Bool.not_false]
      simp only [bne_iff_ne, ne_eq]; intro h
      have h1 := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (lt_trans hqFin_lt32 (by decide))] at h1
      change smallVal / smallRadList.prod = 0 at h1
      omega
  have hdig180 : (FracCodec.decode smallRadList smallVal).getD 180 0 = v180 % 140 := by
    have hsplit : smallRadList = (smallHeadList ++ List.replicate 9 155 ++ List.replicate 160 140) ++ [140] := by
      rw [smallRadList_eq_split]
      have h161 : List.replicate 161 140 = List.replicate 160 140 ++ [140] := by
        rw [show (161 : Nat) = 160 + 1 from rfl, List.replicate_add]; rfl
      rw [h161]; simp only [List.append_assoc]
    conv_lhs => rw [hsplit, decode_append]
    have hlen : (FracCodec.decode (smallHeadList ++ List.replicate 9 155 ++ List.replicate 160 140) smallVal).length = 180 := by
      rw [FracCodec.length_decode]; simp only [List.length_append, List.length_replicate, smallHeadList_len]
    have hget := decode_getD_append_right (FracCodec.decode (smallHeadList ++ List.replicate 9 155 ++ List.replicate 160 140) smallVal)
      (FracCodec.decode [140] (smallVal / (smallHeadList ++ List.replicate 9 155 ++ List.replicate 160 140).prod)) 0
    rw [hlen, Nat.add_zero] at hget
    rw [hget]
    have hprod : (smallHeadList ++ List.replicate 9 155 ++ List.replicate 160 140).prod =
        smallHeadList.prod * 155 ^ 9 * 140 ^ 160 := by
      simp only [List.prod_append, List.prod_replicate]
    rw [hprod]
    change (FracCodec.decode [140] v180).getD 0 0 = v180 % 140
    simp only [FracCodec.decode_cons, List.getD_cons_zero]
  have hdigs_t : SmallDigsInMem t (FracCodec.decode smallRadList smallVal) 181 := fun i hi => by
    rw [hmemTC]
    by_cases h180 : i < 180
    · have ha : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1a00 + 8 * i := by
        clear * - h180; rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hmemTS _ (by intro r hr; simp at hr; subst hr; clear * - h180 ha; omega),
          hmemDT _ (by intro r hr; simp at hr; subst hr; clear * - h180 ha; omega),
          hu13, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemTP]
      exact hdigs11 i h180
    · have hi180 : i = 180 := by clear * - hi h180; omega
      subst hi180; rw [hdig180]
      simp only [hu15, SymState.toState_getMem, usSym167TailStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hu14_19, hu14_10]
      rw [if_pos (by decide)]
  have hstTot := hstLI.trans (hstLL.trans (hstLP.trans (hjal25.trans (hstL2.trans (hstHI.trans (hstHead.trans
    (hstS1I.trans (hstS1.trans (hst167I.trans (hst167.trans (hstTP.trans (hjal101.trans (hstDT.trans (hstTS.trans hstTC))))))))))))))
  refine ⟨t, 6 + 36 * 41 + 2 + 1 + 29 + 7 + 354 * 11 + 4 + 326 * 3 + 8 + st167 + 3 + 1 + 16 + 1 + 8,
    6 + 36 * 41 + 2 + 1 + 29 + 7 + 606 * 11 + 4 + 566 * 3 + 8 + cyc167 + 3 + 1 + 22 + 1 + 8,
    by clear * - hst167_le; omega, by clear * - hcyc167_le; omega,
    Steps.of_eq hstTot
      (by rw [show usSymLoadInit.res.steps = 6 from rfl, show usSymLoadLastPre.res.steps = 2 from rfl,
              show usSymHeadInit.res.steps = 7 from rfl, show usSymS1Init.res.steps = 4 from rfl,
              show usSym167Init.res.steps = 8 from rfl, show usSym167TailPre.res.steps = 3 from rfl,
              show usSym167TailStore.res.steps = 1 from rfl, show usSym167TailChk.res.steps = 8 from rfl]
          clear * -; omega)
      (by rw [show usSymLoadInit.res.cycles = 6 from rfl, show usSymLoadLastPre.res.cycles = 2 from rfl,
              show usSymHeadInit.res.cycles = 7 from rfl, show usSymS1Init.res.cycles = 4 from rfl,
              show usSym167Init.res.cycles = 8 from rfl, show usSym167TailPre.res.cycles = 3 from rfl,
              show usSym167TailStore.res.cycles = 1 from rfl, show usSym167TailChk.res.cycles = 8 from rfl]
          clear * -; omega),
    by simp only [ht, SymState.toState_pc, usSym167TailChk.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
         show (0x1800#64 : Word) = ADDR_SMALL_LIMBS from rfl, BitVec.add_zero, hlimb0_val, hne0_iff]
       cases ok <;> (simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl),
    by rw [hregTC .x19 (by decide), hregTS .x19 (by decide), hu14_19],
    hdigs_t,
    fun r hr => by
      have h15 : t.getReg r = u15.getReg r := hregTC r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl <;> decide)
      have h14 : u15.getReg r = u14.getReg r := hregTS r (by simp)
      have h13 : u14.getReg r = u13.getReg r := hregDT r (by intro h; apply hr; simp [divmodLimbs32Clob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have h12 : u13.getReg r = u12.getReg r := by rw [hu13, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide)]
      have h11 : u12.getReg r = u11.getReg r := hregTP r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl <;> decide)
      have h10 : u11.getReg r = u10.getReg r := hreg167 r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have h9 : u10.getReg r = u9.getReg r := hreg167I r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> decide)
      have h8 : u9.getReg r = u8.getReg r := hregS1 r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have h7 : u8.getReg r = u7.getReg r := hregS1I r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl <;> decide)
      have h6 : u7.getReg r = u6.getReg r := hregHead r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have h5 : u6.getReg r = u5.getReg r := hregHI r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> decide)
      have h4 : u5.getReg r = u4.getReg r := hregL2 r (by intro h; apply hr; simp [loadLeBytesClob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide)
      have h3 : u4.getReg r = u3.getReg r := by rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide)]
      have h2 : u3.getReg r = u2.getReg r := hregLP r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl <;> decide)
      have h1 : u2.getReg r = u1.getReg r := hregLL r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have h0 : u1.getReg r = s.getReg r := hregLI r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl <;> decide)
      exact h15.trans (h14.trans (h13.trans (h12.trans (h11.trans (h10.trans (h9.trans (h8.trans
        (h7.trans (h6.trans (h5.trans (h4.trans (h3.trans (h2.trans (h1.trans h0)))))))))))))),
    fun a ha => by
      have h0 := ha _ List.mem_cons_self
      have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hmemTC,
          hmemTS a (by intro r hr; simp at hr; subst hr; omega),
          hmemDT a (by intro r hr; simp at hr; subst hr; omega),
          hu13, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemTP,
          hmem167 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          hmem167I,
          hmemS1 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          hmemS1I,
          hmemHead a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          hmem_s6 a (by intro r hr; simp at hr; subst hr; omega)]⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigSmall
