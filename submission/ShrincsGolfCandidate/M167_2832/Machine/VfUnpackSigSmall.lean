import ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigTail

/-!
# `M167_2832` `CODE_unpack_sig[10..110]` (`SMALL` Decode + Range Check) (`VfUnpackSigSmall.lean`)

Composes `us_fast_load_loop`, `us_head_loop`, `us_step1_loop`, `us_chain_loop` (`VfUnpackSigLoops`),
and `us_tail_spec` (`VfUnpackSigTail`) with the final `limbs[0] + limbs[1] == 0` canonical check
to prove `unpackSig_small_spec` in exact `11,815` steps / `20,077` cycles.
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

private def usLoadInit     : List (BitVec 32) := sliceCode CODE_unpack_sig 10 7
private def usFastLoadEnd  : List (BitVec 32) := sliceCode CODE_VF_us_fast_load 8 2
private def usHeadInit     : List (BitVec 32) := sliceCode CODE_unpack_sig 27 6
private def usStep1Init    : List (BitVec 32) := sliceCode CODE_VF_us_small_body 0 5
private def usChainInit    : List (BitVec 32) := sliceCode CODE_VF_us_small_body 22 4
private def us167TailChk   : List (BitVec 32) := sliceCode CODE_unpack_sig 105 6

shrincs_block usSymLoadInit     := symRun {} usLoadInit     0x1000#64 10
shrincs_block usSymFastLoadEnd  := symRun {} usFastLoadEnd  0x1000#64 4
shrincs_block usSymHeadInit     := symRun {} usHeadInit     0x1000#64 10
shrincs_block usSymStep1Init    := symRun {} usStep1Init    0x1000#64 8
shrincs_block usSymChainInit    := symRun {} usChainInit    0x1000#64 8
shrincs_block usSym167TailChk   := symRun {} us167TailChk   0x1000#64 12

private theorem usIndepLoadInit    : allPcIndep usLoadInit    = true := rfl
private theorem usIndepFastLoadEnd : allPcIndep usFastLoadEnd = true := rfl
private theorem usIndepHeadInit    : allPcIndep usHeadInit    = true := rfl
private theorem usIndepStep1Init   : allPcIndep usStep1Init   = true := rfl
private theorem usIndepChainInit   : allPcIndep usChainInit   = true := rfl
private theorem usIndep167TailChk  : allPcIndep us167TailChk  = true := rfl

private theorem usMemLoadInit   : usSymLoadInit.res.st.mem   = [] := rfl
private theorem usMemHeadInit   : usSymHeadInit.res.st.mem   = [] := rfl
private theorem usMemStep1Init  : usSymStep1Init.res.st.mem  = [] := rfl
private theorem usMemChainInit  : usSymChainInit.res.st.mem  = [] := rfl
private theorem usMem167TailChk : usSym167TailChk.res.st.mem = [] := rfl

private theorem us_j_43 : CODE_unpack_sig[43]? = some 0x2d80106f#32 := by decide
private theorem dec_j_43 : decodeInstruction 0x2d80106f#32 = some (.base (.JAL .x0 0x0012d8#21)) := rfl

def usSmallClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x13, .x14, .x18, .x19, .x20, .x28, .x29]

/-- Complete specification of `CODE_unpack_sig[10..110]` (`SMALL` load + 181-digit mixed-radix
    decode + canonical range check `limbs[0] + limbs[1] == 0 ↔ smallVal < smallRadList.prod`). -/
theorem unpackSig_small_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unpack_sig)
    (hdml : CodeAt image (base - 0x40#64) CODE_divmod_limbs32)
    (hfl : CodeAt image (base + 0x135c#64) CODE_VF_us_fast_load)
    (hsb : CodeAt image (base + 0x1384#64) CODE_VF_us_small_body)
    (hbase4 : base.toNat % 4 = 0) (raw : Sig)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 10))
    (hro : RodataAt s) (hraw : readBuffer s 80 S_BYTES = raw) :
    let smallVal := (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat
    let ok := decide (smallVal < smallRadList.prod)
    ∃ t : MachineState,
      Steps image s 11815 20077 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if ok then 111 else 225)) ∧
      t.getReg .x19 = ADDR_SMALL_DIGS ∧
      SmallDigsInMem t (FracCodec.decode smallRadList smallVal) 181 ∧
      RegsPreserved usSmallClob s t ∧
      MemEqOutside [(0x1800, 0x1960), (0x1a00, 0x1fb0)] s t := by
  intro smallVal ok
  have hv0 : smallVal < 2 ^ 1280 := (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).isLt
  have hsb4 : (base + 0x1384#64).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, show (0x1384#64 : Word).toNat = 0x1384 from rfl]; omega
  have hdml_sb : CodeAt image ((base + 0x1384#64) - 0x13c4#64) CODE_divmod_limbs32 := by
    have heq : (base + 0x1384#64) - 0x13c4#64 = base - 0x40#64 := by bv_omega
    rw [heq]; exact hdml
  -- Stage 1: `[10..16]` init + jump to `us_fast_load`, load 160 B into 40 limbs, zero limb 40, jump back to `[27]`
  have hsubLI : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) usLoadInit := by
    simpa [usLoadInit] using CodeAt.sub hcode 10 7 (by decide)
  have hstLI := symRun_reloc usSymLoadInit usIndepLoadInit hsubLI s hpc
    (by simp [Result.obligs, usSymLoadInit.res, Oblig.all])
  set u1 := usSymLoadInit.res.st.toState s _ with hu1
  have hregLI : RegsPreserved [.x8, .x9, .x18] s u1 := SymState.regsPreserved (by decide) s _
  have hmemLI : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil usMemLoadInit s _
  have hraw1 : readBuffer u1 80 S_BYTES = raw := by
    rw [← hraw]; apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [readBuffer_getLsbD u1 80 S_BYTES b hb, readBuffer_getLsbD s 80 S_BYTES b hb]
    unfold MachineState.getByte; rw [hmemLI]
  obtain ⟨u2, hstFL, hu2pc, hu2_9, hlimbs40, hregFL, hmemFL⟩ :=
    us_fast_load_loop hfl raw 39 0 (by decide) u1 hraw1
      (by simp only [hu1, SymState.toState_pc, usSymLoadInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp only [hu1, SymState.toState_getReg, usSymLoadInit.res, RegFile.get, E.eval, BinOp.eval])
      (by simp only [hu1, SymState.toState_getReg, usSymLoadInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by simp only [hu1, SymState.toState_getReg, usSymLoadInit.res, RegFile.get, E.eval, BinOp.eval])
      (fun i hi => by omega)
  have hsubFE : CodeAt image ((base + 0x135c#64) + BitVec.ofNat 64 (4 * 8)) usFastLoadEnd := by
    simpa [usFastLoadEnd] using CodeAt.sub hfl 8 2 (by decide)
  have hoblFE : usSymFastLoadEnd.res.obligs u2 := by
    simp only [Result.obligs, usSymFastLoadEnd.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu2_9, BitVec.add_zero, and_true]; decide
  have hstFE := symRun_reloc usSymFastLoadEnd usIndepFastLoadEnd hsubFE u2 hu2pc hoblFE
  set u3 := usSymFastLoadEnd.res.st.toState u2 _ with hu3
  have hregFE : RegsPreserved [] u2 u3 := SymState.regsPreserved (by decide) u2 _
  have hmemFE : MemEqOutside [(0x1940, 0x1948)] u2 u3 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu3, SymState.toState_getMem, memEval_eq_of_ne u2 _ a (by
      intro kv hkv; simp only [usSymFastLoadEnd.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, BinOp.eval, hu2_9, BitVec.add_zero] at h1
      rw [show (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * 40)).toNat = 0x1940 by decide] at h1; omega)]
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 27) := by
    simp only [hu3, SymState.toState_pc, usSymFastLoadEnd.res, E.eval]
    bv_omega
  -- Stage 2: `[27..32]` init head loop; `[33..42]` 11-iter head loop at `n = 40`
  have hsubHI : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) usHeadInit := by
    simpa [usHeadInit] using CodeAt.sub hcode 27 6 (by decide)
  have hstHI := symRun_reloc usSymHeadInit usIndepHeadInit hsubHI u3 hu3pc
    (by simp [Result.obligs, usSymHeadInit.res, Oblig.all])
  set u4 := usSymHeadInit.res.st.toState u3 _ with hu4
  have hregHI : RegsPreserved [.x8, .x9, .x18, .x19] u3 u4 := SymState.regsPreserved (by decide) u3 _
  have hmemHI : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil usMemHeadInit u3 _
  have hmem_s4 : MemEqOutside [(0x1800, 0x1960)] s u4 := fun a ha => by
    have h0 := ha _ List.mem_cons_self
    rw [hmemHI, hmemFE a (by intro r hr; simp at hr; subst hr; omega),
        hmemFL a (by intro r hr; simp at hr; subst hr; omega), hmemLI]
  have hlimbs4 : LimbsInMem u4 40 (smallVal / (smallHeadList.take 0).prod) := by
    refine ⟨by simpa using hv0, fun i hi => ?_⟩
    simp only [List.take_zero, List.prod_nil, Nat.div_one]
    have ha : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)).toNat = 0x1800 + 8 * i := by
      rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    rw [hmemHI, hmemFE _ (by intro r hr; simp at hr; subst hr; omega)]
    exact hlimbs40 i hi
  have hro4 : RodataAt u4 := hro.of_memEqOutside hmem_s4 (by intro r hr; simp at hr; subst hr; unfold RODATA_LO; omega)
  obtain ⟨u5, hstHead, hu5pc, hlimbs5_40, hdigs5, hregHead, hmemHead⟩ :=
    us_head_loop hcode hdml hbase4 smallVal 10 0 (by decide) u4 hro4 hlimbs4 (fun i hi => by omega)
      (by simp only [hu4, SymState.toState_pc, usSymHeadInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp [hu4, usSymHeadInit.res, RegFile.get, E.eval])
      (by simp [hu4, usSymHeadInit.res, RegFile.get, E.eval])
      (by simp only [hu4, SymState.toState_getReg, usSymHeadInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by simp only [hu4, SymState.toState_getReg, usSymHeadInit.res, RegFile.get, E.eval, BinOp.eval])
  have hu5_19 : u5.getReg .x19 = ADDR_SMALL_DIGS := by
    rw [hregHead .x19 (by decide)]
    simp only [hu4, SymState.toState_getReg, usSymHeadInit.res, RegFile.get, E.eval, BinOp.eval]
  -- `[43]` jump to `CODE_VF_us_small_body` (`sbBase = base + 0x1384`)
  have hf43 : fetch image u5 = some (.base (.JAL .x0 0x0012d8#21)) := by
    rw [CodeAt.fetch_at hcode 43 _ us_j_43 u5 hu5pc, dec_j_43]
  have hj43 := Steps.of_j hf43
  set u6 := u5.setPC (u5.pc + signExtend21 0x0012d8#21) with hu6
  have hu6pc : u6.pc = base + 0x1384#64 := by
    change u5.pc + signExtend21 0x0012d8#21 = base + 0x1384#64
    rw [hu5pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 43) + signExtend21 0x0012d8#21 = 0x1384#64 by decide]
  -- Stage 3: `CODE_VF_us_small_body[0..4]` init + `[5..21]` `2 × 143^4` loop (`nl = 37`)
  have hsubS1I : CodeAt image (base + 0x1384#64) usStep1Init := by
    simpa [usStep1Init, sliceCode] using CodeAt.sub hsb 0 5 (by decide)
  have hstS1I := symRun_reloc usSymStep1Init usIndepStep1Init hsubS1I u6 hu6pc
    (by simp [Result.obligs, usSymStep1Init.res, Oblig.all])
  set u7 := usSymStep1Init.res.st.toState u6 _ with hu7
  have hregS1I : RegsPreserved [.x8, .x9, .x18, .x20] u6 u7 := SymState.regsPreserved (by decide) u6 _
  have hmemS1I : ∀ a, u7.getMem a = u5.getMem a := fun a => by
    rw [SymState.memEq_of_nil usMemStep1Init, hu6, MachineState.getMem_setPC]
  have hlimbs7 : LimbsInMem u7 37 (smallVal / (smallHeadList.prod * 143 ^ (4 * 0))) := by
    rw [Nat.mul_zero, pow_zero, Nat.mul_one]
    exact ⟨div_lt_of_lt_mul_le hv0 (by rw [smallHead_prod_val]; positivity) shrink_head,
      fun i hi => by rw [hmemS1I]; exact hlimbs5_40.2 i (by omega)⟩
  obtain ⟨u8, hstS1, hu8pc, hu8_18, hlimbs8, hdigs8, hregS1, hmemS1⟩ :=
    us_step1_loop hsb hdml_sb hsb4 smallVal 1 0 (by decide) u7 hlimbs7
      (fun i hi => by rw [hmemS1I]; exact hdigs5 i hi)
      (by simp only [hu7, SymState.toState_pc, usSymStep1Init.res, E.eval]; exact bv_reloc_eq (base + 0x1384#64) _ _ rfl)
      (by simp [hu7, usSymStep1Init.res, RegFile.get, E.eval])
      (by simp [hu7, usSymStep1Init.res, RegFile.get, E.eval])
      (by simp only [hu7, SymState.toState_getReg, usSymStep1Init.res, RegFile.get, E.eval, BinOp.eval,
            hu6, MachineState.getReg_setPC, hu5_19])
      (by simp only [hu7, SymState.toState_getReg, usSymStep1Init.res, RegFile.get, E.eval, BinOp.eval]; decide)
  -- Stage 4: `CODE_VF_us_small_body[22..25]` init + `[26..46]` `31 × 135^4` loop (`nlChain k`)
  have hsubChI : CodeAt image ((base + 0x1384#64) + BitVec.ofNat 64 (4 * 22)) usChainInit := by
    simpa [usChainInit] using CodeAt.sub hsb 22 4 (by decide)
  have hstChI := symRun_reloc usSymChainInit usIndepChainInit hsubChI u8 hu8pc
    (by simp [Result.obligs, usSymChainInit.res, Oblig.all])
  set u9 := usSymChainInit.res.st.toState u8 _ with hu9
  have hregChI : RegsPreserved [.x8, .x9, .x20] u8 u9 := SymState.regsPreserved (by decide) u8 _
  have hmemChI : ∀ a, u9.getMem a = u8.getMem a := SymState.memEq_of_nil usMemChainInit u8 _
  have hlimbs9 : LimbsInMem u9 (nlChain 0) (smallVal / (smallHeadList.prod * 143 ^ 8 * 135 ^ (4 * 0))) := by
    rw [Nat.mul_zero, pow_zero, Nat.mul_one]
    exact ⟨div_lt_of_lt_mul_le hv0 (by rw [smallHead_prod_val]; positivity) shrink_step1,
      fun i hi => by rw [hmemChI]; exact hlimbs8.2 i (by unfold nlChain at hi; omega)⟩
  obtain ⟨u10, hstCh, hu10pc, hu10_18, hlimbs10, hdigs10, hregCh, hmemCh⟩ :=
    us_chain_loop hsb hdml_sb hsb4 smallVal hv0 30 0 (by decide) u9 hlimbs9
      (fun i hi => by rw [hmemChI]; exact hdigs8 i hi)
      (by simp only [hu9, SymState.toState_pc, usSymChainInit.res, E.eval]; exact bv_reloc_off (base + 0x1384#64) _ _ _ rfl)
      (by simp [hu9, usSymChainInit.res, RegFile.get, E.eval])
      (by simp [hu9, usSymChainInit.res, RegFile.get, E.eval])
      (by rw [hregChI .x18 (by decide), hu8_18])
      (by simp only [hu9, SymState.toState_getReg, usSymChainInit.res, RegFile.get, E.eval, BinOp.eval]; decide)
  rw [show ((List.range' 0 (30 + 1)).map stChain).sum = 6339 by decide,
      show ((List.range' 0 (30 + 1)).map cycChain).sum = 10977 by decide] at hstCh
  -- Stage 5: `CODE_VF_us_small_body[47..106]` 125th chain + 9 Merkle groups + jump to `0x1e70`
  obtain ⟨u11, hstTail, hu11pc, hlimbs11, hdigs11, hregTail, hmemTail⟩ :=
    us_tail_spec hsb hdml_sb hsb4 smallVal hv0 u10 hlimbs10 hdigs10 hu10pc hu10_18
  have hu11pc' : u11.pc = base + BitVec.ofNat 64 (4 * 105) := by
    rw [hu11pc]; bv_omega
  -- Stage 6: `CODE_unpack_sig[105..110]` `limbs[0] + limbs[1] == 0` check
  have hsubTC : CodeAt image (base + BitVec.ofNat 64 (4 * 105)) us167TailChk := by
    simpa [us167TailChk] using CodeAt.sub hcode 105 6 (by decide)
  have hoblTC : usSym167TailChk.res.obligs u11 := by
    simp only [Result.obligs, usSym167TailChk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_zero, and_true]
  have hstTC := symRun_reloc usSym167TailChk usIndep167TailChk hsubTC u11 hu11pc' hoblTC
  set t := usSym167TailChk.res.st.toState u11 _ with ht
  have hregTC : RegsPreserved [.x5, .x6, .x7] u11 t := SymState.regsPreserved (by decide) u11 _
  have hmemTC : ∀ a, t.getMem a = u11.getMem a := SymState.memEq_of_nil usMem167TailChk u11 _
  have hqFin_lt64 : smallVal / smallRadList.prod < 2 ^ 64 :=
    lt_trans (div_lt_of_lt_mul_le hv0 (by rw [smallRadList_prod_eq]; positivity) shrink_final) (by decide)
  have hlimb0_val : u11.getMem ADDR_SMALL_LIMBS = BitVec.ofNat 64 (smallVal / smallRadList.prod % 4294967296) := by
    have h0 := hlimbs11.2 0 (by decide)
    simp only [Nat.mul_zero, pow_zero, Nat.div_one, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    rw [h0]; rfl
  have hlimb1_val : u11.getMem (ADDR_SMALL_LIMBS + 8#64) =
      BitVec.ofNat 64 (smallVal / smallRadList.prod / 4294967296 % 4294967296) := by
    have h1 := hlimbs11.2 1 (by decide)
    simp only [Nat.mul_one, show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl] at h1
    rw [h1]; rfl
  have hlimb1_val' : u11.getMem (BitVec.ofNat 64 0x1808) =
      BitVec.ofNat 64 (smallVal / smallRadList.prod / 4294967296 % 4294967296) := by
    rw [show (BitVec.ofNat 64 0x1808 : Word) = ADDR_SMALL_LIMBS + 8#64 from rfl]; exact hlimb1_val
  have hne0_iff : (BitVec.ofNat 64 (smallVal / smallRadList.prod % 4294967296) +
      BitVec.ofNat 64 (smallVal / smallRadList.prod / 4294967296 % 4294967296) != 0#64) = !ok := by
    have hPpos : 0 < smallRadList.prod := by rw [smallRadList_prod_eq]; positivity
    dsimp only [ok]
    by_cases hlt : smallVal < smallRadList.prod
    · rw [Nat.div_eq_of_lt hlt, decide_eq_true hlt]; rfl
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
  have hstTot := hstLI.trans (hstFL.trans (hstFE.trans (hstHI.trans (hstHead.trans (hj43.trans
    (hstS1I.trans (hstS1.trans (hstChI.trans (hstCh.trans (hstTail.trans hstTC))))))))))
  refine ⟨t, Steps.of_eq hstTot
      (by rw [show usSymLoadInit.res.steps = 7 from rfl, show usSymFastLoadEnd.res.steps = 2 from rfl,
              show usSymHeadInit.res.steps = 6 from rfl, show usSymStep1Init.res.steps = 5 from rfl,
              show usSymChainInit.res.steps = 4 from rfl, show usSym167TailChk.res.steps = 6 from rfl])
      (by rw [show usSymLoadInit.res.cycles = 7 from rfl, show usSymFastLoadEnd.res.cycles = 2 from rfl,
              show usSymHeadInit.res.cycles = 6 from rfl, show usSymStep1Init.res.cycles = 5 from rfl,
              show usSymChainInit.res.cycles = 4 from rfl, show usSym167TailChk.res.cycles = 6 from rfl]),
    by simp only [ht, SymState.toState_pc, usSym167TailChk.res, E.eval, BinOp.eval, CmpOp.eval,
         show (BitVec.ofNat 64 0x1800 : Word) = ADDR_SMALL_LIMBS from rfl, BitVec.add_zero, hlimb0_val, hlimb1_val, hlimb1_val', hne0_iff]
       cases ok <;> (simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl),
    by rw [hregTC .x19 (by decide), hregTail .x19 (by decide), hregCh .x19 (by decide),
         hregChI .x19 (by decide), hregS1 .x19 (by decide), hregS1I .x19 (by decide),
         hu6, MachineState.getReg_setPC, hu5_19],
    fun i hi => by rw [hmemTC]; exact hdigs11 i hi,
    fun r hr => by
      have hm : ∀ (cl : List Reg), (∀ x ∈ cl, x ∈ usSmallClob) → ∀ {a b : MachineState},
          RegsPreserved cl a b → b.getReg r = a.getReg r := fun cl hsub _ _ hp => hp r fun hx => hr (hsub _ hx)
      rw [hm _ (by decide) hregTC, hm _ (by decide) hregTail, hm _ (by decide) hregCh,
          hm _ (by decide) hregChI, hm _ (by decide) hregS1, hm _ (by decide) hregS1I,
          hu6, MachineState.getReg_setPC, hm _ (by decide) hregHead, hm _ (by decide) hregHI,
          hm _ (by decide) hregFE, hm _ (by decide) hregFL, hm _ (by decide) hregLI],
    fun a ha => by
      have h0 := ha _ List.mem_cons_self
      have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hmemTC,
          hmemTail a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          hmemCh a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          hmemChI,
          hmemS1 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          hmemS1I,
          hmemHead a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          hmem_s4 a (by intro r hr; simp at hr; subst hr; omega)]⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigSmall
