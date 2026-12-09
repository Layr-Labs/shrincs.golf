import ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigTail

/-!
# `M167_2832` `CODE_unpack_sig[10..110]` (`SMALL196` Decode + Range Check) (`VfUnpackSigSmall.lean`)

Composes `VfUnpackSigLoops` (`us_load_limbs_loop`, `us_head_loop`, `us_143_loop`, `us_167_loop`)
and `VfUnpackSigTail` (`us_mix_spec`) with the final `limbs[0] + limbs[1] == 0` canonical check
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

private def usLoadInit   : List (BitVec 32) := sliceCode CODE_unpack_sig 10 6
private def usHeadInit   : List (BitVec 32) := sliceCode CODE_unpack_sig 27 6
private def us143Init    : List (BitVec 32) := sliceCode CODE_unpack_sig 43 5
private def us167Init    : List (BitVec 32) := sliceCode CODE_unpack_sig 64 5
private def us167TailChk : List (BitVec 32) := sliceCode CODE_unpack_sig 105 6

shrincs_block usSymLoadInit   := symRun {} usLoadInit   0x1000#64 10
shrincs_block usSymHeadInit   := symRun {} usHeadInit   0x1000#64 10
shrincs_block usSym143Init    := symRun {} us143Init    0x1000#64 8
shrincs_block usSym167Init    := symRun {} us167Init    0x1000#64 8
shrincs_block usSym167TailChk := symRun {} us167TailChk 0x1000#64 12

private theorem usIndepLoadInit   : allPcIndep usLoadInit   = true := rfl
private theorem usIndepHeadInit   : allPcIndep usHeadInit   = true := rfl
private theorem usIndep143Init    : allPcIndep us143Init    = true := rfl
private theorem usIndep167Init    : allPcIndep us167Init    = true := rfl
private theorem usIndep167TailChk : allPcIndep us167TailChk = true := rfl

private theorem usMemLoadInit   : usSymLoadInit.res.st.mem   = [] := rfl
private theorem usMemHeadInit   : usSymHeadInit.res.st.mem   = [] := rfl
private theorem usMem143Init    : usSym143Init.res.st.mem    = [] := rfl
private theorem usMem167Init    : usSym167Init.res.st.mem    = [] := rfl
private theorem usMem167TailChk : usSym167TailChk.res.st.mem = [] := rfl

private theorem us_j_23  : CODE_unpack_sig[23]? = some 0x0100006f#32 := by decide
private theorem us_j_62  : CODE_unpack_sig[62]? = some 0x0080006f#32 := by decide

private theorem dec_j_23 : decodeInstruction 0x0100006f#32 = some (.base (.JAL .x0 0x000010#21)) := rfl
private theorem dec_j_62 : decodeInstruction 0x0080006f#32 = some (.base (.JAL .x0 0x000008#21)) := rfl

def usSmallClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x19, .x20, .x21, .x22, .x23, .x28, .x29]

/-- Complete specification of `CODE_unpack_sig[10..110]` (`SMALL196` load + 180-digit mixed-radix
    decode + canonical range check `limbs[0] + limbs[1] == 0 ↔ smallVal < smallRadList.prod`). -/
theorem unpackSig_small_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unpack_sig)
    (hmcode : CodeAt image (base + 0x1234#64) CODE_vf_us_merkle_small)
    (hllb : CodeAt image (base - 0x118#64) CODE_load_le_bytes)
    (hdml : CodeAt image (base - 0x40#64) CODE_divmod_limbs32)
    (hbase4 : base.toNat % 4 = 0) (raw : Sig)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 10))
    (hro : RodataAt s) (hraw : readBuffer s 80 S_BYTES = raw) :
    let smallVal := (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat
    let ok := decide (smallVal < smallRadList.prod)
    ∃ t : MachineState, ∃ st cyc : Nat,
      st ≤ 18859 ∧ cyc ≤ 30931 ∧
      Steps image s st cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if ok then 111 else 225)) ∧
      t.getReg .x19 = ADDR_SMALL_DIGS ∧
      SmallDigsInMem t (FracCodec.decode smallRadList smallVal) 180 ∧
      RegsPreserved usSmallClob s t ∧
      MemEqOutside [(0x1800, 0x1988), (0x1a00, 0x1fa0)] s t := by
  intro smallVal ok
  have hv0 : smallVal < 2 ^ 1568 := (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).isLt
  -- Stage 1: `[10..23]` Load 196 B into 49 32-bit limbs, then skip dead tail to `[27]`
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
  obtain ⟨u2, hstLL, hu2pc, _, _, hlimbs49, hregLL, hmemLL⟩ :=
    us_load_limbs_loop hcode hllb hbase4 raw 48 0 (by decide) u1 hraw1
      (by simp only [hu1, SymState.toState_pc, usSymLoadInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp only [hu1, SymState.toState_getReg, usSymLoadInit.res, RegFile.get, E.eval, BinOp.eval])
      (by simp only [hu1, SymState.toState_getReg, usSymLoadInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by simp only [hu1, SymState.toState_getReg, usSymLoadInit.res, RegFile.get, E.eval, BinOp.eval])
      (fun i hi => by omega)
  have hf23 : fetch image u2 = some (.base (.JAL .x0 0x000010#21)) := by
    rw [CodeAt.fetch_at hcode 23 _ us_j_23 u2 hu2pc, dec_j_23]
  have hj23 := Steps.of_j hf23
  set u3 := u2.setPC (u2.pc + signExtend21 0x000010#21) with hu3
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 27) := by
    change u2.pc + signExtend21 0x000010#21 = base + BitVec.ofNat 64 (4 * 27)
    rw [hu2pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 23) + signExtend21 0x000010#21 = BitVec.ofNat 64 (4 * 27) by decide]
  -- Stage 2: `[27..32]` init head loop; `[33..42]` 10 head digits at `n = 49`
  have hsubHI : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) usHeadInit := by
    simpa [usHeadInit] using CodeAt.sub hcode 27 6 (by decide)
  have hstHI := symRun_reloc usSymHeadInit usIndepHeadInit hsubHI u3 hu3pc
    (by simp [Result.obligs, usSymHeadInit.res, Oblig.all])
  set u4 := usSymHeadInit.res.st.toState u3 _ with hu4
  have hregHI : RegsPreserved [.x8, .x9, .x18, .x19] u3 u4 := SymState.regsPreserved (by decide) u3 _
  have hmemHI : ∀ a, u4.getMem a = u2.getMem a := fun a => by
    rw [SymState.memEq_of_nil usMemHeadInit, hu3, MachineState.getMem_setPC]
  have hmem_s4 : MemEqOutside [(0x1800, 0x1988)] s u4 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hmemHI, hmemLL a (by intro r hr; simp at hr; subst hr; omega), hmemLI]
  have hlimbs4 : LimbsInMem u4 49 (smallVal / (smallHeadList.take 0).prod) := by
    refine ⟨by simpa using lt_of_lt_of_le hv0 (by decide : 2 ^ 1568 ≤ 2 ^ (32 * 49)), fun i hi => ?_⟩
    simp only [List.take_zero, List.prod_nil, Nat.div_one]
    rw [hmemHI]; exact hlimbs49 i hi
  have hro4 : RodataAt u4 := hro.of_memEqOutside hmem_s4 (by intro r hr; simp at hr; subst hr; unfold RODATA_LO; omega)
  obtain ⟨u5, hstHead, hu5pc, hlimbs5_49, hdigs5, hregHead, hmemHead⟩ :=
    us_head_loop hcode hdml hbase4 smallVal 9 0 (by decide) u4 hro4 hlimbs4 (fun i hi => by omega)
      (by simp only [hu4, SymState.toState_pc, usSymHeadInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp [hu4, usSymHeadInit.res, RegFile.get, E.eval])
      (by simp [hu4, usSymHeadInit.res, RegFile.get, E.eval])
      (by simp only [hu4, SymState.toState_getReg, usSymHeadInit.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by simp only [hu4, SymState.toState_getReg, usSymHeadInit.res, RegFile.get, E.eval, BinOp.eval])
  have hu5_19 : u5.getReg .x19 = ADDR_SMALL_DIGS := by
    rw [hregHead .x19 (by decide)]
    simp only [hu4, SymState.toState_getReg, usSymHeadInit.res, RegFile.get, E.eval, BinOp.eval]
  have hlimbs5 : LimbsInMem u5 46 (smallVal / smallHeadList.prod) :=
    hlimbs5_49.shrink (by decide) (div_lt_of_lt_mul_le hv0 (by rw [smallHead_prod_val]; positivity) shrink_10)
  -- Stage 3: `[43..47]` init `143^3` loop; `[48..61]` 3 × `143^3` loop; `[62]` skip dead `[63]`
  have hsub3I : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) us143Init := by
    simpa [us143Init] using CodeAt.sub hcode 43 5 (by decide)
  have hst3I := symRun_reloc usSym143Init usIndep143Init hsub3I u5 hu5pc
    (by simp [Result.obligs, usSym143Init.res, Oblig.all])
  set u6 := usSym143Init.res.st.toState u5 _ with hu6
  have hreg3I : RegsPreserved [.x8, .x9, .x18, .x20] u5 u6 := SymState.regsPreserved (by decide) u5 _
  have hmem3I : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil usMem143Init u5 _
  obtain ⟨u7, hst143, hu7pc, hlimbs7_46, hdigs7, hreg143, hmem143⟩ :=
    us_143_loop hcode hdml hbase4 smallVal 2 0 (by decide) u6
      (by simp only [Nat.mul_zero, pow_zero, Nat.mul_one]
          exact ⟨hlimbs5.1, fun i hi => by rw [hmem3I]; exact hlimbs5.2 i hi⟩)
      (fun i hi => by rw [hmem3I]; exact hdigs5 i (by omega))
      (by simp only [hu6, SymState.toState_pc, usSym143Init.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp [hu6, usSym143Init.res, RegFile.get, E.eval])
      (by simp [hu6, usSym143Init.res, RegFile.get, E.eval])
      (by simp only [hu6, SymState.toState_getReg, usSym143Init.res, RegFile.get, E.eval, BinOp.eval, hu5_19])
      (by simp only [hu6, SymState.toState_getReg, usSym143Init.res, RegFile.get, E.eval, BinOp.eval]; decide)
  have hu7_19 : u7.getReg .x19 = ADDR_SMALL_DIGS := by
    rw [hreg143 .x19 (by decide), hreg3I .x19 (by decide), hu5_19]
  have hf62 : fetch image u7 = some (.base (.JAL .x0 0x000008#21)) := by
    rw [CodeAt.fetch_at hcode 62 _ us_j_62 u7 hu7pc, dec_j_62]
  have hj62 := Steps.of_j hf62
  set u8 := u7.setPC (u7.pc + signExtend21 0x000008#21) with hu8
  have hu8pc : u8.pc = base + BitVec.ofNat 64 (4 * 64) := by
    change u7.pc + signExtend21 0x000008#21 = base + BitVec.ofNat 64 (4 * 64)
    rw [hu7pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 62) + signExtend21 0x000008#21 = BitVec.ofNat 64 (4 * 64) by decide]
  -- Stage 4: `[64..68]` init `135^4` loop; `[69..97]` 31 × `135^4` loop
  have hsub4I : CodeAt image (base + BitVec.ofNat 64 (4 * 64)) us167Init := by
    simpa [us167Init] using CodeAt.sub hcode 64 5 (by decide)
  have hst4I := symRun_reloc usSym167Init usIndep167Init hsub4I u8 hu8pc
    (by simp [Result.obligs, usSym167Init.res, Oblig.all])
  set u9 := usSym167Init.res.st.toState u8 _ with hu9
  have hreg4I : RegsPreserved [.x8, .x9, .x18, .x20] u8 u9 := SymState.regsPreserved (by decide) u8 _
  have hmem4I : ∀ a, u9.getMem a = u7.getMem a := fun a => by
    rw [SymState.memEq_of_nil usMem167Init, hu8, MachineState.getMem_setPC]
  have hu8_19 : u8.getReg .x19 = ADDR_SMALL_DIGS := by rw [hu8, MachineState.getReg_setPC, hu7_19]
  have hlimbs9 : LimbsInMem u9 44 (smallVal / (smallHeadList.prod * 143 ^ 9 * 135 ^ (4 * 0))) := by
    rw [Nat.mul_zero, pow_zero, Nat.mul_one]
    have hshr := hlimbs7_46.shrink (by decide) (div_lt_of_lt_mul_le hv0 (by rw [smallHead_prod_val]; positivity) shrink_19)
    exact ⟨hshr.1, fun i hi => by rw [hmem4I]; exact hshr.2 i hi⟩
  obtain ⟨u10, st4, cyc4, hst167_le, hcyc167_le, hst167, hu10pc, hu10_18, hlimbs10, hdigs10, hreg167, hmem167⟩ :=
    us_167_loop hcode hdml hbase4 smallVal hv0 30 0 (by decide) u9 hlimbs9
      (fun i hi => by rw [hmem4I]; exact hdigs7 i (by omega))
      (by simp only [hu9, SymState.toState_pc, usSym167Init.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp [hu9, usSym167Init.res, RegFile.get, E.eval])
      (by simp [hu9, usSym167Init.res, RegFile.get, E.eval])
      (by simp only [hu9, SymState.toState_getReg, usSym167Init.res, RegFile.get, E.eval, BinOp.eval, hu8_19])
      (by simp only [hu9, SymState.toState_getReg, usSym167Init.res, RegFile.get, E.eval, BinOp.eval]; decide)
  rw [show ((List.range' 0 (30 + 1)).map st167).sum = 9683 by decide] at hst167_le
  rw [show ((List.range' 0 (30 + 1)).map cyc167).sum = 16643 by decide] at hcyc167_le
  have hu10_19 : u10.getReg .x19 = ADDR_SMALL_DIGS := by
    rw [hreg167 .x19 (by decide), hreg4I .x19 (by decide), hu8_19]
  -- Stage 5: `[98]` + `CODE_vf_us_merkle_small` -> `[105]`: digits `143..179`
  obtain ⟨u11, st5, cyc5, hst5_le, hcyc5_le, hstMix, hu11pc, hlimbs11, hdigs11, hregMix, hmemMix⟩ :=
    us_mix_spec hcode hmcode hdml hbase4 smallVal hv0 u10 hlimbs10 hdigs10 hu10pc hu10_18
  -- Stage 6: `[105..110]` t1 = limbs[0] + limbs[1] and branch to `us_fail` (`[225]`) if nonzero
  have hsubTC : CodeAt image (base + BitVec.ofNat 64 (4 * 105)) us167TailChk := by
    simpa [us167TailChk] using CodeAt.sub hcode 105 6 (by decide)
  have hoblTC : usSym167TailChk.res.obligs u11 := by
    simp only [Result.obligs, usSym167TailChk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_zero, and_true]
  have hstTC := symRun_reloc usSym167TailChk usIndep167TailChk hsubTC u11 hu11pc hoblTC
  set t := usSym167TailChk.res.st.toState u11 _ with ht
  have hregTC : RegsPreserved [.x5, .x6, .x7] u11 t := SymState.regsPreserved (by decide) u11 _
  have hmemTC : ∀ a, t.getMem a = u11.getMem a := SymState.memEq_of_nil usMem167TailChk u11 _
  have hqFin_lt64 : smallVal / smallRadList.prod < 2 ^ 64 :=
    div_lt_of_lt_mul_le hv0 (by rw [smallRadList_prod_eq]; positivity) shrink_final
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
  have hdigs_t : SmallDigsInMem t (FracCodec.decode smallRadList smallVal) 180 := fun i hi => by
    rw [hmemTC]; exact hdigs11 i hi
  have hstTot := hstLI.trans (hstLL.trans (hj23.trans (hstHI.trans (hstHead.trans
    (hst3I.trans (hst143.trans (hj62.trans (hst4I.trans (hst167.trans (hstMix.trans hstTC))))))))))
  refine ⟨t, 6 + 36 * 49 + 1 + 6 + 410 * 10 + 5 + 390 * 3 + 1 + 5 + st4 + st5 + 6,
    6 + 36 * 49 + 1 + 6 + 704 * 10 + 5 + 678 * 3 + 1 + 5 + cyc4 + cyc5 + 6,
    by clear * - hst167_le hst5_le; omega, by clear * - hcyc167_le hcyc5_le; omega,
    Steps.of_eq hstTot
      (by rw [show usSymLoadInit.res.steps = 6 from rfl, show usSymHeadInit.res.steps = 6 from rfl,
              show usSym143Init.res.steps = 5 from rfl, show usSym167Init.res.steps = 5 from rfl,
              show usSym167TailChk.res.steps = 6 from rfl]
          clear * -; omega)
      (by rw [show usSymLoadInit.res.cycles = 6 from rfl, show usSymHeadInit.res.cycles = 6 from rfl,
              show usSym143Init.res.cycles = 5 from rfl, show usSym167Init.res.cycles = 5 from rfl,
              show usSym167TailChk.res.cycles = 6 from rfl]
          clear * -; omega),
    by simp only [ht, SymState.toState_pc, usSym167TailChk.res, E.eval, BinOp.eval, CmpOp.eval,
         show (BitVec.ofNat 64 0x1800 : Word) = ADDR_SMALL_LIMBS from rfl, BitVec.add_zero, hlimb0_val, hlimb1_val, hlimb1_val', hne0_iff]
       cases ok <;> (simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl),
    by rw [hregTC .x19 (by decide), hregMix .x19 (by decide), hu10_19],
    hdigs_t,
    fun r hr => by
      have hm : ∀ (cl : List Reg), (∀ x ∈ cl, x ∈ usSmallClob) → ∀ {a b : MachineState},
          RegsPreserved cl a b → b.getReg r = a.getReg r := fun cl hsub _ _ hp => hp r fun hx => hr (hsub _ hx)
      rw [hm _ (by decide) hregTC, hm _ (by decide) hregMix, hm _ (by decide) hreg167,
          hm _ (by decide) hreg4I, hu8, MachineState.getReg_setPC, hm _ (by decide) hreg143,
          hm _ (by decide) hreg3I, hm _ (by decide) hregHead, hm _ (by decide) hregHI,
          hu3, MachineState.getReg_setPC, hm _ (by decide) hregLL, hm _ (by decide) hregLI],
    fun a ha => by
      have h0 := ha _ List.mem_cons_self
      have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hmemTC,
          hmemMix a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          hmem167 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          hmem4I,
          hmem143 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          hmem3I,
          hmemHead a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          hmem_s4 a (by intro r hr; simp at hr; subst hr; omega)]⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigSmall
