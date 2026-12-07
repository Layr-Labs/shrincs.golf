import ShrincsGolfCandidate.M167_2832.Machine.GolfBgsVerifyParts

/-!
# Compact Drop-In BGS-CC FTS Verification Proof (`GolfBgsVerify.lean`)

Complete lockstep `SimRun` refinement for the 100% original ultra-compact drop-in replacement
`CODE_golf_bgs_verify` (`140` insns = `560 B`, saving `113` insns = `452 B` vs `CODE_bgs_verify`'s
`253` insns = `1,012 B`):
- `gbv_round_iter_spec` (`[7..56]`): single BGS round against `Scheme.bgsVerifyRoundM`
- `gbv_rounds_loop_spec` (`[7..56]`): all 12 rounds against `Scheme.bgsVerifyRoundsM`
- `gbv_mk_and_top_spec` (`[57..78]`): 3-level Merkle climb + top-pair ordering (`k = 0..3`)
- `golfBgsVerify_spec` (`[0..139]`): exact drop-in match for `VfBgsVerifyProof.bgsVerify_spec`
  with the compacted helper offsets (`-0xaf8`, `-0xc58`, `-0xca8`, `-0xd0c`, `-0xcdc`),
  `c.blocks = 525`, `c.calls = 525`, `c.steps ≤ 19527 ≤ 19700`, `c.cycles ≤ 88875 ≤ 89000`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.GolfBgsVerify

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open scoped BigOperators
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyHelpers
open ShrincsGolfCandidate.M167_2832.Machine.GolfBgsVerifyHelpers
open ShrincsGolfCandidate.M167_2832.Machine.GolfBgsVerifyParts

export GolfBgsVerifyHelpers (CODE_golf_bgs_verify CODE_golf_bgs_verify_length)

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ============================================================================
    SECTION 1: Single BGS Round (`[7..56]`) against `Scheme.bgsVerifyRoundM`
    ============================================================================ -/

private def gbvRPre : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 7 13
shrincs_block gbvSymRPre := symRun {} gbvRPre 0x1000#64 20
private theorem gbvIndepRPre : allPcIndep gbvRPre = true := rfl
private theorem gbvMemRPre : gbvSymRPre.res.st.mem = [] := rfl
private theorem gbvPresRPre :
    regFilePreserved [.x5, .x6, .x7, .x9, .x10, .x11, .x12, .x18] gbvSymRPre.res.st.regs = true := rfl

private def gbvRPostUcw : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 21 3
shrincs_block gbvSymRPostUcw := symRun {} gbvRPostUcw 0x1000#64 8
private theorem gbvIndepRPostUcw : allPcIndep gbvRPostUcw = true := rfl
private theorem gbvPresRPostUcw : regFilePreserved [.x19] gbvSymRPostUcw.res.st.regs = true := rfl

private def gbvRL11Pre : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 24 3
shrincs_block gbvSymRL11Pre := symRun {} gbvRL11Pre 0x1000#64 8
private theorem gbvIndepRL11Pre : allPcIndep gbvRL11Pre = true := rfl
private theorem gbvMemRL11Pre : gbvSymRL11Pre.res.st.mem = [] := rfl
private theorem gbvPresRL11Pre : regFilePreserved [.x5, .x13, .x17] gbvSymRL11Pre.res.st.regs = true := rfl

private def gbvR11Dec : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 53 2
shrincs_block gbvSymR11Dec := symRun {} gbvR11Dec 0x1000#64 6
private theorem gbvIndepR11Dec : allPcIndep gbvR11Dec = true := rfl
private theorem gbvMemR11Dec : gbvSymR11Dec.res.st.mem = [] := rfl
private theorem gbvPresR11Dec : regFilePreserved [.x19] gbvSymR11Dec.res.st.regs = true := rfl

private def gbvRLglPre : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 29 7
shrincs_block gbvSymRLglPre := symRun {} gbvRLglPre 0x1000#64 12
private theorem gbvIndepRLglPre : allPcIndep gbvRLglPre = true := rfl
private theorem gbvMemRLglPre : gbvSymRLglPre.res.st.mem = [] := rfl
private theorem gbvPresRLglPre :
    regFilePreserved [.x9, .x10, .x11, .x12, .x19, .x29, .x30] gbvSymRLglPre.res.st.regs = true := rfl

private def gbvRLglPost : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 37 1
shrincs_block gbvSymRLglPost := symRun {} gbvRLglPost 0x1000#64 4
private theorem gbvIndepRLglPost : allPcIndep gbvRLglPost = true := rfl
private theorem gbvMemRLglPost : gbvSymRLglPost.res.st.mem = [] := rfl
private theorem gbvPresRLglPost : regFilePreserved [.x19] gbvSymRLglPost.res.st.regs = true := rfl

private def gbvRDec : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 55 2
shrincs_block gbvSymRDec := symRun {} gbvRDec 0x1000#64 6
private theorem gbvIndepRDec : allPcIndep gbvRDec = true := rfl
private theorem gbvMemRDec : gbvSymRDec.res.st.mem = [] := rfl
private theorem gbvPresRDec : regFilePreserved [.x8] gbvSymRDec.res.st.regs = true := rfl

private def gbvRoundClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19,
   .x28, .x29, .x30, .x31]

private theorem decode_jal_20 :
    decodeInstruction 0xcb8ff0ef#32 = some (.base (.JAL .x1 0x1ff4b8#21)) := rfl
private theorem decode_jal_27 :
    decodeInstruction 0x0ec000ef#32 = some (.base (.JAL .x1 236#21)) := rfl
private theorem decode_jal_28 :
    decodeInstruction 0x0640006f#32 = some (.base (.JAL .x0 100#21)) := rfl
private theorem decode_jal_36 :
    decodeInstruction 0x13c00fef#32 = some (.base (.JAL .x31 316#21)) := rfl

private def gbvRoundOvStep (ri : Nat) : Nat :=
  if ri = 11 then 573 else if ri = 0 then 812 else 797

private def gbvRoundOvCyc (ri : Nat) : Nat :=
  gbvRoundOvStep ri + 3

private theorem bgsShape_unrank_bound (ri : Nat) :
    let B := bgsShapeOf (bgsSh ri)
    11 + 18 * B.m + 7 * B.E ≤ if ri = 11 then 212 else if ri = 0 then 167 else 153 := by
  by_cases h11 : ri = 11
  · subst h11; decide
  · by_cases h0 : ri = 0
    · subst h0; decide
    · have hsh : bgsSh ri = 1 := by simp [bgsSh, h0, h11]
      simp [h11, h0, hsh]; decide

private theorem valid8_digest_ri (ri off : Nat) (hri : ri < 12) (hoff : off ∈ ([480, 288, 384] : List Nat)) :
    accessValid (((BitVec.ofNat 64 ri + 512#64) <<< 3) + BitVec.ofNat 64 off) 8 = true := by
  have hoff_lt : off < 2048 := by simp at hoff; rcases hoff with rfl | rfl | rfl <;> decide
  rw [addr_ri_off_golf ri off hri hoff_lt]
  have htn : (BitVec.ofNat 64 (0x1000 + off) + BitVec.ofNat 64 (8 * ri)).toNat = 0x1000 + off + 8 * ri := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
  refine accessValid_of_nat _ 8 (by rw [htn]; unfold MEMORY_BYTES; omega) ?_
  rw [htn]; simp at hoff; rcases hoff with rfl | rfl | rfl <;> omega

/-- Single iteration of `bv_round_loop` (`[7..56]`) against `Scheme.bgsVerifyRoundM`. -/
private theorem gbv_round_iter_spec {image : Image} {base sp' : Word}
    (hcode : CodeAt image base CODE_golf_bgs_verify)
    (hucw : CodeAt image (base - 0xaf8#64) CODE_unrank_cw)
    (hrc : CodeAt image (base - 0xc58#64) CODE_run_chain)
    (hhmm : CodeAt image (base - 0xca8#64) CODE_hash_merge_m)
    (hhnc1 : CodeAt image (base - 0xd0c#64) CODE_hout_node_c1)
    (hhnm : CodeAt image (base - 0xcdc#64) CODE_hout_nodem)
    (hbase4 : base.toNat % 4 = 0)
    (hsp'8 : sp'.toNat % 8 = 0) (hsp'Lo : 0x50000 - 72 ≤ sp'.toNat) (hsp'Hi : sp'.toNat + 72 ≤ RODATA_LO)
    (gd : GoodDigest) (carryMsg : Nat) (p : ParsedSig) (ri : Nat) (childRoot : Node)
    (hri : ri < 12) (s : MachineState)
    (hro : RodataAt s) (hsig : SigInMem s p) (hd : DigestInMem s gd carryMsg)
    (hcurIn : ri < 11 → CurAt s sp' childRoot)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 7))
    (hx2 : s.getReg .x2 = sp')
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ri) :
    SimRun image s (bgsVerifyRoundM gd p ri childRoot)
      (gbvRoundOvStep ri + 19 * bgsRoundBlocks ri)
      (fun t res c =>
        t.pc = (if 0 < ri then base + BitVec.ofNat 64 (4 * 7) else base + BitVec.ofNat 64 (4 * 57)) ∧
        (0 < ri → t.getReg .x8 = BitVec.ofNat 64 (ri - 1)) ∧
        (ri = 0 → t.getReg .x30 = 0#64) ∧
        CurAt t sp' res ∧
        RegsPreserved gbvRoundClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), (sp'.toNat + 40, sp'.toNat + 72)] s t ∧
        c.steps ≤ gbvRoundOvStep ri + 19 * bgsRoundBlocks ri ∧
        c.cycles ≤ gbvRoundOvCyc ri + 151 * bgsRoundBlocks ri ∧
        c.blocks = bgsRoundBlocks ri ∧ c.calls = bgsRoundBlocks ri) := by
  have hsh3 : bgsSh ri < 3 := bgsSh_lt3 ri
  have hpos_lt : gd.posNat < 2 ^ 40 := gd_pos_lt gd
  have how_lt : gd.owner ri < 256 := gd_owner_lt gd ri
  have hlf_lt : gd.leaf ri < 16 := gd_leaf_lt gd ri
  -- `[7..19]`: round setup
  have hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) gbvRPre := by
    simpa [gbvRPre, sliceCode] using CodeAt.sub hcode 7 13 (by decide)
  have hstPre := symRun_reloc gbvSymRPre gbvIndepRPre hsubPre s hpc
    (by
      simp only [Result.obligs, gbvSymRPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        BinOp.eval, hx8, show (3#64 : Word).toNat % 64 = 3 from rfl,
        valid8_digest_ri ri 480 hri (by decide),
        valid8_digest_ri ri 288 hri (by decide),
        valid8_digest_ri ri 384 hri (by decide),
        show accessValid (4096#64 + 224#64) 8 = true by decide, and_self])
  set u1 := gbvSymRPre.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 20) := by
    simp only [hu1, SymState.toState_pc, gbvSymRPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg1 : RegsPreserved [.x5, .x6, .x7, .x9, .x10, .x11, .x12, .x18] s u1 :=
    SymState.regsPreserved gbvPresRPre s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil gbvMemRPre s _
  have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (bgsSh ri) := by
    simp only [hu1, SymState.toState_getReg, gbvSymRPre.res, RegFile.get, E.eval, BinOp.eval, hx8]
    exact bgsSh_eq_divu ri hri
  have hu1_11 : u1.getReg .x11 = BitVec.ofNat 64 (gd.rank ri) := by
    simp only [hu1, SymState.toState_getReg, gbvSymRPre.res, RegFile.get, E.eval, BinOp.eval,
      Addr.eval, hx8, show (3#64 : Word).toNat % 64 = 3 from rfl,
      addr_ri_off_golf ri 480 hri (by decide)]
    exact hd.ranks ri hri
  have hu1_9 : u1.getReg .x9 = BitVec.ofNat 64 (gd.leaf ri) := by
    simp only [hu1, SymState.toState_getReg, gbvSymRPre.res, RegFile.get, E.eval, BinOp.eval,
      Addr.eval, hx8, show (3#64 : Word).toNat % 64 = 3 from rfl,
      addr_ri_off_golf ri 288 hri (by decide)]
    exact hd.leaves ri hri
  have hu1_18 : u1.getReg .x18 = BitVec.ofNat 64 (bgsWord1 gd.posNat 0 (gd.owner ri)) := by
    simp only [hu1, SymState.toState_getReg, gbvSymRPre.res, RegFile.get, E.eval, BinOp.eval,
      Addr.eval, hx8, show (3#64 : Word).toNat % 64 = 3 from rfl,
      show (48#64 : Word).toNat % 64 = 48 from rfl,
      addr_ri_off_golf ri 384 hri (by decide),
      show (4096#64 + 224#64 : Word) = ADDR_POS from rfl,
      hd.pos, hd.owners ri hri]
    exact bgsWord1_rv64 gd.posNat (gd.owner ri) hpos_lt (by omega)
  have hu1_12 : u1.getReg .x12 = ADDR_BGS_DIGS := by
    simp [hu1, gbvSymRPre.res, RegFile.get, E.eval, BinOp.eval, ADDR_BGS_DIGS]
  -- `[20]`: jal ra, unrank_cw (`base - 0xaf8#64`)
  have hf20 : fetch image u1 = some (.base (.JAL .x1 0x1ff4b8#21)) := by
    rw [CodeAt.fetch_at hcode 20 0xcb8ff0ef#32 gbv_insn_20 u1 hu1pc, decode_jal_20]
  have hst20 := Steps.of_jal_reg hf20
  set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1ff4b8#21) with hu2
  have hu2pc : u2.pc = base - 0xaf8#64 := by
    rw [hu2]; change u1.pc + signExtend21 0x1ff4b8#21 = _
    rw [hu1pc, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 20) + signExtend21 0x1ff4b8#21 = -0xaf8#64 from rfl, ← BitVec.sub_eq_add_neg]
  have hu2ra : u2.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 21) := by
    rw [hu2, jal_reg_getReg_eq u1 (by decide), hu1pc,
      show base + BitVec.ofNat 64 (4 * 20) + 4#64 = base + BitVec.ofNat 64 (4 * 21) by
        rw [BitVec.add_assoc]; rfl]
    exact bv_and_not1_of_mod4 (by rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by decide)]; omega)
  have hro2 : RodataAt u2 := fun off hoff => by
    simp only [MachineState.getByte, hu2, jal_reg_getMem, hmem1]; exact hro off hoff
  have hm_le4 : (bgsShapeOf (bgsSh ri)).m ≤ 4 := by
    rw [bgsShapeOf_m_eq]; split_ifs <;> decide
  obtain ⟨u3, kucw, hkucw, hstUcw, hu3pc, hu3_5, hu3digs, hregUcw, hmemUcw⟩ :=
    unrankCw_t0_spec hucw u2 hro2 hu2pc (bgsSh ri) (gd.rank ri) hsh3 (gd_rank_lt gd ri hri)
      ADDR_BGS_DIGS (by decide) (by change 0x1240 + 8 * (bgsShapeOf (bgsSh ri)).m ≤ RODATA_LO; unfold RODATA_LO; omega)
      (by rw [hu2, jal_reg_getReg_ne u1 (by decide), hu1_10])
      (by rw [hu2, jal_reg_getReg_ne u1 (by decide), hu1_11])
      (by rw [hu2, jal_reg_getReg_ne u1 (by decide), hu1_12])
  rw [hu2ra] at hu3pc
  have hreg3 : RegsPreserved gbvRoundClob s u3 :=
    (((hreg1.mono (by decide)).trans
      ((show RegsPreserved [.x1] u1 u2 from fun r hr => by
        rw [hu2, jal_reg_getReg_ne u1 (fun h => hr (by subst h; simp))]).mono (by decide))
      (fun _ h => h) (fun _ h => h)).trans
      (hregUcw.mono (by decide)) (fun _ h => h) (fun _ h => h))
  have hmem3 : MemEqOutside [(0x1240, 0x1260)] s u3 := fun a ha => by
    have h0 := ha _ List.mem_cons_self
    rw [hmemUcw a (fun r hr => by
      simp only [List.mem_singleton] at hr; rw [hr]
      change a.toNat < 0x1240 ∨ 0x1240 + 8 * (bgsShapeOf (bgsSh ri)).m ≤ a.toNat; omega),
      hu2, jal_reg_getMem, hmem1]
  have hu3_8 : u3.getReg .x8 = BitVec.ofNat 64 ri := by
    rw [hregUcw .x8 (by decide), hu2, jal_reg_getReg_ne u1 (by decide), hreg1 .x8 (by decide), hx8]
  have hu3_10 : u3.getReg .x10 = BitVec.ofNat 64 (bgsSh ri) := by
    rw [hregUcw .x10 (by decide), hu2, jal_reg_getReg_ne u1 (by decide), hu1_10]
  have hu3_9 : u3.getReg .x9 = BitVec.ofNat 64 (gd.leaf ri) := by
    rw [hregUcw .x9 (by decide), hu2, jal_reg_getReg_ne u1 (by decide), hu1_9]
  have hu3_18 : u3.getReg .x18 = BitVec.ofNat 64 (bgsWord1 gd.posNat 0 (gd.owner ri)) := by
    rw [hregUcw .x18 (by decide), hu2, jal_reg_getReg_ne u1 (by decide), hu1_18]
  -- `[21..23]`: sd t0, 40(sp); addi s3, zero, 2; bne a0, s3, -> 29
  have hsubPU : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) gbvRPostUcw := by
    simpa [gbvRPostUcw, sliceCode] using CodeAt.sub hcode 21 3 (by decide)
  have hstPU := symRun_reloc gbvSymRPostUcw gbvIndepRPostUcw hsubPU u3 hu3pc
    (by simp only [Result.obligs, gbvSymRPostUcw.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          BinOp.eval, hreg3 .x2 (by decide), hx2,
          sp_off_valid8 hsp'8 hsp'Hi (off := 40) (by decide) (by decide), and_self])
  set u4 := gbvSymRPostUcw.res.st.toState u3 _ with hu4
  have hreg4_3 : RegsPreserved [.x19] u3 u4 := SymState.regsPreserved gbvPresRPostUcw u3 _
  have hreg4 : RegsPreserved gbvRoundClob s u4 :=
    hreg3.trans (hreg4_3.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hmem4_3 : MemEqOutside [(sp'.toNat + 40, sp'.toNat + 48)] u3 u4 := by
    apply SymState.memEqOutside u3 _
    intro kv hkv a ha; have h0 := ha _ List.mem_cons_self
    simp only [gbvSymRPostUcw.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv; intro heq; have := congrArg BitVec.toNat heq
    simp only [Addr.eval, E.eval, BinOp.eval, hreg3 .x2 (by decide), hx2] at this
    rw [sp_off_toNat hsp'Hi (by decide)] at this; omega
  have hmem4 : MemEqOutside [(0x1240, 0x1260), (sp'.toNat + 40, sp'.toNat + 48)] s u4 := fun a ha => by
    have h1 := ha _ List.mem_cons_self
    have h2 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hmem4_3 a (fun r hr => by simp at hr; rw [hr]; exact h2),
      hmem3 a (fun r hr => by simp at hr; rw [hr]; exact h1)]
  have hu4_meta : u4.getMem (sp' + 40#64) = DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * bgsSh ri) := by
    simp [hu4, gbvSymRPostUcw.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hreg3 .x2 (by decide), hx2, hu3_5]
  have hu4_digs : ∀ i < (bgsShapeOf (bgsSh ri)).m,
      u4.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * i)) =
        BitVec.ofNat 64 ((gd.roundDigits ri).getD i 0) := fun i hi => by
    have htn : (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1240 + 8 * i := by
      rw [BitVec.toNat_add, show ADDR_BGS_DIGS.toNat = 0x1240 from rfl,
        bv_ofNat_toNat_of_lt (by omega)]; omega
    rw [hmem4_3 _ (fun r hr => by simp at hr; rw [hr, htn]; omega),
      hu3digs i hi, bgsRoundDigits_eq_unrank gd ri hri]
  have hro4 : RodataAt u4 := hro.of_memEqOutside hmem4
    (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> unfold RODATA_LO at hsp'Hi ⊢ <;> omega)
  have hsig4 : SigInMem u4 p := hsig.of_memEqOutside hmem4
    (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)
    (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)
  have hpre4 : Steps image s (17 + kucw) (20 + kucw) u4 :=
    Steps.of_eq (hstPre.trans (hst20.trans (hstUcw.trans hstPU)))
      (by simp [gbvSymRPre.res, gbvSymRPostUcw.res]; omega)
      (by simp [gbvSymRPre.res, gbvSymRPostUcw.res]; omega)
  have hkucw_ub := bgsShape_unrank_bound ri
  dsimp only at hkucw_ub
  -- Branch on `ri = 11` (`bv_leaf_11`) vs `ri < 11` (`bv_leaf_gl`), then climb + `bv_round_dec`
  have hbody : SimRun image u4 (bgsVerifyRoundM gd p ri childRoot)
      ((if ri = 11 then 344 else if ri = 0 then 628 else 627) + 19 * bgsRoundBlocks ri)
      (fun t res c =>
        t.pc = (if 0 < ri then base + BitVec.ofNat 64 (4 * 7) else base + BitVec.ofNat 64 (4 * 57)) ∧
        (0 < ri → t.getReg .x8 = BitVec.ofNat 64 (ri - 1)) ∧
        (ri = 0 → t.getReg .x30 = 0#64) ∧
        CurAt t sp' res ∧
        RegsPreserved gbvRoundClob u4 t ∧
        MemEqOutside [(0x1000, 0x1060), (sp'.toNat + 48, sp'.toNat + 72)] u4 t ∧
        c.steps ≤ (if ri = 11 then 344 else if ri = 0 then 628 else 627) + 19 * bgsRoundBlocks ri ∧
        c.cycles ≤ (if ri = 11 then 344 else if ri = 0 then 628 else 627) + 151 * bgsRoundBlocks ri ∧
        c.blocks = bgsRoundBlocks ri ∧ c.calls = bgsRoundBlocks ri) := by
    -- Helper to append `[55..56]` (`bv_round_dec`) after `gbv_climb_loop_spec`
    have finishClimb : ∀ (uC : MachineState) (leafNd : Node),
        RodataAt uC → SigInMem uC p →
        (∀ i < bgsRoundL ri, uC.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * i)) =
          BitVec.ofNat 64 ((gd.roundDigits ri).getD i 0)) →
        uC.pc = base + BitVec.ofNat 64 (4 * 38) →
        uC.getReg .x2 = sp' →
        uC.getMem (sp' + 40#64) = DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * bgsSh ri) →
        uC.getReg .x8 = BitVec.ofNat 64 ri →
        uC.getReg .x9 = BitVec.ofNat 64 (gd.leaf ri) →
        uC.getReg .x18 = BitVec.ofNat 64 (bgsWord1 gd.posNat 0 (gd.owner ri)) →
        uC.getReg .x19 = BitVec.ofNat 64 (bgsRoundL ri - 1) →
        uC.getReg .x10 = nodeLo0 leafNd →
        uC.getReg .x11 = nodeLo1 leafNd →
        uC.getReg .x12 = BitVec.ofNat 64 (nodeHiBit leafNd) →
        let blkSum := ∑ j ∈ Finset.range (bgsRoundL ri),
          (bgsRoundCap ri (bgsRoundL ri - 1 - (0 + j)) +
            (gd.roundDigits ri).getD (bgsRoundL ri - 1 - (0 + j)) 0 + 1)
        let ovC := 145 * bgsRoundL ri + (if ri = 0 then 1 else 0) + 2
        SimRun image uC
          (bgsVerifyOwnerClimbM gd.posNat ri (gd.owner ri) (bgsRoundL ri)
            (sliceChains p (bgsRoundEdgeOff ri) (bgsRoundL ri)) (gd.roundDigits ri)
            (bgsRoundL ri) 0 (gd.leaf ri) leafNd)
          (ovC + 19 * blkSum)
          (fun t res c =>
            t.pc = (if 0 < ri then base + BitVec.ofNat 64 (4 * 7) else base + BitVec.ofNat 64 (4 * 57)) ∧
            (0 < ri → t.getReg .x8 = BitVec.ofNat 64 (ri - 1)) ∧
            (ri = 0 → t.getReg .x30 = 0#64) ∧
            CurAt t sp' res ∧
            RegsPreserved gbvRoundClob uC t ∧
            MemEqOutside [(0x1000, 0x1060), (sp'.toNat + 48, sp'.toNat + 72)] uC t ∧
            c.steps ≤ ovC + 19 * blkSum ∧
            c.cycles ≤ ovC + 151 * blkSum ∧
            c.blocks = blkSum ∧ c.calls = blkSum) := by
      intro uC leafNd hroC hsigC hdigsC huCpc huCx2 huCmeta huCx8 huCx9 huCx18 huCx19 huCa0 huCa1 huCa2
      have hLpos : 0 < bgsRoundL ri := by unfold bgsRoundL; split_ifs <;> decide
      have hLsucc : bgsRoundL ri - 1 + 1 = bgsRoundL ri := by omega
      have hcl := gbv_climb_loop_spec hcode hrc hhmm hhnc1 hhnm hbase4 hsp'8 hsp'Lo hsp'Hi
        gd p ri hri (bgsRoundL ri - 1) 0 (gd.leaf ri) leafNd (by omega) hlf_lt uC hroC hsigC hdigsC
        huCpc huCx2 huCmeta huCx8 huCx9 huCx18 huCx19 huCa0 huCa1 huCa2
      rw [hLsucc] at hcl
      rw [← bind_pure (bgsVerifyOwnerClimbM gd.posNat ri (gd.owner ri) (bgsRoundL ri)
        (sliceChains p (bgsRoundEdgeOff ri) (bgsRoundL ri)) (gd.roundDigits ri)
        (bgsRoundL ri) 0 (gd.leaf ri) leafNd)]
      refine SimRun.bind_to hcl (k2 := 2) (fun uE res c1 hP1 _ => by
        obtain ⟨huEpc, huE30, _, _, _, hcurE, hregE, hmemE, hstE, hcycE, hblkE, hcalE⟩ := hP1
        have hsubDec : CodeAt image (base + BitVec.ofNat 64 (4 * 55)) gbvRDec := by
          simpa [gbvRDec, sliceCode] using CodeAt.sub hcode 55 2 (by decide)
        have hstDec := symRun_reloc gbvSymRDec gbvIndepRDec hsubDec uE huEpc
          (by simp [Result.obligs, gbvSymRDec.res, Oblig.all])
        set t := gbvSymRDec.res.st.toState uE _ with ht
        have hregT : RegsPreserved [.x8] uE t := SymState.regsPreserved gbvPresRDec uE _
        have hmemT : ∀ a, t.getMem a = uE.getMem a := SymState.memEq_of_nil gbvMemRDec uE _
        have huE8 : uE.getReg .x8 = BitVec.ofNat 64 ri := by rw [hregE .x8 (by decide), huCx8]
        have htpc : t.pc = if 0 < ri then base + BitVec.ofNat 64 (4 * 7) else base + BitVec.ofNat 64 (4 * 57) := by
          by_cases hr0 : 0 < ri
          · have hrm1 : BitVec.ofNat 64 ri + 18446744073709551615#64 = BitVec.ofNat 64 (ri - 1) := by
              rw [show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
                bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
                bv_ofNat_toNat_of_lt (by omega)]
            simp only [hr0, ↓reduceIte, ht, SymState.toState_pc, gbvSymRDec.res, E.eval, BinOp.eval,
              CmpOp.eval, huE8, hrm1, bv_lt_zero_of_nat (ri - 1) (by omega), Bool.not_false]
            exact bv_reloc_off base _ _ _ rfl
          · have hreq : ri = 0 := by omega
            simp only [hr0, ↓reduceIte, ht, SymState.toState_pc, gbvSymRDec.res, E.eval, BinOp.eval,
              CmpOp.eval, huE8, hreq,
              show (BitVec.ofNat 64 0 + 18446744073709551615#64 : Word) = 0xffffffffffffffff#64 by decide,
              bv_neg1_slt_zero, Bool.not_true, Bool.false_eq_true]
            exact bv_reloc_off base _ _ _ rfl
        have hstDec2 : Steps image uE 2 2 t :=
          Steps.of_eq hstDec (by simp [gbvSymRDec.res]) (by simp [gbvSymRDec.res])
        refine (SimRun.of_steps_val res hstDec2).conseq le_rfl ?_
        rintro t' res' c2 ⟨rfl, rfl, rfl⟩ _
        refine ⟨htpc,
          fun hr0 => by
            simp only [ht, SymState.toState_getReg, gbvSymRDec.res, RegFile.get, E.eval, BinOp.eval, huE8,
              show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl]
            rw [bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)],
          fun hr0 => by rw [hregT .x30 (by decide), huE30 hr0],
          ⟨(hmemT _).trans hcurE.1, (hmemT _).trans hcurE.2.1, (hmemT _).trans hcurE.2.2⟩,
          (hregE.mono (by decide)).trans (hregT.mono (by decide)) (fun _ h => h) (fun _ h => h),
          fun a ha => (hmemT a).trans (hmemE a ha),
          by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega,
          by simp only [ExecCost.add, hblkE, Nat.add_zero],
          by simp only [ExecCost.add, hcalE, Nat.add_zero]⟩)
        (by omega)
    by_cases h11 : ri = 11
    · -- Branch A (`ri = 11`): `bv_leaf_11` (`[24..28, 53..54]`) + 2 climb iters
      subst h11
      have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 24) := by
        simp only [hu4, SymState.toState_pc, gbvSymRPostUcw.res, E.eval, CmpOp.eval, hu3_10,
          show bgsSh 11 = 2 from rfl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hu4_19 : u4.getReg .x19 = 2#64 := by
        simp [hu4, gbvSymRPostUcw.res, RegFile.get, E.eval, BinOp.eval]
      have hsubL11 : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) gbvRL11Pre := by
        simpa [gbvRL11Pre, sliceCode] using CodeAt.sub hcode 24 3 (by decide)
      have hstL11 := symRun_reloc gbvSymRL11Pre gbvIndepRL11Pre hsubL11 u4 hu4pc
        (by simp [Result.obligs, gbvSymRL11Pre.res, Oblig.all])
      set u5 := gbvSymRL11Pre.res.st.toState u4 _ with hu5
      have hu5pc : u5.pc = base + BitVec.ofNat 64 (4 * 27) := by
        simp only [hu5, SymState.toState_pc, gbvSymRL11Pre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hreg5_4 : RegsPreserved [.x5, .x13, .x17] u4 u5 := SymState.regsPreserved gbvPresRL11Pre u4 _
      have hmem5_4 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil gbvMemRL11Pre u4 _
      have hf27 : fetch image u5 = some (.base (.JAL .x1 236#21)) := by
        rw [CodeAt.fetch_at hcode 27 0x0ec000ef#32 gbv_insn_27 u5 hu5pc, decode_jal_27]
      have hst27 := Steps.of_jal_reg hf27
      set u6 := (u5.setReg .x1 (u5.pc + 4#64)).setPC (u5.pc + signExtend21 236#21) with hu6
      have hu6pc : u6.pc = base + BitVec.ofNat 64 (4 * 86) := by
        rw [hu6]; change u5.pc + signExtend21 236#21 = _; rw [hu5pc, BitVec.add_assoc]; rfl
      have hu6ra : u6.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 28) := by
        rw [hu6, jal_reg_getReg_eq u5 (by decide), hu5pc,
          show base + BitVec.ofNat 64 (4 * 27) + 4#64 = base + BitVec.ofNat 64 (4 * 28) by
            rw [BitVec.add_assoc]; rfl]
        exact bv_and_not1_of_mod4 (by rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by decide)]; omega)
      have hreg6_4 : RegsPreserved [.x1, .x5, .x13, .x17] u4 u6 :=
        (hreg5_4.mono (by decide)).trans
          ((show RegsPreserved [.x1] u5 u6 from fun r hr => by
            rw [hu6, jal_reg_getReg_ne u5 (fun h => hr (by subst h; simp))]).mono (by decide))
          (fun _ h => h) (fun _ h => h)
      have hmem6_4 : ∀ a, u6.getMem a = u4.getMem a := fun a => by rw [hu6, jal_reg_getMem, hmem5_4]
      have hro6 : RodataAt u6 := fun off hoff => by simp only [MachineState.getByte, hmem6_4]; exact hro4 off hoff
      have hstep1_0 := hsig4.step1 ⟨0, by decide⟩
      simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at hstep1_0
      set d2 := (gd.roundDigits 11).getD 2 0
      have hgc11 := gbv_sub_guard_ed_spec hcode hrc hsp'8 hsp'Hi (nodePtr := ADDR_NARR)
        (by decide) (by decide) 11 2 (gd.leaf 11) (bgsWord1 gd.posNat 0 (gd.owner 11)) d2 true
        (p.step1 ⟨0, by decide⟩) (by decide) (by decide) (by omega)
        (by exact gd_round11_d2_le gd) u6 hro6 hu6pc
        (by rw [hreg6_4 .x2 (by decide), hreg4 .x2 (by decide), hx2])
        (by rw [hmem6_4, hu4_meta])
        (by rw [hu6, jal_reg_getReg_ne u5 (by decide)]; simp [hu5, gbvSymRL11Pre.res, RegFile.get, E.eval, ADDR_NARR])
        (by rw [hreg6_4 .x8 (by decide), hreg4_3 .x8 (by decide), hu3_8])
        (by rw [hreg6_4 .x18 (by decide), hreg4_3 .x18 (by decide), hu3_18])
        (by rw [hreg6_4 .x19 (by decide), hu4_19])
        (by rw [hu6, jal_reg_getReg_ne u5 (by decide)]; simp [hu5, gbvSymRL11Pre.res, RegFile.get, E.eval, BinOp.eval, hreg4_3 .x9 (by decide), hu3_9])
        (by rw [hu6, jal_reg_getReg_ne u5 (by decide)]; simp [hu5, gbvSymRL11Pre.res, RegFile.get, E.eval, BinOp.eval])
        (by rw [hmem6_4]; exact hstep1_0.1)
        (by rw [hmem6_4]; exact hstep1_0.2.1)
        (by rw [hmem6_4]; exact hstep1_0.2.2)
        (by rw [hmem6_4]; exact hu4_digs 2 (by decide))
      dsimp only at hgc11
      rw [show (bgsShapeOf (bgsSh 11)).caps ⟨2, by decide⟩ = capL 2 from rfl,
        chainIdeal_eq_bgsGuardChainM_11 gd.posNat (gd.owner 11) (gd.leaf 11)] at hgc11
      have hpreL11 : Steps image u4 4 4 u6 :=
        Steps.of_eq (hstL11.trans hst27) (by simp [gbvSymRL11Pre.res]) (by simp [gbvSymRL11Pre.res])
      simp only [bgsVerifyRoundM, ↓reduceIte]
      have hblk11 := bgs_round_blocks_11 gd
      refine SimRun.bind_to (SimRun.prepend hpreL11 hgc11)
        (k2 := 295 + 19 * ∑ j ∈ Finset.range (bgsRoundL 11),
          (bgsRoundCap 11 (bgsRoundL 11 - 1 - (0 + j)) + (gd.roundDigits 11).getD (bgsRoundL 11 - 1 - (0 + j)) 0 + 1))
        (fun u7 leafNd c1 hP1 _ => by
          obtain ⟨c1', ⟨hu7pc, hu7_10, hu7_11, hu7_12, hreg7_6, hmem7_6, hst1, hcyc1, hblk1, hcal1⟩, rfl⟩ := hP1
          rw [hu6ra] at hu7pc
          -- `[28]`: jal zero, -> 53; `[53..54]`: addi s3, s3, -1; bge s3, zero, -> 38
          have hf28 : fetch image u7 = some (.base (.JAL .x0 100#21)) := by
            rw [CodeAt.fetch_at hcode 28 0x0640006f#32 gbv_insn_28 u7 hu7pc, decode_jal_28]
          have hst28 := Steps.of_jal_reg hf28
          set u8 := (u7.setReg .x0 (u7.pc + 4#64)).setPC (u7.pc + signExtend21 100#21) with hu8
          have hu8eq : u8 = u7.setPC (base + BitVec.ofNat 64 (4 * 53)) := by
            rw [hu8, show u7.setReg .x0 (u7.pc + 4#64) = u7 from rfl, hu7pc, BitVec.add_assoc]; rfl
          have hsubD11 : CodeAt image (base + BitVec.ofNat 64 (4 * 53)) gbvR11Dec := by
            simpa [gbvR11Dec, sliceCode] using CodeAt.sub hcode 53 2 (by decide)
          have hstD11 := symRun_reloc gbvSymR11Dec gbvIndepR11Dec hsubD11 u8 (by rw [hu8eq]; rfl)
            (by simp [Result.obligs, gbvSymR11Dec.res, Oblig.all])
          set u9 := gbvSymR11Dec.res.st.toState u8 _ with hu9
          have hreg9_8 : RegsPreserved [.x19] u8 u9 := SymState.regsPreserved gbvPresR11Dec u8 _
          have hmem9_8 : ∀ a, u9.getMem a = u7.getMem a := fun a => by
            rw [SymState.memEq_of_nil gbvMemR11Dec u8 _ a, hu8eq, MachineState.getMem_setPC]
          have hu7_19 : u7.getReg .x19 = 2#64 := by
            rw [hreg7_6 .x19 (by decide), hreg6_4 .x19 (by decide), hu4_19]
          have hu9pc : u9.pc = base + BitVec.ofNat 64 (4 * 38) := by
            simp only [hu9, SymState.toState_pc, gbvSymR11Dec.res, E.eval, BinOp.eval, CmpOp.eval,
              hu8eq, MachineState.getReg_setPC, hu7_19]
            exact bv_reloc_off base _ _ _ rfl
          have hu9_19 : u9.getReg .x19 = BitVec.ofNat 64 (bgsRoundL 11 - 1) := by
            simp only [hu9, SymState.toState_getReg, gbvSymR11Dec.res, RegFile.get, E.eval, BinOp.eval,
              hu8eq, MachineState.getReg_setPC, hu7_19]; decide
          have hreg9_4 : RegsPreserved gbvRoundClob u4 u9 :=
            (((hreg6_4.mono (by decide)).trans (hreg7_6.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
              (fun r _ => by rw [hu8eq, MachineState.getReg_setPC]) (fun _ h => h) (fun _ h => h)).trans
              (hreg9_8.mono (by decide)) (fun _ h => h) (fun _ h => h)
          have hmem9_4 : MemEqOutside hashBufRange u4 u9 := fun a ha => by
            rw [hmem9_8 a, hmem7_6 a ha, hmem6_4 a]
          have hro9 : RodataAt u9 := hro4.of_memEqOutside hmem9_4
            (by intro r hr; simp [hashBufRange] at hr; rw [hr]; decide)
          have hsig9 : SigInMem u9 p := hsig4.of_memEqOutside hmem9_4
            (by intro r hr; simp [hashBufRange] at hr; rw [hr]; decide)
            (by intro r hr; simp [hashBufRange] at hr; rw [hr]; decide)
          have hdigs9 : ∀ i < bgsRoundL 11, u9.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * i)) =
              BitVec.ofNat 64 ((gd.roundDigits 11).getD i 0) := fun i hi => by
            have hi2 : i < 2 := by simpa [bgsRoundL] using hi
            have htn : (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1240 + 8 * i := by
              rw [BitVec.toNat_add, show ADDR_BGS_DIGS.toNat = 0x1240 from rfl,
                bv_ofNat_toNat_of_lt (by omega)]; omega
            rw [hmem9_4 _ (fun r hr => by simp [hashBufRange] at hr; rw [hr, htn]; omega)]
            exact hu4_digs i (by change i < 3; omega)
          have hcl := finishClimb u9 leafNd hro9 hsig9 hdigs9 hu9pc
            (by rw [hreg9_4 .x2 (by decide), hreg4 .x2 (by decide), hx2])
            (by rw [sp40_of_memEqOutside hsp'Hi hmem9_4 (by intro r hr; simp [hashBufRange] at hr; rw [hr]; omega), hu4_meta])
            (by rw [hreg9_8 .x8 (by decide), hu8eq, MachineState.getReg_setPC, hreg7_6 .x8 (by decide),
                    hreg6_4 .x8 (by decide), hreg4_3 .x8 (by decide), hu3_8])
            (by rw [hreg9_8 .x9 (by decide), hu8eq, MachineState.getReg_setPC, hreg7_6 .x9 (by decide),
                    hreg6_4 .x9 (by decide), hreg4_3 .x9 (by decide), hu3_9])
            (by rw [hreg9_8 .x18 (by decide), hu8eq, MachineState.getReg_setPC, hreg7_6 .x18 (by decide),
                    hreg6_4 .x18 (by decide), hreg4_3 .x18 (by decide), hu3_18])
            hu9_19
            (by rw [hreg9_8 .x10 (by decide), hu8eq, MachineState.getReg_setPC, hu7_10])
            (by rw [hreg9_8 .x11 (by decide), hu8eq, MachineState.getReg_setPC, hu7_11])
            (by rw [hreg9_8 .x12 (by decide), hu8eq, MachineState.getReg_setPC, hu7_12])
          have hmid : Steps image u7 3 3 u9 :=
            Steps.of_eq (hst28.trans hstD11) (by simp [gbvSymR11Dec.res]) (by simp [gbvSymR11Dec.res])
          refine (SimRun.prepend hmid hcl).conseq (by simp [bgsRoundL]; omega) ?_
          rintro t res _ ⟨c2, ⟨htpc, ht8, ht30, hcurT, hregT, hmemT, hst2, hcyc2, hblk2, hcal2⟩, rfl⟩ _
          refine ⟨htpc, ht8, ht30, hcurT,
            hreg9_4.trans hregT (fun _ h => h) (fun _ h => h),
            MemEqOutside.trans
              (fun a ha => hmem9_4 a (fun r hr => by
                simp only [hashBufRange, List.mem_singleton] at hr; rw [hr]; exact ha _ List.mem_cons_self))
              hmemT,
            ?_, ?_, ?_, ?_⟩
          all_goals
            simp only [ExecCost.add, bgsRoundBlocks, bgsRoundL, show (11 : Nat) ≠ 0 by decide, ↓reduceIte] at hblk11 hst2 hcyc2 hblk2 hcal2 ⊢
            dsimp only [d2] at hblk1 hcal1 hst1 hcyc1 ⊢
            omega)
        (by simp only [bgsRoundBlocks, show (11 : Nat) ≠ 0 by decide, ↓reduceIte]; dsimp only [d2]; omega)
    · -- Branch B (`ri < 11`): `bv_leaf_gl` (`[29..37]`) + 4 climb iters
      have hri11 : ri < 11 := by omega
      have hsh_ne2 : (BitVec.ofNat 64 (bgsSh ri) != 2#64) = true := by
        have : bgsSh ri = 0 ∨ bgsSh ri = 1 := by unfold bgsSh; split_ifs <;> omega
        rcases this with h | h <;> simp [h]
      have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 29) := by
        simp only [hu4, SymState.toState_pc, gbvSymRPostUcw.res, E.eval, CmpOp.eval, hu3_10, hsh_ne2, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hcur4 : CurAt u4 sp' childRoot :=
        curAt_of_memEqOutside hsp'Hi (hcurIn hri11) hmem4
          (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)
      have hsubLgl : CodeAt image (base + BitVec.ofNat 64 (4 * 29)) gbvRLglPre := by
        simpa [gbvRLglPre, sliceCode] using CodeAt.sub hcode 29 7 (by decide)
      have hstLgl := symRun_reloc gbvSymRLglPre gbvIndepRLglPre hsubLgl u4 hu4pc
        (by simp [Result.obligs, gbvSymRLglPre.res, Oblig.all])
      set u5 := gbvSymRLglPre.res.st.toState u4 _ with hu5
      have hu5pc : u5.pc = base + BitVec.ofNat 64 (4 * 36) := by
        simp only [hu5, SymState.toState_pc, gbvSymRLglPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hreg5_4 : RegsPreserved [.x9, .x10, .x11, .x12, .x19, .x29, .x30] u4 u5 :=
        SymState.regsPreserved gbvPresRLglPre u4 _
      have hmem5_4 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil gbvMemRLglPre u4 _
      have hf36 : fetch image u5 = some (.base (.JAL .x31 316#21)) := by
        rw [CodeAt.fetch_at hcode 36 0x13c00fef#32 gbv_insn_36 u5 hu5pc, decode_jal_36]
      have hst36 := Steps.of_jal_reg hf36
      set u6 := (u5.setReg .x31 (u5.pc + 4#64)).setPC (u5.pc + signExtend21 316#21) with hu6
      have hu6pc : u6.pc = base + BitVec.ofNat 64 (4 * 115) := by
        rw [hu6]; change u5.pc + signExtend21 316#21 = _; rw [hu5pc, BitVec.add_assoc]; rfl
      have hu6t6 : u6.getReg .x31 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 37) := by
        rw [hu6, jal_reg_getReg_eq u5 (by decide), hu5pc,
          show base + BitVec.ofNat 64 (4 * 36) + 4#64 = base + BitVec.ofNat 64 (4 * 37) by
            rw [BitVec.add_assoc]; rfl]
        exact bv_and_not1_of_mod4 (by rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by decide)]; omega)
      have hreg6_4 : RegsPreserved [.x9, .x10, .x11, .x12, .x19, .x29, .x30, .x31] u4 u6 :=
        (hreg5_4.mono (by decide)).trans
          ((show RegsPreserved [.x31] u5 u6 from fun r hr => by
            rw [hu6, jal_reg_getReg_ne u5 (fun h => hr (by subst h; simp))]).mono (by decide))
          (fun _ h => h) (fun _ h => h)
      have hmem6_4 : ∀ a, u6.getMem a = u4.getMem a := fun a => by rw [hu6, jal_reg_getMem, hmem5_4]
      have hsom := gbv_som_odd_spec hcode hhmm hhnc1 hhnm hbase4 hsp'8 hsp'Hi
        KIND_BGS_LEAF ri (2 * gd.leaf ri) 0 (bgsWord1 gd.posNat 0 (gd.owner ri)) true 0#129 childRoot
        (by decide) (by decide) (by omega) (by omega) (by decide) u6 hu6pc
        (by rw [hreg6_4 .x2 (by decide), hreg4 .x2 (by decide), hx2])
        ⟨(hmem6_4 _).trans hcur4.1, (hmem6_4 _).trans hcur4.2.1, (hmem6_4 _).trans hcur4.2.2⟩
        (by rw [hreg6_4 .x8 (by decide), hreg4_3 .x8 (by decide), hu3_8])
        (by
          rw [hu6, jal_reg_getReg_ne u5 (by decide)]
          simp only [hu5, SymState.toState_getReg, gbvSymRLglPre.res, RegFile.get, E.eval, BinOp.eval,
            hreg4_3 .x9 (by decide), hu3_9, show (1#64 : Word).toNat % 64 = 1 from rfl]
          rw [bv_shl_ofNat_eq (gd.leaf ri) 1 (by decide) (by omega)]
          exact congrArg (BitVec.ofNat 64) (by omega))
        (by rw [hreg6_4 .x18 (by decide), hreg4_3 .x18 (by decide), hu3_18])
        (by rw [hu6, jal_reg_getReg_ne u5 (by decide)]; simp [hu5, gbvSymRLglPre.res, RegFile.get, E.eval, BinOp.eval])
        (by rw [hu6, jal_reg_getReg_ne u5 (by decide)]; simp [hu5, gbvSymRLglPre.res, RegFile.get, E.eval, BinOp.eval, KIND_BGS_LEAF])
        (by rw [hu6, jal_reg_getReg_ne u5 (by decide)]; simp [hu5, gbvSymRLglPre.res, RegFile.get, E.eval, BinOp.eval])
        (by rw [hu6, jal_reg_getReg_ne u5 (by decide)]; simp [hu5, gbvSymRLglPre.res, RegFile.get, E.eval, BinOp.eval]; rfl)
        (by rw [hu6, jal_reg_getReg_ne u5 (by decide)]; simp [hu5, gbvSymRLglPre.res, RegFile.get, E.eval, BinOp.eval]; rfl)
        (by rw [hu6, jal_reg_getReg_ne u5 (by decide)]; simp [hu5, gbvSymRLglPre.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      simp only [show 2 * gd.leaf ri / 2 = gd.leaf ri by omega, ↓reduceIte] at hsom
      change SimRun image u6
        (do let ans ← hQuery (wireBgsLeafGL gd.posNat ri (gd.owner ri) (gd.leaf ri) childRoot)
            pure (chainNodeOf ans)) (36 + 19) _ at hsom
      have hpreLgl : Steps image u4 8 8 u6 :=
        Steps.of_eq (hstLgl.trans hst36) (by simp [gbvSymRLglPre.res]) (by simp [gbvSymRLglPre.res])
      have hcompGl : bgsVerifyRoundM gd p ri childRoot =
          (do let ans ← hQuery (wireBgsLeafGL gd.posNat ri (gd.owner ri) (gd.leaf ri) childRoot)
              pure (chainNodeOf ans)) >>= fun leafNd =>
            bgsVerifyOwnerClimbM gd.posNat ri (gd.owner ri) (bgsRoundL ri)
              (sliceChains p (bgsRoundEdgeOff ri) (bgsRoundL ri)) (gd.roundDigits ri)
              (bgsRoundL ri) 0 (gd.leaf ri) leafNd := by
        simp [bgsVerifyRoundM, h11, bind_assoc]
      rw [hcompGl]
      have hblkGl : 1 + ∑ j ∈ Finset.range (bgsRoundL ri),
          (bgsRoundCap ri (bgsRoundL ri - 1 - (0 + j)) +
            (gd.roundDigits ri).getD (bgsRoundL ri - 1 - (0 + j)) 0 + 1) = bgsRoundBlocks ri := by
        by_cases h0 : ri = 0
        · subst h0; simpa [bgsRoundBlocks] using bgs_round_blocks_0 gd
        · simpa [bgsRoundBlocks, h0, h11] using bgs_round_blocks_mid gd (by omega) (by omega)
      refine SimRun.bind_to (SimRun.prepend hpreLgl hsom)
        (k2 := (if ri = 0 then 584 else 583) + 19 * ∑ j ∈ Finset.range (bgsRoundL ri),
          (bgsRoundCap ri (bgsRoundL ri - 1 - (0 + j)) + (gd.roundDigits ri).getD (bgsRoundL ri - 1 - (0 + j)) 0 + 1))
        (fun u7 leafNd c1 hP1 _ => by
          obtain ⟨c1', ⟨hu7pc, hu7_9, hu7_10, hu7_11, hu7_12, _, hreg7_6, hmem7_6, hst1, hcyc1, hblk1, hcal1⟩, rfl⟩ := hP1
          rw [hu6t6] at hu7pc
          -- `[37]`: addi s3, zero, 3
          have hsubP : CodeAt image (base + BitVec.ofNat 64 (4 * 37)) gbvRLglPost := by
            simpa [gbvRLglPost, sliceCode] using CodeAt.sub hcode 37 1 (by decide)
          have hstP := symRun_reloc gbvSymRLglPost gbvIndepRLglPost hsubP u7 hu7pc
            (by simp [Result.obligs, gbvSymRLglPost.res, Oblig.all])
          set u8 := gbvSymRLglPost.res.st.toState u7 _ with hu8
          have hu8pc : u8.pc = base + BitVec.ofNat 64 (4 * 38) := by
            simp only [hu8, SymState.toState_pc, gbvSymRLglPost.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
          have hreg8_7 : RegsPreserved [.x19] u7 u8 := SymState.regsPreserved gbvPresRLglPost u7 _
          have hmem8_7 : ∀ a, u8.getMem a = u7.getMem a := SymState.memEq_of_nil gbvMemRLglPost u7 _
          have hreg8_4 : RegsPreserved gbvRoundClob u4 u8 :=
            ((hreg6_4.mono (by decide)).trans (hreg7_6.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
              (hreg8_7.mono (by decide)) (fun _ h => h) (fun _ h => h)
          have hmem8_4 : MemEqOutside [(0x1000, 0x1060), (sp'.toNat + 48, sp'.toNat + 72)] u4 u8 := fun a ha => by
            rw [hmem8_7 a, hmem7_6 a ha, hmem6_4 a]
          have hro8 : RodataAt u8 := hro4.of_memEqOutside hmem8_4
            (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> unfold RODATA_LO at hsp'Hi ⊢ <;> omega)
          have hsig8 : SigInMem u8 p := hsig4.of_memEqOutside hmem8_4
            (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)
            (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)
          have hdigs8 : ∀ i < bgsRoundL ri, u8.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * i)) =
              BitVec.ofNat 64 ((gd.roundDigits ri).getD i 0) := fun i hi => by
            have hL4 : bgsRoundL ri = 4 := by simp [bgsRoundL, h11]
            have htn : (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1240 + 8 * i := by
              rw [BitVec.toNat_add, show ADDR_BGS_DIGS.toNat = 0x1240 from rfl,
                bv_ofNat_toNat_of_lt (by omega)]; omega
            rw [hmem8_4 _ (fun r hr => by rw [htn]; simp at hr; rcases hr with rfl | rfl <;> omega)]
            exact hu4_digs i (lt_of_lt_of_le hi (bgsRoundL_le_shape_m ri))
          have hcl := finishClimb u8 leafNd hro8 hsig8 hdigs8 hu8pc
            (by rw [hreg8_4 .x2 (by decide), hreg4 .x2 (by decide), hx2])
            (by rw [sp40_of_memEqOutside hsp'Hi hmem8_4 (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega), hu4_meta])
            (by rw [hreg8_7 .x8 (by decide), hreg7_6 .x8 (by decide), hreg6_4 .x8 (by decide),
                    hreg4_3 .x8 (by decide), hu3_8])
            (by rw [hreg8_7 .x9 (by decide), hu7_9])
            (by rw [hreg8_7 .x18 (by decide), hreg7_6 .x18 (by decide), hreg6_4 .x18 (by decide),
                    hreg4_3 .x18 (by decide), hu3_18])
            (by simp [hu8, gbvSymRLglPost.res, RegFile.get, E.eval, BinOp.eval, bgsRoundL, h11])
            (by rw [hreg8_7 .x10 (by decide), hu7_10])
            (by rw [hreg8_7 .x11 (by decide), hu7_11])
            (by rw [hreg8_7 .x12 (by decide), hu7_12])
          have hmid : Steps image u7 1 1 u8 :=
            Steps.of_eq hstP (by simp [gbvSymRLglPost.res]) (by simp [gbvSymRLglPost.res])
          refine (SimRun.prepend hmid hcl).conseq (by simp [bgsRoundL, h11]; by_cases h0 : ri = 0 <;> simp [h0] <;> omega) ?_
          rintro t res _ ⟨c2, ⟨htpc, ht8, ht30, hcurT, hregT, hmemT, hst2, hcyc2, hblk2, hcal2⟩, rfl⟩ _
          refine ⟨htpc, ht8, ht30, hcurT,
            hreg8_4.trans hregT (fun _ h => h) (fun _ h => h),
            hmem8_4.trans hmemT, ?_, ?_, ?_, ?_⟩
          all_goals
            simp only [ExecCost.add, bgsRoundL, h11, ↓reduceIte] at hblkGl hst2 hcyc2 hblk2 hcal2 ⊢
            by_cases h0 : ri = 0
            · subst h0; simp only [show (0 : Nat) ≠ 11 by decide, ↓reduceIte] at hblkGl hst2 hcyc2 hblk2 hcal2 ⊢; omega
            · simp only [h0, h11, ↓reduceIte] at hblkGl hst2 hcyc2 hblk2 hcal2 ⊢; omega)
        (by
          rw [← hblkGl]
          by_cases h0 : ri = 0
          · subst h0; simp only [show (0 : Nat) ≠ 11 by decide, ↓reduceIte]; omega
          · simp only [h0, h11, ↓reduceIte]; omega)
  refine (SimRun.prepend hpre4 hbody).conseq
    (by
      unfold gbvRoundOvStep
      by_cases h11 : ri = 11
      · subst h11; simp only [show (11 : Nat) ≠ 0 by decide, ↓reduceIte] at hkucw_ub ⊢; omega
      · by_cases h0 : ri = 0
        · subst h0; simp only [h11, ↓reduceIte] at hkucw_ub ⊢; omega
        · simp only [h11, h0, ↓reduceIte] at hkucw_ub ⊢; omega) ?_
  rintro t res _ ⟨c, ⟨htpc, ht8, ht30, hcurT, hregT, hmemT, hstC, hcycC, hblkC, hcalC⟩, rfl⟩ _
  refine ⟨htpc, ht8, ht30, hcurT,
    hreg4.trans hregT (fun _ h => h) (fun _ h => h),
    fun a ha => by
      have ha1 := ha _ List.mem_cons_self
      have ha2 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have ha3 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      dsimp only at ha1 ha2 ha3
      rw [hmemT a (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> first | exact ha1 | omega),
          hmem4 a (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> first | exact ha2 | omega)],
    ?_, ?_, by simp only [ExecCost.add, Nat.zero_add, hblkC], by simp only [ExecCost.add, Nat.zero_add, hcalC]⟩
  · simp only [ExecCost.add, gbvRoundOvStep]
    by_cases h11 : ri = 11
    · subst h11; simp only [show (11 : Nat) ≠ 0 by decide, ↓reduceIte] at hkucw_ub hstC ⊢; omega
    · by_cases h0 : ri = 0
      · subst h0; simp only [h11, ↓reduceIte] at hkucw_ub hstC ⊢; omega
      · simp only [h11, h0, ↓reduceIte] at hkucw_ub hstC ⊢; omega
  · simp only [ExecCost.add, gbvRoundOvCyc, gbvRoundOvStep]
    by_cases h11 : ri = 11
    · subst h11; simp only [show (11 : Nat) ≠ 0 by decide, ↓reduceIte] at hkucw_ub hcycC ⊢; omega
    · by_cases h0 : ri = 0
      · subst h0; simp only [h11, ↓reduceIte] at hkucw_ub hcycC ⊢; omega
      · simp only [h11, h0, ↓reduceIte] at hkucw_ub hcycC ⊢; omega

/-! ============================================================================
    SECTION 2: 12-Round Loop Composition (`bgsVerifyRoundsM`)
    ============================================================================ -/

private def gbvRoundsOvStep : Nat → Nat
  | 0 => 0
  | r + 1 => gbvRoundOvStep r + gbvRoundsOvStep r

private def gbvRoundsOvCyc : Nat → Nat
  | 0 => 0
  | r + 1 => gbvRoundOvCyc r + gbvRoundsOvCyc r

private def gbvRoundsBlks : Nat → Nat
  | 0 => 0
  | r + 1 => bgsRoundBlocks r + gbvRoundsBlks r

private theorem gbvRoundsOvStep_12 : gbvRoundsOvStep 12 = 9355 := by decide
private theorem gbvRoundsOvCyc_12 : gbvRoundsOvCyc 12 = 9391 := by decide
private theorem gbvRoundsBlks_12 : gbvRoundsBlks 12 = 522 := by decide

private theorem gbv_rounds_loop_spec {image : Image} {base sp' : Word}
    (hcode : CodeAt image base CODE_golf_bgs_verify)
    (hucw : CodeAt image (base - 0xaf8#64) CODE_unrank_cw)
    (hrc : CodeAt image (base - 0xc58#64) CODE_run_chain)
    (hhmm : CodeAt image (base - 0xca8#64) CODE_hash_merge_m)
    (hhnc1 : CodeAt image (base - 0xd0c#64) CODE_hout_node_c1)
    (hhnm : CodeAt image (base - 0xcdc#64) CODE_hout_nodem)
    (hbase4 : base.toNat % 4 = 0)
    (hsp'8 : sp'.toNat % 8 = 0) (hsp'Lo : 0x50000 - 72 ≤ sp'.toNat) (hsp'Hi : sp'.toNat + 72 ≤ RODATA_LO)
    (gd : GoodDigest) (carryMsg : Nat) (p : ParsedSig) :
    ∀ rem (_hrem : rem < 12) (childRoot : Node) (s : MachineState),
      RodataAt s → SigInMem s p → DigestInMem s gd carryMsg →
      (rem < 11 → CurAt s sp' childRoot) →
      s.pc = base + BitVec.ofNat 64 (4 * 7) →
      s.getReg .x2 = sp' →
      s.getReg .x8 = BitVec.ofNat 64 rem →
      SimRun image s (bgsVerifyRoundsM gd p (rem + 1) childRoot)
        (gbvRoundsOvStep (rem + 1) + 19 * gbvRoundsBlks (rem + 1))
        (fun t res c =>
          t.pc = base + BitVec.ofNat 64 (4 * 57) ∧
          t.getReg .x30 = 0#64 ∧
          CurAt t sp' res ∧
          RegsPreserved gbvRoundClob s t ∧
          MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), (sp'.toNat + 40, sp'.toNat + 72)] s t ∧
          c.steps ≤ gbvRoundsOvStep (rem + 1) + 19 * gbvRoundsBlks (rem + 1) ∧
          c.cycles ≤ gbvRoundsOvCyc (rem + 1) + 151 * gbvRoundsBlks (rem + 1) ∧
          c.blocks = gbvRoundsBlks (rem + 1) ∧ c.calls = gbvRoundsBlks (rem + 1)) := by
  intro rem; induction rem with
  | zero =>
    intro _ childRoot s hro hsig hd hcurIn hpc hx2 hx8
    have hstep := gbv_round_iter_spec hcode hucw hrc hhmm hhnc1 hhnm hbase4 hsp'8 hsp'Lo hsp'Hi
      gd carryMsg p 0 childRoot (by decide) s hro hsig hd hcurIn hpc hx2 hx8
    have hcomp : bgsVerifyRoundsM gd p 1 childRoot = bgsVerifyRoundM gd p 0 childRoot := by
      simp [bgsVerifyRoundsM]
    rw [hcomp]
    refine hstep.conseq (by decide) ?_
    rintro t res c ⟨htpc, _, ht30, hcurT, hreg, hmem, hst, hcyc, hblk, hcal⟩ _
    simp only [show ¬(0 < 0) by decide, ↓reduceIte] at htpc
    refine ⟨htpc, ht30 rfl, hcurT, hreg, hmem, ?_, ?_, ?_, ?_⟩
    all_goals (simp only [gbvRoundsOvStep, gbvRoundsOvCyc, gbvRoundsBlks, gbvRoundOvStep,
      gbvRoundOvCyc, bgsRoundBlocks] at *; omega)
  | succ rem ih =>
    intro hrem childRoot s hro hsig hd hcurIn hpc hx2 hx8
    have hstep := gbv_round_iter_spec hcode hucw hrc hhmm hhnc1 hhnm hbase4 hsp'8 hsp'Lo hsp'Hi
      gd carryMsg p (rem + 1) childRoot hrem s hro hsig hd hcurIn hpc hx2 hx8
    rw [bgsVerifyRoundsM]
    refine SimRun.bind_to hstep
      (k2 := gbvRoundsOvStep (rem + 1) + 19 * gbvRoundsBlks (rem + 1))
      (fun u nxt c1 hP1 _ => by
        obtain ⟨hupc, hu8, _, hcurU, hreg1, hmem1, hst1, hcyc1, hblk1, hcal1⟩ := hP1
        have hpos : 0 < rem + 1 := Nat.succ_pos rem
        rw [if_pos hpos] at hupc
        have hu8' : u.getReg .x8 = BitVec.ofNat 64 rem := by
          have := hu8 hpos; rwa [Nat.add_sub_cancel] at this
        have hroU : RodataAt u := hro.of_memEqOutside hmem1
          (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> unfold RODATA_LO at hsp'Hi ⊢ <;> omega)
        have hsigU : SigInMem u p := hsig.of_memEqOutside hmem1
          (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> omega)
          (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> omega)
        have hdU : DigestInMem u gd carryMsg := hd.of_memEqOutside hmem1
          (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> omega)
        have htail := ih (by omega) nxt u hroU hsigU hdU (fun _ => hcurU) hupc
          (by rw [hreg1 .x2 (by decide), hx2]) hu8'
        refine htail.conseq le_rfl ?_
        rintro t res c2 ⟨htpc, ht30, hcurT, hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩ _
        have hovS : gbvRoundsOvStep (rem + 1 + 1) = gbvRoundOvStep (rem + 1) + gbvRoundsOvStep (rem + 1) := rfl
        have hovC : gbvRoundsOvCyc (rem + 1 + 1) = gbvRoundOvCyc (rem + 1) + gbvRoundsOvCyc (rem + 1) := rfl
        have hbl : gbvRoundsBlks (rem + 1 + 1) = bgsRoundBlocks (rem + 1) + gbvRoundsBlks (rem + 1) := rfl
        refine ⟨htpc, ht30, hcurT,
          hreg1.trans hreg2 (fun _ h => h) (fun _ h => h), hmem1.trans hmem2, ?_, ?_, ?_, ?_⟩
        all_goals (simp only [ExecCost.add]; clear * - hovS hovC hbl hst1 hst2 hcyc1 hcyc2 hblk1 hblk2 hcal1 hcal2; omega))
      (by
        have hovS : gbvRoundsOvStep (rem + 1 + 1) = gbvRoundOvStep (rem + 1) + gbvRoundsOvStep (rem + 1) := rfl
        have hbl : gbvRoundsBlks (rem + 1 + 1) = bgsRoundBlocks (rem + 1) + gbvRoundsBlks (rem + 1) := rfl
        omega)

/-! ============================================================================
    SECTION 3: Merkle Init, 3-Level Merkle Loop & Top-Pair (`[57..78]`)
    ============================================================================ -/

private def gbvMkInit : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 57 6
shrincs_block gbvSymMkInit := symRun {} gbvMkInit 0x1000#64 12
private theorem gbvIndepMkInit : allPcIndep gbvMkInit = true := rfl
private theorem gbvMemMkInit : gbvSymMkInit.res.st.mem = [] := rfl
private theorem gbvPresMkInit :
    regFilePreserved [.x5, .x8, .x9, .x18, .x19, .x29] gbvSymMkInit.res.st.regs = true := rfl

private def gbvMkBody : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 63 7
shrincs_block gbvSymMkBody := symRun {} gbvMkBody 0x1000#64 14
private theorem gbvIndepMkBody : allPcIndep gbvMkBody = true := rfl
private theorem gbvMemMkBody : gbvSymMkBody.res.st.mem = [] := rfl
private theorem gbvPresMkBody :
    regFilePreserved [.x5, .x10, .x11, .x12, .x29] gbvSymMkBody.res.st.regs = true := rfl

private def gbvMkNext : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 71 2
shrincs_block gbvSymMkNext := symRun {} gbvMkNext 0x1000#64 6
private theorem gbvIndepMkNext : allPcIndep gbvMkNext = true := rfl
private theorem gbvMemMkNext : gbvSymMkNext.res.st.mem = [] := rfl
private theorem gbvPresMkNext : regFilePreserved [.x19] gbvSymMkNext.res.st.regs = true := rfl

private def gbvTopMv : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 73 6
shrincs_block gbvSymTopMv := symRun {} gbvTopMv 0x1000#64 12
private theorem gbvIndepTopMv : allPcIndep gbvTopMv = true := rfl
private theorem gbvMemTopMv : gbvSymTopMv.res.st.mem = [] := rfl
private theorem gbvPresTopMv :
    regFilePreserved [.x10, .x11, .x12, .x13, .x14, .x15] gbvSymTopMv.res.st.regs = true := rfl

private theorem decode_jal_70 :
    decodeInstruction 0x09000fef#32 = some (.base (.JAL .x31 144#21)) := rfl

private theorem bgsWord1_zero (pos : Nat) (hpos : pos < 2 ^ 40) : bgsWord1 pos 0 0 = pos := by
  unfold bgsWord1; rw [Nat.mod_eq_of_lt hpos]; simp

private theorem valid8_merkle_golf (k off : Nat) (hk : k < 4) (hoff : off ≤ 16) (h8 : off % 8 = 0) :
    accessValid (((BitVec.ofNat 64 k + 390#64) <<< 5) + BitVec.ofNat 64 off) 8 = true := by
  rw [addr_merkle_golf k hk]
  have htn : (ADDR_NARR + BitVec.ofNat 64 (32 * (134 + k)) + BitVec.ofNat 64 off).toNat =
      0x2000 + 32 * (134 + k) + off := by
    rw [BitVec.toNat_add, BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  exact accessValid_of_nat _ 8 (by rw [htn]; unfold MEMORY_BYTES; omega) (by rw [htn]; omega)

private def gbvMkIterClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19, .x29, .x31]

/-- One hashed iteration (`k < 3`) of `bv_mk_loop` (`[63..72]`). -/
private theorem gbv_mk_hash_iter_spec {image : Image} {base sp' : Word}
    (hcode : CodeAt image base CODE_golf_bgs_verify)
    (hhmm : CodeAt image (base - 0xca8#64) CODE_hash_merge_m)
    (hhnc1 : CodeAt image (base - 0xd0c#64) CODE_hout_node_c1)
    (hhnm : CodeAt image (base - 0xcdc#64) CODE_hout_nodem)
    (hbase4 : base.toNat % 4 = 0)
    (hsp'8 : sp'.toNat % 8 = 0) (hsp'Hi : sp'.toNat + 72 ≤ RODATA_LO)
    (pos : Nat) (hpos : pos < 2 ^ 40) (p : ParsedSig) (k idx : Nat) (cur : Node)
    (hk : k < 3) (hidx : idx < 16) (s : MachineState) (hsig : SigInMem s p)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 63))
    (hx2 : s.getReg .x2 = sp') (hcur : CurAt s sp' cur)
    (hx8 : s.getReg .x8 = 0#64)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 idx)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 pos)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 k)
    (hx29 : s.getReg .x29 = 1536#64)
    (hx30 : s.getReg .x30 = 0#64) :
    let sib := p.merkle ⟨k, by unfold N_MERKLE_UNCARRY; omega⟩
    let left := if idx % 2 = 0 then cur else sib
    let right := if idx % 2 = 0 then sib else cur
    SimRun image s
      (do let ans ← hQuery (wireBgsMerkle pos k (idx / 2) left right); pure (merkleNodeOf ans))
      69
      (fun t nxt c =>
        t.pc = base + BitVec.ofNat 64 (4 * 63) ∧
        t.getReg .x9 = BitVec.ofNat 64 (idx / 2) ∧
        t.getReg .x19 = BitVec.ofNat 64 (k + 1) ∧
        t.getReg .x29 = 1536#64 ∧
        t.getReg .x30 = 0#64 ∧
        CurAt t sp' nxt ∧
        RegsPreserved gbvMkIterClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (sp'.toNat + 48, sp'.toNat + 72)] s t ∧
        c.steps ≤ 69 ∧ c.cycles ≤ 204 ∧ c.blocks = 1 ∧ c.calls = 1) := by
  intro sib left right
  have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 63)) gbvMkBody := by
    simpa [gbvMkBody, sliceCode] using CodeAt.sub hcode 63 7 (by decide)
  have hstB := symRun_reloc gbvSymMkBody gbvIndepMkBody hsubB s hpc
    (by
      simp only [Result.obligs, gbvSymMkBody.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        BinOp.eval, hx19, BitVec.add_zero, show (5#64 : Word).toNat % 64 = 5 from rfl,
        show accessValid ((BitVec.ofNat 64 k + 390#64) <<< 5) 8 = true by
          simpa using valid8_merkle_golf k 0 (by omega) (by decide) (by decide),
        valid8_merkle_golf k 8 (by omega) (by decide) (by decide),
        valid8_merkle_golf k 16 (by omega) (by decide) (by decide), and_self])
  set u1 := gbvSymMkBody.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 70) := by
    simp only [hu1, SymState.toState_pc, gbvSymMkBody.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg1 : RegsPreserved [.x5, .x10, .x11, .x12, .x29] s u1 := SymState.regsPreserved gbvPresMkBody s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil gbvMemMkBody s _
  have hu1_29 : u1.getReg .x29 = 1536#64 := by
    simp only [hu1, SymState.toState_getReg, gbvSymMkBody.res, RegFile.get, E.eval, BinOp.eval,
      hx19, hx29, show (1 : Word) = 1#64 from rfl, show (0 : Word) = 0#64 from rfl]
    rw [bv_ult3_mul_1536 k (by omega), if_pos hk]
  have hmk_node := hsig.merkle ⟨k, by unfold N_MERKLE_UNCARRY; omega⟩
  have hf70 : fetch image u1 = some (.base (.JAL .x31 144#21)) := by
    rw [CodeAt.fetch_at hcode 70 0x09000fef#32 gbv_insn_70 u1 hu1pc, decode_jal_70]
  have hst70 := Steps.of_jal_reg hf70
  set u2 := (u1.setReg .x31 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 144#21) with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 106) := by
    rw [hu2]; change u1.pc + signExtend21 144#21 = _; rw [hu1pc, BitVec.add_assoc]; rfl
  have hu2t6 : u2.getReg .x31 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 71) := by
    rw [hu2, jal_reg_getReg_eq u1 (by decide), hu1pc,
      show base + BitVec.ofNat 64 (4 * 70) + 4#64 = base + BitVec.ofNat 64 (4 * 71) by
        rw [BitVec.add_assoc]; rfl]
    exact bv_and_not1_of_mod4 (by rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by decide)]; omega)
  have hreg2 : RegsPreserved [.x5, .x10, .x11, .x12, .x29, .x31] s u2 :=
    (hreg1.mono (by decide)).trans
      ((show RegsPreserved [.x31] u1 u2 from fun r hr => by
        rw [hu2, jal_reg_getReg_ne u1 (fun h => hr (by subst h; simp))]).mono (by decide))
      (fun _ h => h) (fun _ h => h)
  have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [hu2, jal_reg_getMem, hmem1]
  have hsom := gbv_sub_order_merge_spec hcode hhmm hhnc1 hhnm hbase4 hsp'8 hsp'Hi
    KIND_BGS_MERKLE 0 idx k pos false sib cur (by decide) (by decide) (by decide) (by omega) (by omega)
    u2 hu2pc
    (by rw [hreg2 .x2 (by decide), hx2])
    ⟨(hmem2 _).trans hcur.1, (hmem2 _).trans hcur.2.1, (hmem2 _).trans hcur.2.2⟩
    (by rw [hreg2 .x8 (by decide), hx8]) (by rw [hreg2 .x9 (by decide), hx9])
    (by rw [hreg2 .x18 (by decide), hx18]) (by rw [hreg2 .x19 (by decide), hx19])
    (by rw [hu2, jal_reg_getReg_ne u1 (by decide), hu1_29]; rfl)
    (by rw [hreg2 .x30 (by decide), hx30]; rfl)
    (by
      rw [hu2, jal_reg_getReg_ne u1 (by decide)]
      simp only [hu1, SymState.toState_getReg, gbvSymMkBody.res, RegFile.get, E.eval, BinOp.eval,
        Addr.eval, hx19, BitVec.add_zero, show (5#64 : Word).toNat % 64 = 5 from rfl,
        addr_merkle_golf k (by omega)]
      exact hmk_node.1)
    (by
      rw [hu2, jal_reg_getReg_ne u1 (by decide)]
      simp only [hu1, SymState.toState_getReg, gbvSymMkBody.res, RegFile.get, E.eval, BinOp.eval,
        Addr.eval, hx19, show (5#64 : Word).toNat % 64 = 5 from rfl,
        addr_merkle_golf k (by omega)]
      exact hmk_node.2.1)
    (by
      rw [hu2, jal_reg_getReg_ne u1 (by decide)]
      simp only [hu1, SymState.toState_getReg, gbvSymMkBody.res, RegFile.get, E.eval, BinOp.eval,
        Addr.eval, hx19, show (5#64 : Word).toNat % 64 = 5 from rfl,
        addr_merkle_golf k (by omega)]
      exact hmk_node.2.2)
  have hpre : Steps image s 8 11 u2 :=
    Steps.of_eq (hstB.trans hst70) (by simp [gbvSymMkBody.res]) (by simp [gbvSymMkBody.res])
  have hcomp : (do let ans ← hQuery (wireBgsMerkle pos k (idx / 2) left right); pure (merkleNodeOf ans)) =
      ((do let ans ← hQuery (wireCircuit 1 le_rfl KIND_BGS_MERKLE 0 pos (idx / 2) k 0 [left, right])
           pure (if false then chainNodeOf ans else merkleNodeOf ans)) >>= pure) := by
    rw [bind_pure]; simp [wireBgsMerkle, bgsWord1_zero pos hpos]
  rw [hcomp]
  refine SimRun.bind_to (SimRun.prepend hpre hsom) (k2 := 2)
    (fun u3 nxt c1 hP1 _ => by
      obtain ⟨c1', ⟨hu3pc, hu3_9, _, _, _, hcur3, hreg3_2, hmem3_2, hst1, hcyc1, hblk1, hcal1⟩, rfl⟩ := hP1
      rw [hu2t6] at hu3pc
      have hu3_29 : u3.getReg .x29 = 1536#64 := by
        rw [hreg3_2 .x29 (by decide), hu2, jal_reg_getReg_ne u1 (by decide), hu1_29]
      have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 71)) gbvMkNext := by
        simpa [gbvMkNext, sliceCode] using CodeAt.sub hcode 71 2 (by decide)
      have hstN := symRun_reloc gbvSymMkNext gbvIndepMkNext hsubN u3 hu3pc
        (by simp [Result.obligs, gbvSymMkNext.res, Oblig.all])
      set t := gbvSymMkNext.res.st.toState u3 _ with ht
      have hregT : RegsPreserved [.x19] u3 t := SymState.regsPreserved gbvPresMkNext u3 _
      have hmemT : ∀ a, t.getMem a = u3.getMem a := SymState.memEq_of_nil gbvMemMkNext u3 _
      have hstN2 : Steps image u3 2 2 t :=
        Steps.of_eq hstN (by simp [gbvSymMkNext.res]) (by simp [gbvSymMkNext.res])
      refine (SimRun.of_steps_val nxt hstN2).conseq le_rfl ?_
      rintro t' nxt' c2 ⟨rfl, rfl, rfl⟩ _
      refine ⟨by simp only [ht, SymState.toState_pc, gbvSymMkNext.res, E.eval, CmpOp.eval, hu3_29,
                  show (1536#64 != 0#64) = true by decide, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl,
        by rw [hregT .x9 (by decide), hu3_9],
        by simp only [ht, SymState.toState_getReg, gbvSymMkNext.res, RegFile.get, E.eval, BinOp.eval,
            hreg3_2 .x19 (by decide), hreg2 .x19 (by decide), hx19,
            show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
        by rw [hregT .x29 (by decide), hu3_29],
        by rw [hregT .x30 (by decide), hreg3_2 .x30 (by decide), hreg2 .x30 (by decide), hx30],
        ⟨(hmemT _).trans hcur3.1, (hmemT _).trans hcur3.2.1, (hmemT _).trans hcur3.2.2⟩,
        ((hreg2.mono (by decide)).trans (hreg3_2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregT.mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a ha => (hmemT a).trans ((hmem3_2 a ha).trans (hmem2 a)),
        by simp only [ExecCost.add, Bool.false_eq_true, ↓reduceIte] at hst1 ⊢; omega,
        by simp only [ExecCost.add, Bool.false_eq_true, ↓reduceIte] at hcyc1 ⊢; omega,
        by simp only [ExecCost.add, hblk1, Nat.zero_add, Nat.add_zero],
        by simp only [ExecCost.add, hcal1, Nat.zero_add, Nat.add_zero]⟩)
    (by decide)

/-- Top-pair iteration (`k = 3`, `[63..78]`): loads `p.merkle ⟨3, _⟩`, zeros `t4`,
orders `(cur, sib)` via `gbv_sub_order_pair_spec`, exits loop, moves `a2..a7 → a0..a5`. -/
private theorem gbv_mk_top_spec {image : Image} {base sp' : Word}
    (hcode : CodeAt image base CODE_golf_bgs_verify)
    (hbase4 : base.toNat % 4 = 0)
    (hsp'8 : sp'.toNat % 8 = 0) (hsp'Hi : sp'.toNat + 72 ≤ RODATA_LO)
    (p : ParsedSig) (idx : Nat) (cur : Node) (hidx : idx < 16)
    (s : MachineState) (hsig : SigInMem s p)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 63))
    (hx2 : s.getReg .x2 = sp') (hcur : CurAt s sp' cur)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 idx)
    (hx19 : s.getReg .x19 = 3#64)
    (hx29 : s.getReg .x29 = 1536#64) :
    let topSib := p.merkle ⟨3, by decide⟩
    let resPair : Node × Node := if idx % 2 = 0 then (cur, topSib) else (topSib, cur)
    ∃ (t : MachineState) (k : Nat),
      k ≤ 27 ∧ Steps image s k (k + 3) t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 79) ∧
      t.getReg .x10 = nodeLo0 resPair.1 ∧ t.getReg .x11 = nodeLo1 resPair.1 ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit resPair.1) ∧
      t.getReg .x13 = nodeLo0 resPair.2 ∧ t.getReg .x14 = nodeLo1 resPair.2 ∧
      t.getReg .x15 = BitVec.ofNat 64 (nodeHiBit resPair.2) ∧
      RegsPreserved gbvRoundClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro topSib resPair
  have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 63)) gbvMkBody := by
    simpa [gbvMkBody, sliceCode] using CodeAt.sub hcode 63 7 (by decide)
  have hstB := symRun_reloc gbvSymMkBody gbvIndepMkBody hsubB s hpc
    (by
      simp only [Result.obligs, gbvSymMkBody.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        BinOp.eval, hx19, BitVec.add_zero, show (5#64 : Word).toNat % 64 = 5 from rfl,
        show accessValid ((3#64 + 390#64) <<< 5) 8 = true by decide,
        show accessValid (((3#64 + 390#64) <<< 5) + 8#64) 8 = true by decide,
        show accessValid (((3#64 + 390#64) <<< 5) + 16#64) 8 = true by decide, and_self])
  set u1 := gbvSymMkBody.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 70) := by
    simp only [hu1, SymState.toState_pc, gbvSymMkBody.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg1 : RegsPreserved [.x5, .x10, .x11, .x12, .x29] s u1 := SymState.regsPreserved gbvPresMkBody s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil gbvMemMkBody s _
  have hu1_29 : u1.getReg .x29 = 0#64 := by
    simp only [hu1, SymState.toState_getReg, gbvSymMkBody.res, RegFile.get, E.eval, BinOp.eval,
      hx19, hx29]; decide
  have hmk3 := hsig.merkle ⟨3, by decide⟩
  have hf70 : fetch image u1 = some (.base (.JAL .x31 144#21)) := by
    rw [CodeAt.fetch_at hcode 70 0x09000fef#32 gbv_insn_70 u1 hu1pc, decode_jal_70]
  have hst70 := Steps.of_jal_reg hf70
  set u2 := (u1.setReg .x31 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 144#21) with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 106) := by
    rw [hu2]; change u1.pc + signExtend21 144#21 = _; rw [hu1pc, BitVec.add_assoc]; rfl
  have hu2t6 : u2.getReg .x31 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 71) := by
    rw [hu2, jal_reg_getReg_eq u1 (by decide), hu1pc,
      show base + BitVec.ofNat 64 (4 * 70) + 4#64 = base + BitVec.ofNat 64 (4 * 71) by
        rw [BitVec.add_assoc]; rfl]
    exact bv_and_not1_of_mod4 (by rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by decide)]; omega)
  have hreg2 : RegsPreserved [.x5, .x10, .x11, .x12, .x29, .x31] s u2 :=
    (hreg1.mono (by decide)).trans
      ((show RegsPreserved [.x31] u1 u2 from fun r hr => by
        rw [hu2, jal_reg_getReg_ne u1 (fun h => hr (by subst h; simp))]).mono (by decide))
      (fun _ h => h) (fun _ h => h)
  have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [hu2, jal_reg_getMem, hmem1]
  obtain ⟨u3, kp, hkp, hstP, hu3pc, hu3_12, hu3_13, hu3_14, hu3_15, hu3_16, hu3_17, hreg3_2, hmem3_2⟩ :=
    gbv_sub_order_pair_spec hcode hsp'8 hsp'Hi idx (by omega) topSib cur u2 hu2pc
      (by rw [hreg2 .x2 (by decide), hx2])
      ⟨(hmem2 _).trans hcur.1, (hmem2 _).trans hcur.2.1, (hmem2 _).trans hcur.2.2⟩
      (by rw [hreg2 .x9 (by decide), hx9])
      (by rw [hu2, jal_reg_getReg_ne u1 (by decide), hu1_29])
      (by rw [hu2, jal_reg_getReg_ne u1 (by decide)]
          simp only [hu1, SymState.toState_getReg, gbvSymMkBody.res, RegFile.get, E.eval, BinOp.eval,
            Addr.eval, hx19, BitVec.add_zero, show (5#64 : Word).toNat % 64 = 5 from rfl,
            show ((3#64 + 390#64) <<< 5 : Word) = ADDR_NARR + BitVec.ofNat 64 (32 * (134 + 3)) by decide]
          exact hmk3.1)
      (by rw [hu2, jal_reg_getReg_ne u1 (by decide)]
          simp only [hu1, SymState.toState_getReg, gbvSymMkBody.res, RegFile.get, E.eval, BinOp.eval,
            Addr.eval, hx19, show (5#64 : Word).toNat % 64 = 5 from rfl,
            show ((3#64 + 390#64) <<< 5 : Word) = ADDR_NARR + BitVec.ofNat 64 (32 * (134 + 3)) by decide]
          exact hmk3.2.1)
      (by rw [hu2, jal_reg_getReg_ne u1 (by decide)]
          simp only [hu1, SymState.toState_getReg, gbvSymMkBody.res, RegFile.get, E.eval, BinOp.eval,
            Addr.eval, hx19, show (5#64 : Word).toNat % 64 = 5 from rfl,
            show ((3#64 + 390#64) <<< 5 : Word) = ADDR_NARR + BitVec.ofNat 64 (32 * (134 + 3)) by decide]
          exact hmk3.2.2)
  rw [hu2t6] at hu3pc
  -- `[71..72]`: addi s3, s3, 1; bne t4, zero, -> 63 (not taken since t4 = 0)
  have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 71)) gbvMkNext := by
    simpa [gbvMkNext, sliceCode] using CodeAt.sub hcode 71 2 (by decide)
  have hstN := symRun_reloc gbvSymMkNext gbvIndepMkNext hsubN u3 hu3pc
    (by simp [Result.obligs, gbvSymMkNext.res, Oblig.all])
  set u4 := gbvSymMkNext.res.st.toState u3 _ with hu4
  have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 73) := by
    have hu3_29 : u3.getReg .x29 = 0#64 := by
      rw [hreg3_2 .x29 (by decide), hu2, jal_reg_getReg_ne u1 (by decide), hu1_29]
    simp only [hu4, SymState.toState_pc, gbvSymMkNext.res, E.eval, CmpOp.eval, hu3_29,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_off base _ _ _ rfl
  have hreg4_3 : RegsPreserved [.x19] u3 u4 := SymState.regsPreserved gbvPresMkNext u3 _
  have hmem4_3 : ∀ a, u4.getMem a = s.getMem a := fun a => by
    rw [SymState.memEq_of_nil gbvMemMkNext u3 _ a, hmem3_2 a, hmem2 a]
  -- `[73..78]`: mv a0..a5, a2..a7
  have hsubM : CodeAt image (base + BitVec.ofNat 64 (4 * 73)) gbvTopMv := by
    simpa [gbvTopMv, sliceCode] using CodeAt.sub hcode 73 6 (by decide)
  have hstM := symRun_reloc gbvSymTopMv gbvIndepTopMv hsubM u4 hu4pc
    (by simp [Result.obligs, gbvSymTopMv.res, Oblig.all])
  set t := gbvSymTopMv.res.st.toState u4 _ with ht
  have hregT_4 : RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15] u4 t :=
    SymState.regsPreserved gbvPresTopMv u4 _
  have hleft_eq : (if idx % 2 = 0 then cur else topSib) = resPair.1 := by
    dsimp only [resPair]; split_ifs <;> rfl
  have hright_eq : (if idx % 2 = 0 then topSib else cur) = resPair.2 := by
    dsimp only [resPair]; split_ifs <;> rfl
  refine ⟨t, kp + 16, by omega,
    Steps.of_eq (hstB.trans (hst70.trans (hstP.trans (hstN.trans hstM))))
      (by simp [gbvSymMkBody.res, gbvSymMkNext.res, gbvSymTopMv.res]; omega)
      (by simp [gbvSymMkBody.res, gbvSymMkNext.res, gbvSymTopMv.res]; omega),
    by simp only [ht, SymState.toState_pc, gbvSymTopMv.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
    by simp [ht, gbvSymTopMv.res, RegFile.get, E.eval, BinOp.eval, hreg4_3 .x12 (by decide), hu3_12, hleft_eq],
    by simp [ht, gbvSymTopMv.res, RegFile.get, E.eval, BinOp.eval, hreg4_3 .x13 (by decide), hu3_13, hleft_eq],
    by simp [ht, gbvSymTopMv.res, RegFile.get, E.eval, BinOp.eval, hreg4_3 .x14 (by decide), hu3_14, hleft_eq],
    by simp [ht, gbvSymTopMv.res, RegFile.get, E.eval, BinOp.eval, hreg4_3 .x15 (by decide), hu3_15, hright_eq],
    by simp [ht, gbvSymTopMv.res, RegFile.get, E.eval, BinOp.eval, hreg4_3 .x16 (by decide), hu3_16, hright_eq],
    by simp [ht, gbvSymTopMv.res, RegFile.get, E.eval, BinOp.eval, hreg4_3 .x17 (by decide), hu3_17, hright_eq],
    (((hreg2.mono (by decide)).trans (hreg3_2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hreg4_3.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregT_4.mono (by decide)) (fun _ h => h) (fun _ h => h),
    fun a => (SymState.memEq_of_nil gbvMemTopMv u4 _ a).trans (hmem4_3 a)⟩

/-! ============================================================================
    SECTION 4: Prologue (`[0..6]`), Epilogue (`[79..85]`), and `golfBgsVerify_spec`
    ============================================================================ -/

private def gbvSave : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 0 7
shrincs_block gbvSymSave := symRun {} gbvSave 0x1000#64 12
private theorem gbvIndepSave : allPcIndep gbvSave = true := rfl
private theorem gbvPresSave : regFilePreserved [.x2, .x8] gbvSymSave.res.st.regs = true := rfl

private def gbvRestore : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 79 6
shrincs_block gbvSymRestore := symRun {} gbvRestore 0x1000#64 12
private theorem gbvIndepRestore : allPcIndep gbvRestore = true := rfl
private theorem gbvMemRestore : gbvSymRestore.res.st.mem = [] := rfl
private theorem gbvPresRestore :
    regFilePreserved [.x1, .x2, .x8, .x9, .x18, .x19] gbvSymRestore.res.st.regs = true := rfl

private theorem gbv_save_spec {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_golf_bgs_verify)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = base) (hx2 : s.getReg .x2 = sp) :
    let sp' := BitVec.ofNat 64 (sp.toNat - 72)
    ∃ u1 : MachineState,
      Steps image s 7 7 u1 ∧
      u1.pc = base + BitVec.ofNat 64 (4 * 7) ∧
      u1.getReg .x2 = sp' ∧
      u1.getReg .x8 = 11#64 ∧
      RegsPreserved [.x2, .x8] s u1 ∧
      SavedSlots72 s u1 sp' ∧
      MemEqOutside [(sp.toNat - 72, sp.toNat - 32)] s u1 := by
  intro sp'
  have hsp'_toNat : sp'.toNat = sp.toNat - 72 := bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspHi; omega)
  have hsp'8 : sp'.toNat % 8 = 0 := by rw [hsp'_toNat]; omega
  have hsp'Hi : sp'.toNat + 72 ≤ RODATA_LO := by rw [hsp'_toNat]; omega
  have hsp_neg : ∀ k < 5, sp + BitVec.ofNat 64 (2 ^ 64 - (72 - 8 * k)) = sp' + BitVec.ofNat 64 (8 * k) := fun k hk =>
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, sp_off_toNat hsp'Hi (by omega), hsp'_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hneg0 : sp + 18446744073709551544#64 = sp' := by simpa using hsp_neg 0 (by decide)
  have hneg1 : sp + 18446744073709551552#64 = sp' + 8#64 := hsp_neg 1 (by decide)
  have hneg2 : sp + 18446744073709551560#64 = sp' + 16#64 := hsp_neg 2 (by decide)
  have hneg3 : sp + 18446744073709551568#64 = sp' + 24#64 := hsp_neg 3 (by decide)
  have hneg4 : sp + 18446744073709551576#64 = sp' + 32#64 := hsp_neg 4 (by decide)
  have hsub : CodeAt image base gbvSave := by simpa [gbvSave, sliceCode] using CodeAt.sub hcode 0 7 (by decide)
  have hst := symRun_reloc gbvSymSave gbvIndepSave hsub s hpc
    (by simp only [Result.obligs, gbvSymSave.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hx2, hneg0, hneg1, hneg2, hneg3, hneg4,
          show accessValid sp' 8 = true by simpa using sp_off_valid8 hsp'8 hsp'Hi (off := 0) (by decide) (by decide),
          sp_off_valid8 hsp'8 hsp'Hi (off := 8) (by decide) (by decide),
          sp_off_valid8 hsp'8 hsp'Hi (off := 16) (by decide) (by decide),
          sp_off_valid8 hsp'8 hsp'Hi (off := 24) (by decide) (by decide),
          sp_off_valid8 hsp'8 hsp'Hi (off := 32) (by decide) (by decide), and_self])
  set u1 := gbvSymSave.res.st.toState s _ with hu1
  have hne : ∀ a b : Nat, a < 40 → b < 40 → a ≠ b →
      sp' + BitVec.ofNat 64 a ≠ sp' + BitVec.ofNat 64 b := fun a b ha hb hab heq => by
    have := congrArg BitVec.toNat heq
    rw [sp_off_toNat hsp'Hi (by omega), sp_off_toNat hsp'Hi (by omega)] at this; omega
  have hne0 : ∀ b : Nat, 0 < b → b < 40 → sp' ≠ sp' + BitVec.ofNat 64 b := fun b hb1 hb2 => by
    simpa using hne 0 b (by decide) hb2 (by omega)
  refine ⟨u1, Steps.of_eq hst (by simp [gbvSymSave.res]) (by simp [gbvSymSave.res]),
    by simp only [hu1, SymState.toState_pc, gbvSymSave.res, E.eval]; exact bv_reloc_eq base _ _ rfl,
    by simp [hu1, gbvSymSave.res, RegFile.get, E.eval, BinOp.eval, hx2, hneg0],
    by simp [hu1, gbvSymSave.res, RegFile.get, E.eval, BinOp.eval],
    SymState.regsPreserved gbvPresSave s _, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [hu1, SymState.toState_getMem, gbvSymSave.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4,
        hne0 32 (by decide) (by decide), hne0 24 (by decide) (by decide),
        hne0 16 (by decide) (by decide), hne0 8 (by decide) (by decide), ↓reduceIte]
    · simp only [hu1, SymState.toState_getMem, gbvSymSave.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4,
        hne 8 32 (by decide) (by decide) (by decide), hne 8 24 (by decide) (by decide) (by decide),
        hne 8 16 (by decide) (by decide) (by decide), ↓reduceIte]
    · simp only [hu1, SymState.toState_getMem, gbvSymSave.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4,
        hne 16 32 (by decide) (by decide) (by decide), hne 16 24 (by decide) (by decide) (by decide), ↓reduceIte]
    · simp only [hu1, SymState.toState_getMem, gbvSymSave.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4,
        hne 24 32 (by decide) (by decide) (by decide), ↓reduceIte]
    · simp only [hu1, SymState.toState_getMem, gbvSymSave.res, memEval, Addr.eval, E.eval, BinOp.eval, hx2,
        hneg0, hneg1, hneg2, hneg3, hneg4, ↓reduceIte]
  · apply SymState.memEqOutside s _
    intro kv hkv a ha; have h0 := ha _ List.mem_cons_self
    simp only [gbvSymSave.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq
       simp only [Addr.eval, E.eval, BinOp.eval, hx2, hneg0, hneg1, hneg2, hneg3, hneg4] at this
       try rw [sp_off_toNat hsp'Hi (by decide)] at this
       rw [hsp'_toNat] at this; omega)

/-- Top-level lockstep specification for `CODE_golf_bgs_verify` (`140` insns = `560 B`),
matching `VfBgsVerifyProof.bgsVerify_spec` identically with the compacted helper offsets. -/
theorem golfBgsVerify_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_golf_bgs_verify)
    (hucw : CodeAt image (base - 0xaf8#64) CODE_unrank_cw)
    (hrc : CodeAt image (base - 0xc58#64) CODE_run_chain)
    (hhmm : CodeAt image (base - 0xca8#64) CODE_hash_merge_m)
    (hhnc1 : CodeAt image (base - 0xd0c#64) CODE_hout_node_c1)
    (hhnm : CodeAt image (base - 0xcdc#64) CODE_hout_nodem)
    (hbase4 : base.toNat % 4 = 0)
    (gd : GoodDigest) (carryMsg : Nat) (p : ParsedSig)
    (s : MachineState) (hro : RodataAt s) (hsig : SigInMem s p) (hd : DigestInMem s gd carryMsg)
    (hpc : s.pc = base)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (hspLo : 0x50000 ≤ (s.getReg .x2).toNat)
    (hspHi : (s.getReg .x2).toNat ≤ RODATA_LO) :
    let sp := s.getReg .x2
    SimRun image s (bgsVerifyFtsM gd p) 19700
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 res.1 ∧ t.getReg .x11 = nodeLo1 res.1 ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        t.getReg .x13 = nodeLo0 res.2 ∧ t.getReg .x14 = nodeLo1 res.2 ∧
        t.getReg .x15 = BitVec.ofNat 64 (nodeHiBit res.2) ∧
        RegsPreserved callerClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), (sp.toNat - 144, sp.toNat)] s t ∧
        c.steps ≤ 19700 ∧ c.cycles ≤ 89000 ∧ c.blocks = 525 ∧ c.calls = 525) := by
  intro sp
  change sp.toNat % 8 = 0 at hsp8
  change 0x50000 ≤ sp.toNat at hspLo
  change sp.toNat ≤ RODATA_LO at hspHi
  set sp' := BitVec.ofNat 64 (sp.toNat - 72) with hsp'_def
  have hsp'_toNat : sp'.toNat = sp.toNat - 72 := bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspHi; omega)
  have hsp'8 : sp'.toNat % 8 = 0 := by rw [hsp'_toNat]; omega
  have hsp'Lo : 0x50000 - 72 ≤ sp'.toNat := by rw [hsp'_toNat]; omega
  have hsp'Hi : sp'.toNat + 72 ≤ RODATA_LO := by rw [hsp'_toNat]; omega
  -- 1. Prologue (`[0..6]`)
  obtain ⟨u1, hstSave, hu1pc, hu1_2, hu1_8, hregSave, hsav1, hmemSave⟩ :=
    gbv_save_spec hcode hsp8 hspLo hspHi s hpc rfl
  have hro1 : RodataAt u1 := hro.of_memEqOutside hmemSave
    (by intro r hr; simp at hr; rw [hr]; unfold RODATA_LO at hspHi ⊢; omega)
  have hsig1 : SigInMem u1 p := hsig.of_memEqOutside hmemSave
    (by intro r hr; simp at hr; rw [hr]; omega)
    (by intro r hr; simp at hr; rw [hr]; omega)
  have hd1 : DigestInMem u1 gd carryMsg := hd.of_memEqOutside hmemSave
    (by intro r hr; simp at hr; rw [hr]; omega)
  -- 2. 12 BGS rounds (`[7..56]`)
  have hrounds := gbv_rounds_loop_spec hcode hucw hrc hhmm hhnc1 hhnm hbase4 hsp'8 hsp'Lo hsp'Hi
    gd carryMsg p 11 (by decide) 0#129 u1 hro1 hsig1 hd1 (fun h => absurd h (by decide)) hu1pc hu1_2 hu1_8
  have hcompFts : bgsVerifyFtsM gd p =
      (bgsVerifyRoundsM gd p 12 0#129) >>= fun owner0Root =>
        (do let ans ← hQuery (wireBgsMerkle gd.posNat 0 (gd.uInit.val / 2)
              (if gd.uInit.val % 2 = 0 then owner0Root else p.merkle ⟨0, by decide⟩)
              (if gd.uInit.val % 2 = 0 then p.merkle ⟨0, by decide⟩ else owner0Root))
            pure (merkleNodeOf ans)) >>= fun cur1 =>
          (do let ans ← hQuery (wireBgsMerkle gd.posNat 1 (gd.uInit.val / 2 / 2)
                (if gd.uInit.val / 2 % 2 = 0 then cur1 else p.merkle ⟨1, by decide⟩)
                (if gd.uInit.val / 2 % 2 = 0 then p.merkle ⟨1, by decide⟩ else cur1))
              pure (merkleNodeOf ans)) >>= fun cur2 =>
            (do let ans ← hQuery (wireBgsMerkle gd.posNat 2 (gd.uInit.val / 2 / 2 / 2)
                  (if gd.uInit.val / 2 / 2 % 2 = 0 then cur2 else p.merkle ⟨2, by decide⟩)
                  (if gd.uInit.val / 2 / 2 % 2 = 0 then p.merkle ⟨2, by decide⟩ else cur2))
                pure (merkleNodeOf ans)) >>= fun curM =>
              pure (if (gd.uInit.val / 2 / 2 / 2) % 2 = 0
                then (curM, p.merkle ⟨3, by decide⟩) else (p.merkle ⟨3, by decide⟩, curM)) := by
    have hslice : sliceMerkle p 0 (BGS_U_LOG - 1) =
        [p.merkle ⟨0, by decide⟩, p.merkle ⟨1, by decide⟩, p.merkle ⟨2, by decide⟩] := by
      simp [sliceMerkle, BGS_U_LOG, List.range_succ, N_MERKLE_UNCARRY]
    have hdiv8 : gd.uInit.val / 2 ^ (BGS_U_LOG - 1) = gd.uInit.val / 2 / 2 / 2 := by
      simp [BGS_U_LOG]; omega
    simp only [bgsVerifyFtsM, BGS_ROUNDS, hslice, bgsVerifyMerkleM, hdiv8, BGS_U_LOG, bind_assoc, pure_bind]; rfl
  rw [hcompFts]
  have hpos_lt : gd.posNat < 2 ^ 40 := gd_pos_lt gd
  have hu_lt : gd.uInit.val < 16 := gd.uInit.isLt
  refine SimRun.bind_to (SimRun.prepend hstSave hrounds) (k2 := 247)
    (fun u2 owner0Root cR hPR _ => by
      obtain ⟨cR', ⟨hu2pc, hu2_30, hcur2, hregR, hmemR, hstR, hcycR, hblkR, hcalR⟩, rfl⟩ := hPR
      have hsig2 : SigInMem u2 p := hsig1.of_memEqOutside hmemR
        (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> omega)
        (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> omega)
      have hd2 : DigestInMem u2 gd carryMsg := hd1.of_memEqOutside hmemR
        (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> omega)
      have hsav2 : SavedSlots72 s u2 sp' :=
        savedSlots72_of_memEqOutside hsp'Hi hsav1 hmemR
          (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> omega)
      -- 3. Merkle init (`[57..62]`)
      have hsubMI : CodeAt image (base + BitVec.ofNat 64 (4 * 57)) gbvMkInit := by
        simpa [gbvMkInit, sliceCode] using CodeAt.sub hcode 57 6 (by decide)
      have hstMI := symRun_reloc gbvSymMkInit gbvIndepMkInit hsubMI u2 hu2pc
        (by simp [Result.obligs, gbvSymMkInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval])
      set u3 := gbvSymMkInit.res.st.toState u2 _ with hu3
      have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 63) := by
        simp only [hu3, SymState.toState_pc, gbvSymMkInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hregMI : RegsPreserved [.x5, .x8, .x9, .x18, .x19, .x29] u2 u3 :=
        SymState.regsPreserved gbvPresMkInit u2 _
      have hmemMI : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil gbvMemMkInit u2 _
      have hsig3 : SigInMem u3 p := hsig2.of_memEqOutside (ranges := []) (fun a _ => hmemMI a) (by intro _ h; cases h) (by intro _ h; cases h)
      have hcur3 : CurAt u3 sp' owner0Root := ⟨(hmemMI _).trans hcur2.1, (hmemMI _).trans hcur2.2.1, (hmemMI _).trans hcur2.2.2⟩
      have hmk0 := gbv_mk_hash_iter_spec hcode hhmm hhnc1 hhnm hbase4 hsp'8 hsp'Hi gd.posNat hpos_lt p
        0 gd.uInit.val owner0Root (by decide) hu_lt u3 hsig3 hu3pc
        (by rw [hregMI .x2 (by decide), hregR .x2 (by decide), hu1_2]) hcur3
        (by simp [hu3, gbvSymMkInit.res, RegFile.get, E.eval, BinOp.eval])
        (by simp only [hu3, SymState.toState_getReg, gbvSymMkInit.res, RegFile.get, E.eval, BinOp.eval,
              Addr.eval, show (4096#64 + 272#64 : Word) = ADDR_UINIT from rfl, hd2.uInit])
        (by simp only [hu3, SymState.toState_getReg, gbvSymMkInit.res, RegFile.get, E.eval, BinOp.eval,
              Addr.eval, show (4096#64 + 224#64 : Word) = ADDR_POS from rfl, hd2.pos])
        (by simp [hu3, gbvSymMkInit.res, RegFile.get, E.eval, BinOp.eval])
        (by simp [hu3, gbvSymMkInit.res, RegFile.get, E.eval, BinOp.eval])
        (by rw [hregMI .x30 (by decide), hu2_30])
      have hstMI6 : Steps image u2 6 6 u3 :=
        Steps.of_eq hstMI (by simp [gbvSymMkInit.res]) (by simp [gbvSymMkInit.res])
      refine SimRun.bind_to (SimRun.prepend hstMI6 hmk0) (k2 := 172)
        (fun u4 cur1 c0 hP0 _ => by
          obtain ⟨c0', ⟨hu4pc, hu4_9, hu4_19, hu4_29, hu4_30, hcur4, hregM0, hmemM0, hst0, hcyc0, hblk0, hcal0⟩, rfl⟩ := hP0
          have hsig4 : SigInMem u4 p := hsig3.of_memEqOutside hmemM0
            (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)
            (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)
          have hmk1 := gbv_mk_hash_iter_spec hcode hhmm hhnc1 hhnm hbase4 hsp'8 hsp'Hi gd.posNat hpos_lt p
            1 (gd.uInit.val / 2) cur1 (by decide) (by omega) u4 hsig4 hu4pc
            (by rw [hregM0 .x2 (by decide), hregMI .x2 (by decide), hregR .x2 (by decide), hu1_2]) hcur4
            (by rw [hregM0 .x8 (by decide)]; simp [hu3, gbvSymMkInit.res, RegFile.get, E.eval, BinOp.eval])
            hu4_9
            (by rw [hregM0 .x18 (by decide)]
                simp only [hu3, SymState.toState_getReg, gbvSymMkInit.res, RegFile.get, E.eval, BinOp.eval,
                  Addr.eval, show (4096#64 + 224#64 : Word) = ADDR_POS from rfl, hd2.pos])
            hu4_19 hu4_29 hu4_30
          refine SimRun.bind_to hmk1 (k2 := 103)
            (fun u5 cur2 c1 hP1 _ => by
              obtain ⟨hu5pc, hu5_9, hu5_19, hu5_29, hu5_30, hcur5, hregM1, hmemM1, hst1, hcyc1, hblk1, hcal1⟩ := hP1
              have hsig5 : SigInMem u5 p := hsig4.of_memEqOutside hmemM1
                (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)
                (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)
              have hmk2 := gbv_mk_hash_iter_spec hcode hhmm hhnc1 hhnm hbase4 hsp'8 hsp'Hi gd.posNat hpos_lt p
                2 (gd.uInit.val / 2 / 2) cur2 (by decide) (by omega) u5 hsig5 hu5pc
                (by rw [hregM1 .x2 (by decide), hregM0 .x2 (by decide), hregMI .x2 (by decide), hregR .x2 (by decide), hu1_2]) hcur5
                (by rw [hregM1 .x8 (by decide), hregM0 .x8 (by decide)]; simp [hu3, gbvSymMkInit.res, RegFile.get, E.eval, BinOp.eval])
                hu5_9
                (by rw [hregM1 .x18 (by decide), hregM0 .x18 (by decide)]
                    simp only [hu3, SymState.toState_getReg, gbvSymMkInit.res, RegFile.get, E.eval, BinOp.eval,
                      Addr.eval, show (4096#64 + 224#64 : Word) = ADDR_POS from rfl, hd2.pos])
                hu5_19 hu5_29 hu5_30
              refine SimRun.bind_to hmk2 (k2 := 34)
                (fun u6 curM c2 hP2 _ => by
                  obtain ⟨hu6pc, hu6_9, hu6_19, hu6_29, _, hcur6, hregM2, hmemM2, hst2, hcyc2, hblk2, hcal2⟩ := hP2
                  have hsig6 : SigInMem u6 p := hsig5.of_memEqOutside hmemM2
                    (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)
                    (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)
                  have hmemM_all : MemEqOutside [(0x1000, 0x1060), (sp'.toNat + 48, sp'.toNat + 72)] u2 u6 :=
                    MemEqOutside.trans (fun a ha => (hmemM0 a ha).trans (hmemMI a)) (hmemM1.trans hmemM2)
                  have hregM_all : RegsPreserved gbvRoundClob u2 u6 :=
                    ((hregMI.mono (by decide)).trans (hregM0.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
                      ((hregM1.mono (by decide)).trans (hregM2.mono (by decide)) (fun _ h => h) (fun _ h => h))
                      (fun _ h => h) (fun _ h => h)
                  -- 4. Top-pair (`k = 3`, `[63..78]`)
                  obtain ⟨u7, ktop, hktop, hstTop, hu7pc, hu7_10, hu7_11, hu7_12, hu7_13, hu7_14, hu7_15, hregTop, hmemTop⟩ :=
                    gbv_mk_top_spec hcode hbase4 hsp'8 hsp'Hi p (gd.uInit.val / 2 / 2 / 2) curM (by omega)
                      u6 hsig6 hu6pc
                      (by rw [hregM_all .x2 (by decide), hregR .x2 (by decide), hu1_2]) hcur6 hu6_9 hu6_19 hu6_29
                  have hsav7 : SavedSlots72 s u7 sp' :=
                    savedSlots72_of_memEqOutside hsp'Hi hsav2
                      (fun a ha => (hmemTop a).trans (hmemM_all a ha))
                      (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)
                  -- 5. Epilogue (`[79..85]`): restore `ra, s0..s3`, `sp += 72`, `ret`
                  have hsubRes : CodeAt image (base + BitVec.ofNat 64 (4 * 79)) gbvRestore := by
                    simpa [gbvRestore, sliceCode] using CodeAt.sub hcode 79 6 (by decide)
                  have hu7_2 : u7.getReg .x2 = sp' := by
                    rw [hregTop .x2 (by decide), hregM_all .x2 (by decide), hregR .x2 (by decide), hu1_2]
                  have hstRes := symRun_reloc gbvSymRestore gbvIndepRestore hsubRes u7 hu7pc
                    (by simp only [Result.obligs, gbvSymRestore.res, Oblig.all, Oblig.holds, Addr.eval,
                          E.eval, BinOp.eval, hu7_2, BitVec.add_zero,
                          show accessValid sp' 8 = true by simpa using sp_off_valid8 hsp'8 hsp'Hi (off := 0) (by decide) (by decide),
                          sp_off_valid8 hsp'8 hsp'Hi (off := 8) (by decide) (by decide),
                          sp_off_valid8 hsp'8 hsp'Hi (off := 16) (by decide) (by decide),
                          sp_off_valid8 hsp'8 hsp'Hi (off := 24) (by decide) (by decide),
                          sp_off_valid8 hsp'8 hsp'Hi (off := 32) (by decide) (by decide), and_self])
                  set u8 := gbvSymRestore.res.st.toState u7 _ with hu8
                  have hu8pc : u8.pc = base + BitVec.ofNat 64 (4 * 85) := by
                    simp only [hu8, SymState.toState_pc, gbvSymRestore.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
                  have hret := Steps.of_ret hcode 85 gbv_insn_85 u8 hu8pc
                  set t := u8.setPC (u8.getReg .x1 &&& ~~~1#64) with ht
                  have hregRes : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19] u7 u8 :=
                    SymState.regsPreserved gbvPresRestore u7 _
                  have hu8_1 : u8.getReg .x1 = s.getReg .x1 := by
                    simp [hu8, gbvSymRestore.res, RegFile.get, E.eval, Addr.eval, hu7_2, hsav7.1]
                  have hstFin : Steps image u6 (ktop + 7) (ktop + 10) t :=
                    Steps.of_eq (hstTop.trans (hstRes.trans hret))
                      (by simp [gbvSymRestore.res]) (by simp [gbvSymRestore.res])
                  set resPair : Node × Node :=
                    if (gd.uInit.val / 2 / 2 / 2) % 2 = 0
                    then (curM, p.merkle ⟨3, by decide⟩) else (p.merkle ⟨3, by decide⟩, curM)
                  refine (SimRun.of_steps_val resPair hstFin).conseq (by omega) ?_
                  rintro t' rp' c3 ⟨rfl, rfl, rfl⟩ _
                  refine ⟨by rw [ht, hu8_1]; rfl,
                    by rw [ht, MachineState.getReg_setPC, hregRes .x10 (by decide), hu7_10],
                    by rw [ht, MachineState.getReg_setPC, hregRes .x11 (by decide), hu7_11],
                    by rw [ht, MachineState.getReg_setPC, hregRes .x12 (by decide), hu7_12],
                    by rw [ht, MachineState.getReg_setPC, hregRes .x13 (by decide), hu7_13],
                    by rw [ht, MachineState.getReg_setPC, hregRes .x14 (by decide), hu7_14],
                    by rw [ht, MachineState.getReg_setPC, hregRes .x15 (by decide), hu7_15],
                    ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · intro r hr; rw [ht, MachineState.getReg_setPC]
                    by_cases hr2 : r = .x2
                    · subst hr2
                      simp only [hu8, SymState.toState_getReg, gbvSymRestore.res, RegFile.get, E.eval,
                        BinOp.eval, hu7_2, hsp'_def]
                      exact bv_sub_add_cancel_nat (by omega)
                    · by_cases hrs : r ∈ ([.x8, .x9, .x18, .x19] : List Reg)
                      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrs
                        rcases hrs with rfl | rfl | rfl | rfl
                        · simp [hu8, gbvSymRestore.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hu7_2, hsav7.2.1]
                        · simp [hu8, gbvSymRestore.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hu7_2, hsav7.2.2.1]
                        · simp [hu8, gbvSymRestore.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hu7_2, hsav7.2.2.2.1]
                        · simp [hu8, gbvSymRestore.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hu7_2, hsav7.2.2.2.2]
                      · have hnotR : r ∉ ([.x1, .x2, .x8, .x9, .x18, .x19] : List Reg) := by
                          intro h; simp at h; rcases h with rfl | rfl | h
                          · exact hr (by decide)
                          · exact hr2 rfl
                          · exact hrs (by simp [h])
                        have hnotClob : r ∉ gbvRoundClob := by
                          intro h
                          simp only [gbvRoundClob, List.mem_cons, List.not_mem_nil, or_false] at h
                          rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                            first | exact hr (by decide) | exact hrs (by decide)
                        rw [hregRes r hnotR, hregTop r hnotClob, hregM_all r hnotClob,
                            hregR r hnotClob, hregSave r (by intro h; simp at h; rcases h with rfl | rfl <;> first | exact hr2 rfl | exact hrs (by decide))]
                  · intro a ha
                    have ha1 := ha _ List.mem_cons_self
                    have ha2 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
                    have ha3 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                    dsimp only at ha1 ha2 ha3
                    rw [ht, MachineState.getMem_setPC, SymState.memEq_of_nil gbvMemRestore, hmemTop a,
                        hmemM_all a (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> first | exact ha1 | (rw [hsp'_toNat]; omega)),
                        hmemR a (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> first | exact ha1 | exact ha2 | (rw [hsp'_toNat]; omega)),
                        hmemSave a (fun r hr => by simp at hr; rw [hr]; omega)]
                  · have hovS12 := gbvRoundsOvStep_12; have hbl12 := gbvRoundsBlks_12
                    simp only [ExecCost.add, hovS12, hbl12] at hstR ⊢
                    clear * - hstR hst0 hst1 hst2 hktop; omega
                  · have hovC12 := gbvRoundsOvCyc_12; have hbl12 := gbvRoundsBlks_12
                    simp only [ExecCost.add, hovC12, hbl12] at hcycR ⊢
                    clear * - hcycR hcyc0 hcyc1 hcyc2 hktop; omega
                  · have hbl12 := gbvRoundsBlks_12
                    simp only [ExecCost.add, hblkR, hblk0, hblk1, hblk2, hbl12]
                  · have hbl12 := gbvRoundsBlks_12
                    simp only [ExecCost.add, hcalR, hcal0, hcal1, hcal2, hbl12])
                (by decide))
            (by decide))
        (by decide))
    (by
      show 7 + (gbvRoundsOvStep 12 + 19 * gbvRoundsBlks 12) + 247 ≤ 19700
      simp only [gbvRoundsOvStep_12, gbvRoundsBlks_12]; decide)

end ShrincsGolfCandidate.M167_2832.Machine.GolfBgsVerify
