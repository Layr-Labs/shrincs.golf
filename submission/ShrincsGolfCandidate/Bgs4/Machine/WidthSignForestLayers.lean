import ShrincsGolfCandidate.Bgs4.Machine.WidthOwnerLoop
import ShrincsGolfCandidate.Bgs4.Machine.WidthForestPrefix
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestLayers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Wire Codebook Scheme Rv Images Base TablesAndCtrs SigMem SignProof CodebookHelpers
open WidthRoute (SignFlags)
open private LowMemEq.of_memEqOutside MemAlignedEqOutside.mono MemAlignedEqOutside.of_memEqOutside MemAlignedEqOutside.trans RanksTableAt SigPrefixInv.of_lowMemEq aligned_preserves_getByte aligned_preserves_getHalfword bgsBuildOwnerClob bgsBuildOwnerMem bgsCurPtr bgsCurRange bgsDpTableAt_frame bgsLayerClob bgsNextPtr hmsg_leaf_extract hmsg_uIdx_extract sgBlkBgsLayerAddr sgBlkBgsLayerBr sgBlkBgsLayerInner sgBlkBgsLayerLf sgBlkBgsLayerNext sgBlkBgsLayerSwap0 sgBlkBgsLayerSwapCur sgBlkBgsLayerSwapNxt sgBlkBgsLayerTop sgIndepBgsLayerAddr sgIndepBgsLayerBr sgIndepBgsLayerInner sgIndepBgsLayerLf sgIndepBgsLayerNext sgIndepBgsLayerSwap0 sgIndepBgsLayerSwapCur sgIndepBgsLayerSwapNxt sgIndepBgsLayerTop sgMemNilBgsLayerAddr sgMemNilBgsLayerBr sgMemNilBgsLayerInner sgMemNilBgsLayerLf sgMemNilBgsLayerNext sgMemNilBgsLayerSwap0 sgMemNilBgsLayerSwapCur sgMemNilBgsLayerSwapNxt sgMemNilBgsLayerTop sgPresBgsLayerAddr sgPresBgsLayerBr sgPresBgsLayerInner sgPresBgsLayerLf sgPresBgsLayerNext sgPresBgsLayerSwap0 sgPresBgsLayerSwapCur sgPresBgsLayerSwapNxt sgPresBgsLayerTop from ShrincsGolfCandidate.Bgs4.Machine.SignProof
set_option maxRecDepth 9000
set_option maxHeartbeats 3300000
set_option linter.unusedSimpArgs false
def ranges : List (Nat×Nat) := (0x50,0xc00)::(0x1300,0x1318)::(0x20018,0x200d8)::(0x1800,0x2800)::bgsBuildOwnerMem

theorem run
    (ownerSteps ownerCycles : Nat)
    (hBuildOwner : ∀ (skSeed : BitVec 128) (pos layer owner sigBase : Nat)
        (rNext : Option (List Node)) (targetLeaf : Option Nat) (cw : Option BgsDigits)
        (rNextPtr : Word) (s : MachineState),
      pos < 2 ^ 37 → layer < BGS_R → owner < BGS_T →
      (∀ rs, rNext = some rs → rs.length = BGS_T ∧ RootBufAt rNextPtr rs s ∧
        (rNextPtr = ADDR_RNEXT ∨ rNextPtr = ADDR_RCUR)) →
      (rNext = none → rNextPtr = 0#64) →
      (∀ tl, targetLeaf = some tl → tl < BGS_T ∧ sigBase + 7 ≤ TOTAL_NODES ∧
        (∃ d, cw = some d ∧ (∀ j : Fin 7, (d j).val ≤ bgsCap j.val) ∧
          ∀ j : Fin 7, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (d j).val) ∧
        (∀ idx, sigBase ≤ idx → idx < sigBase + 7 →
          (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))).getLsbD (idx % 8) = false)) →
      s.pc = SG_PC_bgs_build_owner →
      s.getReg .x2 = SP_INIT →
      s.getReg .x8 = BitVec.ofNat 64 layer →
      s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) →
      s.getReg .x18 = rNextPtr →
      s.getReg .x19 = (match targetLeaf with | none => 0xffffffffffffffff#64 | some tl => BitVec.ofNat 64 tl) →
      s.getReg .x20 = BitVec.ofNat 64 sigBase →
      s.getMem 16#64 = skSeed.extractLsb' 0 64 →
      s.getMem 24#64 = skSeed.extractLsb' 64 64 →
      CCapTableAt s →
      WidthLift.Run WidthImages.signImage s (bgsOwnerTreeM skSeed pos layer owner rNext targetLeaf cw) ownerSteps
        (fun t res cost =>
          t.pc = s.getReg .x1 &&& ~~~1#64 ∧
          t.getReg .x14 = nodeLo0 res.1 ∧
          t.getReg .x15 = nodeLo1 res.1 ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
          RegsPreserved bgsBuildOwnerClob s t ∧
          MemAlignedEqOutside ((0x0050, 0x0c00) :: bgsBuildOwnerMem) s t ∧
          (targetLeaf = none → SigOutsidePreserved 0 0 s t) ∧
          (∀ tl, targetLeaf = some tl →
            res.2.length = 7 ∧
            SigOutsidePreserved sigBase (sigBase + 7) s t ∧
            (∀ j (hj : j < res.2.length), SigNodeAt t (sigBase + j) res.2[j])) ∧
          cost.steps ≤ ownerSteps ∧ cost.cycles ≤ ownerCycles))
    (skSeed r : BitVec 128) (ans : BitVec 256) (gd : GoodDigest)
    (hdec : decodeHMsg ans = some gd) :
    ∀ (rem : Nat) (rNext : Option (List Node)) (sigNodes : List Node) (s : MachineState),
      1 ≤ rem → rem ≤ BGS_R →
      (rem = BGS_R ↔ rNext = none) →
      s.pc = SG_PC_sign_bgs_layer →
      s.getReg .x2 = SP_INIT →
      s.getReg .x4 = BitVec.ofNat 64 gd.pos.toNat →
      s.getReg .x8 = BitVec.ofNat 64 (rem - 1) →
      s.getReg .x18 = bgsNextPtr (rem - 1) →
      s.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase (rem - 1)) →
      s.getReg .x21 = bgsCurPtr (rem - 1) →
      s.getReg .x27 = hMsgW1 ans →
      CCapTableAt s →
      BgsDpTableAt s →
      RanksTableAt ans s →
      (∀ rs, rNext = some rs → rs.length = BGS_T ∧ RootBufAt (bgsNextPtr (rem - 1)) rs s) →
      SigPrefixInv skSeed r (bgsLayerSigBase (rem - 1)) sigNodes s →
      SignFlags (WidthForestPrefix.prior gd (rem-1)) s →
      WidthLift.Run WidthImages.signImage s (bgsSignLayersM skSeed gd rem rNext sigNodes)
        ((BGS_T * (ownerSteps + 15) + 1010) * rem)
        (fun t res cost =>
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 109) ∧
          t.getReg .x18 = ADDR_RNEXT ∧
          t.getReg .x22 = BitVec.ofNat 64 gd.uIdx.val ∧
          res.1.length = BGS_T ∧
          RootBufAt ADDR_RNEXT res.1 t ∧
          SigPrefixInv skSeed r BGS_OTREE_SIG_BASE res.2 t ∧
          SignFlags (WidthFlags.forest gd) t ∧
          RegsPreserved bgsLayerClob s t ∧
          MemAlignedEqOutside ranges s t ∧
          cost.steps ≤ (BGS_T * (ownerSteps + 15) + 1010) * rem ∧
          cost.cycles ≤ (BGS_T * (ownerCycles + 15) + 1010) * rem) := by
  have hsubAddr : CodeAt WidthImages.signImage SG_PC_sign_bgs_layer sgBlkBgsLayerAddr := CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hsubBr : CodeAt WidthImages.signImage (0x1000#64 + BitVec.ofNat 64 (4 * 70)) sgBlkBgsLayerBr :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hsubInner : CodeAt WidthImages.signImage (0x1000#64 + BitVec.ofNat 64 (4 * 71)) sgBlkBgsLayerInner :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hsubTop : CodeAt WidthImages.signImage (0x1000#64 + BitVec.ofNat 64 (4 * 78)) sgBlkBgsLayerTop :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hsubLf : CodeAt WidthImages.signImage (0x1000#64 + BitVec.ofNat 64 (4 * 81)) sgBlkBgsLayerLf :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hsubSwap0 : CodeAt WidthImages.signImage (0x1000#64 + BitVec.ofNat 64 (4 * 99)) sgBlkBgsLayerSwap0 :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hsubSwapNxt : CodeAt WidthImages.signImage (0x1000#64 + BitVec.ofNat 64 (4 * 103)) sgBlkBgsLayerSwapNxt :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hsubSwapCur : CodeAt WidthImages.signImage (0x1000#64 + BitVec.ofNat 64 (4 * 105)) sgBlkBgsLayerSwapCur :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hsubNext : CodeAt WidthImages.signImage (0x1000#64 + BitVec.ofNat 64 (4 * 106)) sgBlkBgsLayerNext :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hlhu_code : signTopCode[68]? = some 0x0002d503#32 := rfl
  have hjal_unr : signTopCode[69]? = some 0x630000ef#32 := rfl
  have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
  have hsh48 : (48#64 : Word).toNat % 64 = 48 := rfl
  have hpos_lt : gd.pos.toNat < 2 ^ 37 := gd.pos.isLt
  have hgd_fields : gd.pos = extractPos ans ∧ gd.uIdx = extractUIdx ans ∧
      gd.leaves = extractLeaf ans ∧ gd.ranks = extractRank ans := by
    unfold decodeHMsg at hdec; split_ifs at hdec
    injection hdec with h; rw [← h]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hlm_al : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
    intro rng hrng
    simp only [ranges, bgsBuildOwnerMem, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro rNext sigNodes s _ hrem_le hrn_none hpc hsp htp hs0 hs2 hs4 hs5 hs11 hccap hdp hranks hrNext hsig hflags
    have hrem_sub : rem' + 1 - 1 = rem' := Nat.add_sub_cancel rem' 1
    rw [hrem_sub] at hs0 hs2 hs4 hs5 hrNext hsig hflags
    have hs_lt : rem' < BGS_R := by omega
    -- 1. sgBlkBgsLayerAddr (4) + lhu a0, 0(t0) (1) + jal bgs_unrank (1) + hUnrank (≤500)
    have hstAddr : Steps WidthImages.signImage s 4 4 _ :=
      symRun_reloc sgSymBgsLayerAddr sgIndepBgsLayerAddr hsubAddr s hpc trivial
    set s1 := sgSymBgsLayerAddr.res.st.toState s
      (sgSymBgsLayerAddr.res.pc.eval s + (SG_PC_sign_bgs_layer - 0x1000#64))
    have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 68) := by
      simp only [s1, SymState.toState_pc, sgSymBgsLayerAddr.res, E.eval]
      exact bv_reloc_pc0 SG_PC_sign_bgs_layer 0x10#64
    have hregs1 : RegsPreserved [.x5, .x6] s s1 := SymState.regsPreserved sgPresBgsLayerAddr s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil sgMemNilBgsLayerAddr s _
    have hs1_x5 : s1.getReg .x5 = ADDR_RANKS + BitVec.ofNat 64 (2 * rem') := by
      simp only [s1, SymState.toState_getReg, sgSymBgsLayerAddr.res, RegFile.get, E.eval, BinOp.eval,
        hs0, hsh1, bv_ofNat_shl]
      apply BitVec.eq_of_toNat_eq
      simp only [ADDR_RANKS, BitVec.toNat_add,
        bv_ofNat_toNat_of_lt (by unfold BGS_R at hs_lt; omega : rem' * 2 ^ 1 < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by unfold BGS_R at hs_lt; omega : 2 * rem' < 2 ^ 64)]
      simp only [BitVec.toNat_ofNat]
      omega
    have hfLhu : fetch WidthImages.signImage s1 = some (.base (.LHU .x10 .x5 0#12)) := by
      exact (CodeAt.fetch_at (CodeAt.of_take (by decide) (by decide) (by decide) (by decide) : CodeAt WidthImages.signImage 0x1110#64 [0x0002d503#32]) 0 _ rfl s1 (by simpa using hpc1)).trans rfl
    have hvLhu : accessValid (s1.getReg .x5 + signExtend12 0#12) 2 = true := by
      rw [hs1_x5, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero,
          show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add]
      exact accessValid_of_nat _ 2
        (by rw [bv_ofNat_toNat_of_lt (by unfold BGS_R at hs_lt; omega)]; unfold BGS_R at hs_lt; simp [MEMORY_BYTES]; omega)
        (by rw [bv_ofNat_toNat_of_lt (by unfold BGS_R at hs_lt; omega)]; omega)
    have hstLhu := Steps.of_lhu hfLhu hvLhu
    set s2 := (s1.setReg .x10 ((s1.getHalfword (s1.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC
      (s1.pc + 4#64)
    have hpc2 : s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 69) := by
      change s1.pc + 4#64 = _; rw [hpc1]; decide
    have hs2_a0 : s2.getReg .x10 = BitVec.ofNat 64 (gd.ranks ⟨rem', hs_lt⟩).val := by
      dsimp only [s2]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1_x5,
          show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      have hhw : s1.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * rem')) =
          s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * rem')) := by
        unfold MachineState.getHalfword; rw [hmem1]
      rw [hhw, hgd_fields.2.2.2]
      apply BitVec.eq_of_toNat_eq
      change (BitVec.setWidth 64 (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * rem')))).toNat = _
      rw [BitVec.toNat_setWidth, hranks ⟨rem', hs_lt⟩,
          bv_ofNat_toNat_of_lt (lt_trans (extractRank ans ⟨rem', hs_lt⟩).isLt (by unfold BGS_N; decide)),
          Nat.mod_eq_of_lt (lt_trans (extractRank ans ⟨rem', hs_lt⟩).isLt (by unfold BGS_N; decide))]
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
      dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1 a]
    let row : Fin BGS_R := ⟨rem',hs_lt⟩
    let fs := WidthForestPrefix.prior gd rem'
    have fcnt : fs.length=bgsLayerSigBase rem' := WidthForestPrefix.count gd row
    have scant : fs.length+13≤184 := by
      rw [fcnt];unfold bgsLayerSigBase BGS_R BGS_L;omega
    have r12 : RegsPreserved [.x5,.x6,.x10] s s2 := hregs1.trans
      ((setReg_regsPreserved (clob := [.x10]) (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)) (by decide) (by decide)
    obtain ⟨kU,cU,s4,hkU,hcU,hstU,hpc4',hregsU,hmemU,hdig4,flags4⟩ :=
      WidthForestSignFrame.run fs row (gd.ranks row) s2 hpc2 hs2_a0 ((r12 .x8 (by decide)).trans hs0)
        (by rw [r12 .x20 (by decide),hs4,fcnt]) scant
        (bgsDpTableAt_frame s s2 (fun a _ _ _ => hmem2 a) hdp)
        (fun j hj => by rw [MachineState.getByte,hmem2];exact hflags j hj)
    have hregs_s_s4 : RegsPreserved [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x28,.x29,.x30,.x31] s s4 :=
      r12.trans hregsU (by decide) (by decide)
    have hmem_s_s4 : MemEqOutside WidthSignTrial.maskMem s s4 := fun u hu => (hmemU u hu).trans (hmem2 u)
    -- 2. Branch on s0 == 0 (sgBlkBgsLayerBr + sgBlkBgsLayerTop/Inner + sgBlkBgsLayerLf)
    set openOwner :=
      if _ : rem' = 0 then gd.uIdx.val
      else if hlt : rem' - 1 < BGS_R then (gd.leaves ⟨rem' - 1, hlt⟩).val
      else 0
    have hopen_lt : openOwner < BGS_T := by
      dsimp only [openOwner]
      split_ifs with h0 h1
      · exact gd.uIdx.isLt
      · exact (gd.leaves ⟨rem' - 1, h1⟩).isLt
      · unfold BGS_T; decide
    have hstBr : Steps WidthImages.signImage s4 1 1 _ :=
      symRun_reloc sgSymBgsLayerBr sgIndepBgsLayerBr hsubBr s4 hpc4' trivial
    set s5 := sgSymBgsLayerBr.res.st.toState s4
      (sgSymBgsLayerBr.res.pc.eval s4 + (0x1000#64 + BitVec.ofNat 64 (4 * 70) - 0x1000#64))
    have hregs5 : RegsPreserved [] s4 s5 := SymState.regsPreserved sgPresBgsLayerBr s4 _
    have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil sgMemNilBgsLayerBr s4 _
    have hs4_s0 : s4.getReg .x8 = BitVec.ofNat 64 rem' := by rw [hregs_s_s4 .x8 (by decide), hs0]
    have hs4_s11 : s4.getReg .x27 = hMsgW1 ans := by rw [hregs_s_s4 .x27 (by decide), hs11]
    have hMid : ∃ (kM cM : Nat) (s6 : MachineState),
        kM ≤ 8 ∧ cM ≤ 11 ∧ Steps WidthImages.signImage s4 kM cM s6 ∧
        s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 81) ∧
        s6.getReg .x22 = BitVec.ofNat 64 openOwner ∧
        s6.getReg .x24 = BitVec.ofNat 64 BGS_T ∧
        RegsPreserved [.x5, .x6, .x22, .x24] s4 s6 ∧
        (∀ a, s6.getMem a = s4.getMem a) := by
      by_cases hr0 : rem' = 0
      · have hpc5 : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 78) := by
          simp only [s5, SymState.toState_pc, sgSymBgsLayerBr.res, E.eval, CmpOp.eval, hs4_s0, hr0,
            beq_self_eq_true, ↓reduceIte]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 70)) 0x20#64
        have hstTop : Steps WidthImages.signImage s5 3 3 _ :=
          symRun_reloc sgSymBgsLayerTop sgIndepBgsLayerTop hsubTop s5 hpc5 trivial
        set s6 := sgSymBgsLayerTop.res.st.toState s5
          (sgSymBgsLayerTop.res.pc.eval s5 + (0x1000#64 + BitVec.ofNat 64 (4 * 78) - 0x1000#64))
        refine ⟨4, 4, s6, by omega, by omega, Steps.of_eq (hstBr.trans hstTop) rfl rfl,
          by simp only [s6, SymState.toState_pc, sgSymBgsLayerTop.res, E.eval]
             exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 78)) 0xc#64,
          by simp only [openOwner, hr0, ↓reduceDIte]
             simp only [s6, SymState.toState_getReg, sgSymBgsLayerTop.res, RegFile.get, E.eval, BinOp.eval,
               hregs5 .x27 (by simp), hs4_s11, hsh48, hgd_fields.2.1]
             exact hmsg_uIdx_extract ans,
          by simp [s6, sgSymBgsLayerTop.res, RegFile.get, E.eval, BGS_T],
          hregs5.trans (SymState.regsPreserved sgPresBgsLayerTop s5 _) (by simp) (by decide),
          fun a => by rw [SymState.memEq_of_nil sgMemNilBgsLayerTop s5 _ a, hmem5 a]⟩
      · have hne0 : BitVec.ofNat 64 rem' ≠ 0#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by unfold BGS_R at hs_lt; omega)] at this; exact hr0 this
        have hpc5 : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 71) := by
          simp only [s5, SymState.toState_pc, sgSymBgsLayerBr.res, E.eval, CmpOp.eval, hs4_s0,
            beq_iff_eq.not.mpr hne0, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 70)) 4#64
        have hstIn : Steps WidthImages.signImage s5 7 10 _ :=
          symRun_reloc sgSymBgsLayerInner sgIndepBgsLayerInner hsubInner s5 hpc5 trivial
        set s6 := sgSymBgsLayerInner.res.st.toState s5
          (sgSymBgsLayerInner.res.pc.eval s5 + (0x1000#64 + BitVec.ofNat 64 (4 * 71) - 0x1000#64))
        have hlt1 : rem' - 1 < BGS_R := by omega
        have hsub1 : BitVec.ofNat 64 rem' + 0xffffffffffffffff#64 = BitVec.ofNat 64 (rem' - 1) := by
          have h := bv_ofNat_add_neg1 (n := rem' - 1) (by unfold BGS_R at hs_lt; omega)
          rwa [Nat.sub_add_cancel (by omega)] at h
        have hmul6 : (BitVec.ofNat 64 (rem' - 1) * 6#64).toNat % 64 = 6 * (rem' - 1) := by
          rw [show (6#64 : Word) = BitVec.ofNat 64 6 from rfl, BitVec.toNat_mul,
              bv_ofNat_toNat_of_lt (by unfold BGS_R at hs_lt; omega),
              bv_ofNat_toNat_of_lt (by decide),
              Nat.mod_eq_of_lt (by unfold BGS_R at hs_lt; omega : (rem' - 1) * 6 < 2 ^ 64),
              Nat.mod_eq_of_lt (by unfold BGS_R at hs_lt; omega : (rem' - 1) * 6 < 64)]
          omega
        refine ⟨8, 11, s6, by omega, by omega, Steps.of_eq (hstBr.trans hstIn) rfl rfl,
          by simp only [s6, SymState.toState_pc, sgSymBgsLayerInner.res, E.eval]
             exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 71)) 0x28#64,
          by simp only [openOwner, hr0, hlt1, ↓reduceDIte]
             simp only [s6, SymState.toState_getReg, sgSymBgsLayerInner.res, RegFile.get, E.eval, BinOp.eval,
               hregs5 .x8 (by simp), hregs5 .x27 (by simp), hs4_s0, hs4_s11, hsub1, hmul6, hgd_fields.2.2.1]
             exact hmsg_leaf_extract ans ⟨rem' - 1, hlt1⟩,
          by simp [s6, sgSymBgsLayerInner.res, RegFile.get, E.eval, BGS_T],
          hregs5.trans (SymState.regsPreserved sgPresBgsLayerInner s5 _) (by simp) (by decide),
          fun a => by rw [SymState.memEq_of_nil sgMemNilBgsLayerInner s5 _ a, hmem5 a]⟩
    obtain ⟨kM, cM, s6, hkM, hcM, hstMid, hpc6, hs6_22, hs6_24, hregs46, hmem46⟩ := hMid
    -- 3. sgBlkBgsLayerLf (5 steps, 8 cycles due to `mul`): s7 = leaves[rem'], gp = 0
    have hstLf : Steps WidthImages.signImage s6 5 8 _ :=
      symRun_reloc sgSymBgsLayerLf sgIndepBgsLayerLf hsubLf s6 hpc6 trivial
    set s7 := sgSymBgsLayerLf.res.st.toState s6
      (sgSymBgsLayerLf.res.pc.eval s6 + (0x1000#64 + BitVec.ofNat 64 (4 * 81) - 0x1000#64))
    have hpc7 : s7.pc = SG_PC_sign_bgs_tau := by
      simp only [s7, SymState.toState_pc, sgSymBgsLayerLf.res, E.eval]; decide
    have hregs67 : RegsPreserved [.x3, .x5, .x6, .x23] s6 s7 := SymState.regsPreserved sgPresBgsLayerLf s6 _
    have hmem67 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil sgMemNilBgsLayerLf s6 _
    have hs7_x23 : s7.getReg .x23 = BitVec.ofNat 64 (gd.leaves ⟨rem', hs_lt⟩).val := by
      have hmul6 : (BitVec.ofNat 64 rem' * 6#64).toNat % 64 = 6 * rem' := by
        rw [show (6#64 : Word) = BitVec.ofNat 64 6 from rfl, BitVec.toNat_mul,
            bv_ofNat_toNat_of_lt (by unfold BGS_R at hs_lt; omega),
            bv_ofNat_toNat_of_lt (by decide),
            Nat.mod_eq_of_lt (by unfold BGS_R at hs_lt; omega : rem' * 6 < 2 ^ 64),
            Nat.mod_eq_of_lt (by unfold BGS_R at hs_lt; omega : rem' * 6 < 64)]
        omega
      simp only [s7, SymState.toState_getReg, sgSymBgsLayerLf.res, RegFile.get, E.eval, BinOp.eval,
        hregs46 .x8 (by decide), hregs46 .x27 (by decide), hs4_s0, hs4_s11, hmul6, hgd_fields.2.2.1]
      exact hmsg_leaf_extract ans ⟨rem', hs_lt⟩
    have hs7_x3 : s7.getReg .x3 = 0#64 := by simp [s7, sgSymBgsLayerLf.res, RegFile.get, E.eval]
    have hregs_s_s6 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x22, .x24, .x28, .x29, .x30, .x31] s s6 :=
      hregs_s_s4.trans hregs46 (by decide) (by decide)
    have hregs_s_s7 : RegsPreserved [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x22, .x23, .x24, .x28, .x29, .x30, .x31] s s7 :=
      hregs_s_s6.trans hregs67 (by decide) (by decide)
    have hmem_s_s7 : MemEqOutside WidthSignTrial.maskMem s s7 := fun a ha => by
      rw [hmem67 a, hmem46 a, hmem_s_s4 a ha]
    have hStepPre : Steps WidthImages.signImage s (4 + 1 + kU + kM + 5) (4 + 1 + cU + cM + 8) s7 :=
      Steps.of_eq ((((hstAddr.trans hstLhu).trans hstU).trans hstMid).trans hstLf) (by omega) (by omega)
    -- 4. Call WidthOwnerLoop.run (64 owners)
    have hTau := WidthOwnerLoop.run ownerSteps ownerCycles hBuildOwner skSeed r gd.pos.toNat rem'
      openOwner (gd.leaves ⟨rem', hs_lt⟩).val (bgsUnrank (gd.ranks ⟨rem', hs_lt⟩)) rNext sigNodes
      hpos_lt hs_lt hopen_lt (gd.leaves ⟨rem', hs_lt⟩).isLt
      (bgsUnrank_cap (gd.ranks ⟨rem', hs_lt⟩))
      (by constructor
          · intro h7; exact hrn_none.mp (by unfold BGS_R; omega)
          · intro hn; have := hrn_none.mpr hn; unfold BGS_R at this; omega)
      BGS_T 0 [] [] s7 (by unfold BGS_T; decide) (by simp) rfl (by simp) hpc7
      (by rw [hregs_s_s7 .x2 (by decide), hsp])
      hs7_x3
      (by rw [hregs_s_s7 .x4 (by decide), htp])
      (by rw [hregs_s_s7 .x8 (by decide), hs0])
      (by rw [hregs_s_s7 .x18 (by decide), hs2])
      (by rw [hregs_s_s7 .x20 (by decide), hs4])
      (by rw [hregs_s_s7 .x21 (by decide), hs5])
      (by rw [hregs67 .x22 (by decide), hs6_22])
      hs7_x23
      (by rw [hregs67 .x24 (by decide), hs6_24])
      (fun j hj => by
        unfold MachineState.getByte
        rw [WidthForestPrefix.narrow hmem_s_s7 _ (by
          right
          rw [alignToDword_toNat, show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add,
              bv_ofNat_toNat_of_lt (by omega)]; omega) (by
          left;rw [alignToDword_toNat, show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add,bv_ofNat_toNat_of_lt (by omega)];omega)]
        exact hccap j hj)
      (fun j => by unfold MachineState.getByte; rw [hmem67, hmem46]; exact hdig4 j)
      (fun rs hrs => by
        obtain ⟨hrslen, hrbuf⟩ := hrNext rs hrs
        refine ⟨hrslen, ⟨hrbuf.1, fun i hi => ?_⟩⟩
        have hne7 : rem' ≠ 7 := fun h7 => by have h0 := hrn_none.mp (by unfold BGS_R; omega); rw [h0] at hrs; cases hrs
        have hkeep : ∀ off : Nat, off < 24 →
            s7.getMem (bgsNextPtr rem' + BitVec.ofNat 64 (32 * i + off)) =
              s.getMem (bgsNextPtr rem' + BitVec.ofNat 64 (32 * i + off)) := fun off hoff =>
          WidthForestPrefix.narrow hmem_s_s7 _ (by
            right
            unfold bgsNextPtr; rw [if_neg hne7]; split_ifs
            · rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add,
                  bv_ofNat_toNat_of_lt (by unfold BGS_T at hrslen; omega)]; omega
            · rw [show ADDR_RCUR = BitVec.ofNat 64 0x2000 by rfl, bv_ofNat_add,
                  bv_ofNat_toNat_of_lt (by unfold BGS_T at hrslen; omega)]; omega) (by
            left;unfold bgsNextPtr;rw [if_neg hne7];split_ifs <;> simp only [ADDR_RNEXT,ADDR_RCUR,BitVec.toNat_add,BitVec.toNat_ofNat] <;> unfold BGS_T at hrslen <;> omega)
        have hb := hrbuf.2 i hi
        have h0 := hkeep 0 (by omega); simp only [Nat.add_zero] at h0
        exact ⟨h0.trans hb.1, (hkeep 8 (by omega)).trans hb.2.1, (hkeep 16 (by omega)).trans hb.2.2⟩)
      (fun k hk => by omega)
      (by simpa using SigPrefixInv.of_lowMemEq hsig (fun a ha => WidthForestPrefix.narrow hmem_s_s7 a (Or.inl (by omega)) (Or.inl (by omega))))
    have hRunTau := WidthLift.Run.steps_then hStepPre hTau
    unfold bgsSignLayersM
    simp only [hs_lt, ↓reduceDIte]
    refine (WidthLift.Run.bind hRunTau
      (m₂ := 9 + (BGS_T * (ownerSteps + 15) + 1010) * rem')
      (P₂ := fun _ _ _ (t : MachineState) (res : List Node × List Node) (c : ExecCost) =>
        t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 109) ∧
        t.getReg .x18 = ADDR_RNEXT ∧
        t.getReg .x22 = BitVec.ofNat 64 gd.uIdx.val ∧
        res.1.length = BGS_T ∧
        RootBufAt ADDR_RNEXT res.1 t ∧
        SigPrefixInv skSeed r BGS_OTREE_SIG_BASE res.2 t ∧
        SignFlags (WidthFlags.forest gd) t ∧
          RegsPreserved bgsLayerClob s t ∧
        MemAlignedEqOutside ranges s t ∧
        c.steps ≤ 9 + (BGS_T * (ownerSteps + 15) + 1010) * rem' ∧
        c.cycles ≤ 9 + (BGS_T * (ownerCycles + 15) + 1010) * rem')
      (fun s8 tauRes c1 ⟨_, ⟨hs8_pc, htau1, htau2, htauBuf, htauSig, hregsTau, hmaTau, _, _⟩, _, _⟩ _ => by
        -- 5. Swap buffers (sgBlkBgsLayerSwap0 + Nxt/Cur + Next)
        have hregs_s_s8 : RegsPreserved [.x1, .x3, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19, .x22, .x23, .x24, .x28, .x29, .x30, .x31] s s8 :=
          hregs_s_s7.trans hregsTau (by decide) (by decide)
        have hs8_s0 : s8.getReg .x8 = BitVec.ofNat 64 rem' := by rw [hregs_s_s8 .x8 (by decide), hs0]
        have hs8_s4 : s8.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase rem') := by rw [hregs_s_s8 .x20 (by decide), hs4]
        have hs8_s5 : s8.getReg .x21 = bgsCurPtr rem' := by rw [hregs_s_s8 .x21 (by decide), hs5]
        have hs8_s6 : s8.getReg .x22 = BitVec.ofNat 64 openOwner := by rw [hregsTau .x22 (by decide), hregs67 .x22 (by decide), hs6_22]
        have hstSw0 : Steps WidthImages.signImage s8 4 4 _ :=
          symRun_reloc sgSymBgsLayerSwap0 sgIndepBgsLayerSwap0 hsubSwap0 s8 hs8_pc trivial
        set s9 := sgSymBgsLayerSwap0.res.st.toState s8
          (sgSymBgsLayerSwap0.res.pc.eval s8 + (0x1000#64 + BitVec.ofNat 64 (4 * 99) - 0x1000#64))
        have hregs9 : RegsPreserved [.x5, .x18] s8 s9 := SymState.regsPreserved sgPresBgsLayerSwap0 s8 _
        have hmem9 : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil sgMemNilBgsLayerSwap0 s8 _
        have hs9_s2 : s9.getReg .x18 = bgsCurPtr rem' := by
          simp [s9, sgSymBgsLayerSwap0.res, RegFile.get, E.eval, hs8_s5]
        have hSwap : ∃ (kSw : Nat) (s10 : MachineState),
            kSw ≤ 6 ∧ Steps WidthImages.signImage s8 kSw kSw s10 ∧
            s10.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 106) ∧
            s10.getReg .x18 = bgsCurPtr rem' ∧
            s10.getReg .x21 = (if rem' % 2 = 1 then ADDR_RNEXT else ADDR_RCUR) ∧
            RegsPreserved [.x5, .x18, .x21] s8 s10 ∧
            (∀ a, s10.getMem a = s8.getMem a) := by
          by_cases hodd : rem' % 2 = 1
          · have hcur : bgsCurPtr rem' = ADDR_RCUR := by simp [bgsCurPtr, hodd]
            have hpc9 : s9.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 103) := by
              simp only [s9, SymState.toState_pc, sgSymBgsLayerSwap0.res, E.eval, CmpOp.eval,
                hs8_s5, hcur, ADDR_RCUR,
                show ((0x2000#64 : Word) == 0x1800#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
              exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 99)) 0x10#64
            have hstNxt : Steps WidthImages.signImage s9 2 2 _ :=
              symRun_reloc sgSymBgsLayerSwapNxt sgIndepBgsLayerSwapNxt hsubSwapNxt s9 hpc9 trivial
            set s10 := sgSymBgsLayerSwapNxt.res.st.toState s9
              (sgSymBgsLayerSwapNxt.res.pc.eval s9 + (0x1000#64 + BitVec.ofNat 64 (4 * 103) - 0x1000#64))
            refine ⟨6, s10, by omega, Steps.of_eq (hstSw0.trans hstNxt) rfl rfl,
              by simp only [s10, SymState.toState_pc, sgSymBgsLayerSwapNxt.res, E.eval]
                 exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 103)) 0xc#64,
              by rw [SymState.regsPreserved sgPresBgsLayerSwapNxt s9 _ .x18 (by decide), hs9_s2],
              by rw [if_pos hodd]
                 simp only [s10, SymState.toState_getReg, sgSymBgsLayerSwapNxt.res, RegFile.get, E.eval,
                   s9, sgSymBgsLayerSwap0.res, ADDR_RNEXT],
              hregs9.trans (SymState.regsPreserved sgPresBgsLayerSwapNxt s9 _) (by decide) (by decide),
              fun a => by rw [SymState.memEq_of_nil sgMemNilBgsLayerSwapNxt s9 _ a, hmem9 a]⟩
          · have hcur : bgsCurPtr rem' = ADDR_RNEXT := by simp [bgsCurPtr, hodd]
            have hpc9 : s9.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 105) := by
              simp only [s9, SymState.toState_pc, sgSymBgsLayerSwap0.res, E.eval, CmpOp.eval,
                hs8_s5, hcur, ADDR_RNEXT,
                beq_self_eq_true, ↓reduceIte]
              exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 99)) 0x18#64
            have hstCur : Steps WidthImages.signImage s9 1 1 _ :=
              symRun_reloc sgSymBgsLayerSwapCur sgIndepBgsLayerSwapCur hsubSwapCur s9 hpc9 trivial
            set s10 := sgSymBgsLayerSwapCur.res.st.toState s9
              (sgSymBgsLayerSwapCur.res.pc.eval s9 + (0x1000#64 + BitVec.ofNat 64 (4 * 105) - 0x1000#64))
            refine ⟨5, s10, by omega, Steps.of_eq (hstSw0.trans hstCur) rfl rfl,
              by simp only [s10, SymState.toState_pc, sgSymBgsLayerSwapCur.res, E.eval]
                 exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 105)) 4#64,
              by rw [SymState.regsPreserved sgPresBgsLayerSwapCur s9 _ .x18 (by decide), hs9_s2],
              by rw [if_neg hodd]; simp [s10, sgSymBgsLayerSwapCur.res, RegFile.get, E.eval, ADDR_RCUR],
              hregs9.trans (SymState.regsPreserved sgPresBgsLayerSwapCur s9 _) (by decide) (by decide),
              fun a => by rw [SymState.memEq_of_nil sgMemNilBgsLayerSwapCur s9 _ a, hmem9 a]⟩
        obtain ⟨kSw, s10, hkSw, hstSwap, hpc10, hs10_18, hs10_21, hregs810, hmem810⟩ := hSwap
        have hstNext : Steps WidthImages.signImage s10 3 3 _ :=
          symRun_reloc sgSymBgsLayerNext sgIndepBgsLayerNext hsubNext s10 hpc10 trivial
        set s11 := sgSymBgsLayerNext.res.st.toState s10
          (sgSymBgsLayerNext.res.pc.eval s10 + (0x1000#64 + BitVec.ofNat 64 (4 * 106) - 0x1000#64))
        have hregs11 : RegsPreserved [.x8, .x20] s10 s11 := SymState.regsPreserved sgPresBgsLayerNext s10 _
        have hmem11 : ∀ a, s11.getMem a = s10.getMem a := SymState.memEq_of_nil sgMemNilBgsLayerNext s10 _
        have hregs_s_s10 : RegsPreserved [.x1, .x3, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x21, .x22, .x23, .x24, .x28, .x29, .x30, .x31] s s10 :=
          hregs_s_s8.trans hregs810 (by decide) (by decide)
        have hregs_s_s11 : RegsPreserved bgsLayerClob s s11 :=
          hregs_s_s10.trans hregs11 (by decide) (by decide)
        have f7 : SignFlags (fs++WidthForestRouted.suffix row (gd.ranks row)) s7 := by
          intro j hj;rw [MachineState.getByte,hmem67,hmem46];exact flags4 j hj
        have f8 := WidthForestPrefix.during (by
          rw [List.length_append];unfold WidthForestRouted.suffix
          simp only [List.length_append,WidthFlags.owner,List.length_ofFn]
          split <;> first | change fs.length+(7+6)≤184;omega | change fs.length+(7+0)≤184;omega) rem' hmaTau f7
        have f11 : SignFlags (fs++WidthForestRouted.suffix row (gd.ranks row)) s11 := by
          intro j hj;rw [MachineState.getByte,hmem11,hmem810];exact f8 j hj
        have hma_s_s11 : MemAlignedEqOutside ranges s s11 := by
          have m1 : MemAlignedEqOutside ranges s s7 :=
            MemAlignedEqOutside.mono (MemAlignedEqOutside.of_memEqOutside hmem_s_s7) (fun q hq a ha => by
              simp only [WidthSignTrial.maskMem,decodeWotsMem,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hq
              rcases hq with rfl|rfl <;> exact ha _ (by simp [ranges]))
          have m2 : MemAlignedEqOutside ranges s7 s8 :=
            MemAlignedEqOutside.mono hmaTau (fun r' hr' a ha => by
              simp only [List.mem_cons] at hr'
              rcases hr' with rfl | rfl | hr'
              · exact ha _ (by simp [ranges])
              · have h1 := ha (0x1800, 0x2800) (by simp [ranges])
                unfold bgsCurRange; split_ifs <;> omega
              · exact ha _ (by simp [ranges, hr']))
          exact MemAlignedEqOutside.trans (MemAlignedEqOutside.trans m1 m2) (fun a _ _ _ => by rw [hmem11 a, hmem810 a])
        have hStepEnd : Steps WidthImages.signImage s8 (kSw + 3) (kSw + 3) s11 :=
          Steps.of_eq (hstSwap.trans hstNext) rfl rfl
        have hs10_s0 : s10.getReg .x8 = BitVec.ofNat 64 rem' := by rw [hregs810 .x8 (by decide), hs8_s0]
        have hs10_s4 : s10.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase rem') := by rw [hregs810 .x20 (by decide), hs8_s4]
        cases rem' with
        | zero =>
          have hpc11 : s11.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 109) := by
            simp only [s11, SymState.toState_pc, sgSymBgsLayerNext.res, E.eval, CmpOp.eval, BinOp.eval,
              hs10_s0, show (BitVec.ofNat 64 0 + 0xffffffffffffffff#64 : Word) = 0xffffffffffffffff#64 by decide,
              show (!(0xffffffffffffffff#64 : Word).slt 0#64) = false by decide,
              Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 106)) 0xc#64
          unfold bgsSignLayersM
          refine (WidthLift.Run.of_steps_val (tauRes.1, sigNodes ++ tauRes.2) hStepEnd).conseq (by omega) ?_
          rintro t res c ⟨rfl, rfl, rfl⟩ _
          have hcur0 : bgsCurPtr 0 = ADDR_RNEXT := by decide
          refine ⟨hpc11,
            by rw [hregs11 .x18 (by decide), hs10_18, hcur0],
            by rw [hregs11 .x22 (by decide), hregs810 .x22 (by decide), hs8_s6]; simp [openOwner],
            htau1,
            by rw [hcur0] at htauBuf
               exact ⟨htauBuf.1, fun i hi => by rw [hmem11, hmem810, hmem11, hmem810, hmem11, hmem810]; exact htauBuf.2 i hi⟩,
            by have hsig11 := SigPrefixInv.of_lowMemEq htauSig (fun a _ => by rw [hmem11 a, hmem810 a])
               simpa [bgsLayerSigBase, BGS_R, BGS_L, BGS_OTREE_SIG_BASE] using hsig11,
            (WidthForestPrefix.last gd) ▸ f11, hregs_s_s11, hma_s_s11, by dsimp; omega, by dsimp; omega⟩
        | succ rem'' =>
          have hsub1 : BitVec.ofNat 64 (rem'' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 rem'' :=
            bv_ofNat_add_neg1 (by unfold BGS_R at hs_lt; omega)
          have hsge : (!(BitVec.ofNat 64 rem'').slt 0#64) = true := by
            rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl,
                bv_ofNat_slt (by unfold BGS_R at hs_lt; omega) (by decide)]
            simp
          have hpc11 : s11.pc = SG_PC_sign_bgs_layer := by
            simp only [s11, SymState.toState_pc, sgSymBgsLayerNext.res, E.eval, CmpOp.eval, BinOp.eval,
              hs10_s0, hsub1, hsge, ↓reduceIte]
            decide
          have hsb_next : bgsLayerSigBase (rem'' + 1) + 7 = bgsLayerSigBase rem'' := by
            unfold BGS_R at hs_lt; unfold bgsLayerSigBase BGS_R BGS_L; omega
          have hptr_eq1 : bgsCurPtr (rem'' + 1) = bgsNextPtr rem'' := by
            unfold bgsCurPtr bgsNextPtr
            have hne7 : rem'' ≠ 7 := by unfold BGS_R at hs_lt; omega
            simp only [hne7, ↓reduceIte]
            by_cases hpar : rem'' % 2 = 1 <;>
              simp [hpar, show (rem'' + 1) % 2 = 1 ↔ rem'' % 2 ≠ 1 by omega]
          have hptr_eq2 : (if (rem'' + 1) % 2 = 1 then ADDR_RNEXT else ADDR_RCUR) = bgsCurPtr rem'' := by
            unfold bgsCurPtr
            by_cases hpar : rem'' % 2 = 1
            · rw [if_neg (by omega), if_pos hpar]
            · rw [if_pos (by omega), if_neg hpar]
          have hrec := ih (some tauRes.1) (sigNodes ++ tauRes.2) s11
            (by omega) (by omega)
            (by constructor
                · intro h; unfold BGS_R at hs_lt h; omega
                · intro h; cases h)
            hpc11
            (by rw [hregs_s_s11 .x2 (by decide), hsp])
            (by rw [hregs_s_s11 .x4 (by decide), htp])
            (by simp only [Nat.add_sub_cancel, s11, SymState.toState_getReg, sgSymBgsLayerNext.res,
                  RegFile.get, E.eval, BinOp.eval, hs10_s0, hsub1])
            (by simp only [Nat.add_sub_cancel]; rw [hregs11 .x18 (by decide), hs10_18, hptr_eq1])
            (by simp only [Nat.add_sub_cancel, s11, SymState.toState_getReg, sgSymBgsLayerNext.res,
                  RegFile.get, E.eval, BinOp.eval, hs10_s4, bv_ofNat_add, hsb_next])
            (by simp only [Nat.add_sub_cancel]; rw [hregs11 .x21 (by decide), hs10_21, hptr_eq2])
            (by rw [hregs_s_s11 .x27 (by decide), hs11])
            (fun j hj => by
              rw [aligned_preserves_getByte hma_s_s11 hlm_al _
                (by rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
                (fun r' hr' => by
                  simp only [ranges, bgsBuildOwnerMem, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hr'
                  rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
                  rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)]
              exact hccap j hj)
            (bgsDpTableAt_frame s s11 (fun a hal h1 h2 => hma_s_s11 a hal (by omega) (fun r' hr' => by
              simp only [ranges, bgsBuildOwnerMem, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hr'
              rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)) hdp)
            (fun idx => by
              have ha_nat : (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val)).toNat = 0x1330 + 2 * idx.val := by
                rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add,
                    bv_ofNat_toNat_of_lt (by have := idx.isLt; unfold BGS_R at this; omega)]
              rw [aligned_preserves_getHalfword hma_s_s11 hlm_al _
                (by rw [ha_nat]; omega) (by rw [ha_nat]; have := idx.isLt; unfold BGS_R at this; omega)
                (fun r' hr' => by
                  simp only [ranges, bgsBuildOwnerMem, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hr'
                  rw [ha_nat]; have := idx.isLt; unfold BGS_R at this
                  rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)]
              exact hranks idx)
            (fun rs hrs => by
              injection hrs with hrs'; subst hrs'
              simp only [Nat.add_sub_cancel]
              rw [← hptr_eq1]
              exact ⟨htau1, ⟨htauBuf.1, fun i hi => by
                rw [hmem11, hmem810, hmem11, hmem810, hmem11, hmem810]; exact htauBuf.2 i hi⟩⟩)
            (by simp only [Nat.add_sub_cancel]
                rw [← hsb_next]
                exact SigPrefixInv.of_lowMemEq htauSig (fun a _ => by rw [hmem11 a, hmem810 a]))
            (by rw [Nat.add_sub_cancel];exact (WidthForestPrefix.next gd rem'' hs_lt) ▸ f11)
          refine (WidthLift.Run.steps_then hStepEnd hrec).conseq (by omega) ?_
          rintro t res c ⟨c', ⟨htpc, ht18, ht22, ht1, htrb, htsig, hf', hregs', hma', hst', hcy'⟩, _, rfl⟩ _
          exact ⟨htpc, ht18, ht22, ht1, htrb, htsig, hf',
            hregs_s_s11.trans hregs' (fun _ h => h) (fun _ h => h),
            MemAlignedEqOutside.trans hma_s_s11 hma',
            by simp [WidthLift.plain,ExecCost.add]; omega,
            by simp [WidthLift.plain,ExecCost.add]; omega⟩)).conseq (by rw [Nat.mul_succ _ rem', Nat.mul_comm (ownerSteps + 15) BGS_T]; omega) ?_
    rintro t res cost ⟨s8, tauRes, c1, c2, ⟨cT, ⟨_, _, _, _, _, _, _, hstT, hcyT⟩, _, rfl⟩, _,
      ⟨htpc, ht18, ht22, ht1, htrb, htsig, hf, hregs, hma, hst2, hcy2⟩, _, rfl⟩ _
    exact ⟨htpc, ht18, ht22, ht1, htrb, htsig, hf, hregs, hma,
      by simp only [WidthLift.plain,ExecCost.add]; rw [Nat.mul_succ _ rem']; rw [Nat.mul_comm (ownerSteps + 15) BGS_T] at hstT; omega,
      by simp only [WidthLift.plain,ExecCost.add]; rw [Nat.mul_succ _ rem']; rw [Nat.mul_comm (ownerCycles + 15) BGS_T] at hcyT; omega⟩


#print axioms run
end ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestLayers
