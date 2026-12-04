import ShrincsGolfCandidate.Bgs4.Machine.WidthForestAuth
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Rv Base Wire Codebook Scheme Images
open TablesAndCtrs SigMem CodebookHelpers VerTree Security.FiniteTable VerifyProof
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
open private bv_ofNat_toNat_small bv_ofNat_slt_small bv_ofNat_shr_small pack_bgsGuard_w0 pack_hiPair pack_bgsNode_w0 bv_ofNat_xor_64 bgsCap_le_4 chainWireM_bgsGuard_eq InputsIntact.refl InputsIntact.of_memEqOutside InputsIntact.sigNodeAt vrBlkVbcCurCh vrBlkVbcRdSib vrBlkVbcSibCh0 vrBlkVbcSibCh1 vrBlkVbcSibCh2 vrBlkVbcBranch vrBlkVbcLeft vrBlkVbcRight vrBlkVbcGo vrBlkVbcPost vrIndepVbcCurCh vrIndepVbcRdSib vrIndepVbcSibCh0 vrIndepVbcSibCh1 vrIndepVbcSibCh2 vrIndepVbcBranch vrIndepVbcLeft vrIndepVbcRight vrIndepVbcGo vrIndepVbcPost vrPresVbcCurCh vrPresVbcRdSib vrPresVbcSibCh0 vrPresVbcSibCh1 vrPresVbcSibCh2 vrPresVbcBranch vrPresVbcLeft vrPresVbcRight vrPresVbcGo vrPresVbcPost vrMemNilVbcCurCh vrMemNilVbcRdSib vrMemNilVbcSibCh0 vrMemNilVbcSibCh1 vrMemNilVbcSibCh2 vrMemNilVbcBranch vrMemNilVbcPost hbufMemEq_of_write8 memEqOutside_mono writeHash_hout_words writeHash_memEqOutside_hout runChain_cost_le bv_sub_nat_lt64 from ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
abbrev Chain : Prop := ∀ (kind layer word1 idx1 idx2 start n : Nat) (nd : Node)
    (hk : kind < 16) (hl : layer < 16) (hi1 : idx1 < 4096) (hi2 : idx2 < 32)
    (hsteps : start + n ≤ 128)
    (s : MachineState) (hpc : s.pc = VR_PC_run_chain)
    (ha0 : s.getReg .x10 = packHdr0 TAG_CIRCUIT kind layer idx1 idx2 0 0)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 word1)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 start)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 n)
    (ha4 : s.getReg .x14 = nodeLo0 nd)
    (ha5 : s.getReg .x15 = nodeLo1 nd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd)),
    WidthLift.Run WidthImages.verifyImage s (chainWireM kind layer word1 idx1 idx2 start n nd) (14 + 18 * n)
      (fun t res cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res ∧
        t.getReg .x15 = nodeLo1 res ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved runChainClob s t ∧
        MemEqOutside runChainMem s t ∧
        cost = if n = 0 then ⟨2, 2, 0, 0⟩ else ⟨14 + 18 * n, 14 + 147 * n, n, n⟩)
theorem verBgsClimb_simRun (chain : Chain) (gate : Gate 0x12fc) (pos layer owner sigBase : Nat) (cw : BgsDigits) (sigLayer : List Node)
    (_hpos : pos < 2 ^ 37) (hl : layer < BGS_R) (_hown : owner < BGS_T)
    (hsigBound : sigBase + (BGS_L + 1) ≤ TOTAL_NODES)
    (hcw : ∀ j : Fin 7, (cw j).val ≤ bgsCap j.val) :
    ∀ (rem h0 idx : Nat) (cur : Node) (s : MachineState),
      rem + h0 = BGS_L →
      idx < 2 ^ rem →
      s.pc = (if rem = 0 then 0x1000#64 + BitVec.ofNat 64 (4 * 201) else VR_PC_ver_bgs_climb) →
      s.getReg .x4 = BitVec.ofNat 64 pos →
      s.getReg .x8 = BitVec.ofNat 64 layer →
      s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) →
      s.getReg .x20 = BitVec.ofNat 64 sigBase →
      s.getReg .x21 = BitVec.ofNat 64 h0 →
      s.getReg .x22 = BitVec.ofNat 64 idx →
      s.getReg .x14 = nodeLo0 cur →
      s.getReg .x15 = nodeLo1 cur →
      s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur) →
      (∀ j < 7, SigNodeAt s (sigBase + j) (sigLayer.getD j 0)) →
      (∀ j < 7, s.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = BitVec.ofNat 8 (bgsCap j)) →
      (∀ j : Fin 7, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (cw j).val) →
      WidthLift.Run WidthImages.verifyImage s
        (bgsVerifyOwnerClimbM pos layer owner cw sigLayer rem h0 idx cur)
        (280 * rem)
        (fun t res c =>
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 201) ∧
          t.getReg .x14 = nodeLo0 res ∧
          t.getReg .x15 = nodeLo1 res ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res) ∧
          RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x21, .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31] s t ∧
          MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
          c.steps ≤ 280 * rem ∧
          c.cycles ≤ 1600 * rem) := by
  have hsubCurCh : CodeAt WidthImages.verifyImage VR_PC_ver_bgs_climb vrBlkVbcCurCh :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hsubRdSib : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 132)) vrBlkVbcRdSib :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hsubSibCh0 : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 137)) vrBlkVbcSibCh0 :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hsubSibCh1 : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 141)) vrBlkVbcSibCh1 :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hsubSibCh2 : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 145)) vrBlkVbcSibCh2 :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hlbu_ccap_130 : verifyTopCode[130]? = some 0x0002c683#32 := rfl
  have hlbu_ccap_140 : verifyTopCode[140]? = some 0x0002c303#32 := rfl
  have hlbu_dig_144  : verifyTopCode[144]? = some 0x0002c683#32 := rfl
  have hsubBr : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 156)) vrBlkVbcBranch :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hsubL : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 159)) vrBlkVbcLeft :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hsubR : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 166)) vrBlkVbcRight :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hsubGo : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 172)) vrBlkVbcGo :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hsubPost : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 192)) vrBlkVbcPost :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hjal_rc131 : verifyTopCode[131]? = some 0x0d5000ef#32 := rfl
  have hjal_rsn136 : verifyTopCode[136]? = some 0x141000ef#32 := rfl
  have hjal_rc155 : verifyTopCode[155]? = some 0x075000ef#32 := rfl
  have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
  have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
  have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
  have hsh28 : (28#64 : Word).toNat % 64 = 28 := rfl
  have hsh40 : (40#64 : Word).toNat % 64 = 40 := rfl
  have hl16 : layer < 16 := by unfold BGS_R at hl; omega
  intro rem
  induction rem with
  | zero =>
    intro h0 idx cur s _ _ hpc _ _ _ _ _ _ hx14 hx15 hx16 _ _ _
    simp only [↓reduceIte] at hpc
    rw [bgsVerifyOwnerClimbM]
    refine (WidthLift.Run.of_steps_val cur (Steps.refl s)).conseq (by omega) ?_
    rintro t res c ⟨rfl, rfl, rfl⟩ _
    exact ⟨hpc, hx14, hx15, hx16, RegsPreserved.refl _ _, MemEqOutside.refl _ _, by simp, by simp⟩
  | succ rem ih =>
    intro h0 idx cur s hsum hidx hpc hx4 hx8 hx9 hx20 hx21 hx22 hx14 hx15 hx16 hsig hccap hdig
    have hh0_lt : h0 < 6 := by unfold BGS_L at hsum; omega
    have hpow_le : 2 ^ rem ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by unfold BGS_L at hsum; omega)
    have hidx64 : idx < 64 := lt_of_lt_of_le hidx (by omega)
    have hidx_xor64 : idx ^^^ 1 < 64 := Nat.xor_lt_two_pow (n := 6) hidx64 (by decide)
    let j : Nat := 5 - h0
    have hj_lt6 : j < 6 := by omega
    have hj_lt7 : j < 7 := by omega
    let cap : Nat := bgsCap j
    have hcap_le4 : cap ≤ 4 := bgsCap_le_4 hj_lt6
    let e : Nat := (cw ⟨j, hj_lt7⟩).val
    have he_le : e ≤ cap := hcw ⟨j, hj_lt7⟩
    have hj_def : BGS_L - 1 - h0 = j := by unfold BGS_L; rfl
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte] at hpc
    have hj_sub_sub : 5#64 - BitVec.ofNat 64 h0 = BitVec.ofNat 64 j :=
      bv_sub_nat_lt64 (by omega) (by decide)
    -- 1. vrBlkVbcCurCh (14 steps) + lbu a3, 0(t0) (1 step)
    have hstCurCh0 : Steps WidthImages.verifyImage s 14 14 _ :=
      symRun_reloc vrSymVbcCurCh vrIndepVbcCurCh hsubCurCh s hpc trivial
    set s1a := vrSymVbcCurCh.res.st.toState s
      (vrSymVbcCurCh.res.pc.eval s + (VR_PC_ver_bgs_climb - 0x1000#64))
    have hregs1a : RegsPreserved [.x5, .x7, .x10, .x11, .x12, .x26] s s1a :=
      SymState.regsPreserved vrPresVbcCurCh s _
    have hmem1a : ∀ a, s1a.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilVbcCurCh s _
    have hpc1a : s1a.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 130) := by
      simp only [s1a, SymState.toState_pc, vrSymVbcCurCh.res, E.eval]
      exact bv_reloc_pc0 VR_PC_ver_bgs_climb 0x38#64
    have hs1a_26 : s1a.getReg .x26 = BitVec.ofNat 64 j := by
      simp only [s1a, SymState.toState_getReg, vrSymVbcCurCh.res, RegFile.get, E.eval, BinOp.eval, hx21]
      exact hj_sub_sub
    have hs1a_10 : s1a.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer idx j 0 0 := by
      simp only [s1a, SymState.toState_getReg, vrSymVbcCurCh.res, RegFile.get, E.eval, BinOp.eval,
        hx8, hx22, hx21, hsh12, hsh16, hsh28]
      rw [hj_sub_sub]
      exact pack_bgsGuard_w0 layer idx j hl16 (by omega) (by omega)
    have hs1a_11 : s1a.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
      simp only [s1a, SymState.toState_getReg, vrSymVbcCurCh.res, RegFile.get, E.eval, hx9]
    have hs1a_12 : s1a.getReg .x12 = BitVec.ofNat 64 0 := by
      simp [s1a, vrSymVbcCurCh.res, RegFile.get, E.eval]
    have hs1a_5 : s1a.getReg .x5 = ADDR_CCAP + BitVec.ofNat 64 j := by
      simp only [s1a, SymState.toState_getReg, vrSymVbcCurCh.res, RegFile.get, E.eval, BinOp.eval, hx21]
      rw [hj_sub_sub, BitVec.add_comm]; rfl
    have hflbu1 : fetch WidthImages.verifyImage s1a = some (.base (.LBU .x13 .x5 0#12)) := by
      change fetch WidthImages.verifyImage (initialMachine.setPC s1a.pc)=_
      rw [hpc1a];rfl
    have haddr1 : s1a.getReg .x5 + signExtend12 0#12 = ADDR_CCAP + BitVec.ofNat 64 j := by
      rw [hs1a_5]; simp [signExtend12]
    have hval1 : accessValid (s1a.getReg .x5 + signExtend12 0#12) 1 = true := by
      rw [haddr1, show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add]
      exact accessValid_of_nat _ 1
        (by rw [bv_ofNat_toNat_small (n := 0x1320 + j) (by omega)]; unfold MEMORY_BYTES; omega)
        (Nat.mod_one _)
    have hstLbu1 := Steps.of_lbu hflbu1 hval1
    set s1 := (s1a.setReg .x13 ((s1a.getByte (s1a.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s1a.pc + 4#64)
    have hstCurCh : Steps WidthImages.verifyImage s 15 15 s1 :=
      Steps.of_eq (hstCurCh0.trans hstLbu1) rfl rfl
    have hregs1 : RegsPreserved [.x5, .x7, .x10, .x11, .x12, .x13, .x26] s s1 := by
      have rLbu : RegsPreserved [.x13] s1a s1 :=
        (setReg_regsPreserved (clob := [.x13]) (by decide) s1a _).trans
          (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      exact hregs1a.trans rLbu (by decide) (by decide)
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := fun a => by
      dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1a a]
    have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 131) := by
      change s1a.pc + 4#64 = _; rw [hpc1a, BitVec.add_assoc]; rfl
    have hs1_26 : s1.getReg .x26 = BitVec.ofNat 64 j := by
      dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1a_26]
    have hs1_10 : s1.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer idx j 0 0 := by
      dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1a_10]
    have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
      dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1a_11]
    have hs1_12 : s1.getReg .x12 = BitVec.ofNat 64 0 := by
      dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1a_12]
    have hs1_13 : s1.getReg .x13 = BitVec.ofNat 64 cap := by
      dsimp only [s1]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr1]
      have hgb : s1a.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = s.getByte (ADDR_CCAP + BitVec.ofNat 64 j) := by
        unfold MachineState.getByte; rw [hmem1a]
      rw [hgb, hccap j hj_lt7]
      apply BitVec.eq_of_toNat_eq
      rw [bv_zeroExtend8_toNat, bv_ofNat_toNat_of_lt (by omega : cap < 2 ^ 64),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 8)]
    -- 2. jal ra, run_chain (1 step) + runChain_spec (gCur)
    have hfJalRc1 : fetch WidthImages.verifyImage s1 = some (.base (.JAL .x1 0x8d4#21)) := by
      change fetch WidthImages.verifyImage (initialMachine.setPC s1.pc)=_
      rw [hpc1];rfl
    have hstJalRc1 := Steps.of_jal_ra hfJalRc1
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x8d4#21)
    have hpc2 : s2.pc = VR_PC_run_chain := by
      change s1.pc + signExtend21 0x8d4#21 = _; rw [hpc1]; decide
    have hs2_ra : s2.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 132) := by
      dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc1]; decide
    have hregs_s_s2 : RegsPreserved [.x1, .x5, .x7, .x10, .x11, .x12, .x13, .x26] s s2 := by
      have r2 : RegsPreserved [.x1] s1 s2 :=
        (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      exact hregs1.trans r2 (by decide) (by decide)
    have hrc1 := chain KIND_BGS_GUARD layer (bgsWord1 pos 0 owner) idx j 0 cap cur
      (by decide) hl16 (by omega) (by omega) (by omega) s2 hpc2
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_10])
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_11])
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_12])
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_13])
      (by rw [hregs_s_s2 .x14 (by decide), hx14])
      (by rw [hregs_s_s2 .x15 (by decide), hx15])
      (by rw [hregs_s_s2 .x16 (by decide), hx16])
    rw [chainWireM_bgsGuard_eq] at hrc1
    have hrc1Run := WidthLift.Run.steps_then (hstCurCh.trans hstJalRc1) hrc1
    rw [bgsVerifyOwnerClimbM]
    simp only [hj_def, hj_lt7, ↓reduceDIte]
    let PC : MachineState → Node → ExecCost → Prop := fun t res c =>
      t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 201) ∧
      t.getReg .x14 = nodeLo0 res ∧
      t.getReg .x15 = nodeLo1 res ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x21, .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
      c.steps ≤ 170 + 280 * rem ∧
      c.cycles ≤ 900 + 1600 * rem
    refine (WidthLift.Run.bind hrc1Run (m₂ := 170 + 280 * rem) (P₂ := fun _ _ _ => PC)
      (fun s3 gCur _ ⟨cRc1, ⟨hpc3, hs3_14, hs3_15, hs3_16, hregs3, hmem3, _⟩, _, _⟩ _ => by
        have hpc3' : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 132) := by
          rw [hpc3, hs2_ra]; decide
        have hregs_s_s3 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x26, .x28, .x29, .x30, .x31] s s3 :=
          hregs_s_s2.trans hregs3 (by decide) (by decide)
        have hmem_s_s3 : MemEqOutside runChainMem s s3 := by
          have hm_s2 : MemEqOutside runChainMem s s2 := fun a _ => by
            dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1 a]
          exact hm_s2.trans hmem3
        have hs3_26 : s3.getReg .x26 = BitVec.ofNat 64 j := by
          rw [hregs3 .x26 (by decide)]
          dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_26]
        have hs3_20 : s3.getReg .x20 = BitVec.ofNat 64 sigBase := by rw [hregs_s_s3 .x20 (by decide), hx20]
        -- 3. vrBlkVbcRdSib (4 steps): save gCur to s7..s9, set a0 = sigBase + j
        have hstRdSib : Steps WidthImages.verifyImage s3 4 4 _ :=
          symRun_reloc vrSymVbcRdSib vrIndepVbcRdSib hsubRdSib s3 hpc3' trivial
        set s4 := vrSymVbcRdSib.res.st.toState s3
          (vrSymVbcRdSib.res.pc.eval s3 + (0x1000#64 + BitVec.ofNat 64 (4 * 132) - 0x1000#64))
        have hregs4 : RegsPreserved [.x10, .x23, .x24, .x25] s3 s4 := SymState.regsPreserved vrPresVbcRdSib s3 _
        have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil vrMemNilVbcRdSib s3 _
        have hpc4 : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 136) := by
          simp only [s4, SymState.toState_pc, vrSymVbcRdSib.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 132)) 0x10#64
        have hs4_10 : s4.getReg .x10 = BitVec.ofNat 64 (sigBase + j) := by
          simp only [s4, SymState.toState_getReg, vrSymVbcRdSib.res, RegFile.get, E.eval, BinOp.eval,
            hs3_20, hs3_26]
          exact bv_ofNat_add sigBase j
        have hs4_23 : s4.getReg .x23 = nodeLo0 gCur := by
          simp [s4, vrSymVbcRdSib.res, RegFile.get, E.eval, hs3_14]
        have hs4_24 : s4.getReg .x24 = nodeLo1 gCur := by
          simp [s4, vrSymVbcRdSib.res, RegFile.get, E.eval, hs3_15]
        have hs4_25 : s4.getReg .x25 = BitVec.ofNat 64 (nodeHiBit gCur) := by
          simp [s4, vrSymVbcRdSib.res, RegFile.get, E.eval, hs3_16]
        -- 4. jal ra, read_sig_node (1 step) + readSigNode_spec_at (13 steps)
        have hfJalRsn : fetch WidthImages.verifyImage s4 = some (.base (.JAL .x1 0x940#21)) := by
          change fetch WidthImages.verifyImage (initialMachine.setPC s4.pc)=_
          rw [hpc4];rfl
        have hstJalRsn := Steps.of_jal_ra hfJalRsn
        set s5 := (s4.setReg .x1 (s4.pc + 4#64)).setPC (s4.pc + signExtend21 0x940#21)
        have hpc5 : s5.pc = VR_PC_read_sig_node := by
          change s4.pc + signExtend21 0x940#21 = _; rw [hpc4]; decide
        have hs5_ra : s5.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 137) := by
          dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc4]; decide
        have hsig_s4 : ∀ k < 7, SigNodeAt s4 (sigBase + k) (sigLayer.getD k 0) := by
          intro k hk
          have hm := hsig k hk
          have hklt : sigBase + k < TOTAL_NODES := by unfold BGS_L at hsigBound; omega
          have hdisj : ∀ rng ∈ runChainMem, 0x1000 ≤ rng.1 := by
            intro rng hrng; simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl <;> decide
          have hmem_s_s4 : MemEqOutside runChainMem s s4 := hmem_s_s3.trans (fun a _ => hmem4 a)
          exact InputsIntact.sigNodeAt (InputsIntact.of_memEqOutside (InputsIntact.refl s) hmem_s_s4 hdisj) hklt hm
        have hsig5 : SigNodeAt s5 (sigBase + j) (sigLayer.getD j 0) := by
          have hm := hsig_s4 j hj_lt7
          exact ⟨by dsimp only [s5]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hm.1,
                 by dsimp only [s5]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hm.2.1,
                 by unfold MachineState.getByte; dsimp only [s5]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hm.2.2⟩
        obtain ⟨s6, hstRsn, hpc6, hs6_14, hs6_15, hs6_16, hregs6, hmem6⟩ :=
          readSigNode_spec_at (CodeAt.of_take (by decide) (by decide) (by decide) rfl : CodeAt WidthImages.verifyImage VR_PC_read_sig_node readSigNodeCode) (sigBase + j)
            (by unfold BGS_L at hsigBound; omega) (sigLayer.getD j 0) s5 hpc5
            (by dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs4_10])
            hsig5
        have hpc6' : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 137) := by rw [hpc6, hs5_ra]; decide
        have hregs_s_s6 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31] s s6 := by
          have r5 : RegsPreserved [.x1] s4 s5 :=
            (setReg_regsPreserved (by decide) s4 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
          have r45 : RegsPreserved [.x1, .x10, .x23, .x24, .x25] s3 s5 := hregs4.trans r5 (by decide) (by decide)
          have r36 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x14, .x15, .x16, .x23, .x24, .x25] s3 s6 :=
            r45.trans hregs6 (by decide) (by decide)
          exact hregs_s_s3.trans r36 (by decide) (by decide)
        have hmem_s_s6 : MemEqOutside runChainMem s s6 := by
          have hm45 : ∀ a, s5.getMem a = s3.getMem a := fun a => by
            dsimp only [s5]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem4 a]
          exact hmem_s_s3.trans (fun a _ => (hmem6 a).trans (hm45 a))
        -- 5. vrBlkVbcSibCh0 (3) + lbu t1,0(t0) (1) + vrBlkVbcSibCh1 (3) + lbu a3,0(t0) (1) + vrBlkVbcSibCh2 (10)
        have hccap6 : s6.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = BitVec.ofNat 8 cap := by
          have := hmem_s_s6.getByte (fun rng hrng => by
            simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl <;> decide) (ADDR_CCAP + BitVec.ofNat 64 j)
            (fun rng hrng => by
              rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add,
                  bv_ofNat_toNat_small (n := 0x1320 + j) (by omega)]
              simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl <;> omega)
          rw [this]; exact hccap j hj_lt7
        have hdig6 : (s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 j)).toNat = e := by
          have := hmem_s_s6.getByte (fun rng hrng => by
            simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl <;> decide) (ADDR_DIGITS + BitVec.ofNat 64 j)
            (fun rng hrng => by
              rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add,
                  bv_ofNat_toNat_small (n := 0x1300 + j) (by omega)]
              simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl <;> omega)
          rw [this]; exact hdig ⟨j, hj_lt7⟩
        have hs6_26 : s6.getReg .x26 = BitVec.ofNat 64 j := by
          rw [hregs6 .x26 (by decide)]
          dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hregs4 .x26 (by decide), hs3_26]
        have hs6_8 : s6.getReg .x8 = BitVec.ofNat 64 layer := by rw [hregs_s_s6 .x8 (by decide), hx8]
        have hs6_9 : s6.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by rw [hregs_s_s6 .x9 (by decide), hx9]
        have hs6_22 : s6.getReg .x22 = BitVec.ofNat 64 idx := by rw [hregs_s_s6 .x22 (by decide), hx22]
        have hstSibCh0 : Steps WidthImages.verifyImage s6 3 3 _ :=
          symRun_reloc vrSymVbcSibCh0 vrIndepVbcSibCh0 hsubSibCh0 s6 hpc6' trivial
        set s7a := vrSymVbcSibCh0.res.st.toState s6
          (vrSymVbcSibCh0.res.pc.eval s6 + (0x1000#64 + BitVec.ofNat 64 (4 * 137) - 0x1000#64))
        have hpc7a : s7a.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 140) := by
          simp only [s7a, SymState.toState_pc, vrSymVbcSibCh0.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 137)) 0xc#64
        have hs7a_5 : s7a.getReg .x5 = ADDR_CCAP + BitVec.ofNat 64 j := by
          simp only [s7a, SymState.toState_getReg, vrSymVbcSibCh0.res, RegFile.get, E.eval, BinOp.eval, hs6_26]
          rw [BitVec.add_comm]; rfl
        have hflbu2 : fetch WidthImages.verifyImage s7a = some (.base (.LBU .x6 .x5 0#12)) := by
          change fetch WidthImages.verifyImage (initialMachine.setPC s7a.pc)=_
          rw [hpc7a];rfl
        have haddr2 : s7a.getReg .x5 + signExtend12 0#12 = ADDR_CCAP + BitVec.ofNat 64 j := by
          rw [hs7a_5]; simp [signExtend12]
        have hval2 : accessValid (s7a.getReg .x5 + signExtend12 0#12) 1 = true := by
          rw [haddr2, show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add]
          exact accessValid_of_nat _ 1
            (by rw [bv_ofNat_toNat_small (n := 0x1320 + j) (by omega)]; unfold MEMORY_BYTES; omega)
            (Nat.mod_one _)
        have hstLbu2 := Steps.of_lbu hflbu2 hval2
        set s7b := (s7a.setReg .x6 ((s7a.getByte (s7a.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s7a.pc + 4#64)
        have hpc7b : s7b.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 141) := by
          change s7a.pc + 4#64 = _; rw [hpc7a, BitVec.add_assoc]; rfl
        have hmem7a : ∀ a, s7a.getMem a = s6.getMem a := SymState.memEq_of_nil vrMemNilVbcSibCh0 s6 _
        have hmem7b : ∀ a, s7b.getMem a = s6.getMem a := fun a => by
          dsimp only [s7b]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem7a]
        have hs7b_6 : s7b.getReg .x6 = BitVec.ofNat 64 cap := by
          dsimp only [s7b]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr2]
          have hgb : s7a.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = s6.getByte (ADDR_CCAP + BitVec.ofNat 64 j) := by
            unfold MachineState.getByte; rw [hmem7a]
          rw [hgb, hccap6]
          apply BitVec.eq_of_toNat_eq
          rw [bv_zeroExtend8_toNat, bv_ofNat_toNat_of_lt (by omega : cap < 2 ^ 64),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 8)]
        have hregs7a : RegsPreserved [.x5] s6 s7a := SymState.regsPreserved vrPresVbcSibCh0 s6 _
        have hregs7b : RegsPreserved [.x5, .x6] s6 s7b := by
          have rL2 : RegsPreserved [.x6] s7a s7b :=
            (setReg_regsPreserved (clob := [.x6]) (by decide) s7a _).trans
              (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
          exact hregs7a.trans rL2 (by decide) (by decide)
        have hs7b_26 : s7b.getReg .x26 = BitVec.ofNat 64 j := by rw [hregs7b .x26 (by decide), hs6_26]
        have hstSibCh1 : Steps WidthImages.verifyImage s7b 3 3 _ :=
          symRun_reloc vrSymVbcSibCh1 vrIndepVbcSibCh1 hsubSibCh1 s7b hpc7b trivial
        set s7c := vrSymVbcSibCh1.res.st.toState s7b
          (vrSymVbcSibCh1.res.pc.eval s7b + (0x1000#64 + BitVec.ofNat 64 (4 * 141) - 0x1000#64))
        have hpc7c : s7c.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 144) := by
          simp only [s7c, SymState.toState_pc, vrSymVbcSibCh1.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 141)) 0xc#64
        have hs7c_5 : s7c.getReg .x5 = ADDR_DIGITS + BitVec.ofNat 64 j := by
          simp only [s7c, SymState.toState_getReg, vrSymVbcSibCh1.res, RegFile.get, E.eval, BinOp.eval, hs7b_26]
          rw [BitVec.add_comm]; rfl
        have hflbu3 : fetch WidthImages.verifyImage s7c = some (.base (.LBU .x13 .x5 0#12)) := by
          change fetch WidthImages.verifyImage (initialMachine.setPC s7c.pc)=_
          rw [hpc7c];rfl
        have haddr3 : s7c.getReg .x5 + signExtend12 0#12 = ADDR_DIGITS + BitVec.ofNat 64 j := by
          rw [hs7c_5]; simp [signExtend12]
        have hval3 : accessValid (s7c.getReg .x5 + signExtend12 0#12) 1 = true := by
          rw [haddr3, show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add]
          exact accessValid_of_nat _ 1
            (by rw [bv_ofNat_toNat_small (n := 0x1300 + j) (by omega)]; unfold MEMORY_BYTES; omega)
            (Nat.mod_one _)
        have hstLbu3 := Steps.of_lbu hflbu3 hval3
        set s7d := (s7c.setReg .x13 ((s7c.getByte (s7c.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s7c.pc + 4#64)
        have hpc7d : s7d.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 145) := by
          change s7c.pc + 4#64 = _; rw [hpc7c, BitVec.add_assoc]; rfl
        have hmem7c : ∀ a, s7c.getMem a = s6.getMem a := fun a =>
          (SymState.memEq_of_nil vrMemNilVbcSibCh1 s7b _ a).trans (hmem7b a)
        have hmem7d : ∀ a, s7d.getMem a = s6.getMem a := fun a => by
          dsimp only [s7d]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem7c]
        have hs7d_13 : s7d.getReg .x13 = BitVec.ofNat 64 e := by
          dsimp only [s7d]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr3]
          have hgb : s7c.getByte (ADDR_DIGITS + BitVec.ofNat 64 j) = s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 j) := by
            unfold MachineState.getByte; rw [hmem7c]
          rw [hgb]
          apply BitVec.eq_of_toNat_eq
          rw [bv_zeroExtend8_toNat, hdig6, bv_ofNat_toNat_of_lt (by omega : e < 2 ^ 64)]
        have hregs7c : RegsPreserved [.x5] s7b s7c := SymState.regsPreserved vrPresVbcSibCh1 s7b _
        have hregs7d : RegsPreserved [.x5, .x6, .x13] s6 s7d := by
          have rbc : RegsPreserved [.x5, .x6] s6 s7c := hregs7b.trans hregs7c (by decide) (by decide)
          have rL3 : RegsPreserved [.x13] s7c s7d :=
            (setReg_regsPreserved (clob := [.x13]) (by decide) s7c _).trans
              (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
          exact rbc.trans rL3 (by decide) (by decide)
        have hs7d_6 : s7d.getReg .x6 = BitVec.ofNat 64 cap := by
          dsimp only [s7d]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hregs7c .x6 (by decide), hs7b_6]
        have hs7d_8 : s7d.getReg .x8 = BitVec.ofNat 64 layer := by rw [hregs7d .x8 (by decide), hs6_8]
        have hs7d_9 : s7d.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by rw [hregs7d .x9 (by decide), hs6_9]
        have hs7d_22 : s7d.getReg .x22 = BitVec.ofNat 64 idx := by rw [hregs7d .x22 (by decide), hs6_22]
        have hs7d_26 : s7d.getReg .x26 = BitVec.ofNat 64 j := by rw [hregs7d .x26 (by decide), hs6_26]
        have hstSibCh2 : Steps WidthImages.verifyImage s7d 10 10 _ :=
          symRun_reloc vrSymVbcSibCh2 vrIndepVbcSibCh2 hsubSibCh2 s7d hpc7d trivial
        set s7 := vrSymVbcSibCh2.res.st.toState s7d
          (vrSymVbcSibCh2.res.pc.eval s7d + (0x1000#64 + BitVec.ofNat 64 (4 * 145) - 0x1000#64))
        have hstSibCh : Steps WidthImages.verifyImage s6 18 18 s7 :=
          Steps.of_eq ((((hstSibCh0.trans hstLbu2).trans hstSibCh1).trans hstLbu3).trans hstSibCh2) rfl rfl
        have hregs7 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13] s6 s7 :=
          hregs7d.trans (SymState.regsPreserved vrPresVbcSibCh2 s7d _) (by decide) (by decide)
        have hmem7 : ∀ a, s7.getMem a = s6.getMem a := fun a =>
          (SymState.memEq_of_nil vrMemNilVbcSibCh2 s7d _ a).trans (hmem7d a)
        have hpc7 : s7.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 155) := by
          simp only [s7, SymState.toState_pc, vrSymVbcSibCh2.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 145)) 0x28#64
        have hs7_13 : s7.getReg .x13 = BitVec.ofNat 64 e := by
          rw [(SymState.regsPreserved vrPresVbcSibCh2 s7d _) .x13 (by decide), hs7d_13]
        have hs7_12 : s7.getReg .x12 = BitVec.ofNat 64 (cap - e) := by
          simp only [s7, SymState.toState_getReg, vrSymVbcSibCh2.res, RegFile.get, E.eval, BinOp.eval,
            hs7d_6, hs7d_13]
          exact bv_sub_nat_lt64 he_le (by omega)
        have hs7_10 : s7.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer (idx ^^^ 1) j 0 0 := by
          simp only [s7, SymState.toState_getReg, vrSymVbcSibCh2.res, RegFile.get, E.eval, BinOp.eval,
            hs7d_8, hs7d_22, hs7d_26, hsh12, hsh16, hsh28]
          rw [bv_ofNat_xor_64 hidx64]
          exact pack_bgsGuard_w0 layer (idx ^^^ 1) j hl16 (by omega) (by omega)
        have hs7_11 : s7.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
          simp only [s7, SymState.toState_getReg, vrSymVbcSibCh2.res, RegFile.get, E.eval, hs7d_9]
        -- 6. jal ra, run_chain (1 step) + runChain_spec (gSib)
        have hfJalRc2 : fetch WidthImages.verifyImage s7 = some (.base (.JAL .x1 0x874#21)) := by
          change fetch WidthImages.verifyImage (initialMachine.setPC s7.pc)=_
          rw [hpc7];rfl
        have hstJalRc2 := Steps.of_jal_ra hfJalRc2
        set s8 := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 0x874#21)
        have hpc8 : s8.pc = VR_PC_run_chain := by
          change s7.pc + signExtend21 0x874#21 = _; rw [hpc7]; decide
        have hs8_ra : s8.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 156) := by
          dsimp only [s8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc7]; decide
        have hregs_s6_s8 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13] s6 s8 := by
          have r8 : RegsPreserved [.x1] s7 s8 :=
            (setReg_regsPreserved (by decide) s7 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
          exact hregs7.trans r8 (by decide) (by decide)
        have hregs_s4_s8 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16] s4 s8 := by
          have r5 : RegsPreserved [.x1] s4 s5 :=
            (setReg_regsPreserved (by decide) s4 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
          have r46 : RegsPreserved [.x1, .x5, .x6, .x7, .x14, .x15, .x16] s4 s6 :=
            r5.trans hregs6 (by decide) (by decide)
          exact r46.trans hregs_s6_s8 (by decide) (by decide)
        have hrc2 := chain KIND_BGS_GUARD layer (bgsWord1 pos 0 owner) (idx ^^^ 1) j (cap - e) e (sigLayer.getD j 0)
          (by decide) hl16 (by omega) (by omega) (by omega) s8 hpc8
          (by dsimp only [s8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs7_10])
          (by dsimp only [s8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs7_11])
          (by dsimp only [s8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs7_12])
          (by dsimp only [s8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs7_13])
          (by rw [hregs_s6_s8 .x14 (by decide), hs6_14])
          (by rw [hregs_s6_s8 .x15 (by decide), hs6_15])
          (by rw [hregs_s6_s8 .x16 (by decide), hs6_16])
        rw [chainWireM_bgsGuard_eq] at hrc2
        have hPreRc2 : Steps WidthImages.verifyImage s3 (4 + (1 + 13) + 18 + 1) (4 + (1 + 13) + 18 + 1) s8 :=
          (((hstRdSib.trans (hstJalRsn.trans hstRsn)).trans hstSibCh).trans hstJalRc2)
        have hrc2Run := WidthLift.Run.steps_then hPreRc2 hrc2
        let PN : MachineState → Node → ExecCost → Prop := fun t res c =>
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 201) ∧
          t.getReg .x14 = nodeLo0 res ∧
          t.getReg .x15 = nodeLo1 res ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res) ∧
          RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x21, .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31] s t ∧
          MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
          c.steps ≤ 45 + 280 * rem ∧
          c.cycles ≤ 250 + 1600 * rem
        refine (WidthLift.Run.bind hrc2Run (m₂ := 45 + 280 * rem) (P₂ := fun _ _ _ => PN)
          (fun s9 gSib _ ⟨cRc2, ⟨hpc9, hs9_14, hs9_15, hs9_16, hregs9, hmem9, _⟩, _, _⟩ _ => by
            have hpc9' : s9.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 156) := by rw [hpc9, hs8_ra]; decide
            have hregs_s4_s9 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31] s4 s9 :=
              hregs_s4_s8.trans hregs9 (by decide) (by decide)
            have hregs_s_s9 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31] s s9 := by
              have r34 : RegsPreserved [.x10, .x23, .x24, .x25] s3 s4 := hregs4
              have r_s_s4 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31] s s4 :=
                hregs_s_s3.trans r34 (by decide) (by decide)
              exact r_s_s4.trans hregs_s4_s9 (by decide) (by decide)
            have hmem_s_s9 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s s9 := by
              have hm68 : MemEqOutside runChainMem s6 s8 := fun a _ => by
                dsimp only [s8]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem7 a]
              have hm_s8 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s s8 := hmem_s_s6.trans hm68
              exact hm_s8.trans hmem9
            have hs9_22 : s9.getReg .x22 = BitVec.ofNat 64 idx := by rw [hregs_s_s9 .x22 (by decide), hx22]
            have hs9_23 : s9.getReg .x23 = nodeLo0 gCur := by rw [hregs_s4_s9 .x23 (by decide), hs4_23]
            have hs9_24 : s9.getReg .x24 = nodeLo1 gCur := by rw [hregs_s4_s9 .x24 (by decide), hs4_24]
            have hs9_25 : s9.getReg .x25 = BitVec.ofNat 64 (nodeHiBit gCur) := by rw [hregs_s4_s9 .x25 (by decide), hs4_25]
            -- 7. vrBlkVbcBranch (3 steps)
            have hstBr : Steps WidthImages.verifyImage s9 3 3 _ :=
              symRun_reloc vrSymVbcBranch vrIndepVbcBranch hsubBr s9 hpc9' trivial
            set s10 := vrSymVbcBranch.res.st.toState s9
              (vrSymVbcBranch.res.pc.eval s9 + (0x1000#64 + BitVec.ofNat 64 (4 * 156) - 0x1000#64))
            have hregs10 : RegsPreserved [.x5, .x6] s9 s10 := SymState.regsPreserved vrPresVbcBranch s9 _
            have hmem10 : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil vrMemNilVbcBranch s9 _
            have hregs_s_s10 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31] s s10 :=
              hregs_s_s9.trans hregs10 (by decide) (by decide)
            have hs10_6 : s10.getReg .x6 = 0x1000#64 := by simp [s10, vrSymVbcBranch.res, RegFile.get, E.eval]
            have hs10_14 : s10.getReg .x14 = nodeLo0 gSib := by rw [hregs10 .x14 (by decide), hs9_14]
            have hs10_15 : s10.getReg .x15 = nodeLo1 gSib := by rw [hregs10 .x15 (by decide), hs9_15]
            have hs10_16 : s10.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gSib) := by rw [hregs10 .x16 (by decide), hs9_16]
            have hs10_23 : s10.getReg .x23 = nodeLo0 gCur := by rw [hregs10 .x23 (by decide), hs9_23]
            have hs10_24 : s10.getReg .x24 = nodeLo1 gCur := by rw [hregs10 .x24 (by decide), hs9_24]
            have hs10_25 : s10.getReg .x25 = BitVec.ofNat 64 (nodeHiBit gCur) := by rw [hregs10 .x25 (by decide), hs9_25]
            have hand1 : (BitVec.ofNat 64 idx &&& 1#64) = BitVec.ofNat 64 (idx % 2) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega),
                  show (1#64 : Word).toNat = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
                  bv_ofNat_toNat_small (by omega)]
            -- 8. Unify vrBlkVbcLeft (7 steps) and vrBlkVbcRight (6 steps)
            let left := if idx % 2 = 0 then gCur else gSib
            let right := if idx % 2 = 0 then gSib else gCur
            have hStepMid : ∃ (kMid : Nat) (s11 : MachineState),
                kMid ≤ 7 ∧
                Steps WidthImages.verifyImage s10 kMid kMid s11 ∧
                s11.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 172) ∧
                RegsPreserved [.x30] s10 s11 ∧
                MemEqOutside [(0x1000, 0x1040)] s10 s11 ∧
                s11.getReg .x30 = BitVec.ofNat 64 (hiMaskOf [left, right]) ∧
                s11.getReg .x6 = 0x1000#64 ∧
                s11.getMem 0x1010#64 = nodeLo0 left ∧
                s11.getMem 0x1018#64 = nodeLo1 left ∧
                s11.getMem 0x1020#64 = nodeLo0 right ∧
                s11.getMem 0x1028#64 = nodeLo1 right := by
              by_cases hev : idx % 2 = 0
              · have hleft : left = gCur := by simp [left, hev]
                have hright : right = gSib := by simp [right, hev]
                have hpc10 : s10.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 159) := by
                  simp only [s10, SymState.toState_pc, vrSymVbcBranch.res, E.eval, CmpOp.eval, BinOp.eval,
                    hs9_22, hand1, hev, show (BitVec.ofNat 64 0 != 0#64) = false by decide,
                    Bool.false_eq_true, ↓reduceIte]
                  exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 156)) 0xc#64
                have hoblL : vrSymVbcLeft.res.obligs s10 := by
                  simp only [Result.obligs, vrSymVbcLeft.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs10_6]
                  decide
                have hstL : Steps WidthImages.verifyImage s10 7 7 _ :=
                  symRun_reloc vrSymVbcLeft vrIndepVbcLeft hsubL s10 hpc10 hoblL
                set s11 := vrSymVbcLeft.res.st.toState s10
                  (vrSymVbcLeft.res.pc.eval s10 + (0x1000#64 + BitVec.ofNat 64 (4 * 159) - 0x1000#64))
                have hpc11 : s11.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 172) := by
                  simp only [s11, SymState.toState_pc, vrSymVbcLeft.res, E.eval]
                  exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 159)) 0x34#64
                have hmem11_out : MemEqOutside [(0x1000, 0x1040)] s10 s11 := by
                  apply hbufMemEq_of_write8; intro a hne
                  simp only [s11, SymState.toState_getMem, vrSymVbcLeft.res, memEval, Addr.eval, E.eval, hs10_6]
                  simp [hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1]
                refine ⟨7, s11, le_rfl, hstL, hpc11, SymState.regsPreserved vrPresVbcLeft s10 _, hmem11_out, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · simp only [s11, SymState.toState_getReg, vrSymVbcLeft.res, RegFile.get, E.eval, BinOp.eval,
                    hs10_25, hs10_16, hsh1, hleft, hright]
                  exact pack_hiPair gCur gSib
                · exact (SymState.regsPreserved vrPresVbcLeft s10 _) .x6 (by decide) |>.trans hs10_6
                · simp [s11, vrSymVbcLeft.res, memEval, Addr.eval, E.eval, hs10_6, hs10_23, hleft]
                · simp [s11, vrSymVbcLeft.res, memEval, Addr.eval, E.eval, hs10_6, hs10_24, hleft]
                · simp [s11, vrSymVbcLeft.res, memEval, Addr.eval, E.eval, hs10_6, hs10_14, hright]
                · simp [s11, vrSymVbcLeft.res, memEval, Addr.eval, E.eval, hs10_6, hs10_15, hright]
              · have hmod1 : idx % 2 = 1 := by omega
                have hleft : left = gSib := by simp [left, hmod1]
                have hright : right = gCur := by simp [right, hmod1]
                have hpc10 : s10.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 166) := by
                  simp only [s10, SymState.toState_pc, vrSymVbcBranch.res, E.eval, CmpOp.eval, BinOp.eval,
                    hs9_22, hand1, hmod1, show (BitVec.ofNat 64 1 != 0#64) = true by decide, ↓reduceIte]
                  exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 156)) 0x28#64
                have hoblR : vrSymVbcRight.res.obligs s10 := by
                  simp only [Result.obligs, vrSymVbcRight.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs10_6]
                  decide
                have hstR : Steps WidthImages.verifyImage s10 6 6 _ :=
                  symRun_reloc vrSymVbcRight vrIndepVbcRight hsubR s10 hpc10 hoblR
                set s11 := vrSymVbcRight.res.st.toState s10
                  (vrSymVbcRight.res.pc.eval s10 + (0x1000#64 + BitVec.ofNat 64 (4 * 166) - 0x1000#64))
                have hpc11 : s11.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 172) := by
                  simp only [s11, SymState.toState_pc, vrSymVbcRight.res, E.eval]
                  exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 166)) 0x18#64
                have hmem11_out : MemEqOutside [(0x1000, 0x1040)] s10 s11 := by
                  apply hbufMemEq_of_write8; intro a hne
                  simp only [s11, SymState.toState_getMem, vrSymVbcRight.res, memEval, Addr.eval, E.eval, hs10_6]
                  simp [hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1]
                refine ⟨6, s11, by omega, hstR, hpc11, SymState.regsPreserved vrPresVbcRight s10 _, hmem11_out, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · simp only [s11, SymState.toState_getReg, vrSymVbcRight.res, RegFile.get, E.eval, BinOp.eval,
                    hs10_25, hs10_16, hsh1, hleft, hright]
                  exact pack_hiPair gSib gCur
                · exact (SymState.regsPreserved vrPresVbcRight s10 _) .x6 (by decide) |>.trans hs10_6
                · simp [s11, vrSymVbcRight.res, memEval, Addr.eval, E.eval, hs10_6, hs10_14, hleft]
                · simp [s11, vrSymVbcRight.res, memEval, Addr.eval, E.eval, hs10_6, hs10_15, hleft]
                · simp [s11, vrSymVbcRight.res, memEval, Addr.eval, E.eval, hs10_6, hs10_23, hright]
                · simp [s11, vrSymVbcRight.res, memEval, Addr.eval, E.eval, hs10_6, hs10_24, hright]
            obtain ⟨kMid, s11, hkMid, hstMid, hpc11, hregs11, hmem11_out, hs11_30, hs11_6, hs11_m10, hs11_m18, hs11_m20, hs11_m28⟩ := hStepMid
            have hregs_s_s11 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31] s s11 :=
              hregs_s_s10.trans hregs11 (by decide) (by decide)
            have hs11_8 : s11.getReg .x8 = BitVec.ofNat 64 layer := by rw [hregs_s_s11 .x8 (by decide), hx8]
            have hs11_9 : s11.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by rw [hregs_s_s11 .x9 (by decide), hx9]
            have hs11_21 : s11.getReg .x21 = BitVec.ofNat 64 h0 := by rw [hregs_s_s11 .x21 (by decide), hx21]
            have hs11_22 : s11.getReg .x22 = BitVec.ofNat 64 idx := by rw [hregs_s_s11 .x22 (by decide), hx22]
            have hs11_26 : s11.getReg .x26 = BitVec.ofNat 64 j := by
              rw [hregs11 .x26 (by decide), hregs10 .x26 (by decide), hregs9 .x26 (by decide)]
              dsimp only [s8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                hregs7 .x26 (by decide), hs6_26]
            -- 9. vrBlkVbcGo (19 steps)
            have hoblGo : vrSymVbcGo.res.obligs s11 := by
              simp only [Result.obligs, vrSymVbcGo.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs11_6]
              decide
            have hstGo : Steps WidthImages.verifyImage s11 19 19 _ :=
              symRun_reloc vrSymVbcGo vrIndepVbcGo hsubGo s11 hpc11 hoblGo
            set s12 := vrSymVbcGo.res.st.toState s11
              (vrSymVbcGo.res.pc.eval s11 + (0x1000#64 + BitVec.ofNat 64 (4 * 172) - 0x1000#64))
            have hregs12 : RegsPreserved [.x5, .x7, .x10, .x11, .x12, .x22, .x30] s11 s12 :=
              SymState.regsPreserved vrPresVbcGo s11 _
            have hregs_s_s12 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31] s s12 :=
              hregs_s_s11.trans hregs12 (by decide) (by decide)
            have hpc12 : s12.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 191) := by
              simp only [s12, SymState.toState_pc, vrSymVbcGo.res, E.eval]
              exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 172)) 0x4c#64
            have hmem_s_s12 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s s12 := by
              have hm9_10 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s9 s10 := fun a _ => hmem10 a
              have hm10_11 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s10 s11 :=
                memEqOutside_mono hmem11_out (by simp)
              have hm11_12 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s11 s12 := by
                refine memEqOutside_mono (r₁ := [(0x1000, 0x1040)]) ?_ (by simp)
                apply hbufMemEq_of_write8; intro a hne
                simp only [s12, SymState.toState_getMem, vrSymVbcGo.res, memEval, Addr.eval, E.eval, hs11_6]
                simp [hne.1, hne.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2]
              exact ((hmem_s_s9.trans hm9_10).trans hm10_11).trans hm11_12
            have hs12_5 : s12.getReg .x5 = 0#64 := by simp [s12, vrSymVbcGo.res, RegFile.get, E.eval]
            have hs12_10 : s12.getReg .x10 = ADDR_HBUF := by simp [s12, vrSymVbcGo.res, RegFile.get, E.eval]; rfl
            have hs12_11 : s12.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s12, vrSymVbcGo.res, RegFile.get, E.eval]
            have hs12_12 : s12.getReg .x12 = ADDR_HOUT := by simp [s12, vrSymVbcGo.res, RegFile.get, E.eval]; rfl
            have hvalid : hashArgumentsValid s12 = true :=
              hashArgumentsValid_of s12 ADDR_HBUF ADDR_HOUT 1 hs12_10 hs12_11 hs12_12
                (by decide) (by decide) (by decide) (by decide) (by decide)
            have hquery : hashInput s12 = wireBgsNode pos 0 layer owner j (idx / 2) left right := by
              rw [hashInput_eq_mkQuery s12 ADDR_HBUF 1 (by decide) hs12_10 hs12_11 (by decide) (by decide)]
              unfold wireBgsNode wireCircuit
              apply mkQuery_congr; intro q hq
              have hcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
              rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide]
                simp only [s12, SymState.toState_getMem, vrSymVbcGo.res, memEval, Addr.eval, E.eval, BinOp.eval,
                  hs11_6, hs11_8, hs11_22, hs11_26, hs11_30, hsh1, hsh12, hsh16, hsh28, hsh40,
                  bv_ofNat_shr_small (by omega : idx < 0x10000000), ↓reduceIte]
                exact pack_bgsNode_w0 layer (idx / 2) j left right hl16 (by omega) (by omega)
              · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide]
                simp only [s12, SymState.toState_getMem, vrSymVbcGo.res, memEval, Addr.eval, E.eval,
                  hs11_6, hs11_9, Nat.reduceEqDiff, ↓reduceIte]
                rfl
              · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide]
                simp only [s12, SymState.toState_getMem, vrSymVbcGo.res, memEval, Addr.eval, E.eval,
                  hs11_6, Nat.reduceEqDiff, ↓reduceIte, hs11_m10]
                rfl
              · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide]
                simp only [s12, SymState.toState_getMem, vrSymVbcGo.res, memEval, Addr.eval, E.eval,
                  hs11_6, Nat.reduceEqDiff, ↓reduceIte, hs11_m18]
                rfl
              · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide]
                simp only [s12, SymState.toState_getMem, vrSymVbcGo.res, memEval, Addr.eval, E.eval,
                  hs11_6, Nat.reduceEqDiff, ↓reduceIte, hs11_m20]
                rfl
              · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide]
                simp only [s12, SymState.toState_getMem, vrSymVbcGo.res, memEval, Addr.eval, E.eval,
                  hs11_6, Nat.reduceEqDiff, ↓reduceIte, hs11_m28]
                rfl
              · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide]
                simp only [s12, SymState.toState_getMem, vrSymVbcGo.res, memEval, Addr.eval, E.eval,
                  hs11_6, Nat.reduceEqDiff, ↓reduceIte]
                rfl
              · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 by decide]
                simp only [s12, SymState.toState_getMem, vrSymVbcGo.res, memEval, Addr.eval, E.eval,
                  hs11_6, Nat.reduceEqDiff, ↓reduceIte]
                rfl
            have hPreEcall : Steps WidthImages.verifyImage s9 (3 + kMid + 19) (3 + kMid + 19) s12 :=
              (hstBr.trans hstMid).trans hstGo
            have hNodeRun := WidthLift.Run.steps_then hPreEcall (gate _ _ hpc12 hs12_5 hvalid hquery)
            -- 10. Compose with vrBlkVbcPost + IH
            let PPost : MachineState → Node → ExecCost → Prop := fun t res c =>
              t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 201) ∧
              t.getReg .x14 = nodeLo0 res ∧
              t.getReg .x15 = nodeLo1 res ∧
              t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res) ∧
              RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x21, .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31] s t ∧
              MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
              c.steps ≤ 9 + 280 * rem ∧
              c.cycles ≤ 9 + 1600 * rem
            refine (WidthLift.Run.bind hNodeRun (m₂ := 9 + 280 * rem) (P₂ := fun _ _ _ => PPost)
              (fun sHash mAns _ ⟨_, ⟨hsHash_eq, _⟩, _, _⟩ _ => by
                have hpcH : sHash.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 192) := by
                  rw [hsHash_eq, writeHash_pc, hpc12, BitVec.add_assoc]; rfl
                have hstPost : Steps WidthImages.verifyImage sHash 9 9 _ :=
                  symRun_reloc vrSymVbcPost vrIndepVbcPost hsubPost sHash hpcH trivial
                set s13 := vrSymVbcPost.res.st.toState sHash
                  (vrSymVbcPost.res.pc.eval sHash + (0x1000#64 + BitVec.ofNat 64 (4 * 192) - 0x1000#64))
                have hregs13 : RegsPreserved [.x5, .x6, .x14, .x15, .x16, .x21] sHash s13 :=
                  SymState.regsPreserved vrPresVbcPost sHash _
                have hmem13 : ∀ a, s13.getMem a = sHash.getMem a := SymState.memEq_of_nil vrMemNilVbcPost sHash _
                have hwWords := writeHash_hout_words s12 mAns hs12_12
                have hs13_14 : s13.getReg .x14 = nodeLo0 (ansNode mAns) := by
                  simp only [s13, SymState.toState_getReg, vrSymVbcPost.res, RegFile.get, E.eval]
                  rw [hsHash_eq]; exact hwWords.1
                have hs13_15 : s13.getReg .x15 = nodeLo1 (ansNode mAns) := by
                  simp only [s13, SymState.toState_getReg, vrSymVbcPost.res, RegFile.get, E.eval]
                  rw [hsHash_eq]; exact hwWords.2.1
                have hs13_16 : s13.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNode mAns)) := by
                  simp only [s13, SymState.toState_getReg, vrSymVbcPost.res, RegFile.get, E.eval]
                  rw [hsHash_eq, hwWords.2.2.1]; exact nodeHiBit_eq_and1 mAns
                have hregs_s12_s13 : RegsPreserved [.x5, .x6, .x14, .x15, .x16, .x21] s12 s13 :=
                  (writeHash_regsPreserved [] s12 mAns).trans (hsHash_eq ▸ hregs13) (by simp) (by simp)
                have hregs_s_s13 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x21, .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31] s s13 :=
                  hregs_s_s12.trans hregs_s12_s13 (by decide) (by decide)
                have hmem_s12_sHash : MemEqOutside [(0x1200, 0x1220)] s12 sHash := by
                  rw [hsHash_eq]; exact writeHash_memEqOutside_hout s12 mAns hs12_12
                have hmem_s_s13 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s s13 := by
                  have hm2 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s12 sHash :=
                    memEqOutside_mono hmem_s12_sHash (by simp)
                  exact (hmem_s_s12.trans hm2).trans (fun a _ => hmem13 a)
                have hs12_21 : s12.getReg .x21 = BitVec.ofNat 64 h0 := by rw [hregs12 .x21 (by decide), hs11_21]
                have hsHash_21 : sHash.getReg .x21 = BitVec.ofNat 64 h0 := by rw [hsHash_eq, writeHash_getReg, hs12_21]
                have hslt : BitVec.slt (BitVec.ofNat 64 h0 + 1#64) 6#64 = decide (h0 + 1 < 6) := by
                  rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add,
                      show (6#64 : Word) = BitVec.ofNat 64 6 by rfl]
                  exact bv_ofNat_slt_small (by omega) (by decide)
                have hpc13 : s13.pc = if rem = 0 then 0x1000#64 + BitVec.ofNat 64 (4 * 201) else VR_PC_ver_bgs_climb := by
                  simp only [s13, SymState.toState_pc, vrSymVbcPost.res, E.eval, CmpOp.eval, BinOp.eval,
                    hsHash_21, hslt]
                  by_cases hrem0 : rem = 0
                  · have h6 : ¬ (h0 + 1 < 6) := by unfold BGS_L at hsum; omega
                    simp only [hrem0, ↓reduceIte, h6]
                    exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 192)) 0x24#64
                  · have hlt6 : h0 + 1 < 6 := by unfold BGS_L at hsum; omega
                    simp only [hrem0, ↓reduceIte, hlt6, VR_PC_ver_bgs_climb]
                    decide
                have hdisj13 : ∀ rng ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)), 0x1000 ≤ rng.1 := by
                  intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl <;> decide
                have hsig13 : ∀ k < 7, SigNodeAt s13 (sigBase + k) (sigLayer.getD k 0) := by
                  intro k hk
                  have hklt : sigBase + k < TOTAL_NODES := by unfold BGS_L at hsigBound; omega
                  exact InputsIntact.sigNodeAt
                    (InputsIntact.of_memEqOutside (InputsIntact.refl s) hmem_s_s13 hdisj13) hklt (hsig k hk)
                have hccap13 : ∀ k < 7, s13.getByte (ADDR_CCAP + BitVec.ofNat 64 k) = BitVec.ofNat 8 (bgsCap k) := by
                  intro k hk
                  have heq := hmem_s_s13.getByte (fun rng hrng => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                    rcases hrng with rfl | rfl <;> decide) (ADDR_CCAP + BitVec.ofNat 64 k)
                    (fun rng hrng => by
                      rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                      rcases hrng with rfl | rfl <;> omega)
                  rw [heq]; exact hccap k hk
                have hdig13 : ∀ k : Fin 7, (s13.getByte (ADDR_DIGITS + BitVec.ofNat 64 k.val)).toNat = (cw k).val := by
                  intro k
                  have heq := hmem_s_s13.getByte (fun rng hrng => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                    rcases hrng with rfl | rfl <;> decide) (ADDR_DIGITS + BitVec.ofNat 64 k.val)
                    (fun rng hrng => by
                      rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                      rcases hrng with rfl | rfl <;> omega)
                  rw [heq]; exact hdig k
                have hs12_22 : s12.getReg .x22 = BitVec.ofNat 64 (idx / 2) := by
                  simp only [s12, SymState.toState_getReg, vrSymVbcGo.res, RegFile.get, E.eval, BinOp.eval,
                    hs11_22, hsh1]
                  exact bv_ofNat_shr_small (by omega)
                have hs13_22 : s13.getReg .x22 = BitVec.ofNat 64 (idx / 2) := by
                  rw [hregs13 .x22 (by decide), hsHash_eq, writeHash_getReg, hs12_22]
                have hidx2_rem : idx / 2 < 2 ^ rem :=
                  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← pow_succ]; exact hidx)
                have hrec := ih (h0 + 1) (idx / 2) (ansNode mAns) s13 (by omega) hidx2_rem hpc13
                  (by rw [hregs_s_s13 .x4 (by decide), hx4])
                  (by rw [hregs_s_s13 .x8 (by decide), hx8])
                  (by rw [hregs_s_s13 .x9 (by decide), hx9])
                  (by rw [hregs_s_s13 .x20 (by decide), hx20])
                  (by simp only [s13, SymState.toState_getReg, vrSymVbcPost.res, RegFile.get, E.eval, BinOp.eval, hsHash_21]
                      exact bv_ofNat_add h0 1)
                  hs13_22 hs13_14 hs13_15 hs13_16 hsig13 hccap13 hdig13
                refine (WidthLift.Run.steps_then hstPost hrec).conseq (m₂ := 9 + 280 * rem) (by omega) ?_
                rintro t res c ⟨cPost, ⟨htpc, ht14, ht15, ht16, hrt, hmt, hst, hcy⟩, _, rfl⟩ _
                refine ⟨htpc, ht14, ht15, ht16, hregs_s_s13.trans hrt (fun _ h => h) (fun _ h => h),
                  hmem_s_s13.trans hmt, ?_, ?_⟩
                · simp only [WidthLift.plain,ExecCost.add]; omega
                · simp only [WidthLift.plain,ExecCost.add]; omega)).conseq (m₂ := 45 + 280 * rem) (by omega) ?_
            rintro t res c ⟨sHash, mAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _,
              ⟨htpc, ht14, ht15, ht16, hrt, hmt, hst, hcy⟩, _, rfl⟩ _
            refine ⟨htpc, ht14, ht15, ht16, hrt, hmt, ?_, ?_⟩
            · simp only [WidthLift.plain,ExecCost.add]; omega
            · simp only [WidthLift.plain,ExecCost.add, blocks_wireBgsNode, ORACLE_QUERY_RISCV_CYCLES]; omega)).conseq
          (m₂ := 170 + 280 * rem) (by omega) ?_
        rintro t res c ⟨s9, gSib, c1, c2, ⟨cR2, ⟨_, _, _, _, _, _, hcostR2⟩, _, rfl⟩, _,
          ⟨htpc, ht14, ht15, ht16, hrt, hmt, hst, hcy⟩, _, rfl⟩ _
        have ⟨hstR2, hcyR2⟩ := hcostR2 ▸ runChain_cost_le e
        refine ⟨htpc, ht14, ht15, ht16, hrt, hmt, ?_, ?_⟩
        · simp only [WidthLift.plain,ExecCost.add]; omega
        · simp only [WidthLift.plain,ExecCost.add]; omega)).conseq (m₂ := 280 * (rem + 1)) (by omega) ?_
    rintro t res c ⟨s3, gCur, c1, c2, ⟨cR1, ⟨_, _, _, _, _, _, hcostR1⟩, _, rfl⟩, _,
      ⟨htpc, ht14, ht15, ht16, hrt, hmt, hst, hcy⟩, _, rfl⟩ _
    have ⟨hstR1, hcyR1⟩ := hcostR1 ▸ runChain_cost_le cap
    refine ⟨htpc, ht14, ht15, ht16, hrt, hmt, ?_, ?_⟩
    · simp only [WidthLift.plain,ExecCost.add]; omega
    · simp only [WidthLift.plain,ExecCost.add]; omega
end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
