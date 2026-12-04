import ShrincsGolfCandidate.Bgs4.Machine.WidthForestClimb
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Rv Base Wire Codebook Scheme Images
open TablesAndCtrs SigMem CodebookHelpers VerTree Security.FiniteTable VerifyProof
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
open private bv_ofNat_toNat_small pack_bgsWord1 pack_bgsGuard_w0 chainWireM_bgsGuard_eq InputsIntact.refl InputsIntact.of_memEqOutside InputsIntact.sigNodeAt vrBlkVblBranch vrBlkVblOwnNorm vrBlkVblOwnTop vrBlkVblRdLf vrBlkVblChLf vrIndepVblBranch vrIndepVblOwnNorm vrIndepVblOwnTop vrIndepVblRdLf vrIndepVblChLf vrPresVblBranch vrPresVblOwnNorm vrPresVblOwnTop vrPresVblRdLf vrPresVblChLf vrMemNilVblBranch vrMemNilVblOwnNorm vrMemNilVblOwnTop vrMemNilVblRdLf vrMemNilVblChLf vrBlkVblRank0 vrIndepVblRank0 vrPresVblRank0 vrMemNilVblRank0 memEqOutside_mono runChain_cost_le bv_sub_nat_lt64 sliceNodes_getD hMsgW1_extract6 decodeHMsg_fields getByte_ld_bu6_ccap getByte_ld_bu6_dig mul_nat_6_ofNat RanksAt verBgsLayerMem from ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
theorem verBgsLayer_pre_simRun (chain : Chain) (ans : BitVec 256) (gd : GoodDigest) (hdec : decodeHMsg ans = some gd)
    (nodes : Fin TOTAL_NODES → Node) (layer : Nat) (hl : layer < BGS_R)
    (s : MachineState)
    (hpc : s.pc = 0x10b4)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 gd.pos.toNat)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase layer))
    (hx27 : s.getReg .x27 = hMsgW1 ans)
    (hnodes : ∀ k : Fin TOTAL_NODES, SigNodeAt s k.val (nodes k))
    (hccap : CCapTableAt s) (hdig2 : ∀ j : Fin 7, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (bgsUnrank (gd.ranks ⟨layer,hl⟩) j).val) :
    let owner := if layer = 0 then gd.uIdx.val else if hlt : layer - 1 < BGS_R then (gd.leaves ⟨layer - 1, hlt⟩).val else 0
    let leaf := (gd.leaves ⟨layer, hl⟩).val
    let cw := bgsUnrank (gd.ranks ⟨layer, hl⟩)
    let sigLayer := sliceNodes nodes (bgsLayerSigBase layer) (BGS_L + 1)
    WidthLift.Run WidthImages.verifyImage s
      (bgsGuardChainM gd.pos.toNat layer owner BGS_L leaf
        (bgsCap BGS_L - (cw ⟨6, by decide⟩).val) (cw ⟨6, by decide⟩).val (sigLayer.getD BGS_L 0))
      160
      (fun s6 gEnd c =>
        s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 79) ∧
        s6.getReg .x9 = BitVec.ofNat 64 (bgsWord1 gd.pos.toNat 0 owner) ∧
        s6.getReg .x14 = nodeLo0 gEnd ∧
        s6.getReg .x15 = nodeLo1 gEnd ∧
        s6.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gEnd) ∧
        s6.getReg .x18 = BitVec.ofNat 64 owner ∧
        s6.getReg .x19 = BitVec.ofNat 64 leaf ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x18, .x19, .x28, .x29, .x30, .x31] s s6 ∧
        MemEqOutside verBgsLayerMem s s6 ∧
        (∀ j : Fin 7, (s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (cw j).val) ∧
        c.steps ≤ 160 ∧
        c.cycles ≤ 820) := by
  intro owner leaf cw sigLayer
  have ⟨hf_pos, hf_u, hf_lf, hf_rk⟩ := decodeHMsg_fields hdec
  have hl8 : layer < 8 := hl
  have hl16 : layer < 16 := by omega
  have hpos37 : gd.pos.toNat < 2 ^ 37 := gd.pos.isLt
  have hleaf_lt : leaf < BGS_T := (gd.leaves ⟨layer, hl⟩).isLt
  have hleaf_4096 : leaf < 4096 := lt_trans hleaf_lt (by decide)
  have hown_lt : owner < BGS_T := by
    dsimp only [owner]
    split_ifs with h0 h1
    · exact lt_of_lt_of_le gd.uIdx.isLt (by decide : BGS_O ≤ BGS_T)
    · exact (gd.leaves ⟨layer - 1, h1⟩).isLt
    · omega
  have hsigBound : bgsLayerSigBase layer + (BGS_L + 1) ≤ TOTAL_NODES := by
    unfold bgsLayerSigBase BGS_R BGS_L TOTAL_NODES at *; omega
  have hsig_slice : ∀ j < 7, SigNodeAt s (bgsLayerSigBase layer + j) (sigLayer.getD j 0) := by
    intro j hj
    dsimp only [sigLayer]
    rw [sliceNodes_getD nodes _ _ j (by unfold BGS_L; omega) hsigBound]
    exact hnodes ⟨bgsLayerSigBase layer + j, by unfold BGS_L at hsigBound; omega⟩
  have hsubBr : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 45)) vrBlkVblBranch :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hsubOwnNorm : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 46)) vrBlkVblOwnNorm :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hsubOwnTop : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 52)) vrBlkVblOwnTop :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hsubRdLf : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 54)) vrBlkVblRdLf :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hsubChLf : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 62)) vrBlkVblChLf :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  let s2 := s
  have hpc2' : s2.pc=0x1000#64+BitVec.ofNat 64 (4*45) := hpc
  have hregs_s_s2 : RegsPreserved [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x28,.x29,.x30,.x31] s s2 := RegsPreserved.refl _ _
  have hmem_s_s2 : MemEqOutside bgsUnrankMem s s2 := MemEqOutside.refl _ _
  have hs2_8 : s2.getReg .x8=BitVec.ofNat 64 layer := hx8
  have hs2_27 : s2.getReg .x27=hMsgW1 ans := hx27
  -- 3. vrBlkVblBranch + unify vrBlkVblOwnNorm (6) and vrBlkVblOwnTop (2)
  have hstBr : Steps WidthImages.verifyImage s2 1 1 _ := symRun_reloc vrSymVblBranch vrIndepVblBranch hsubBr s2 hpc2' trivial
  set s2b := vrSymVblBranch.res.st.toState s2 (vrSymVblBranch.res.pc.eval s2 + (0x1000#64 + BitVec.ofNat 64 (4 * 45) - 0x1000#64))
  have hregs2b : RegsPreserved ([] : List Reg) s2 s2b := SymState.regsPreserved vrPresVblBranch s2 _
  have hmem2b : ∀ a, s2b.getMem a = s2.getMem a := SymState.memEq_of_nil vrMemNilVblBranch s2 _
  have hs2b_27 : s2b.getReg .x27 = hMsgW1 ans := by rw [hregs2b .x27 (by decide), hs2_27]
  have hStepOwn : ∃ (kOwn cOwn : Nat) (s3a : MachineState),
      kOwn ≤ 6 ∧ cOwn ≤ 9 ∧
      Steps WidthImages.verifyImage s2b kOwn cOwn s3a ∧
      s3a.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 54) ∧
      RegsPreserved [.x5, .x6, .x18] s2b s3a ∧
      (∀ a, s3a.getMem a = s2b.getMem a) ∧
      s3a.getReg .x18 = BitVec.ofNat 64 owner := by
    by_cases hl0 : layer = 0
    · have hown0 : owner = gd.uIdx.val := by simp [owner, hl0]
      have hpc2b : s2b.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 52) := by
        simp only [s2b, SymState.toState_pc, vrSymVblBranch.res, E.eval, CmpOp.eval, hs2_8, hl0]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 45)) 0x1c#64
      have hstTop : Steps WidthImages.verifyImage s2b 2 2 _ :=
        symRun_reloc vrSymVblOwnTop vrIndepVblOwnTop hsubOwnTop s2b hpc2b trivial
      set s3a := vrSymVblOwnTop.res.st.toState s2b (vrSymVblOwnTop.res.pc.eval s2b + (0x1000#64 + BitVec.ofNat 64 (4 * 52) - 0x1000#64))
      refine ⟨2, 2, s3a, by omega, by omega, hstTop, ?_,
        (SymState.regsPreserved vrPresVblOwnTop s2b _).trans (RegsPreserved.refl ([] : List Reg) _) (by decide) (by simp),
        SymState.memEq_of_nil vrMemNilVblOwnTop s2b _, ?_⟩
      · simp only [s3a, SymState.toState_pc, vrSymVblOwnTop.res, E.eval]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 52)) 8#64
      · simp only [s3a, SymState.toState_getReg, vrSymVblOwnTop.res, RegFile.get, E.eval, BinOp.eval, hs2b_27]
        rw [show (48#64 : Word).toNat % 64 = 48 by rfl, hMsgW1_extract6 ans 48 (by omega), hown0, hf_u]
        rfl
    · have hl1 : layer - 1 < BGS_R := by omega
      have hown1 : owner = (gd.leaves ⟨layer - 1, hl1⟩).val := by simp [owner, hl0, hl1]
      have hs2_8_ne : (BitVec.ofNat 64 layer == 0#64) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        have h1 := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_small (by omega)] at h1
        exact hl0 h1
      have hpc2b : s2b.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 46) := by
        simp only [s2b, SymState.toState_pc, vrSymVblBranch.res, E.eval, CmpOp.eval, hs2_8, hs2_8_ne]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 45)) 4#64
      have hstNorm : Steps WidthImages.verifyImage s2b 6 9 _ :=
        Steps.of_eq (symRun_reloc vrSymVblOwnNorm vrIndepVblOwnNorm hsubOwnNorm s2b hpc2b trivial) (by decide) (by decide)
      set s3a := vrSymVblOwnNorm.res.st.toState s2b (vrSymVblOwnNorm.res.pc.eval s2b + (0x1000#64 + BitVec.ofNat 64 (4 * 46) - 0x1000#64))
      have hs2b_8 : s2b.getReg .x8 = BitVec.ofNat 64 layer := by rw [hregs2b .x8 (by decide), hs2_8]
      refine ⟨6, 9, s3a, by omega, by omega, hstNorm, ?_, SymState.regsPreserved vrPresVblOwnNorm s2b _,
        SymState.memEq_of_nil vrMemNilVblOwnNorm s2b _, ?_⟩
      · simp only [s3a, SymState.toState_pc, vrSymVblOwnNorm.res, E.eval]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 46)) 0x20#64
      · simp only [s3a, SymState.toState_getReg, vrSymVblOwnNorm.res, RegFile.get, E.eval, BinOp.eval,
          hs2b_8, hs2b_27]
        have hsub1 : BitVec.ofNat 64 layer + 18446744073709551615#64 = BitVec.ofNat 64 (layer - 1) := by
          rw [show (18446744073709551615#64 : Word) = -1#64 by decide, ← BitVec.sub_eq_add_neg]
          exact bv_sub_nat_lt64 (by omega) (by omega)
        rw [hsub1, mul_nat_6_ofNat (layer - 1) (by omega),
            bv_ofNat_toNat_small (by omega : 6 * (layer - 1) < 0x10000000),
            Nat.mod_eq_of_lt (by omega : 6 * (layer - 1) < 64),
            hMsgW1_extract6 ans (6 * (layer - 1)) (by omega), hown1, hf_lf]
        rfl
  obtain ⟨kOwn, cOwn, s3a, hkOwn, hcOwn, hstOwn, hpc3a, hregs3a, hmem3a, hs3a_18⟩ := hStepOwn
  -- 4. vrBlkVblRdLf (7 steps, 10 cycles) + jal rsn (1 step) + readSigNode (13 steps)
  have hregs_s_s2b : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31] s s2b :=
    hregs_s_s2.trans hregs2b (by decide) (by decide)
  have hregs_s_s3a : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x18, .x28, .x29, .x30, .x31] s s3a :=
    hregs_s_s2b.trans hregs3a (by decide) (by decide)
  have hs3a_4  : s3a.getReg .x4  = BitVec.ofNat 64 gd.pos.toNat := by rw [hregs_s_s3a .x4  (by decide), hx4]
  have hs3a_8  : s3a.getReg .x8  = BitVec.ofNat 64 layer := by rw [hregs_s_s3a .x8  (by decide), hx8]
  have hs3a_20 : s3a.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase layer) := by rw [hregs_s_s3a .x20 (by decide), hx20]
  have hs3a_27 : s3a.getReg .x27 = hMsgW1 ans := by rw [hregs_s_s3a .x27 (by decide), hx27]
  have hstRdLf : Steps WidthImages.verifyImage s3a 7 10 _ :=
    Steps.of_eq (symRun_reloc vrSymVblRdLf vrIndepVblRdLf hsubRdLf s3a hpc3a trivial) (by decide) (by decide)
  set s3 := vrSymVblRdLf.res.st.toState s3a (vrSymVblRdLf.res.pc.eval s3a + (0x1000#64 + BitVec.ofNat 64 (4 * 54) - 0x1000#64))
  have hregs3 : RegsPreserved [.x5, .x6, .x9, .x10, .x19] s3a s3 := SymState.regsPreserved vrPresVblRdLf s3a _
  have hmem3 : ∀ a, s3.getMem a = s3a.getMem a := SymState.memEq_of_nil vrMemNilVblRdLf s3a _
  have hpc3 : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 61) := by
    simp only [s3, SymState.toState_pc, vrSymVblRdLf.res, E.eval]
    exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 54)) 0x1c#64
  have hs3_9 : s3.getReg .x9 = BitVec.ofNat 64 (bgsWord1 gd.pos.toNat 0 owner) := by
    simp only [s3, SymState.toState_getReg, vrSymVblRdLf.res, RegFile.get, E.eval, BinOp.eval, hs3a_4, hs3a_18]
    rw [show (48#64 : Word).toNat % 64 = 48 by rfl]
    exact pack_bgsWord1 gd.pos.toNat owner hpos37 hown_lt
  have hs3_19 : s3.getReg .x19 = BitVec.ofNat 64 leaf := by
    simp only [s3, SymState.toState_getReg, vrSymVblRdLf.res, RegFile.get, E.eval, BinOp.eval, hs3a_8, hs3a_27]
    dsimp only [leaf]
    rw [mul_nat_6_ofNat layer (by omega), bv_ofNat_toNat_small (by omega : 6 * layer < 0x10000000),
        Nat.mod_eq_of_lt (by omega : 6 * layer < 64), hMsgW1_extract6 ans (6 * layer) (by omega), hf_lf]
    rfl
  have hs3_10 : s3.getReg .x10 = BitVec.ofNat 64 (bgsLayerSigBase layer + BGS_L) := by
    simp only [s3, SymState.toState_getReg, vrSymVblRdLf.res, RegFile.get, E.eval, BinOp.eval, hs3a_20]
    rw [show (6#64 : Word) = BitVec.ofNat 64 BGS_L by rfl]
    exact bv_ofNat_add _ _
  have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 owner := by rw [hregs3 .x18 (by decide), hs3a_18]
  have hregs_s_s3 : RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x18, .x19, .x28, .x29, .x30, .x31] s s3 :=
    hregs_s_s3a.trans hregs3 (by decide) (by decide)
  have hmem_s_s3 : MemEqOutside bgsUnrankMem s s3 := fun a ha => by
    rw [hmem3 a, hmem3a a, hmem2b a]
  -- jal read_sig_node
  have hfJalRsn : fetch WidthImages.verifyImage s3 = some (.base (.JAL .x1 0xa6c#21)) := by
    change fetch WidthImages.verifyImage (initialMachine.setPC s3.pc)=_
    rw [hpc3];rfl
  have hstJalRsn := Steps.of_jal_ra hfJalRsn
  set s4a := (s3.setReg .x1 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 0xa6c#21)
  have hpc4a : s4a.pc = VR_PC_read_sig_node := by change s3.pc + signExtend21 0xa6c#21 = _; rw [hpc3]; decide
  have hs4a_ra : s4a.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 62) := by
    dsimp only [s4a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc3]; decide
  have hsig4a : SigNodeAt s4a (bgsLayerSigBase layer + BGS_L) (sigLayer.getD BGS_L 0) := by
    have hm := hsig_slice BGS_L (by unfold BGS_L; decide)
    have hdisj : ∀ rng ∈ bgsUnrankMem, 0x1000 ≤ rng.1 := by
      intro rng hrng; simp only [bgsUnrankMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
      subst hrng; decide
    have hm3 : SigNodeAt s3 (bgsLayerSigBase layer + BGS_L) (sigLayer.getD BGS_L 0) := by
      have hklt : bgsLayerSigBase layer + BGS_L < TOTAL_NODES := by unfold BGS_L at *; omega
      exact InputsIntact.sigNodeAt (InputsIntact.of_memEqOutside (InputsIntact.refl s) hmem_s_s3 hdisj) hklt hm
    exact ⟨by dsimp only [s4a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hm3.1,
           by dsimp only [s4a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hm3.2.1,
           by unfold MachineState.getByte; dsimp only [s4a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hm3.2.2⟩
  obtain ⟨s4, hstRsn, hpc4, hs4_14, hs4_15, hs4_16, hregs4, hmem4⟩ :=
    readSigNode_spec_at (CodeAt.of_take (by decide) (by decide) (by decide) rfl : CodeAt WidthImages.verifyImage VR_PC_read_sig_node readSigNodeCode) (bgsLayerSigBase layer + BGS_L)
      (by unfold BGS_L at *; omega) (sigLayer.getD BGS_L 0) s4a hpc4a
      (by dsimp only [s4a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3_10])
      hsig4a
  have hpc4' : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 62) := by rw [hpc4, hs4a_ra]; decide
  have r34aa : RegsPreserved [.x1] s3 (s3.setReg .x1 (s3.pc + 4#64)) := setReg_regsPreserved (by decide) s3 _
  have r34a : RegsPreserved [.x1] s3 s4a :=
    r34aa.trans (setPC_regsPreserved ([] : List Reg) _ _) (fun _ h => h) (by simp)
  have r34 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x14, .x15, .x16] s3 s4 :=
    r34a.trans hregs4 (by decide) (by decide)
  have hregs_s_s4 : RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x18, .x19, .x28, .x29, .x30, .x31] s s4 :=
    hregs_s_s3.trans r34 (by decide) (by decide)
  have hmem_s_s4 : MemEqOutside bgsUnrankMem s s4 := fun a ha => by
    rw [hmem4 a]; dsimp only [s4a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hmem_s_s3 a ha
  -- 5. vrBlkVblChLf (16 steps) + jal run_chain + runChain_spec (gEnd)
  have hs4_8  : s4.getReg .x8  = BitVec.ofNat 64 layer := by rw [hregs_s_s4 .x8  (by decide), hx8]
  have hs4_9  : s4.getReg .x9  = BitVec.ofNat 64 (bgsWord1 gd.pos.toNat 0 owner) := by rw [r34 .x9  (by decide), hs3_9]
  have hs4_19 : s4.getReg .x19 = BitVec.ofNat 64 leaf := by rw [r34 .x19 (by decide), hs3_19]
  have hoblChLf : vrSymVblChLf.res.obligs s4 := by
    simp only [Result.obligs, vrSymVblChLf.res, Oblig.all]
  have hstChLf : Steps WidthImages.verifyImage s4 16 16 _ := symRun_reloc vrSymVblChLf vrIndepVblChLf hsubChLf s4 hpc4' hoblChLf
  set s5a := vrSymVblChLf.res.st.toState s4 (vrSymVblChLf.res.pc.eval s4 + (0x1000#64 + BitVec.ofNat 64 (4 * 62) - 0x1000#64))
  have hregs5a : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13] s4 s5a := SymState.regsPreserved vrPresVblChLf s4 _
  have hmem5a : ∀ a, s5a.getMem a = s4.getMem a := SymState.memEq_of_nil vrMemNilVblChLf s4 _
  have hpc5a : s5a.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 78) := by
    simp only [s5a, SymState.toState_pc, vrSymVblChLf.res, E.eval]
    exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 62)) 0x40#64
  have hcap6_eq : bgsCap BGS_L = 5 := rfl
  have he6_le : (cw ⟨6, by decide⟩).val ≤ 5 := by
    have := bgsUnrank_cap (gd.ranks ⟨layer, hl⟩) ⟨6, by decide⟩
    rw [show bgsCap 6 = 5 by decide] at this
    exact this
  have hccap6_s4 : s4.getByte (ADDR_CCAP + 6#64) = BitVec.ofNat 8 5 := by
    have heq := hmem_s_s4 (alignToDword (ADDR_CCAP + 6#64)) (fun rng hrng => by
      simp only [bgsUnrankMem, List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
      rw [show alignToDword (ADDR_CCAP + 6#64) = 0x1320#64 by decide]; decide)
    have hgb : s4.getByte (ADDR_CCAP + 6#64) = s.getByte (ADDR_CCAP + 6#64) := by
      unfold MachineState.getByte; rw [heq]
    rw [hgb]; exact hccap 6 (by decide)
  have hmem_s2_s4 : ∀ a, s4.getMem a = s2.getMem a := fun a => by
    rw [hmem4 a]; dsimp only [s4a]
    rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3 a, hmem3a a, hmem2b a]
  have hdig6_s4 : (s4.getByte (ADDR_DIGITS + 6#64)).toNat = (cw ⟨6, by decide⟩).val := by
    have hgb : s4.getByte (ADDR_DIGITS + 6#64) =
        s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 (⟨6, by decide⟩ : Fin 7).val) := by
      unfold MachineState.getByte
      rw [show (ADDR_DIGITS + 6#64 : Word) = ADDR_DIGITS + BitVec.ofNat 64 (⟨6, by decide⟩ : Fin 7).val by decide,
          hmem_s2_s4]
    rw [hgb]; exact hdig2 ⟨6, by decide⟩
  have hs5a_13 : s5a.getReg .x13 = BitVec.ofNat 64 (cw ⟨6, by decide⟩).val := by
    simp only [s5a, SymState.toState_getReg, vrSymVblChLf.res, RegFile.get, E.eval,
      getByte_ld_bu6_dig]
    apply BitVec.eq_of_toNat_eq
    rw [bv_zeroExtend8_toNat, hdig6_s4, bv_ofNat_toNat_small (by omega)]
  have hs5a_12 : s5a.getReg .x12 = BitVec.ofNat 64 (bgsCap BGS_L - (cw ⟨6, by decide⟩).val) := by
    simp only [s5a, SymState.toState_getReg, vrSymVblChLf.res, RegFile.get, E.eval, BinOp.eval,
      getByte_ld_bu6_ccap, getByte_ld_bu6_dig, hccap6_s4, hcap6_eq]
    have ht1 : (BitVec.ofNat 8 5).zeroExtend 64 = BitVec.ofNat 64 5 := by decide
    have ha3 : (s4.getByte (ADDR_DIGITS + 6#64)).zeroExtend 64 = BitVec.ofNat 64 (cw ⟨6, by decide⟩).val := by
      apply BitVec.eq_of_toNat_eq
      rw [bv_zeroExtend8_toNat, hdig6_s4, bv_ofNat_toNat_small (by omega)]
    rw [ht1, ha3]
    exact bv_sub_nat_lt64 he6_le (by decide)
  have hs5a_10 : s5a.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer leaf BGS_L 0 0 := by
    simp only [s5a, SymState.toState_getReg, vrSymVblChLf.res, RegFile.get, E.eval, BinOp.eval,
      hs4_8, hs4_19]
    rw [show (12#64 : Word).toNat % 64 = 12 by rfl, show (16#64 : Word).toNat % 64 = 16 by rfl,
        show (1610612736#64 : Word) = BitVec.ofNat 64 BGS_L <<< 28 by decide]
    exact pack_bgsGuard_w0 layer leaf BGS_L hl16 hleaf_4096 (by decide)
  have hs5a_11 : s5a.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.toNat 0 owner) := by
    simp only [s5a, SymState.toState_getReg, vrSymVblChLf.res, RegFile.get, E.eval, hs4_9]
  -- jal run_chain
  have hfJalRc : fetch WidthImages.verifyImage s5a = some (.base (.JAL .x1 0x9a8#21)) := by
    change fetch WidthImages.verifyImage (initialMachine.setPC s5a.pc)=_
    rw [hpc5a];rfl
  have hstJalRc := Steps.of_jal_ra hfJalRc
  set s5 := (s5a.setReg .x1 (s5a.pc + 4#64)).setPC (s5a.pc + signExtend21 0x9a8#21)
  have hpc5 : s5.pc = VR_PC_run_chain := by change s5a.pc + signExtend21 0x9a8#21 = _; rw [hpc5a]; decide
  have hs5_ra : s5.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 79) := by
    dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc5a]; decide
  have hregs45 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13] s4 s5 := by
    have r5a5 : RegsPreserved [.x1] s5a s5 :=
      (setReg_regsPreserved (by decide) s5a _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    exact hregs5a.trans r5a5 (by decide) (by decide)
  have hrc := chain KIND_BGS_GUARD layer (bgsWord1 gd.pos.toNat 0 owner)
    leaf BGS_L (bgsCap BGS_L - (cw ⟨6, by decide⟩).val) (cw ⟨6, by decide⟩).val (sigLayer.getD BGS_L 0)
    (by decide) hl16 hleaf_4096 (by decide) (by rw [hcap6_eq]; omega) s5 hpc5
    (by dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5a_10])
    (by dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5a_11])
    (by dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5a_12])
    (by dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5a_13])
    (by rw [hregs45 .x14 (by decide), hs4_14])
    (by rw [hregs45 .x15 (by decide), hs4_15])
    (by rw [hregs45 .x16 (by decide), hs4_16])
  rw [chainWireM_bgsGuard_eq] at hrc
  have hPreRc : Steps WidthImages.verifyImage s
      (1+kOwn+7+(1+13)+16+1) (1+cOwn+10+(1+13)+16+1) s5 :=
    ((((hstBr.trans hstOwn).trans hstRdLf).trans (hstJalRsn.trans hstRsn)).trans hstChLf).trans hstJalRc
  have hrcRun := WidthLift.Run.steps_then hPreRc hrc
  refine hrcRun.conseq (by have := he6_le; omega) ?_
  rintro s6 gEnd c ⟨cRc, ⟨hpc6, hs6_14, hs6_15, hs6_16, hregs6, hmem6, hcRc⟩, _, rfl⟩ _
  have hpc6' : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 79) := by rw [hpc6, hs5_ra]; decide
  have hregs_s4_s6 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31] s4 s6 :=
    hregs45.trans hregs6 (by decide) (by decide)
  have hregs_s_s6 : RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x18, .x19, .x28, .x29, .x30, .x31] s s6 :=
    hregs_s_s4.trans hregs_s4_s6 (by decide) (by decide)
  have hmem_s4_s5 : MemEqOutside runChainMem s4 s5 := fun a _ => by
    dsimp only [s5]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem5a a]
  have hmem_s_s6 : MemEqOutside verBgsLayerMem s s6 :=
    (memEqOutside_mono hmem_s_s4 (by simp [verBgsLayerMem, bgsUnrankMem])).trans
      (memEqOutside_mono (hmem_s4_s5.trans hmem6) (by simp [verBgsLayerMem, runChainMem]))
  have hmem_s2_s5 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s2 s5 := fun a _ => by
    dsimp only [s5]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem5a a, hmem_s2_s4 a]
  have hmem_s2_s6 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s2 s6 :=
    hmem_s2_s5.trans (memEqOutside_mono hmem6 (by simp [runChainMem]))
  have hdig6 : ∀ j : Fin 7, (s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (cw j).val := by
    intro j
    have hhal : ∀ rng ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)), rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
      intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;> decide
    have heq := hmem_s2_s6.getByte hhal (ADDR_DIGITS + BitVec.ofNat 64 j.val) (fun rng hrng => by
      have hj7 : j.val < 7 := j.isLt
      rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add,
          bv_ofNat_toNat_small (n := 0x1300 + j.val) (by omega)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;> omega)
    rw [heq]; exact hdig2 j
  have ⟨hstRc, hcyRc⟩ := hcRc ▸ runChain_cost_le (cw ⟨6, by decide⟩).val
  exact ⟨hpc6',
    by rw [hregs_s4_s6 .x9 (by decide), hs4_9],
    hs6_14, hs6_15, hs6_16,
    by rw [hregs_s4_s6 .x18 (by decide), r34 .x18 (by decide), hs3_18],
    by rw [hregs_s4_s6 .x19 (by decide), hs4_19],
    hregs_s_s6, hmem_s_s6, hdig6,
    by simp only [WidthLift.plain,ExecCost.add]; have := he6_le; omega,
    by simp only [WidthLift.plain,ExecCost.add]; have := he6_le; omega⟩
end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
