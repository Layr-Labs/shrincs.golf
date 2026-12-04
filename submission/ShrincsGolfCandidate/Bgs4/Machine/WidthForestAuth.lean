import ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftGate
import ShrincsGolfCandidate.Bgs4.Machine.WidthImages
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Rv Base Wire Codebook Scheme Images
open TablesAndCtrs SigMem CodebookHelpers VerTree Security.FiniteTable VerifyProof
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
open private bv_ofNat_toNat_small bv_ofNat_slt_small bv_ofNat_shr_small pos_eq_bgsWord1 pack_hiPair pack_bgsMerkle_w0 InputsIntact.refl InputsIntact.of_memEqOutside InputsIntact.sigNodeAt vrBlkURead vrBlkUBranch vrBlkULeft vrBlkURight vrBlkUGo vrBlkUPost vrIndepURead vrIndepUBranch vrIndepULeft vrIndepURight vrIndepUGo vrIndepUPost vrPresURead vrPresUBranch vrPresULeft vrPresURight vrPresUGo vrPresUPost vrMemNilURead vrMemNilUBranch vrMemNilUPost decode_jal_rsn_210 hbufMemEq_of_write8 memEqOutside_mono writeHash_hout_words writeHash_memEqOutside_hout from ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
abbrev Gate (pc : Word) := ∀ (s : MachineState) (q : Query), s.pc=pc → s.getReg .x5=0 → hashArgumentsValid s=true → hashInput s=q →
  WidthLift.Run WidthImages.verifyImage s (qQuery q) 1 (fun t a c => t=writeHash s a ∧ c=⟨1,ORACLE_QUERY_RISCV_CYCLES*q.blocks,q.blocks,1⟩)
theorem verU_loop_simRun (gate : Gate 0x13d0) (pos : Nat) (hpos : pos < 2 ^ 37) (uAuth : List Node)
    (hlen : uAuth.length = BGS_U) :
    ∀ (rem h idx : Nat) (cur : Node) (s : MachineState),
      rem + h = BGS_U →
      idx < 2 ^ rem →
      s.pc = (if rem = 0 then 0x1000#64 + BitVec.ofNat 64 (4 * 254) else VR_PC_ver_u_loop) →
      s.getReg .x4 = BitVec.ofNat 64 pos →
      s.getReg .x8 = BitVec.ofNat 64 h →
      s.getReg .x19 = BitVec.ofNat 64 idx →
      s.getReg .x20 = BitVec.ofNat 64 BGS_OTREE_SIG_BASE →
      s.getReg .x23 = nodeLo0 cur →
      s.getReg .x24 = nodeLo1 cur →
      s.getReg .x25 = BitVec.ofNat 64 (nodeHiBit cur) →
      (∀ i < BGS_U, SigNodeAt s (BGS_OTREE_SIG_BASE + i) (uAuth.getD i 0)) →
      WidthLift.Run WidthImages.verifyImage s
        (bgsVerifyMerkleM pos h idx (uAuth.drop h) cur)
        (54 * rem)
        (fun t res c =>
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 254) ∧
          t.getReg .x23 = nodeLo0 res ∧
          t.getReg .x24 = nodeLo1 res ∧
          t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit res) ∧
          RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x14, .x15, .x16, .x19, .x23, .x24, .x25, .x30] s t ∧
          MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
          c.steps ≤ 54 * rem ∧
          c.cycles ≤ 200 * rem) := by
  have hsubRead : CodeAt WidthImages.verifyImage VR_PC_ver_u_loop vrBlkURead :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hsubBr : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 211)) vrBlkUBranch :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hsubL : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 214)) vrBlkULeft :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hsubR : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 221)) vrBlkURight :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hsubGo : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 227)) vrBlkUGo :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hsubPost : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 245)) vrBlkUPost :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hjal_rsn : verifyTopCode[210]? = some 0x019000ef#32 := rfl
  have hdec_rsn : decodeInstruction 0x019000ef#32 = some (.base (.JAL .x1 0x818#21)) := decode_jal_rsn_210
  have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
  have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
  have hsh28 : (28#64 : Word).toNat % 64 = 28 := rfl
  have hsh40 : (40#64 : Word).toNat % 64 = 40 := rfl
  intro rem
  induction rem with
  | zero =>
    intro h idx cur s hsum _ hpc _ _ _ _ hx23 hx24 hx25 _
    have hh : h = BGS_U := by omega
    have hdrop : uAuth.drop h = [] := by rw [List.drop_eq_nil_iff]; omega
    simp only [↓reduceIte] at hpc
    rw [hdrop, bgsVerifyMerkleM]
    refine (WidthLift.Run.of_steps_val cur (Steps.refl s)).conseq (by omega) ?_
    rintro t res c ⟨rfl, rfl, rfl⟩ _
    exact ⟨hpc, hx23, hx24, hx25, RegsPreserved.refl _ _, MemEqOutside.refl _ _, by simp, by simp⟩
  | succ rem ih =>
    intro h idx cur s hsum hidx hpc hx4 hx8 hx19 hx20 hx23 hx24 hx25 hsig
    have hhlt : h < BGS_U := by unfold BGS_U at hsum ⊢; omega
    have hpow_le : 2 ^ (rem + 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold BGS_U at hsum; omega)
    have hidx64 : idx < 64 := lt_of_lt_of_le (lt_of_lt_of_le hidx hpow_le) (by decide)
    have hlen_gt : h < uAuth.length := by rw [hlen]; exact hhlt
    set sib := uAuth.getD h 0
    have hdrop : uAuth.drop h = sib :: uAuth.drop (h + 1) := by
      rw [List.drop_eq_getElem_cons hlen_gt]
      simp [sib, List.getElem?_eq_getElem hlen_gt]
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte] at hpc
    -- 1. vrBlkURead (1 step): a0 = BGS_OTREE_SIG_BASE + h
    have hstRd : Steps WidthImages.verifyImage s 1 1 _ :=
      symRun_reloc vrSymURead vrIndepURead hsubRead s hpc trivial
    set s1 := vrSymURead.res.st.toState s (vrSymURead.res.pc.eval s + (VR_PC_ver_u_loop - 0x1000#64))
    have hregs1 : RegsPreserved [.x10] s s1 := SymState.regsPreserved vrPresURead s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilURead s _
    have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 210) := by
      simp only [s1, SymState.toState_pc, vrSymURead.res, E.eval]
      exact bv_reloc_pc0 VR_PC_ver_u_loop 4#64
    have hs1_a0 : s1.getReg .x10 = BitVec.ofNat 64 (BGS_OTREE_SIG_BASE + h) := by
      simp only [s1, SymState.toState_getReg, vrSymURead.res, RegFile.get, E.eval, BinOp.eval,
        hx20, hx8]
      exact bv_ofNat_add BGS_OTREE_SIG_BASE h
    -- 2. jal ra, read_sig_node (1 step) + readSigNode_spec_at (13 steps)
    have hfJal : fetch WidthImages.verifyImage s1 = some (.base (.JAL .x1 0x818#21)) := by
      change fetch WidthImages.verifyImage (initialMachine.setPC s1.pc)=_
      rw [hpc1];rfl
    have hstJal := Steps.of_jal_ra hfJal
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x818#21)
    have hpc2 : s2.pc = VR_PC_read_sig_node := by
      change s1.pc + signExtend21 0x818#21 = _; rw [hpc1]; decide
    have hs2_ra : s2.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 211) := by
      dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc1]; decide
    have hs2_a0 : s2.getReg .x10 = BitVec.ofNat 64 (BGS_OTREE_SIG_BASE + h) := by
      dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_a0]
    have hsig2 : SigNodeAt s2 (BGS_OTREE_SIG_BASE + h) sib := by
      have hm := hsig h hhlt
      exact ⟨by dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]; exact hm.1,
             by dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]; exact hm.2.1,
             by unfold MachineState.getByte; dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]; exact hm.2.2⟩
    have hidxBound : BGS_OTREE_SIG_BASE + h < TOTAL_NODES := by
      dsimp only [BGS_OTREE_SIG_BASE, BGS_U, TOTAL_NODES] at hhlt ⊢; omega
    obtain ⟨s3, hstRsn, hpc3, hs3_14, hs3_15, hs3_16, hregs3, hmem3⟩ :=
      readSigNode_spec_at (CodeAt.of_take (by decide) (by decide) (by decide) rfl : CodeAt WidthImages.verifyImage VR_PC_read_sig_node readSigNodeCode) (BGS_OTREE_SIG_BASE + h) hidxBound sib s2 hpc2 hs2_a0 hsig2
    have hpc3' : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 211) := by rw [hpc3, hs2_ra]; decide
    have hregs_s_s3 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x14, .x15, .x16] s s3 := by
      have r2 : RegsPreserved [.x1] s1 s2 :=
        (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ hh => hh) (by simp)
      have r12 : RegsPreserved [.x1, .x10] s s2 := hregs1.trans r2 (by decide) (by decide)
      exact r12.trans hregs3 (by decide) (by decide)
    have hmem_s_s3 : ∀ a, s3.getMem a = s.getMem a := fun a => by
      rw [hmem3 a]; dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1 a]
    -- 3. vrBlkUBranch (3 steps)
    have hstBr : Steps WidthImages.verifyImage s3 3 3 _ :=
      symRun_reloc vrSymUBranch vrIndepUBranch hsubBr s3 hpc3' trivial
    set s4 := vrSymUBranch.res.st.toState s3
      (vrSymUBranch.res.pc.eval s3 + (0x1000#64 + BitVec.ofNat 64 (4 * 211) - 0x1000#64))
    have hregs4 : RegsPreserved [.x5, .x6] s3 s4 := SymState.regsPreserved vrPresUBranch s3 _
    have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil vrMemNilUBranch s3 _ a).trans (hmem_s_s3 a)
    have hregs_s_s4 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x14, .x15, .x16] s s4 :=
      hregs_s_s3.trans hregs4 (by decide) (by decide)
    have hs4_x6 : s4.getReg .x6 = 0x1000#64 := by
      simp [s4, vrSymUBranch.res, RegFile.get, E.eval]
    have hs4_x14 : s4.getReg .x14 = nodeLo0 sib := by rw [hregs4 .x14 (by decide), hs3_14]
    have hs4_x15 : s4.getReg .x15 = nodeLo1 sib := by rw [hregs4 .x15 (by decide), hs3_15]
    have hs4_x16 : s4.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sib) := by rw [hregs4 .x16 (by decide), hs3_16]
    have hs4_x19 : s4.getReg .x19 = BitVec.ofNat 64 idx := by rw [hregs_s_s4 .x19 (by decide), hx19]
    have hs4_x23 : s4.getReg .x23 = nodeLo0 cur := by rw [hregs_s_s4 .x23 (by decide), hx23]
    have hs4_x24 : s4.getReg .x24 = nodeLo1 cur := by rw [hregs_s_s4 .x24 (by decide), hx24]
    have hs4_x25 : s4.getReg .x25 = BitVec.ofNat 64 (nodeHiBit cur) := by rw [hregs_s_s4 .x25 (by decide), hx25]
    have hand1 : (BitVec.ofNat 64 idx &&& 1#64) = BitVec.ofNat 64 (idx % 2) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega),
          show (1#64 : Word).toNat = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
          bv_ofNat_toNat_small (by omega)]
    have hs3_19 : s3.getReg .x19 = BitVec.ofNat 64 idx := by rw [hregs_s_s3 .x19 (by decide), hx19]
    -- 4. Unify vrBlkULeft (7 steps) and vrBlkURight (6 steps)
    let left := if idx % 2 = 0 then cur else sib
    let right := if idx % 2 = 0 then sib else cur
    have hStepMid : ∃ (kMid : Nat) (s5 : MachineState),
        kMid ≤ 7 ∧
        Steps WidthImages.verifyImage s4 kMid kMid s5 ∧
        s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 227) ∧
        RegsPreserved [.x30] s4 s5 ∧
        MemEqOutside [(0x1000, 0x1040)] s4 s5 ∧
        s5.getReg .x30 = BitVec.ofNat 64 (hiMaskOf [left, right]) ∧
        s5.getReg .x6 = 0x1000#64 ∧
        s5.getMem 0x1010#64 = nodeLo0 left ∧
        s5.getMem 0x1018#64 = nodeLo1 left ∧
        s5.getMem 0x1020#64 = nodeLo0 right ∧
        s5.getMem 0x1028#64 = nodeLo1 right := by
      by_cases hev : idx % 2 = 0
      · have hleft : left = cur := by simp [left, hev]
        have hright : right = sib := by simp [right, hev]
        have hpc4 : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 214) := by
          simp only [s4, SymState.toState_pc, vrSymUBranch.res, E.eval, CmpOp.eval, BinOp.eval,
            hs3_19, hand1, hev, show (BitVec.ofNat 64 0 != 0#64) = false by decide,
            Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 211)) 0xc#64
        have hoblL : vrSymULeft.res.obligs s4 := by
          simp only [Result.obligs, vrSymULeft.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            hs4_x6]
          decide
        have hstL : Steps WidthImages.verifyImage s4 7 7 _ := symRun_reloc vrSymULeft vrIndepULeft hsubL s4 hpc4 hoblL
        set s5 := vrSymULeft.res.st.toState s4
          (vrSymULeft.res.pc.eval s4 + (0x1000#64 + BitVec.ofNat 64 (4 * 214) - 0x1000#64))
        have hpc5 : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 227) := by
          simp only [s5, SymState.toState_pc, vrSymULeft.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 214)) 0x34#64
        have hmem5_out : MemEqOutside [(0x1000, 0x1040)] s4 s5 := by
          apply hbufMemEq_of_write8; intro a hne
          simp only [s5, SymState.toState_getMem, vrSymULeft.res, memEval, Addr.eval, E.eval, hs4_x6]
          simp [hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1]
        refine ⟨7, s5, le_rfl, hstL, hpc5, SymState.regsPreserved vrPresULeft s4 _, hmem5_out, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [s5, SymState.toState_getReg, vrSymULeft.res, RegFile.get, E.eval, BinOp.eval,
            hs4_x25, hs4_x16, hsh1, hleft, hright]
          exact pack_hiPair cur sib
        · exact (SymState.regsPreserved vrPresULeft s4 _) .x6 (by decide) |>.trans hs4_x6
        · simp [s5, vrSymULeft.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_x23, hleft]
        · simp [s5, vrSymULeft.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_x24, hleft]
        · simp [s5, vrSymULeft.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_x14, hright]
        · simp [s5, vrSymULeft.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_x15, hright]
      · have hmod1 : idx % 2 = 1 := by omega
        have hleft : left = sib := by simp [left, hmod1]
        have hright : right = cur := by simp [right, hmod1]
        have hpc4 : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 221) := by
          simp only [s4, SymState.toState_pc, vrSymUBranch.res, E.eval, CmpOp.eval, BinOp.eval,
            hs3_19, hand1, hmod1, show (BitVec.ofNat 64 1 != 0#64) = true by decide, ↓reduceIte]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 211)) 0x28#64
        have hoblR : vrSymURight.res.obligs s4 := by
          simp only [Result.obligs, vrSymURight.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            hs4_x6]
          decide
        have hstR : Steps WidthImages.verifyImage s4 6 6 _ := symRun_reloc vrSymURight vrIndepURight hsubR s4 hpc4 hoblR
        set s5 := vrSymURight.res.st.toState s4
          (vrSymURight.res.pc.eval s4 + (0x1000#64 + BitVec.ofNat 64 (4 * 221) - 0x1000#64))
        have hpc5 : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 227) := by
          simp only [s5, SymState.toState_pc, vrSymURight.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 221)) 0x18#64
        have hmem5_out : MemEqOutside [(0x1000, 0x1040)] s4 s5 := by
          apply hbufMemEq_of_write8; intro a hne
          simp only [s5, SymState.toState_getMem, vrSymURight.res, memEval, Addr.eval, E.eval, hs4_x6]
          simp [hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1]
        refine ⟨6, s5, by omega, hstR, hpc5, SymState.regsPreserved vrPresURight s4 _, hmem5_out, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [s5, SymState.toState_getReg, vrSymURight.res, RegFile.get, E.eval, BinOp.eval,
            hs4_x25, hs4_x16, hsh1, hleft, hright]
          exact pack_hiPair sib cur
        · exact (SymState.regsPreserved vrPresURight s4 _) .x6 (by decide) |>.trans hs4_x6
        · simp [s5, vrSymURight.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_x14, hleft]
        · simp [s5, vrSymURight.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_x15, hleft]
        · simp [s5, vrSymURight.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_x23, hright]
        · simp [s5, vrSymURight.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_x24, hright]
    obtain ⟨kMid, s5, hkMid, hstMid, hpc5, hregs5, hmem5_out, hs5_30, hs5_6, hs5_m10, hs5_m18, hs5_m20, hs5_m28⟩ := hStepMid
    have hregs_s_s5 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x14, .x15, .x16, .x30] s s5 :=
      hregs_s_s4.trans hregs5 (by decide) (by decide)
    have hs5_4 : s5.getReg .x4 = BitVec.ofNat 64 pos := by rw [hregs_s_s5 .x4 (by decide), hx4]
    have hs5_8 : s5.getReg .x8 = BitVec.ofNat 64 h := by rw [hregs_s_s5 .x8 (by decide), hx8]
    have hs5_19 : s5.getReg .x19 = BitVec.ofNat 64 idx := by rw [hregs_s_s5 .x19 (by decide), hx19]
    -- 5. vrBlkUGo (17 steps)
    have hoblGo : vrSymUGo.res.obligs s5 := by
      simp only [Result.obligs, vrSymUGo.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs5_6]
      decide
    have hstGo : Steps WidthImages.verifyImage s5 17 17 _ := symRun_reloc vrSymUGo vrIndepUGo hsubGo s5 hpc5 hoblGo
    set s6 := vrSymUGo.res.st.toState s5
      (vrSymUGo.res.pc.eval s5 + (0x1000#64 + BitVec.ofNat 64 (4 * 227) - 0x1000#64))
    have hregs6 : RegsPreserved [.x5, .x7, .x10, .x11, .x12, .x19, .x30] s5 s6 :=
      SymState.regsPreserved vrPresUGo s5 _
    have hregs_s_s6 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x19, .x30] s s6 :=
      hregs_s_s5.trans hregs6 (by decide) (by decide)
    have hpc6 : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 244) := by
      simp only [s6, SymState.toState_pc, vrSymUGo.res, E.eval]
      exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 227)) 0x44#64
    have hmem6_out : MemEqOutside [(0x1000, 0x1040)] s s6 := by
      have hm56 : MemEqOutside [(0x1000, 0x1040)] s5 s6 := by
        apply hbufMemEq_of_write8; intro a hne
        simp only [s6, SymState.toState_getMem, vrSymUGo.res, memEval, Addr.eval, E.eval, hs5_6]
        simp [hne.1, hne.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2]
      have hm_s4 : MemEqOutside [(0x1000, 0x1040)] s s4 := fun a _ => hmem4 a
      exact (hm_s4.trans hmem5_out).trans hm56
    have hs6_5 : s6.getReg .x5 = 0#64 := by simp [s6, vrSymUGo.res, RegFile.get, E.eval]
    have hs6_10 : s6.getReg .x10 = ADDR_HBUF := by simp [s6, vrSymUGo.res, RegFile.get, E.eval]; rfl
    have hs6_11 : s6.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s6, vrSymUGo.res, RegFile.get, E.eval]
    have hs6_12 : s6.getReg .x12 = ADDR_HOUT := by simp [s6, vrSymUGo.res, RegFile.get, E.eval]; rfl
    have hvalid : hashArgumentsValid s6 = true :=
      hashArgumentsValid_of s6 ADDR_HBUF ADDR_HOUT 1 hs6_10 hs6_11 hs6_12
        (by decide) (by decide) (by decide) (by decide) (by decide)
    have hidx2_lt : idx / 2 < 4096 := by omega
    have hquery : hashInput s6 = wireBgsMerkle pos 0 h (idx / 2) left right := by
      rw [hashInput_eq_mkQuery s6 ADDR_HBUF 1 (by decide) hs6_10 hs6_11 (by decide) (by decide)]
      unfold wireBgsMerkle wireCircuit
      apply mkQuery_congr; intro j hj
      have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymUGo.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hs5_6, hs5_19, hs5_8, hs5_30, hsh1, hsh16, hsh28, hsh40, bv_ofNat_shr_small (by omega : idx < 0x10000000),
          ↓reduceIte]
        exact pack_bgsMerkle_w0 (idx / 2) h left right hidx2_lt (by unfold BGS_U at hsum; omega)
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymUGo.res, memEval, Addr.eval, E.eval,
          hs5_6, hs5_4, Nat.reduceEqDiff, ↓reduceIte]
        exact pos_eq_bgsWord1 pos hpos
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymUGo.res, memEval, Addr.eval, E.eval,
          hs5_6, Nat.reduceEqDiff, ↓reduceIte, hs5_m10]
        rfl
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymUGo.res, memEval, Addr.eval, E.eval,
          hs5_6, Nat.reduceEqDiff, ↓reduceIte, hs5_m18]
        rfl
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymUGo.res, memEval, Addr.eval, E.eval,
          hs5_6, Nat.reduceEqDiff, ↓reduceIte, hs5_m20]
        rfl
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymUGo.res, memEval, Addr.eval, E.eval,
          hs5_6, Nat.reduceEqDiff, ↓reduceIte, hs5_m28]
        rfl
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymUGo.res, memEval, Addr.eval, E.eval,
          hs5_6, Nat.reduceEqDiff, ↓reduceIte]
        rfl
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymUGo.res, memEval, Addr.eval, E.eval,
          hs5_6, Nat.reduceEqDiff, ↓reduceIte]
        rfl
    have hPreSteps : Steps WidthImages.verifyImage s (1 + (1 + 13) + 3 + kMid + 17) (1 + (1 + 13) + 3 + kMid + 17) s6 :=
      ((((hstRd.trans (hstJal.trans hstRsn)).trans hstBr).trans hstMid).trans hstGo)
    have hHashRun := WidthLift.Run.steps_then hPreSteps (gate _ _ hpc6 hs6_5 hvalid hquery)
    -- 6. Compose with vrBlkUPost + IH
    rw [hdrop, bgsVerifyMerkleM]
    dsimp only [left, right] at hHashRun
    let PU : MachineState → Node → ExecCost → Prop := fun t res c =>
      t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 254) ∧
      t.getReg .x23 = nodeLo0 res ∧
      t.getReg .x24 = nodeLo1 res ∧
      t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit res) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x14, .x15, .x16, .x19, .x23, .x24, .x25, .x30] s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
      c.steps ≤ 9 + 54 * rem ∧
      c.cycles ≤ 9 + 200 * rem
    refine (WidthLift.Run.bind hHashRun (m₂ := 9 + 54 * rem) (P₂ := fun _ _ _ => PU)
      (fun sHash mAns _ ⟨_, ⟨hsHash_eq, _⟩, _, _⟩ _ => by
        have hpcH : sHash.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 245) := by
          rw [hsHash_eq, writeHash_pc, hpc6, BitVec.add_assoc]; rfl
        have hstPost : Steps WidthImages.verifyImage sHash 9 9 _ :=
          symRun_reloc vrSymUPost vrIndepUPost hsubPost sHash hpcH trivial
        set s7 := vrSymUPost.res.st.toState sHash
          (vrSymUPost.res.pc.eval sHash + (0x1000#64 + BitVec.ofNat 64 (4 * 245) - 0x1000#64))
        have hregs7 : RegsPreserved [.x5, .x6, .x8, .x23, .x24, .x25] sHash s7 :=
          SymState.regsPreserved vrPresUPost sHash _
        have hmem7 : ∀ a, s7.getMem a = sHash.getMem a := SymState.memEq_of_nil vrMemNilUPost sHash _
        have hwWords := writeHash_hout_words s6 mAns hs6_12
        have hs7_23 : s7.getReg .x23 = nodeLo0 (ansNode mAns) := by
          simp only [s7, SymState.toState_getReg, vrSymUPost.res, RegFile.get, E.eval]
          rw [hsHash_eq]; exact hwWords.1
        have hs7_24 : s7.getReg .x24 = nodeLo1 (ansNode mAns) := by
          simp only [s7, SymState.toState_getReg, vrSymUPost.res, RegFile.get, E.eval]
          rw [hsHash_eq]; exact hwWords.2.1
        have hs7_25 : s7.getReg .x25 = BitVec.ofNat 64 (nodeHiBit (ansNode mAns)) := by
          simp only [s7, SymState.toState_getReg, vrSymUPost.res, RegFile.get, E.eval]
          rw [hsHash_eq, hwWords.2.2.1]; exact nodeHiBit_eq_and1 mAns
        have hregs_s6_s7 : RegsPreserved [.x5, .x6, .x8, .x23, .x24, .x25] s6 s7 :=
          (writeHash_regsPreserved [] s6 mAns).trans (hsHash_eq ▸ hregs7) (by simp) (by simp)
        have hregs_s_s7 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x14, .x15, .x16, .x19, .x23, .x24, .x25, .x30] s s7 :=
          hregs_s_s6.trans hregs_s6_s7 (by decide) (by decide)
        have hmem_s6_sHash : MemEqOutside [(0x1200, 0x1220)] s6 sHash := by
          rw [hsHash_eq]; exact writeHash_memEqOutside_hout s6 mAns hs6_12
        have hmem_s_s7 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s s7 := by
          have hm1 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s s6 :=
            memEqOutside_mono hmem6_out (by simp)
          have hm2 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s6 sHash :=
            memEqOutside_mono hmem_s6_sHash (by simp)
          exact (hm1.trans hm2).trans (fun a _ => hmem7 a)
        have hs6_8 : s6.getReg .x8 = BitVec.ofNat 64 h := by rw [hregs6 .x8 (by decide), hs5_8]
        have hsHash_8 : sHash.getReg .x8 = BitVec.ofNat 64 h := by rw [hsHash_eq, writeHash_getReg, hs6_8]
        have hslt : BitVec.slt (BitVec.ofNat 64 h + 1#64) 6#64 = decide (h + 1 < 6) := by
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add,
              show (6#64 : Word) = BitVec.ofNat 64 6 by rfl]
          exact bv_ofNat_slt_small (by unfold BGS_U at hsum; omega) (by decide)
        have hpc7 : s7.pc = if rem = 0 then 0x1000#64 + BitVec.ofNat 64 (4 * 254) else VR_PC_ver_u_loop := by
          simp only [s7, SymState.toState_pc, vrSymUPost.res, E.eval, CmpOp.eval, BinOp.eval,
            hsHash_8, hslt]
          by_cases hrem0 : rem = 0
          · have h6 : ¬ (h + 1 < 6) := by unfold BGS_U at hsum; omega
            simp only [hrem0, ↓reduceIte, h6, decide_false, Bool.false_eq_true]
            exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 245)) 0x24#64
          · have hlt6 : h + 1 < 6 := by unfold BGS_U at hsum; omega
            simp only [hrem0, ↓reduceIte, hlt6, decide_true, VR_PC_ver_u_loop]
            decide
        have hsig7 : ∀ i < BGS_U, SigNodeAt s7 (BGS_OTREE_SIG_BASE + i) (uAuth.getD i 0) := by
          intro i hi
          have hm := hsig i hi
          have hidx_lt : BGS_OTREE_SIG_BASE + i < TOTAL_NODES := by
            dsimp only [BGS_OTREE_SIG_BASE, BGS_U, TOTAL_NODES] at hi ⊢; omega
          have hdisj : ∀ rng ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)), 0x1000 ≤ rng.1 := by
            intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl <;> decide
          exact InputsIntact.sigNodeAt
            (InputsIntact.of_memEqOutside (InputsIntact.refl s) hmem_s_s7 hdisj) hidx_lt hm
        have hs6_19 : s6.getReg .x19 = BitVec.ofNat 64 (idx / 2) := by
          simp only [s6, SymState.toState_getReg, vrSymUGo.res, RegFile.get, E.eval, BinOp.eval,
            hs5_19, hsh1]
          exact bv_ofNat_shr_small (by omega)
        have hs7_19 : s7.getReg .x19 = BitVec.ofNat 64 (idx / 2) := by
          rw [hregs7 .x19 (by decide), hsHash_eq, writeHash_getReg, hs6_19]
        have hs7_4 : s7.getReg .x4 = BitVec.ofNat 64 pos := by
          rw [hregs_s_s7 .x4 (by decide), hx4]
        have hs7_8 : s7.getReg .x8 = BitVec.ofNat 64 (h + 1) := by
          simp only [s7, SymState.toState_getReg, vrSymUPost.res, RegFile.get, E.eval, BinOp.eval,
            hsHash_8]
          exact bv_ofNat_add h 1
        have hs7_20 : s7.getReg .x20 = BitVec.ofNat 64 BGS_OTREE_SIG_BASE := by
          rw [hregs_s_s7 .x20 (by decide), hx20]
        have hidx2_rem : idx / 2 < 2 ^ rem :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← pow_succ]; exact hidx)
        have hrec := ih (h + 1) (idx / 2) (ansNode mAns) s7
          (by omega) hidx2_rem hpc7 hs7_4 hs7_8 hs7_19 hs7_20 hs7_23 hs7_24 hs7_25 hsig7
        refine (WidthLift.Run.steps_then hstPost hrec).conseq (m₂ := 9 + 54 * rem) (by omega) ?_
        rintro t res c ⟨cPost, ⟨htpc, ht23, ht24, ht25, hrt, hmt, hst, hcy⟩, _, rfl⟩ _
        refine ⟨htpc, ht23, ht24, ht25, hregs_s_s7.trans hrt (fun _ h => h) (fun _ h => h),
          hmem_s_s7.trans hmt, ?_, ?_⟩
        · simp only [WidthLift.plain, ExecCost.add]; omega
        · simp only [WidthLift.plain, ExecCost.add]; omega)).conseq (m₂ := 54 * (rem + 1)) (by omega) ?_
    rintro t res c ⟨sHash, mAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _,
      ⟨htpc, ht23, ht24, ht25, hrt, hmt, hst, hcy⟩, _, rfl⟩ _
    refine ⟨htpc, ht23, ht24, ht25, hrt, hmt, ?_, ?_⟩
    · simp only [WidthLift.plain, ExecCost.add]; omega
    · simp only [WidthLift.plain, ExecCost.add, blocks_wireBgsMerkle, ORACLE_QUERY_RISCV_CYCLES]; omega
end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
