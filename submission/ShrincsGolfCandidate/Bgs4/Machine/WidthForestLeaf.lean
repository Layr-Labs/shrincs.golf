import ShrincsGolfCandidate.Bgs4.Machine.WidthForestAuth
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Rv Base Wire Codebook Scheme Images
open TablesAndCtrs SigMem CodebookHelpers VerTree Security.FiniteTable VerifyProof
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
open private bv_ofNat_toNat_small pack_bgsLeaf_w0_none pack_bgsLeaf_w0_some vrBlkVblLfPre vrBlkVblLfChild vrBlkVblLfBot vrBlkVblLfGo vrIndepVblLfPre vrIndepVblLfChild vrIndepVblLfBot vrIndepVblLfGo vrPresVblLfPre vrPresVblLfChild vrPresVblLfBot vrPresVblLfGo hbufMemEq_of_write8 memEqOutside_mono writeHash_hout_words writeHash_memEqOutside_hout from ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
theorem verBgsLayer_leaf_simRun (gate : Gate 0x11ac) (pos layer owner leaf : Nat) (gEnd : Node)
    (childRoot : Option Node) (s6 : MachineState)
    (hl16 : layer < 16) (hleaf_4096 : leaf < 4096)
    (hpc6' : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 79))
    (hs6_8 : s6.getReg .x8 = BitVec.ofNat 64 layer)
    (hs6_9 : s6.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs6_14 : s6.getReg .x14 = nodeLo0 gEnd)
    (hs6_15 : s6.getReg .x15 = nodeLo1 gEnd)
    (hs6_16 : s6.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gEnd))
    (hs6_19 : s6.getReg .x19 = BitVec.ofNat 64 leaf)
    (hchild : match childRoot with
      | none => layer = BGS_R - 1
      | some cr => layer < BGS_R - 1 ∧
          s6.getReg .x23 = nodeLo0 cr ∧ s6.getReg .x24 = nodeLo1 cr ∧ s6.getReg .x25 = BitVec.ofNat 64 (nodeHiBit cr)) :
    WidthLift.Run WidthImages.verifyImage s6 (qQuery (wireBgsLeaf pos 0 layer owner leaf gEnd childRoot)) 27
      (fun sHash leafAns c =>
        sHash.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 108) ∧
        sHash.getMem 0x1200#64 = nodeLo0 (ansNode leafAns) ∧
        sHash.getMem 0x1208#64 = nodeLo1 (ansNode leafAns) ∧
        sHash.getMem 0x1210#64 = leafAns.extractLsb' 128 64 ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s6 sHash ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s6 sHash ∧
        c.steps ≤ 27 ∧
        c.cycles ≤ 26 + ORACLE_QUERY_RISCV_CYCLES * (wireBgsLeaf pos 0 layer owner leaf gEnd childRoot).blocks) := by
  have hsubLfPre : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 79)) vrBlkVblLfPre :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hsubLfChild : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 94)) vrBlkVblLfChild :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hsubLfBot : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 99)) vrBlkVblLfBot :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hsubLfGo : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 101)) vrBlkVblLfGo :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hoblLfPre : vrSymVblLfPre.res.obligs s6 := by
    simp only [Result.obligs, vrSymVblLfPre.res, Oblig.all]
  have hstLfPre : Steps WidthImages.verifyImage s6 15 15 _ := symRun_reloc vrSymVblLfPre vrIndepVblLfPre hsubLfPre s6 hpc6' hoblLfPre
  set s7a := vrSymVblLfPre.res.st.toState s6 (vrSymVblLfPre.res.pc.eval s6 + (0x1000#64 + BitVec.ofNat 64 (4 * 79) - 0x1000#64))
  have hregs7a : RegsPreserved [.x5, .x6, .x7] s6 s7a := SymState.regsPreserved vrPresVblLfPre s6 _
  have hmem7a_out : MemEqOutside [(0x1000, 0x1040)] s6 s7a := by
    apply hbufMemEq_of_write8; intro a hne
    simp only [s7a, SymState.toState_getMem, vrSymVblLfPre.res, memEval, Addr.eval, E.eval]
    simp [hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2]
  have hs7a_6 : s7a.getReg .x6 = 0x1000#64 := by simp [s7a, vrSymVblLfPre.res, RegFile.get, E.eval]
  have hs7a_5 : s7a.getReg .x5 =
      ((1024#64 ||| (BitVec.ofNat 64 layer <<< 12)) ||| (BitVec.ofNat 64 leaf <<< 16)) |||
        (BitVec.ofNat 64 (nodeHiBit gEnd) <<< 40) := by
    simp only [s7a, SymState.toState_getReg, vrSymVblLfPre.res, RegFile.get, E.eval, BinOp.eval,
      hs6_8, hs6_19, hs6_16, show (12#64 : Word).toNat % 64 = 12 by rfl,
      show (16#64 : Word).toNat % 64 = 16 by rfl, show (40#64 : Word).toNat % 64 = 40 by rfl]
  have hs7a_m8  : s7a.getMem 0x1008#64 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
    simp [s7a, vrSymVblLfPre.res, memEval, Addr.eval, E.eval, hs6_9]
  have hs7a_m10 : s7a.getMem 0x1010#64 = nodeLo0 gEnd := by
    simp [s7a, vrSymVblLfPre.res, memEval, Addr.eval, E.eval, hs6_14]
  have hs7a_m18 : s7a.getMem 0x1018#64 = nodeLo1 gEnd := by
    simp [s7a, vrSymVblLfPre.res, memEval, Addr.eval, E.eval, hs6_15]
  have hs7a_m30 : s7a.getMem 0x1030#64 = 0#64 := by
    simp [s7a, vrSymVblLfPre.res, memEval, Addr.eval, E.eval]
  have hs7a_m38 : s7a.getMem 0x1038#64 = 0#64 := by
    simp [s7a, vrSymVblLfPre.res, memEval, Addr.eval, E.eval]
  have hStepLfMid : ∃ (kLf : Nat) (s7b : MachineState),
      kLf ≤ 5 ∧
      Steps WidthImages.verifyImage s7a kLf kLf s7b ∧
      s7b.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 101) ∧
      RegsPreserved [.x5, .x7] s7a s7b ∧
      MemEqOutside [(0x1000, 0x1040)] s7a s7b ∧
      s7b.getReg .x5 = packHdr0 TAG_CIRCUIT KIND_BGS_LEAF layer leaf 0 0
        (match childRoot with | none => hiMaskOf [gEnd] | some cr => hiMaskOf [gEnd, cr]) ∧
      s7b.getReg .x6 = 0x1000#64 ∧
      s7b.getMem 0x1008#64 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) ∧
      s7b.getMem 0x1010#64 = nodeLo0 gEnd ∧
      s7b.getMem 0x1018#64 = nodeLo1 gEnd ∧
      s7b.getMem 0x1020#64 = (match childRoot with | none => 0#64 | some cr => nodeLo0 cr) ∧
      s7b.getMem 0x1028#64 = (match childRoot with | none => 0#64 | some cr => nodeLo1 cr) ∧
      s7b.getMem 0x1030#64 = 0#64 ∧
      s7b.getMem 0x1038#64 = 0#64 := by
    cases childRoot with
    | none =>
      have hl7 : layer = 7 := by dsimp only at hchild; unfold BGS_R at hchild; exact hchild
      have hpc7a : s7a.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 99) := by
        simp only [s7a, SymState.toState_pc, vrSymVblLfPre.res, E.eval, CmpOp.eval, hs6_8, hl7,
          show ((7#64 : Word) == 7#64) = true by decide, ↓reduceIte]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 79)) 0x50#64
      have hoblBot : vrSymVblLfBot.res.obligs s7a := by
        simp only [Result.obligs, vrSymVblLfBot.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs7a_6]
        decide
      have hstBot : Steps WidthImages.verifyImage s7a 2 2 _ := symRun_reloc vrSymVblLfBot vrIndepVblLfBot hsubLfBot s7a hpc7a hoblBot
      set s7b := vrSymVblLfBot.res.st.toState s7a (vrSymVblLfBot.res.pc.eval s7a + (0x1000#64 + BitVec.ofNat 64 (4 * 99) - 0x1000#64))
      have hmem7b : MemEqOutside [(0x1000, 0x1040)] s7a s7b := by
        apply hbufMemEq_of_write8; intro a hne
        simp only [s7b, SymState.toState_getMem, vrSymVblLfBot.res, memEval, Addr.eval, E.eval, hs7a_6]
        simp [hne.2.2.2.2.1, hne.2.2.2.2.2.1]
      refine ⟨2, s7b, by omega, hstBot, ?_,
        (fun r _ => SymState.regsPreserved vrPresVblLfBot s7a _ r (by simp)),
        hmem7b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [s7b, SymState.toState_pc, vrSymVblLfBot.res, E.eval]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 99)) 8#64
      · rw [(SymState.regsPreserved vrPresVblLfBot s7a _) .x5 (by decide), hs7a_5]
        exact pack_bgsLeaf_w0_none layer leaf gEnd hl16 hleaf_4096
      · exact (SymState.regsPreserved vrPresVblLfBot s7a _) .x6 (by decide) |>.trans hs7a_6
      · rw [show s7b.getMem 0x1008#64 = s7a.getMem 0x1008#64 by simp [s7b, vrSymVblLfBot.res, memEval, Addr.eval, E.eval, hs7a_6], hs7a_m8]
      · rw [show s7b.getMem 0x1010#64 = s7a.getMem 0x1010#64 by simp [s7b, vrSymVblLfBot.res, memEval, Addr.eval, E.eval, hs7a_6], hs7a_m10]
      · rw [show s7b.getMem 0x1018#64 = s7a.getMem 0x1018#64 by simp [s7b, vrSymVblLfBot.res, memEval, Addr.eval, E.eval, hs7a_6], hs7a_m18]
      · simp [s7b, vrSymVblLfBot.res, memEval, Addr.eval, E.eval, hs7a_6]
      · simp [s7b, vrSymVblLfBot.res, memEval, Addr.eval, E.eval, hs7a_6]
      · rw [show s7b.getMem 0x1030#64 = s7a.getMem 0x1030#64 by simp [s7b, vrSymVblLfBot.res, memEval, Addr.eval, E.eval, hs7a_6], hs7a_m30]
      · rw [show s7b.getMem 0x1038#64 = s7a.getMem 0x1038#64 by simp [s7b, vrSymVblLfBot.res, memEval, Addr.eval, E.eval, hs7a_6], hs7a_m38]
    | some cr =>
      obtain ⟨hlt7, hcr23, hcr24, hcr25⟩ := hchild
      have hne7 : layer ≠ 7 := by unfold BGS_R at hlt7; omega
      have hbe7 : (BitVec.ofNat 64 layer == 7#64) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        have h1 := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_small (by omega)] at h1
        exact hne7 h1
      have hpc7a : s7a.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 94) := by
        simp only [s7a, SymState.toState_pc, vrSymVblLfPre.res, E.eval, CmpOp.eval, hs6_8, hbe7,
          Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 79)) 0x3c#64
      have hoblChild : vrSymVblLfChild.res.obligs s7a := by
        simp only [Result.obligs, vrSymVblLfChild.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs7a_6]
        decide
      have hstChild : Steps WidthImages.verifyImage s7a 5 5 _ :=
        symRun_reloc vrSymVblLfChild vrIndepVblLfChild hsubLfChild s7a hpc7a hoblChild
      set s7b := vrSymVblLfChild.res.st.toState s7a (vrSymVblLfChild.res.pc.eval s7a + (0x1000#64 + BitVec.ofNat 64 (4 * 94) - 0x1000#64))
      have hmem7b : MemEqOutside [(0x1000, 0x1040)] s7a s7b := by
        apply hbufMemEq_of_write8; intro a hne
        simp only [s7b, SymState.toState_getMem, vrSymVblLfChild.res, memEval, Addr.eval, E.eval, hs7a_6]
        simp [hne.2.2.2.2.1, hne.2.2.2.2.2.1]
      have hregs7b : RegsPreserved [.x5, .x7] s7a s7b := SymState.regsPreserved vrPresVblLfChild s7a _
      refine ⟨5, s7b, le_rfl, hstChild, ?_, hregs7b, hmem7b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [s7b, SymState.toState_pc, vrSymVblLfChild.res, E.eval]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 94)) 0x1c#64
      · simp only [s7b, SymState.toState_getReg, vrSymVblLfChild.res, RegFile.get, E.eval, BinOp.eval,
          hs7a_5, hregs7a .x25 (by decide), hcr25, show (41#64 : Word).toNat % 64 = 41 by rfl]
        exact pack_bgsLeaf_w0_some layer leaf gEnd cr hl16 hleaf_4096
      · exact hregs7b .x6 (by decide) |>.trans hs7a_6
      · rw [show s7b.getMem 0x1008#64 = s7a.getMem 0x1008#64 by simp [s7b, vrSymVblLfChild.res, memEval, Addr.eval, E.eval, hs7a_6], hs7a_m8]
      · rw [show s7b.getMem 0x1010#64 = s7a.getMem 0x1010#64 by simp [s7b, vrSymVblLfChild.res, memEval, Addr.eval, E.eval, hs7a_6], hs7a_m10]
      · rw [show s7b.getMem 0x1018#64 = s7a.getMem 0x1018#64 by simp [s7b, vrSymVblLfChild.res, memEval, Addr.eval, E.eval, hs7a_6], hs7a_m18]
      · simp [s7b, vrSymVblLfChild.res, memEval, Addr.eval, E.eval, hs7a_6, hregs7a .x23 (by decide), hcr23]
      · simp [s7b, vrSymVblLfChild.res, memEval, Addr.eval, E.eval, hs7a_6, hregs7a .x24 (by decide), hcr24]
      · rw [show s7b.getMem 0x1030#64 = s7a.getMem 0x1030#64 by simp [s7b, vrSymVblLfChild.res, memEval, Addr.eval, E.eval, hs7a_6], hs7a_m30]
      · rw [show s7b.getMem 0x1038#64 = s7a.getMem 0x1038#64 by simp [s7b, vrSymVblLfChild.res, memEval, Addr.eval, E.eval, hs7a_6], hs7a_m38]
  obtain ⟨kLf, s7b, hkLf, hstLfMid, hpc7b, hregs7b, hmem7b, hs7b_5, hs7b_6, hs7b_m8, hs7b_m10,
    hs7b_m18, hs7b_m20, hs7b_m28, hs7b_m30, hs7b_m38⟩ := hStepLfMid
  have hoblGo : vrSymVblLfGo.res.obligs s7b := by
    simp only [Result.obligs, vrSymVblLfGo.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs7b_6]
    decide
  have hstGo : Steps WidthImages.verifyImage s7b 6 6 _ := symRun_reloc vrSymVblLfGo vrIndepVblLfGo hsubLfGo s7b hpc7b hoblGo
  set s8 := vrSymVblLfGo.res.st.toState s7b (vrSymVblLfGo.res.pc.eval s7b + (0x1000#64 + BitVec.ofNat 64 (4 * 101) - 0x1000#64))
  have hregs78 : RegsPreserved [.x5, .x10, .x11, .x12] s7b s8 := SymState.regsPreserved vrPresVblLfGo s7b _
  have hregs_s6_s7b : RegsPreserved [.x5, .x6, .x7] s6 s7b :=
    hregs7a.trans hregs7b (by decide) (by decide)
  have hregs_s6_s8 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s6 s8 :=
    hregs_s6_s7b.trans hregs78 (by decide) (by decide)
  have hmem_s6_s8 : MemEqOutside [(0x1000, 0x1040)] s6 s8 := by
    have hm8 : MemEqOutside [(0x1000, 0x1040)] s7b s8 := by
      apply hbufMemEq_of_write8; intro a hne
      simp only [s8, SymState.toState_getMem, vrSymVblLfGo.res, memEval, Addr.eval, E.eval, hs7b_6]
      simp [hne.1]
    exact (hmem7a_out.trans hmem7b).trans hm8
  have hpc8 : s8.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 107) := by
    simp only [s8, SymState.toState_pc, vrSymVblLfGo.res, E.eval]
    exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 101)) 0x18#64
  have hs8_5  : s8.getReg .x5  = 0#64 := by simp [s8, vrSymVblLfGo.res, RegFile.get, E.eval]
  have hs8_10 : s8.getReg .x10 = ADDR_HBUF := by simp [s8, vrSymVblLfGo.res, RegFile.get, E.eval]; rfl
  have hs8_11 : s8.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s8, vrSymVblLfGo.res, RegFile.get, E.eval]
  have hs8_12 : s8.getReg .x12 = ADDR_HOUT := by simp [s8, vrSymVblLfGo.res, RegFile.get, E.eval]; rfl
  have hvalid : hashArgumentsValid s8 = true :=
    hashArgumentsValid_of s8 ADDR_HBUF ADDR_HOUT 1 hs8_10 hs8_11 hs8_12
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hquery : hashInput s8 = wireBgsLeaf pos 0 layer owner leaf gEnd childRoot := by
    rw [hashInput_eq_mkQuery s8 ADDR_HBUF 1 (by decide) hs8_10 hs8_11 (by decide) (by decide)]
    unfold wireBgsLeaf wireCircuit
    apply mkQuery_congr; intro q hq
    have hcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide]
      simp only [s8, SymState.toState_getMem, vrSymVblLfGo.res, memEval, Addr.eval, E.eval,
        hs7b_6, hs7b_5, ↓reduceIte]
      cases childRoot <;> rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide]
      simp only [s8, SymState.toState_getMem, vrSymVblLfGo.res, memEval, Addr.eval, E.eval,
        hs7b_6, hs7b_m8]
      rw [if_neg (by decide)]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide]
      simp only [s8, SymState.toState_getMem, vrSymVblLfGo.res, memEval, Addr.eval, E.eval,
        hs7b_6, hs7b_m10]
      rw [if_neg (by decide)]; cases childRoot <;> rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide]
      simp only [s8, SymState.toState_getMem, vrSymVblLfGo.res, memEval, Addr.eval, E.eval,
        hs7b_6, hs7b_m18]
      rw [if_neg (by decide)]; cases childRoot <;> rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide]
      simp only [s8, SymState.toState_getMem, vrSymVblLfGo.res, memEval, Addr.eval, E.eval,
        hs7b_6, hs7b_m20]
      rw [if_neg (by decide)]; cases childRoot <;> rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide]
      simp only [s8, SymState.toState_getMem, vrSymVblLfGo.res, memEval, Addr.eval, E.eval,
        hs7b_6, hs7b_m28]
      rw [if_neg (by decide)]; cases childRoot <;> rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide]
      simp only [s8, SymState.toState_getMem, vrSymVblLfGo.res, memEval, Addr.eval, E.eval,
        hs7b_6, hs7b_m30]
      rw [if_neg (by decide)]; cases childRoot <;> rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 by decide]
      simp only [s8, SymState.toState_getMem, vrSymVblLfGo.res, memEval, Addr.eval, E.eval,
        hs7b_6, hs7b_m38]
      rw [if_neg (by decide)]; cases childRoot <;> rfl
  have hPreLf : Steps WidthImages.verifyImage s6 (15 + kLf + 6) (15 + kLf + 6) s8 :=
    (hstLfPre.trans hstLfMid).trans hstGo
  refine (WidthLift.Run.steps_then hPreLf (gate _ _ hpc8 hs8_5 hvalid hquery)).conseq (by omega) ?_
  rintro sHash leafAns c ⟨c', ⟨rfl, rfl⟩, _, rfl⟩ _
  have hwWords := writeHash_hout_words s8 leafAns hs8_12
  refine ⟨by rw [writeHash_pc, hpc8, BitVec.add_assoc]; rfl,
    hwWords.1, hwWords.2.1, hwWords.2.2.1,
    hregs_s6_s8.trans (writeHash_regsPreserved ([] : List Reg) s8 leafAns) (fun _ h => h) (by simp),
    (memEqOutside_mono hmem_s6_s8 (by simp)).trans
      (memEqOutside_mono (writeHash_memEqOutside_hout s8 leafAns hs8_12) (by simp)),
    by simp only [WidthLift.plain,ExecCost.add]; omega,
    by simp only [WidthLift.plain,ExecCost.add]; omega⟩
end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
