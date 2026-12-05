import ShrincsGolfCandidate.Bgs4.CarryMachine.VerifyGate
import ShrincsGolfCandidate.Bgs4.CarryMachine.CarryPadding

namespace ShrincsGolfCandidate.Bgs4.CarryMachine.VerifyProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.CarryMachine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
open ShrincsGolfCandidate.Bgs4.CarryMachine.VerTree
open ShrincsGolfCandidate.Bgs4.CarryMachine.VerHtLoop
open ShrincsGolfCandidate.Bgs4.CarryMachine.BgsVerify
open ShrincsGolfCandidate.Bgs4.Machine.SigCodec
open ShrincsGolfCandidate.Bgs4.CarryMachine.SigUnpack
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private theorem htSafe_hbuf : HtSafe [(0x1000, 0x1040)] := by unfold HtSafe; decide
private theorem htSafe_dig : HtSafe [(0x1240, 0x1260)] := by unfold HtSafe; decide

private theorem writeHash_memEqOutside_dig (s : MachineState) (mAns : BitVec 256)
    (hs12 : s.getReg .x12 = ADDR_DIG) :
    MemEqOutside [(0x1240, 0x1260)] s (writeHash s mAns) := by
  apply writeHash_memEqOutside s mAns
  intro k hk addr haddr
  rw [hs12]
  have ha := haddr (0x1240, 0x1260) List.mem_cons_self
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> intro heq <;> rw [heq] at ha <;> revert ha <;> decide

private theorem verify_phase1 (s₀ : MachineState) (msg : Message) (pk : PublicKey)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (hmsg₀ : ∀ k < 4, s₀.getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) = msg.extractLsb' (64 * k) 64)
    (hz₀ : s₀.getHalfword 2970#64 = 0#16)
    (p : ParsedSig) (hp : Encodable p) (hctrs : ∀ l : Fin D_LAYERS, p.ctrsHt l < 2 ^ 24)
    (s : MachineState) (hpc : s.pc = TP 4) (hsp : s.getReg .x2 = SP_INIT)
    (hinv : HtInv p s) (hccap : CCapTableAt s) (hdp : BgsDpTableAt s)
    (hsel : SelTableAt s) (hinp : InputsIntact s₀ s) :
    SimRun verifyImage s
      (do
        let hAns ← hQuery (wireHMsg p.r msg)
        CarryVerifyShape.afterHMsg pk p hAns)
      141200
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles ≤ 479100) := by
  have hsubRI : CodeAt verifyImage (TP 4) vrBlkRIdx :=
    CodeAt.sub codeAt_verifyTop 4 1 (by rw [verifyTopCode_len]; decide)
  have hsubHM : CodeAt verifyImage (TP 6) vrBlkHMsg :=
    CodeAt.sub codeAt_verifyTop 6 20 (by rw [verifyTopCode_len]; decide)
  -- li a0, 12 (word 4)
  have hst1 : Steps verifyImage s 1 1 _ := symRun_reloc vrSymRIdx vrIndepRIdx hsubRI s hpc trivial
  set s1 := vrSymRIdx.res.st.toState s (vrSymRIdx.res.pc.eval s + (TP 4 - 0x1000#64)) with hs1_def
  have hpc1 : s1.pc = TP 5 := by simp only [hs1_def, SymState.toState_pc, vrSymRIdx.res, E.eval] <;> decide
  have hregs1 : RegsPreserved [.x10] s s1 := SymState.regsPreserved vrPresRIdx s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilRIdx s _
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 12 := by simp [hs1_def, vrSymRIdx.res, RegFile.get, E.eval]
  -- call read_sig_node (word 5): `R` node = `NARR[12]`
  have hstJ := vrCallRsn s1 hpc1
  set s2 := (s1.setReg .x1 (TP 6)).setPC Machine.AutoLayout.VR_PC_read_sig_node with hs2_def
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => (memEq_jal s1 _ _ a).trans (hmem1 a)
  have hs2_10 : s2.getReg .x10 = BitVec.ofNat 64 12 := (jal_getReg s1 _ _ .x10 (by decide)).trans hs1_10
  have hnarr2 : NarrAt s2 12 (narrNodeOf p 12) := by
    have h := hinv.1.narrAt_lt141 (i := 12) (by decide)
    exact ⟨(hmem2 _).trans h.1, (hmem2 _).trans h.2.1, (hmem2 _).trans h.2.2⟩
  obtain ⟨s3, hst3, hpc3, h14, h15, h16, hmem3, hregs3⟩ :=
    readSigNode_narr CarryMachine.CodeAt.codeAt_readSigNode_verify s2 (jal_pc s1 _ _) 12 (by decide) hs2_10 _ hnarr2
  have hR : narrNodeOf p 12 = p.r.setWidth 129 := narrNodeOf_R p
  rw [hR] at h14 h15 h16
  obtain ⟨hr0, hr1, hr2⟩ := rVal_hmsg_regs p.r
  rw [hr0] at h14; rw [hr1] at h15; rw [hr2] at h16
  have hra2 : s2.getReg .x1 = TP 6 := jal_ra s1 _ _
  have hpc3' : s3.pc = TP 6 := by rw [hpc3, hra2] <;> decide
  have hmem3' : ∀ a, s3.getMem a = s.getMem a := fun a => (hmem3 a).trans (hmem2 a)
  have hsp3 : s3.getReg .x2 = SP_INIT :=
    (hregs3 .x2 (by unfold readSigNodeClob; decide)).trans
      ((jal_getReg s1 _ _ .x2 (by decide)).trans ((hregs1 .x2 (by decide)).trans hsp))
  -- H_msg block (words 6..25)
  have hst4 : Steps verifyImage s3 20 20 _ := symRun_reloc vrSymHMsg vrIndepHMsg hsubHM s3 hpc3' trivial
  set s4 := vrSymHMsg.res.st.toState s3 (vrSymHMsg.res.pc.eval s3 + (TP 6 - 0x1000#64)) with hs4_def
  have hregs4 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s3 s4 :=
    SymState.regsPreserved vrPresHMsg s3 _
  have hpc4 : s4.pc = TP 26 := by simp only [hs4_def, SymState.toState_pc, vrSymHMsg.res, E.eval] <;> decide
  have hs4_5 : s4.getReg .x5 = 0#64 := by simp [hs4_def, vrSymHMsg.res, RegFile.get, E.eval]
  have hs4_10 : s4.getReg .x10 = ADDR_HBUF := by
    simp [hs4_def, vrSymHMsg.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by
    simp [hs4_def, vrSymHMsg.res, RegFile.get, E.eval]
  have hs4_12 : s4.getReg .x12 = ADDR_DIG := by
    simp [hs4_def, vrSymHMsg.res, RegFile.get, E.eval, ADDR_DIG]
  have hm4 : MemEqOutside [(0x1000, 0x1040)] s3 s4 := by
    apply SymState.memEqOutside
    intro kv hkv a ha
    have ha' := ha (0x1000, 0x1040) List.mem_cons_self
    simp only [vrSymHMsg.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval] at heq; rw [heq] at ha'; revert ha'; decide)
  have hfEcall : fetch verifyImage s4 = some (.base .ECALL) := by
    rw [top_fetch_eq 26 _ rfl s4 hpc4, decode_ecall]
  have hvalid : hashArgumentsValid s4 = true :=
    hashArgumentsValid_of s4 ADDR_HBUF ADDR_DIG 1 hs4_10 hs4_11 hs4_12 le_rfl (by decide) (by decide)
      (by decide) (by decide)
  have hinp3 : InputsIntact s₀ s3 := hinp.of_memEq hmem3'
  have hsh8 : (8#64 : Word).toNat % 64 = 8 := rfl
  have hquery : hashInput s4 = wireHMsg p.r msg := by
    rw [hashInput_eq_mkQuery s4 ADDR_HBUF 1 le_rfl hs4_10 hs4_11 (by decide) (by decide)]
    unfold wireHMsg
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, h16, hsh8, ↓reduceIte]
      decide
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      exact h14
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      exact h15
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hinp3 48#64 (by decide)]; simpa [LAYOUT_MSG] using hmsg₀ 0 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hinp3 56#64 (by decide)]; simpa [LAYOUT_MSG] using hmsg₀ 1 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hinp3 64#64 (by decide)]; simpa [LAYOUT_MSG] using hmsg₀ 2 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hinp3 72#64 (by decide)]; simpa [LAYOUT_MSG] using hmsg₀ 3 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 by decide]
      simp only [hs4_def, SymState.toState_getMem, vrSymHMsg.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
  -- invariants at s4
  have hinv3 : HtInv p s3 := hinv.of_memEq hmem3'
  have hinv4 : HtInv p s4 := hinv3.of_memEqOutside hm4 htSafe_hbuf
  have hal_hbuf : ∀ rng ∈ [((0x1000 : Nat), (0x1040 : Nat))], rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by decide
  have hccap4 : CCapTableAt s4 :=
    ccap_of_memEqOutside (ccap_of_memEq hccap hmem3') hm4 hal_hbuf (by decide)
  have hdp4 : BgsDpTableAt s4 := dp_of_memEqOutside (dp_of_memEq hdp hmem3') hm4 hal_hbuf (by decide)
  have hsel4 : SelTableAt s4 :=
    (hsel.of_getMem_eq (fun a _ => hmem3' a)).of_memEqOutside hm4 (by unfold SEL_LO; decide)
  have hinp4 : InputsIntact s₀ s4 := hinp3.of_memEqOutside hm4 (by decide)
  have hsp4 : s4.getReg .x2 = SP_INIT := by rw [hregs4 .x2 (by decide), hsp3]
  have hPre : Steps verifyImage s (1 + 1 + 7 + 20) (1 + 1 + 7 + 20) s4 :=
    Steps.of_eq (((hst1.trans hstJ).trans hst3).trans hst4) (by omega) (by omega)
  have hHMsgRun := SimRun.steps_then hPre (SimRun.of_hash hfEcall hs4_5 hvalid hquery)
  refine (SimRun.bind hHMsgRun (m₂ := 140800)
    (P₂ := fun _ _ _ t o c => HaltOut t o ∧ c.cycles ≤ 478100)
    (fun sHash mAns _ ⟨_, ⟨hsHash_eq, _⟩, _, _⟩ _ => by
      subst hsHash_eq
      have hpcH : (writeHash s4 mAns).pc = TP 27 := by rw [writeHash_pc, hpc4]; decide
      have hspH : (writeHash s4 mAns).getReg .x2 = SP_INIT := by rw [writeHash_getReg, hsp4]
      have hwDig := writeHash_getMem_words s4 mAns
      rw [hs4_12] at hwDig
      have hdigH : DigValid mAns (writeHash s4 mAns) :=
        ⟨hwDig.1, hwDig.2.1, hwDig.2.2.1, hwDig.2.2.2⟩
      have hmH := writeHash_memEqOutside_dig s4 mAns hs4_12
      have hal_dig : ∀ rng ∈ [((0x1240 : Nat), (0x1260 : Nat))], rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
        decide
      exact verify_phase2 s₀ pk hpk₀ p hp hctrs mAns (writeHash s4 mAns) hpcH hspH hdigH
        (hinv4.of_memEqOutside hmH htSafe_dig)
        (ccap_of_memEqOutside hccap4 hmH hal_dig (by decide))
        (dp_of_memEqOutside hdp4 hmH hal_dig (by decide))
        (hsel4.of_memEqOutside hmH (by unfold SEL_LO; decide))
        (hinp4.of_memEqOutside hmH (by decide)) (by
          rw [(hinp4.of_memEqOutside hmH (by decide)).getHalfword _ (by decide)]
          exact hz₀))).conseq (by omega) ?_
  rintro t idealOut cost ⟨sHash, mAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _, ⟨hh, hcy2⟩, _, rfl⟩ _
  refine ⟨hh, ?_⟩
  simp only [ExecCost.add, blocks_wireHMsg, ORACLE_QUERY_RISCV_CYCLES] at hcy2 ⊢
  omega

/-! ============================================================================
    SECTION 9: Tables, `unpack_sig` (words `0..3`) and the master `SimRun`
    ============================================================================ -/

/-- Proved worst-case `verify` cycle count (accept path; every reject path is cheaper):
    `(1 + 221) + (1 + 15,429) + (1 + 42,807) + 1` (tables, `unpack_sig`, `bnez`)
    `+ 1 + (1 + 7) + 20 + 130` (`R`, `H_msg` block and compression)
    `+ (1 + 42) + 1 + (1 + 214)` (`check_hmsg`, `beqz`, `extract_ranks`)
    `+ 112,254 + (1 + 311,809) + 9` (BGS FTS, HT loop, PK check) `+ 1` (halting `ecall`). -/
def VERIFY_CYCLES_MAX : Nat := 542600

theorem verify_cycles_max_le : VERIFY_CYCLES_MAX ≤ C_LIMIT := by decide

/-- Master `SimRun` from an abstract initial state `s₀` (keeps `initialState` out of the kernel). -/
theorem verify_simRun_aux (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES)
    (hzero : CarryWire.carry sig = 0) (s₀ : MachineState)
    (hpc₀ : s₀.pc = 0x1000#64)
    (hsp₀ : s₀.getReg .x2 = SP_INIT)
    (hsel₀ : SelTableAt s₀)
    (hsig₀ : SigBytesAt s₀ sig)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (hmsg₀ : ∀ k < 4, s₀.getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) = msg.extractLsb' (64 * k) 64) :
    SimRun verifyImage s₀ (CarryScheme.verifyIdeal (msg, pk, sig))
      207600
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles + 1 ≤ VERIFY_CYCLES_MAX) := by
  -- (a) jal init_tables + init_tables (209 steps, 221 cycles)
  have hstJ1 := vrCallIT s₀ (by rw [hpc₀]; decide)
  set sA := (s₀.setReg .x1 (TP 1)).setPC Machine.AutoLayout.VR_PC_init_tables with hsA
  obtain ⟨s1, hst1, hpc1, hccap1, hpar1, hregs1, hmem1⟩ :=
    initTables_spec CarryMachine.CodeAt.codeAt_initTables_verify sA (jal_pc s₀ _ _)
  have hraA : sA.getReg .x1 = TP 1 := jal_ra s₀ _ _
  have hpc1' : s1.pc = TP 1 := by rw [hpc1, hraA] <;> decide
  -- (b) jal bgs_build_dp + bgs_build_dp (≤ 15429)
  have hstJ2 := vrCallDp s1 hpc1'
  set sB := (s1.setReg .x1 (TP 2)).setPC Machine.AutoLayout.VR_PC_bgs_build_dp with hsB
  have hccapB : CCapTableAt sB := ccap_of_memEq hccap1 (memEq_jal s1 _ _)
  obtain ⟨kDp, cDp, s2, hkDp, hcDp, hst2, hpc2, hdp2, hregs2, hmem2⟩ :=
    bgsBuildDp_spec CarryMachine.CodeAt.codeAt_bgsBuildDp_verify sB (jal_pc s1 _ _) hccapB
  have hraB : sB.getReg .x1 = TP 2 := jal_ra s1 _ _
  have hpc2' : s2.pc = TP 2 := by rw [hpc2, hraB] <;> decide
  -- (c) jal unpack_sig + unpack_sig (≤ 30555 steps, ≤ 42807 cycles)
  have hstJ3 := vrCallUs s2 hpc2'
  set sC := (s2.setReg .x1 (TP 3)).setPC Machine.AutoLayout.VR_PC_unpack_sig with hsC
  -- frames up to `sC`
  have hm0A : ∀ a, sA.getMem a = s₀.getMem a := memEq_jal s₀ _ _
  have hinpC : InputsIntact s₀ sC := by
    have h1 : InputsIntact s₀ s1 :=
      ((InputsIntact.refl s₀).of_memEq hm0A).of_memEqOutside hmem1 (by unfold initTablesMem; decide)
    have h2 : InputsIntact s₀ s2 :=
      (h1.of_memEq (memEq_jal s1 _ _)).of_memEqOutside hmem2 (by unfold bgsBuildDpMem; decide)
    exact h2.of_memEq (memEq_jal s2 _ _)
  have hspC : sC.getReg .x2 = SP_INIT :=
    (jal_getReg s2 _ _ .x2 (by decide)).trans ((hregs2 .x2 (by unfold bgsBuildDpClob; decide)).trans
      ((jal_getReg s1 _ _ .x2 (by decide)).trans ((hregs1 .x2 (by unfold initTablesClob; decide)).trans
        ((jal_getReg s₀ _ _ .x2 (by decide)).trans hsp₀))))
  have hparC : HtParamsTableAt sC := by
    have hB : HtParamsTableAt sB := htParams_of_memEq hpar1 (memEq_jal s1 _ _)
    have h2 := VerHtLoop.htParams_of_memEqOutside hB hmem2 (by unfold bgsBuildDpMem; decide)
    exact htParams_of_memEq h2 (memEq_jal s2 _ _)
  have hal_dp : ∀ rng ∈ bgsBuildDpMem, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by unfold bgsBuildDpMem; decide
  have hccapC : CCapTableAt sC :=
    ccap_of_memEq (ccap_of_memEqOutside hccapB hmem2 hal_dp (by unfold bgsBuildDpMem; decide))
      (memEq_jal s2 _ _)
  have hdpC : BgsDpTableAt sC := dp_of_memEq hdp2 (memEq_jal s2 _ _)
  have hselC : SelTableAt sC := by
    have h1 := (hsel₀.of_getMem_eq (fun a _ => hm0A a)).of_memEqOutside hmem1
      (by unfold initTablesMem SEL_LO; decide)
    have h2 := (h1.of_getMem_eq (fun a _ => memEq_jal s1 _ _ a)).of_memEqOutside hmem2
      (by unfold bgsBuildDpMem SEL_LO; decide)
    exact h2.of_getMem_eq (fun a _ => memEq_jal s2 _ _ a)
  have hsigC : SigBytesAt sC sig := fun j hj => by
    rw [hinpC.getByte (BitVec.ofNat 64 (80 + j))
      (by rw [bv_ofNat_toNat_small (by unfold S_BYTES at hj; omega)]; unfold S_BYTES at hj; omega)]
    exact hsig₀ j hj
  obtain ⟨s3, k3, c3, hst3, hk3, hc3, hpc3, hregs3, hmem3, hnone3, hsome3⟩ :=
    unpackSig_spec_bytes sC (jal_pc s2 _ _) sig hsigC hparC (by rw [hspC]; exact spOK_init)
  rw [hspC] at hmem3
  have hraC : sC.getReg .x1 = TP 3 := jal_ra s2 _ _
  have hpc3' : s3.pc = TP 3 := by rw [hpc3, hraC] <;> decide
  have hsp3 : s3.getReg .x2 = SP_INIT := by rw [hregs3 .x2 (by unfold unpackSigClob; decide), hspC]
  have hus_lo : ∀ rng ∈ usMem SP_INIT, 0x1000 ≤ rng.1 := by unfold usMem usRegions SP_INIT; decide
  have hinp3 : InputsIntact s₀ s3 := hinpC.of_memEqOutside hmem3 hus_lo
  have hal_us : ∀ rng ∈ usMem SP_INIT, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
    unfold usMem usRegions SP_INIT; decide
  have hccap3 : CCapTableAt s3 :=
    ccap_of_memEqOutside hccapC hmem3 hal_us (by unfold usMem usRegions SP_INIT; decide)
  have hdp3 : BgsDpTableAt s3 :=
    dp_of_memEqOutside hdpC hmem3 hal_us (by unfold usMem usRegions SP_INIT; decide)
  have hpar3 : HtParamsTableAt s3 :=
    VerHtLoop.htParams_of_memEqOutside hparC hmem3 (by unfold usMem usRegions SP_INIT; decide)
  have hsel3 : SelTableAt s3 := hselC.of_memEqOutside hmem3 (by unfold usMem usRegions SP_INIT SEL_LO; decide)
  -- (c') bnez a0, ver_fail (word 3)
  have hsubPad : CodeAt verifyImage (TP 3) vrBlkPadChk :=
    CodeAt.sub codeAt_verifyTop 3 1 (by rw [verifyTopCode_len]; decide)
  have hstPad : Steps verifyImage s3 1 1 _ := symRun_reloc vrSymPadChk vrIndepPadChk hsubPad s3 hpc3' trivial
  set s3b := vrSymPadChk.res.st.toState s3 (vrSymPadChk.res.pc.eval s3 + (TP 3 - 0x1000#64)) with hs3b
  have hregs3b : RegsPreserved [] s3 s3b := SymState.regsPreserved vrPresPadChk s3 _
  have hmem3b : ∀ a, s3b.getMem a = s3.getMem a := SymState.memEq_of_nil vrMemNilPadChk s3 _
  have hPre3 : Steps verifyImage s₀ (1 + 245 + 1 + kDp + 1 + k3 + 1) (1 + 269 + 1 + cDp + 1 + c3 + 1) s3b :=
    Steps.of_eq ((((((hstJ1.trans hst1).trans hstJ2).trans hst2).trans hstJ3).trans hst3).trans hstPad)
      (by omega) (by omega)
  have hz₀ : s₀.getHalfword 2970#64 = 0#16 := by
    exact (CarryPadding.sig_half s₀ sig (hsig₀ 2890 (by decide))
      (hsig₀ 2891 (by decide))).trans hzero
  rw [CarryVerifyShape.shape msg pk sig hzero]
  cases hdec : decodeSig sig with
  | none =>
    have ha0 : s3.getReg .x10 = 1#64 := hnone3 hdec
    have hpc3b : s3b.pc = Machine.AutoLayout.VR_PC_ver_fail := by
      simp only [hs3b, SymState.toState_pc, vrSymPadChk.res, E.eval, CmpOp.eval, ha0]
        <;> decide
    refine (SimRun.steps_then hPre3 (verFail_simRun s3b hpc3b)).conseq (by unfold US_STEPS at hk3; omega) ?_
    rintro t res c ⟨c', ⟨hh, rfl, rfl⟩, _, rfl⟩ _
    refine ⟨hh, ?_⟩
    simp only [ExecCost.add, VERIFY_CYCLES_MAX]; unfold US_CYCLES at hc3; omega
  | some p =>
    obtain ⟨hk3e, hc3e, ha0, hnarr3, hctr3⟩ := hsome3 p hdec
    have hpc3b : s3b.pc = TP 4 := by
      simp only [hs3b, SymState.toState_pc, vrSymPadChk.res, E.eval, CmpOp.eval, ha0]
        <;> decide
    have hinv3b : HtInv p s3b := by
      refine HtInv.of_memEq ⟨hnarr3, hpar3, fun l => ?_⟩ hmem3b
      rw [← ctrW_eq]; exact hctr3 l
    refine (SimRun.steps_then hPre3
      (verify_phase1 s₀ msg pk hpk₀ hmsg₀ hz₀ p (decodeSig_encodable hdec) (ctrsHt_lt hdec) s3b hpc3b
        (by rw [hregs3b .x2 (by decide), hsp3]) hinv3b
        (ccap_of_memEq hccap3 hmem3b) (dp_of_memEq hdp3 hmem3b)
        (hsel3.of_getMem_eq (fun a _ => hmem3b a)) (hinp3.of_memEq hmem3b))).conseq
      (by unfold US_STEPS at hk3; omega) ?_
    rintro t res c ⟨c', ⟨hh, hcy⟩, _, rfl⟩ _
    refine ⟨hh, ?_⟩
    simp only [ExecCost.add, VERIFY_CYCLES_MAX]; unfold US_CYCLES at hc3; omega

/-! ============================================================================
    SECTION 10: Entry Adapter, `verify_execSim` & Certificate Theorems
    ============================================================================ -/

/-- Entry adapter from `initialState submission .verify` to the abstract-state master simulation. -/
private theorem verify_simRun (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES) (hz : CarryWire.carry sig = 0) :
    SimRun verifyImage (initialState submission .verify (msg, pk, sig)) (CarryScheme.verifyIdeal (msg, pk, sig)) 207600
      (fun t idealOut cost => HaltOut t idealOut ∧ cost.cycles + 1 ≤ VERIFY_CYCLES_MAX) :=
  verify_simRun_aux msg pk sig hz _
    (initialState_verify_pc msg pk sig) (initialState_verify_sp msg pk sig)
    (initialState_verify_sel msg pk sig) (initialState_verify_sigBytes msg pk sig)
    (fun k hk => initialState_verify_pk msg pk sig k hk)
    (fun k hk => initialState_verify_msg msg pk sig k hk)

/-- Lockstep simulation with the proved worst-case cycle count `VERIFY_CYCLES_MAX = 482,953`. -/
theorem verify_execSim_tight (input : Input submission.sizes .verify) (hz : CarryWire.carry input.2.2 = 0) :
    ExecSim (fun e idealOut blks _calls =>
      (if e.exit = .success then some () else none) = idealOut ∧
      e.compressions = blks ∧
      e.cycles ≤ VERIFY_CYCLES_MAX)
      (Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify input))
      (CarryScheme.verifyIdeal input) := by
  rcases input with ⟨msg, pk, sig⟩
  refine (verify_simRun msg pk sig hz).halt (by decide : 207600 + 1 ≤ CYCLE_LIMIT) ?_
  intro t idealOut c ⟨⟨hf, hx5, hout⟩, hcy⟩ _
  refine ⟨hf, hx5, ?_, rfl, hcy⟩
  by_cases h0 : t.getReg .x10 = 0#64
  · simpa [h0] using hout
  · simpa [h0] using hout

/-- Master exact lockstep simulation theorem for `verifyImage` under `CYCLE_LIMIT` fuel. -/
theorem verify_execSim (input : Input submission.sizes .verify) (hz : CarryWire.carry input.2.2 = 0) :
    ExecSim (fun e idealOut blks _calls =>
      (if e.exit = .success then some () else none) = idealOut ∧
      e.compressions = blks ∧
      e.cycles ≤ C_LIMIT)
      (Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify input))
      (CarryScheme.verifyIdeal input) :=
  (verify_execSim_tight input hz).conseq fun _ _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, le_trans h3 verify_cycles_max_le⟩

/-! ### Exported `Certificate` Verification Requirements

Field lemmas for `Submission.run` are stated for an abstract `sub`, so no defeq check ever
unfolds the concrete RISC-V execution of `submission`. -/

private theorem run_verify_eval_fields (h : Hash) (sub : Submission) (input : Input sub.sizes .verify) :
    let e := evalWithAnswerFn h (Riscv.execute (sub.image .verify) CYCLE_LIMIT (initialState sub .verify input))
    (evalWithAnswerFn h (sub.run .verify input)).output = (if e.exit = .success then some () else none) ∧
    (evalWithAnswerFn h (sub.run .verify input)).compressions = e.compressions ∧
    (evalWithAnswerFn h (sub.run .verify input)).cycles = e.cycles := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  exact ⟨rfl, rfl, rfl⟩

private theorem calls_run_verify (h : Hash) (sub : Submission) (input : Input sub.sizes .verify) :
    calls h (sub.run .verify input) =
      hashCalls h (Riscv.execute (sub.image .verify) CYCLE_LIMIT (initialState sub .verify input)) := by
  unfold Submission.run
  rw [Security.FiniteTable.calls_bind]
  simp only [Security.FiniteTable.calls_pure, Nat.add_zero]
  rfl

private theorem image_verify : submission.image .verify = verifyImage := rfl

theorem verify_output (h : Hash) (input : Input submission.sizes .verify) (hz : CarryWire.carry input.2.2 = 0) :
    (evalWithAnswerFn h (submission.run .verify input)).output =
      evalWithAnswerFn h (CarryScheme.verifyIdeal input) := by
  rw [(run_verify_eval_fields h submission input).1, image_verify]
  exact ((verify_execSim input hz).eval h).1

theorem verify_compressions (h : Hash) (input : Input submission.sizes .verify) (hz : CarryWire.carry input.2.2 = 0) :
    (evalWithAnswerFn h (submission.run .verify input)).compressions =
      compBlocks h (CarryScheme.verifyIdeal input) := by
  rw [(run_verify_eval_fields h submission input).2.1, image_verify]
  exact ((verify_execSim input hz).eval h).2.1

theorem verify_calls (h : Hash) (input : Input submission.sizes .verify) (hz : CarryWire.carry input.2.2 = 0) :
    calls h (CarryScheme.verifyIdeal input) ≤ calls h (submission.run .verify input) := by
  rw [calls_run_verify, image_verify]
  exact le_of_eq ((verify_execSim input hz).hashCalls_eq h).symm

theorem verify_cycles_tight (h : Hash) (input : Input submission.sizes .verify)
    (hz : CarryWire.carry input.2.2 = 0) :
    (evalWithAnswerFn h (submission.run .verify input)).cycles ≤ VERIFY_CYCLES_MAX := by
  rw [(run_verify_eval_fields h submission input).2.2,image_verify]
  exact ((verify_execSim_tight input hz).eval h).2.2

theorem verify_termination (h : Hash) (input : Input submission.sizes .verify)
    (hz : CarryWire.carry input.2.2 = 0) :
    (evalWithAnswerFn h (submission.run .verify input)).cycles < CYCLE_LIMIT :=
  lt_of_le_of_lt (verify_cycles_tight h input hz) (by decide)

end ShrincsGolfCandidate.Bgs4.CarryMachine.VerifyProof
