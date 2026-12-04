import ShrincsGolfCandidate.Bgs4.Machine.VerifyCore
import ShrincsGolfCandidate.Bgs4.Machine.VerifyPadding
import ShrincsGolfCandidate.Bgs4.Machine.CompactSigMem
import ShrincsGolfCandidate.Bgs4.Machine.CompactContracts
import ShrincsGolfCandidate.Bgs4.CompactWireViews
namespace ShrincsGolfCandidate.Bgs4.Machine.VerifyProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.SigMem
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
open ShrincsGolfCandidate.Bgs4.Machine.VerTree
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable

set_option maxRecDepth 2000

private theorem vr_zeroExtend_eq_ofNat {w : Nat} (y : BitVec w) :
    y.zeroExtend 64 = BitVec.ofNat 64 y.toNat := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.setWidth 64 y).toNat = (BitVec.ofNat 64 y.toNat).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

/-- Master `SimRun` from an abstract initial state `s₀` (keeps `initialState` out of the kernel). -/
private theorem verify_simRun_aux (unpackCtr : CompactContracts.Unpack) (msg : Message) (pk : PublicKey) (p : ParsedSig) (v112 : BitVec 112)
    (s₀ : MachineState)
    (hpc₀ : s₀.pc = 0x1000#64)
    (hclear₀ : (s₀.getByte 3046#64).getLsbD 7 = false)
    (hsp₀ : s₀.getReg .x2 = SP_INIT)
    (hsig₀ : ∀ k : Fin TOTAL_NODES, SigNodeAt s₀ k.val (p.nodes k))
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (hmsg₀ : ∀ k < 4, s₀.getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) = msg.extractLsb' (64 * k) 64)
    (hr₀ : s₀.getMem (BitVec.ofNat 64 LAYOUT_SIG) = p.r.extractLsb' 0 64 ∧
      s₀.getMem (BitVec.ofNat 64 (LAYOUT_SIG + 8)) = p.r.extractLsb' 64 64)
    (hctrB₀ : ∀ j < 14, s₀.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + j)) =
      v112.extractLsb' (8 * j) 8)
    (hfields : CompactWire.decoded v112 = (p.ctrFts.toNat, (p.ctrsHt ⟨0, by decide⟩).toNat,
      (p.ctrsHt ⟨1, by decide⟩).toNat, (p.ctrsHt ⟨2, by decide⟩).toNat, (p.ctrsHt ⟨3, by decide⟩).toNat)) :
    SimRun verifyImage s₀
      (do
        let hAns ← hQuery (wireHMsg p.ctrFts.toNat p.r msg)
        match decodeHMsg hAns with
        | none => pure none
        | some gd => do
            let forestRoot ← bgsVerifyFtsM gd p.nodes
            let topRes ← verifyHtLoop p.nodes p.ctrsHt D_LAYERS gd.pos.toNat forestRoot
            match topRes with
            | none => pure none
            | some topRoot => if nodeLo topRoot = pk then pure (some ()) else pure none)
      100000
      (fun t idealOut cost =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
        cost.cycles + 1 ≤ 596200) := by
  -- (a) jal init_tables + init_tables (93 steps)
  have hjalIT : verifyTopCode[0]? = some 0x52d000ef#32 := rfl
  have hfIT : fetch verifyImage s₀ = some (.base (.JAL .x1 0xd2c#21)) := by
    rw [top_fetch_eq 0 _ hjalIT s₀ (by rw [hpc₀]; decide), decode_jal_init_tables]
  have hstJIT := Steps.of_jal_ra hfIT
  set sA := (s₀.setReg .x1 (s₀.pc + 4#64)).setPC (s₀.pc + signExtend21 0xd2c#21) with hsA_def
  have hpcA : sA.pc = 0x1d2c#64 := by
    change s₀.pc + signExtend21 0xd2c#21 = _; rw [hpc₀]; decide
  have hraA : sA.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 1) := by
    rw [hsA_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc₀]
  obtain ⟨s1, hst1, hpc1, hccap1, hpar1, hregs1, hmem1⟩ :=
    VerifyPadding.startOK sA hpcA (by simpa [hsA_def,MachineState.getByte] using hclear₀)
  have hpc1' : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 1) := by rw [hpc1, hraA]; decide
  -- (b) jal bgs_build_dp + bgs_build_dp (≤ 6500 steps)
  have hjalDp : verifyTopCode[1]? = some 0x650000ef#32 := rfl
  have hfDp : fetch verifyImage s1 = some (.base (.JAL .x1 0x650#21)) := by
    rw [top_fetch_eq 1 _ hjalDp s1 hpc1', decode_jal_bgs_build_dp]
  have hstJDp := Steps.of_jal_ra hfDp
  set sB := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x650#21) with hsB_def
  have hpcB : sB.pc = VR_PC_bgs_build_dp := by
    change s1.pc + signExtend21 0x650#21 = _; rw [hpc1']; decide
  have hraB : sB.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 2) := by
    rw [hsB_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc1']; decide
  have hccapB : CCapTableAt sB := ccap_of_memEq hccap1 (memEq_jal s1 _ _)
  obtain ⟨kDp, cDp, s2, hkDp, hcDp, hst2, hpc2, hdp2, hregs2, hmem2⟩ :=
    bgsBuildDp_spec codeAt_bgsBuildDp_verify sB hpcB hccapB
  have hpc2' : s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 2) := by rw [hpc2, hraB]; decide
  -- (c) jal unpack_ctrs + unpack_ctrs (119 steps)
  have hjalUc : verifyTopCode[2]? = some 0x409000ef#32 := rfl
  have hfUc : fetch verifyImage s2 = some (.base (.JAL .x1 0xc08#21)) := by
    rw [top_fetch_eq 2 _ hjalUc s2 hpc2', decode_jal_unpack_ctrs]
  have hstJUc := Steps.of_jal_ra hfUc
  set sC := (s2.setReg .x1 (s2.pc + 4#64)).setPC (s2.pc + signExtend21 0xc08#21) with hsC_def
  have hpcC : sC.pc = 0x1c10 := by
    change s2.pc + signExtend21 0xc08#21 = _; rw [hpc2']; decide
  have hraC : sC.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 3) := by
    rw [hsC_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc2']; decide
  have hinp1 : InputsIntact s₀ s1 :=
    ((InputsIntact.refl s₀).jal _ _).of_memEqOutside hmem1 (by unfold initTablesMem; decide)
  have hinpC : InputsIntact s₀ sC :=
    ((hinp1.jal _ _).of_memEqOutside hmem2 (by unfold bgsBuildDpMem; decide)).jal _ _
  obtain ⟨s3, hst3, hpc3, hsp3, hc0, hc1, hc2, hc3, hc4, hmem3⟩ :=
    unpackCtr v112 sC hpcC (fun j hj => by
      rw [hinpC.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + j))
        (by rw [bv_ofNat_toNat_small (by unfold LAYOUT_SIG OFF_CTR; omega)]
            unfold LAYOUT_SIG OFF_CTR; omega)]
      exact hctrB₀ j hj)
  have hpc3' : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 3) := by rw [hpc3]; decide
  have hinp3 : InputsIntact s₀ s3 := hinpC.of_memEqOutside hmem3 (by unfold unpackCtrsMem; decide)
  have hpar3 : HtParamsTableAt s3 := by
    have hB : HtParamsTableAt sB := htParams_of_memEq hpar1 (memEq_jal s1 _ _)
    have h2 := htParams_of_memEqOutside hB hmem2 (by unfold bgsBuildDpMem; decide)
    have hC : HtParamsTableAt sC := htParams_of_memEq h2 (memEq_jal s2 _ _)
    exact htParams_of_memEqOutside hC hmem3 (by unfold unpackCtrsMem; decide)
  rw [hfields] at hc0 hc1 hc2 hc3 hc4
  have hctr3 : CtrsHtAt p.ctrsHt s3 := by
    have e1 : ADDR_CTRS + 8#64 = BitVec.ofNat 64 (0x1350 + 8 * (0 + 1)) := by decide
    have e2 : ADDR_CTRS + 16#64 = BitVec.ofNat 64 (0x1350 + 8 * (1 + 1)) := by decide
    have e3 : ADDR_CTRS + 24#64 = BitVec.ofNat 64 (0x1350 + 8 * (2 + 1)) := by decide
    have e4 : ADDR_CTRS + 32#64 = BitVec.ofNat 64 (0x1350 + 8 * (3 + 1)) := by decide
    rw [e1] at hc1; rw [e2] at hc2; rw [e3] at hc3; rw [e4] at hc4
    intro l
    change Fin 4 at l
    fin_cases l
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
  have hal_dp : ∀ rng ∈ bgsBuildDpMem, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by unfold bgsBuildDpMem; decide
  have hal_uc : ∀ rng ∈ unpackCtrsMem, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by unfold unpackCtrsMem; decide
  have hccap3 : CCapTableAt s3 := by
    have h2 := ccap_of_memEqOutside hccapB hmem2 hal_dp (by unfold bgsBuildDpMem; decide)
    have hC : CCapTableAt sC := ccap_of_memEq h2 (memEq_jal s2 _ _)
    exact ccap_of_memEqOutside hC hmem3 hal_uc (by unfold unpackCtrsMem; decide)
  have hdp3 : BgsDpTableAt s3 := by
    have hC : BgsDpTableAt sC := dp_of_memEq hdp2 (memEq_jal s2 _ _)
    exact dp_of_memEqOutside hC hmem3 hal_uc (by unfold unpackCtrsMem; decide)
  have hr03 : s3.getReg .x2=s₀.getReg .x2 := by
    have a : RegsPreserved [.x1, .x5, .x6, .x7] s₀ s1 := (regs_jal s₀ _ _).trans hregs1 (by decide) (by decide)
    have a' : RegsPreserved [.x1, .x5, .x6, .x7] s₀ sB := a.trans (regs_jal s1 _ _) (fun _ h => h) (by decide)
    have b : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31] s₀ s2 :=
      a'.trans hregs2 (by decide) (by decide)
    have b' : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31] s₀ sC :=
      b.trans (regs_jal s2 _ _) (fun _ h => h) (by decide)
    exact hsp3.trans (b' .x2 (by decide))
  -- (d) HMsg0 block (25 steps) + H_msg ecall
  have hsubHM0 : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 3)) vrBlkHMsg0 :=
    CodeAt.sub codeAt_verifyTop 3 25 (by rw [verifyTopCode_len]; decide)
  have hecallHM_code : verifyTopCode[28]? = some 0x00000073#32 := rfl
  have hstHM0 : Steps verifyImage s3 25 25 _ := symRun_reloc vrSymHMsg0 vrIndepHMsg0 hsubHM0 s3 hpc3' trivial
  set s4 := vrSymHMsg0.res.st.toState s3
    (vrSymHMsg0.res.pc.eval s3 + (0x1000#64 + BitVec.ofNat 64 (4 * 3) - 0x1000#64)) with hs4_def
  have hregs4 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s3 s4 :=
    SymState.regsPreserved vrPresHMsg0 s3 _
  have hpc4 : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 28) := by
    simp only [s4, SymState.toState_pc, vrSymHMsg0.res, E.eval]; decide
  have hs4_5 : s4.getReg .x5 = 0#64 := by simp [s4, vrSymHMsg0.res, RegFile.get, E.eval]
  have hs4_10 : s4.getReg .x10 = ADDR_HBUF := by simp [s4, vrSymHMsg0.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by
    simp [s4, vrSymHMsg0.res, RegFile.get, E.eval]
  have hs4_12 : s4.getReg .x12 = ADDR_DIG := by simp [s4, vrSymHMsg0.res, RegFile.get, E.eval, ADDR_DIG]
  have hm4 : MemEqOutside [(0x1000, 0x1040)] s3 s4 := by
    apply SymState.memEqOutside
    intro kv hkv a ha
    have ha' := ha (0x1000, 0x1040) List.mem_cons_self
    simp only [vrSymHMsg0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval] at heq; rw [heq] at ha'; revert ha'; decide)
  have hfEcallHM : fetch verifyImage s4 = some (.base .ECALL) := by
    rw [top_fetch_eq 28 _ hecallHM_code s4 hpc4, decode_ecall]
  have hvalidHM : hashArgumentsValid s4 = true :=
    hashArgumentsValid_of s4 ADDR_HBUF ADDR_DIG 1 hs4_10 hs4_11 hs4_12 le_rfl (by decide) (by decide)
      (by decide) (by decide)
  have hctrW : s3.getMem 4944#64 = p.ctrFts.zeroExtend 64 := by rw [vr_zeroExtend_eq_ofNat];change s3.getMem ADDR_CTRS=_;exact hc0
  have hqueryHM : hashInput s4 = wireHMsg p.ctrFts.toNat p.r msg := by
    rw [hashInput_eq_mkQuery s4 ADDR_HBUF 1 le_rfl hs4_10 hs4_11 (by decide) (by decide)]
    unfold wireHMsg
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    have hsh32 : (32#64 : Word).toNat % 64 = 32 := rfl
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide]
      simp only [s4, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, hctrW, hsh32, ↓reduceIte]
      exact pack_wireHMsg_w0 p.ctrFts
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide]
      simp only [s4, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hinp3 80#64 (by decide)]; simpa [LAYOUT_SIG] using hr₀.1
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide]
      simp only [s4, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hinp3 88#64 (by decide)]; simpa [LAYOUT_SIG] using hr₀.2
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide]
      simp only [s4, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hinp3 48#64 (by decide)]; simpa [LAYOUT_MSG] using hmsg₀ 0 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide]
      simp only [s4, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hinp3 56#64 (by decide)]; simpa [LAYOUT_MSG] using hmsg₀ 1 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide]
      simp only [s4, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hinp3 64#64 (by decide)]; simpa [LAYOUT_MSG] using hmsg₀ 2 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide]
      simp only [s4, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hinp3 72#64 (by decide)]; simpa [LAYOUT_MSG] using hmsg₀ 3 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 by decide]
      simp only [s4, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
  have hinv4 : HtInv s₀ p.ctrsHt s4 := HtInv.of_memEqOutside ⟨hinp3, hpar3, hctr3⟩ hm4 htSafe_hbuf
  have hal_hbuf : ∀ rng ∈ [((0x1000 : Nat), (0x1040 : Nat))], rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by decide
  have hccap4 : CCapTableAt s4 := ccap_of_memEqOutside hccap3 hm4 hal_hbuf (by decide)
  have hdp4 : BgsDpTableAt s4 := dp_of_memEqOutside hdp3 hm4 hal_hbuf (by decide)
  have hPre : Steps verifyImage s₀ (1 + 88 + 1 + kDp + 1 + 583 + 25) (1 + 133 + 1 + cDp + 1 + 817 + 25) s4 :=
    Steps.of_eq ((((((hstJIT.trans hst1).trans hstJDp).trans hst2).trans hstJUc).trans hst3).trans hstHM0)
      (by omega) (by omega)
  have hHMsgRun := SimRun.steps_then hPre (SimRun.of_hash hfEcallHM hs4_5 hvalidHM hqueryHM)
  let Ptail : MachineState → Option Unit → ExecCost → Prop := fun t idealOut cost =>
    fetch verifyImage t = some (.base .ECALL) ∧
    t.getReg .x5 = 1#64 ∧
    (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
    cost.cycles ≤ 530300
  refine (SimRun.bind hHMsgRun (m₂ := 83000) (P₂ := fun _ _ _ => Ptail)
    (fun sHash mAns _ ⟨_, ⟨hsHash_eq, _⟩, _, _⟩ _ => by
      subst hsHash_eq
      have hpcH : (writeHash s4 mAns).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 29) := by
        rw [writeHash_pc, hpc4]; decide
      have hspH : (writeHash s4 mAns).getReg .x2 = SP_INIT := by
        rw [writeHash_getReg, hregs4 .x2 (by decide), hr03, hsp₀]
      have hwDig := writeHash_getMem_words s4 mAns
      rw [hs4_12] at hwDig
      have hdigH : DigValid mAns (writeHash s4 mAns) := by
        intro k hk
        have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hc with rfl | rfl | rfl | rfl
        · simpa using hwDig.1
        · exact hwDig.2.1
        · exact hwDig.2.2.1
        · exact hwDig.2.2.2
      have hmH := writeHash_memEqOutside_dig s4 mAns hs4_12
      have hal_dig : ∀ rng ∈ [((0x1240 : Nat), (0x1260 : Nat))], rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
        decide
      exact verify_phase2 s₀ pk p mAns hsig₀ hpk₀ (writeHash s4 mAns) hpcH hspH hdigH
        (hinv4.of_memEqOutside hmH htSafe_dig)
        (ccap_of_memEqOutside hccap4 hmH hal_dig (by decide))
        (dp_of_memEqOutside hdp4 hmH hal_dig (by decide)))).conseq (m₂ := 100000)
    (by omega) ?_
  rintro t idealOut cost ⟨sHash, mAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _,
    ⟨hf, hx5, hout, hcy2⟩, _, rfl⟩ _
  refine ⟨hf, hx5, hout, ?_⟩
  simp only [ExecCost.add, blocks_wireHMsg, ORACLE_QUERY_RISCV_CYCLES] at hcy2 ⊢
  omega

/-! ============================================================================
    SECTION 11: Entry Adapter, `verify_execSim` & Certificate Theorems
    ============================================================================ -/

private theorem vr_extractLsb'_extractLsb' {n : Nat} (x : BitVec n) (a b c d : Nat) (h : c + d ≤ b) :
    (x.extractLsb' a b).extractLsb' c d = x.extractLsb' (a + c) d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    show c + i < b by omega, Nat.add_assoc]

private theorem vr_setWidth24_toNat (y : BitVec 23) : (y.setWidth 24).toNat = y.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans y.isLt (by decide))]

/-- Entry adapter from `initialState shortSubmission .verify` to the abstract-state master simulation. -/
private theorem verify_simRun (unpackCtr : CompactContracts.Unpack) (msg : Message) (pk : PublicKey) (sig : CompactWire.Short) :
    SimRun verifyImage (initialState shortSubmission .verify (msg, pk, sig)) (verifyIdeal (msg, pk, CompactWire.expand sig)) 100000
      (fun t idealOut cost =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
        cost.cycles + 1 ≤ 596200) := by
  have hbytes : ∀ i < 2981, (initialState shortSubmission .verify (msg, pk, sig)).getByte
      (BitVec.ofNat 64 (LAYOUT_SIG + i)) = sig.extractLsb' (8 * i) 8 :=
    fun i hi => initialState_verify_sigBytes msg pk sig i hi
  have padRead : ((initialState shortSubmission .verify (msg,pk,sig)).getByte 3046#64).getLsbD 7 =
      sig.getLsbD 23735 := by
    have H := hbytes 2966 (by decide)
    change (initialState shortSubmission .verify (msg,pk,sig)).getByte 3046#64 = sig.extractLsb' 23728 8 at H
    rw [H,BitVec.getLsbD_extractLsb']; rfl
  unfold verifyIdeal
  dsimp only
  cases hdec : decodeSig (CompactWire.expand sig) with
  | none =>
    have bad0 : (CompactWire.expand sig).getLsbD 23735 = true := by
      cases h : (CompactWire.expand sig).getLsbD 23735 <;> simp [decodeSig,h] at hdec ⊢
    have bad : sig.getLsbD 23735 = true := (CompactWire.expand_prefix sig 23735 (by decide)).symm.trans bad0
    let s0 := initialState shortSubmission .verify (msg,pk,sig)
    have pc := initialState_verify_pc msg pk sig
    have hj : verifyTopCode[0]? = some 0x52d000ef#32 := rfl
    have hf : fetch verifyImage s0 = some (.base (.JAL .x1 0xd2c#21)) := by
      rw [top_fetch_eq 0 _ hj s0 (by simpa [s0] using pc),decode_jal_init_tables]
    have hs := Steps.of_jal_ra hf
    let s1 := (s0.setReg .x1 (s0.pc+4#64)).setPC (s0.pc + signExtend21 0xd2c#21)
    have hpc1 : s1.pc=0x1d2c#64 := by change s0.pc + signExtend21 0xd2c#21 = _; dsimp only [s0]; rw [pc]; decide
    obtain ⟨u,hg,hgu,_,_⟩ := VerifyPadding.dispatch s1 hpc1
    have hbit : (s1.getByte 3046#64).getLsbD 7 = true := by
      simpa [s0,s1,MachineState.getByte] using padRead.trans bad
    simp only [hbit,↓reduceIte] at hgu
    refine (SimRun.steps_then (hs.trans hg) (verFail_simRun u hgu)).conseq (by decide) ?_
    rintro t result c ⟨cc,⟨rfl,halt,hx5,hx10,rfl⟩,_,rfl⟩ _
    refine ⟨halt,hx5,by simp [hx10],?_⟩
    decide
  | some p =>
    have full (i : Nat) (hi : i<OFF_CTR) : (initialState shortSubmission .verify (msg, pk, sig)).getByte
        (BitVec.ofNat 64 (LAYOUT_SIG+i)) = (CompactWire.expand sig).extractLsb' (8*i) 8 := by
      rw [hbytes i (by unfold OFF_CTR at hi; omega)]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_extractLsb',hk,decide_true,Bool.true_and]
      exact (CompactWire.expand_prefix sig _ (by unfold OFF_CTR at hi;omega)).symm
    obtain ⟨nodes,r⟩ := CompactSigMem.prefixOfBytes _ _ p full hdec
    exact verify_simRun_aux unpackCtr msg pk p (sig.extractLsb' 23736 112) _
      (initialState_verify_pc msg pk sig)
      (padRead.trans ((CompactWire.expand_prefix sig 23735 (by decide)).symm.trans (pad_false_of_decode hdec)))
      (initialState_verify_sp msg pk sig) nodes
      (fun k hk => initialState_verify_pk msg pk sig k hk)
      (fun k hk => initialState_verify_msg msg pk sig k hk) r
      (fun j hj => by
        rw [vr_extractLsb'_extractLsb' sig 23736 112 (8 * j) 8 (by omega),
          show LAYOUT_SIG + OFF_CTR + j = LAYOUT_SIG + (2967 + j) by unfold OFF_CTR; omega,
          show 23736 + 8 * j = 8 * (2967 + j) by omega]
        exact hbytes _ (by omega))
      (CompactWire.decode_fields sig p hdec)

/-- Master exact lockstep simulation theorem for `verifyImage` under `CYCLE_LIMIT` fuel. -/
theorem verify_execSim_of_unpack (unpackCtr : CompactContracts.Unpack) (input : Input shortSubmission.sizes .verify) :
    ExecSim (fun e idealOut blks _calls =>
      (if e.exit = .success then some () else none) = idealOut ∧
      e.compressions = blks ∧
      e.cycles ≤ 596200)
      (Riscv.execute verifyImage CYCLE_LIMIT (initialState shortSubmission .verify input))
      (verifyIdeal (input.1,input.2.1,CompactWire.expand input.2.2)) := by
  rcases input with ⟨msg, pk, sig⟩
  refine (verify_simRun unpackCtr msg pk sig).halt (by decide : 100000 + 1 ≤ CYCLE_LIMIT) ?_
  intro t idealOut c ⟨hf, hx5, hout, hcy⟩ _
  refine ⟨hf, hx5, ?_, rfl, hcy⟩
  by_cases h0 : t.getReg .x10 = 0#64
  · simpa [h0] using hout
  · simpa [h0] using hout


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

private theorem image_verify : shortSubmission.image .verify=verifyImage := rfl

theorem verify_output_of_unpack (unpackCtr : CompactContracts.Unpack) (h : Hash) (input : Input shortSubmission.sizes .verify) :
    (evalWithAnswerFn h (shortSubmission.run .verify input)).output =
      evalWithAnswerFn h (verifyIdeal (input.1,input.2.1,CompactWire.expand input.2.2)) := by
  rw [(run_verify_eval_fields h shortSubmission input).1, image_verify]
  exact ((verify_execSim_of_unpack unpackCtr input).eval h).1

theorem verify_compressions_of_unpack (unpackCtr : CompactContracts.Unpack) (h : Hash) (input : Input shortSubmission.sizes .verify) :
    (evalWithAnswerFn h (shortSubmission.run .verify input)).compressions =
      compBlocks h (verifyIdeal (input.1,input.2.1,CompactWire.expand input.2.2)) := by
  rw [(run_verify_eval_fields h shortSubmission input).2.1, image_verify]
  exact ((verify_execSim_of_unpack unpackCtr input).eval h).2.1

theorem verify_calls_of_unpack (unpackCtr : CompactContracts.Unpack) (h : Hash) (input : Input shortSubmission.sizes .verify) :
    calls h (verifyIdeal (input.1,input.2.1,CompactWire.expand input.2.2)) ≤ calls h (shortSubmission.run .verify input) := by
  rw [calls_run_verify, image_verify]
  exact le_of_eq ((verify_execSim_of_unpack unpackCtr input).hashCalls_eq h).symm

theorem verify_cycles_of_unpack (unpackCtr : CompactContracts.Unpack) : shortSubmission.VerificationCycles 596200 := by
  intro h input
  rw [(run_verify_eval_fields h shortSubmission input).2.2, image_verify]
  exact ((verify_execSim_of_unpack unpackCtr input).eval h).2.2

theorem verify_compressionLimit_of_unpack (unpackCtr : CompactContracts.Unpack) : shortSubmission.VerificationCompressionLimit := by
  intro h input
  rw [verify_compressions_of_unpack unpackCtr h input]
  have hle : compBlocks h (verifyIdeal (input.1,input.2.1,CompactWire.expand input.2.2)) ≤ VERIFY_MAX_BLOCKS :=
    compBlocks_verifyIdeal_le h _
  exact le_trans (Nat.mul_le_mul_left VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR hle)
    (by decide)

theorem verify_termination_of_unpack (unpackCtr : CompactContracts.Unpack) (h : Hash) (input : Input shortSubmission.sizes .verify) :
    (evalWithAnswerFn h (shortSubmission.run .verify input)).cycles < CYCLE_LIMIT :=
  lt_of_le_of_lt (verify_cycles_of_unpack unpackCtr h input) (by decide)

end ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
