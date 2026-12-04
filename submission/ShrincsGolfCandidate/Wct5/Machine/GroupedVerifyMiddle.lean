import ShrincsGolfCandidate.Wct5.Machine.GroupedVerifyBase
import ShrincsGolfCandidate.Wct5.Machine.GroupedHmsgSim
import ShrincsGolfCandidate.Wct5.Machine.GroupedVerifyOuter

namespace ShrincsGolfCandidate.Wct5.Machine.VerifyProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5 Wire Codebook Scheme Rv Images Helpers CodebookHelpers VerTree
open GroupedScheme GroupedWire GroupedFast
set_option maxRecDepth 2000

abbrev HtLaw : Prop := ∀ (s₀ : MachineState) (p : ParsedSig)
    (hsig₀ : ∀ k : Fin TOTAL_NODES, SigNodeAt s₀ k.val (p.nodes k))
    (hctr₀ : ∀ (l : Fin D_LAYERS) (b : Nat), b < 3 →
      s₀.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l.val + b)) =
        (p.ctrsHt l).extractLsb' (8 * b) 8)
    (hbase : ∀ l : Fin D_LAYERS, (p.ctrsHt l).toNat % 2 = 0),
    ∀ (rem l remPos : Nat) (curRoot : Node) (s : MachineState),
      1 ≤ rem → l + rem = D_LAYERS → remPos < 2 ^ 43 →
      s.pc = VR_PC_ver_ht_loop →
      s.getReg .x2 = SP_INIT →
      s.getReg .x21 = BitVec.ofNat 64 (htSigBase l) →
      s.getReg .x22 = BitVec.ofNat 64 l →
      s.getReg .x23 = nodeLo0 curRoot →
      s.getReg .x24 = nodeLo1 curRoot →
      s.getReg .x25 = BitVec.ofNat 64 (nodeHiBit curRoot) →
      s.getReg .x26 = BitVec.ofNat 64 remPos →
      InputsIntact s₀ s →
      SimRun verifyImage s (verifyHtFast p.nodes p.ctrsHt rem remPos curRoot) (14000 * rem)
        (fun t res cost =>
          InputsIntact s₀ t ∧
          cost.steps ≤ 14000 * rem ∧
          cost.cycles ≤ 90000 * rem ∧
          match res with
          | none => t.pc = VR_PC_ver_fail
          | some topRoot =>
              t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 172) ∧
              t.getReg .x23 = nodeLo0 topRoot ∧
              t.getReg .x24 = nodeLo1 topRoot ∧
              t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit topRoot))

theorem grouped_phase6 (s₀ : MachineState) (pk : PublicKey)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (htRes : Option Node) (s14 : MachineState)
    (hinp14 : InputsIntact s₀ s14)
    (hmatch14 : match htRes with
      | none => s14.pc = VR_PC_ver_fail
      | some topRoot =>
          s14.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 172) ∧
          s14.getReg .x23 = nodeLo0 topRoot ∧
          s14.getReg .x24 = nodeLo1 topRoot ∧
          s14.getReg .x25 = BitVec.ofNat 64 (nodeHiBit topRoot)) :
    SimRun verifyImage s14
      (match htRes with
       | none => pure none
       | some topRoot => if nodeLo topRoot = pk then pure (some ()) else pure none) 6
      (fun t idealOut cost =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
        cost.cycles ≤ 6) := by
  have hsubPk0 : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 172)) vrBlkPk0 :=
    CodeAt.sub codeAt_verifyTop 172 3 (by rw [verifyTopCode_len]; decide)
  have hsubPk1 : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 175)) vrBlkPk1 :=
    CodeAt.sub codeAt_verifyTop 175 1 (by rw [verifyTopCode_len]; decide)
  have hsubOk : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 176)) vrBlkOk :=
    CodeAt.sub codeAt_verifyTop 176 2 (by rw [verifyTopCode_len]; decide)
  have hecallOk_code : verifyTopCode[178]? = some 0x00000073#32 := rfl
  cases htRes with
  | none =>
    refine (verFail_simRun s14 hmatch14).conseq (m₂ := 6) (by omega) ?_
    rintro t res c ⟨rfl, hf, hx5, hx10, rfl⟩ _
    exact ⟨hf, hx5, by simp [hx10], by simp⟩
  | some topRoot =>
    obtain ⟨hpc14, hs14_23, hs14_24, _⟩ := hmatch14
    have hstPk0 : Steps verifyImage s14 3 3 _ :=
      symRun_reloc vrSymPk0 vrIndepPk0 hsubPk0 s14 hpc14 trivial
    set s15 := vrSymPk0.res.st.toState s14
      (vrSymPk0.res.pc.eval s14 + (0x1000#64 + BitVec.ofNat 64 (4 * 172) - 0x1000#64))
    have hregs15 : RegsPreserved [.x5, .x6] s14 s15 := SymState.regsPreserved vrPresPk0 s14 _
    have hpk0 : s14.getMem 0x20#64 = pk.extractLsb' 0 64 := by
      rw [hinp14 0x20#64 (by decide)]
      simpa [LAYOUT_PK] using hpk₀ 0 (by decide)
    have hpk1 : s14.getMem 0x28#64 = pk.extractLsb' 64 64 := by
      rw [hinp14 0x28#64 (by decide)]
      simpa [LAYOUT_PK] using hpk₀ 1 (by decide)
    have hs15_x6 : s15.getReg .x6 = pk.extractLsb' 64 64 := by
      simp only [s15, SymState.toState_getReg, vrSymPk0.res, RegFile.get, E.eval, hpk1]
    have hs15_24 : s15.getReg .x24 = nodeLo1 topRoot := by
      rw [hregs15 .x24 (by decide), hs14_24]
    by_cases hlo0 : nodeLo0 topRoot = pk.extractLsb' 0 64
    · have hpc15 : s15.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 175) := by
        simp only [s15, SymState.toState_pc, vrSymPk0.res, E.eval, CmpOp.eval,
          hs14_23, hpk0, hlo0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 172)) 0xc#64
      have hstPk1 : Steps verifyImage s15 1 1 _ :=
        symRun_reloc vrSymPk1 vrIndepPk1 hsubPk1 s15 hpc15 trivial
      set s16 := vrSymPk1.res.st.toState s15
        (vrSymPk1.res.pc.eval s15 + (0x1000#64 + BitVec.ofNat 64 (4 * 175) - 0x1000#64))
      by_cases hlo1 : nodeLo1 topRoot = pk.extractLsb' 64 64
      · have hpk_eq : nodeLo topRoot = pk := (nodeLo_eq_iff topRoot pk).mpr ⟨hlo0, hlo1⟩
        simp only [hpk_eq, ↓reduceIte]
        have hpc16 : s16.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 176) := by
          simp only [s16, SymState.toState_pc, vrSymPk1.res, E.eval, CmpOp.eval,
            hs15_24, hs15_x6, hlo1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 175)) 4#64
        have hstOk : Steps verifyImage s16 2 2 _ :=
          symRun_reloc vrSymOk vrIndepOk hsubOk s16 hpc16 trivial
        set s17 := vrSymOk.res.st.toState s16
          (vrSymOk.res.pc.eval s16 + (0x1000#64 + BitVec.ofNat 64 (4 * 176) - 0x1000#64))
        have hpc17 : s17.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 178) := by
          simp only [s17, SymState.toState_pc, vrSymOk.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 176)) 8#64
        have hOkSteps : Steps verifyImage s14 6 6 s17 :=
          Steps.of_eq ((hstPk0.trans hstPk1).trans hstOk) rfl rfl
        refine (SimRun.of_steps_val (some ()) hOkSteps).conseq le_rfl ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        refine ⟨by rw [top_fetch_eq 178 _ hecallOk_code s17 hpc17, decode_ecall],
          by simp [s17, vrSymOk.res, RegFile.get, E.eval],
          by simp [s17, vrSymOk.res, RegFile.get, E.eval], by simp⟩
      · have hpk_ne : nodeLo topRoot ≠ pk := fun h => hlo1 ((nodeLo_eq_iff topRoot pk).mp h).2
        simp only [hpk_ne, ↓reduceIte]
        have hpc16 : s16.pc = VR_PC_ver_fail := by
          simp only [s16, SymState.toState_pc, vrSymPk1.res, E.eval, CmpOp.eval,
            hs15_24, hs15_x6, bne_iff_ne.mpr hlo1, ↓reduceIte, VR_PC_ver_fail]
          decide
        have hP01 : Steps verifyImage s14 4 4 s16 := Steps.of_eq (hstPk0.trans hstPk1) rfl rfl
        refine (SimRun.steps_then hP01 (verFail_simRun s16 hpc16)).conseq (m₂ := 6) le_rfl ?_
        rintro t res c ⟨c', ⟨rfl, hf, hx5, hx10, rfl⟩, _, rfl⟩ _
        exact ⟨hf, hx5, by simp [hx10], by simp [ExecCost.add]⟩
    · have hpk_ne : nodeLo topRoot ≠ pk := fun h => hlo0 ((nodeLo_eq_iff topRoot pk).mp h).1
      simp only [hpk_ne, ↓reduceIte]
      have hpc15 : s15.pc = VR_PC_ver_fail := by
        simp only [s15, SymState.toState_pc, vrSymPk0.res, E.eval, CmpOp.eval,
          hs14_23, hpk0, bne_iff_ne.mpr hlo0, ↓reduceIte, VR_PC_ver_fail]
        decide
      refine (SimRun.steps_then hstPk0 (verFail_simRun s15 hpc15)).conseq (m₂ := 6) (by omega) ?_
      rintro t res c ⟨c', ⟨rfl, hf, hx5, hx10, rfl⟩, _, rfl⟩ _
      exact ⟨hf, hx5, by simp [hx10], by simp [ExecCost.add]⟩

private theorem grouped_tail (htLaw : HtLaw) (s₀ : MachineState) (pk : PublicKey) (p : ParsedSig)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (hsig₀ : ∀ k : Fin TOTAL_NODES, SigNodeAt s₀ k.val (p.nodes k))
    (hctr₀ : ∀ (l : Fin D_LAYERS) (b : Nat), b < 3 →
      s₀.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l.val + b)) =
        (p.ctrsHt l).extractLsb' (8 * b) 8)
    (hbase : ∀ l : Fin D_LAYERS, (p.ctrsHt l).toNat%2=0)
    (pos : Nat) (hpos : pos < 2 ^ 43)
    (treeRoots : List Node) (hlenTR : treeRoots.length = WCT_K)
    (s12 : MachineState)
    (hpc12 : s12.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 70))
    (hsp12 : s12.getReg .x2 = SP_INIT)
    (hs12_21 : s12.getReg .x21 = BitVec.ofNat 64 66)
    (hs12_26 : s12.getReg .x26 = BitVec.ofNat 64 pos)
    (hs12_27 : s12.getReg .x27 = BitVec.ofNat 64 (hiMaskOf treeRoots))
    (hinp12 : InputsIntact s₀ s12)
    (hfroot12 : ∀ k (hk : k < treeRoots.length),
      s12.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) = nodeLo0 treeRoots[k] ∧
      s12.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) = nodeLo1 treeRoots[k]) :
    SimRun verifyImage s12
      (do
        let frAns ← hQuery (wireForestRoot pos treeRoots)
        let htRes ← verifyHtFast p.nodes p.ctrsHt D_LAYERS pos (ansNode frAns)
        match htRes with
        | none => pure none
        | some topRoot => if nodeLo topRoot = pk then pure (some ()) else pure none)
      70051
      (fun t idealOut cost =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
        cost.cycles ≤ 450310) := by
  have hFrRun := verForestRoot_spec s₀ pos treeRoots hpos hlenTR s12 hpc12
    hsp12 hs12_21 hs12_26 hs12_27 hinp12 hfroot12
  let Ppk : MachineState → Option Unit → ExecCost → Prop := fun t idealOut cost =>
    fetch verifyImage t = some (.base .ECALL) ∧
    t.getReg .x5 = 1#64 ∧
    (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
    cost.cycles ≤ 6
  let PhtPk : MachineState → Option Unit → ExecCost → Prop := fun t idealOut cost =>
    fetch verifyImage t = some (.base .ECALL) ∧
    t.getReg .x5 = 1#64 ∧
    (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
    cost.cycles ≤ 450006
  refine (SimRun.bind hFrRun (m₂ := 70006) (P₂ := fun _ _ _ => PhtPk)
    (fun s13 frAns cFr ⟨hpc13, hsp13, hs13_21, hs13_22, hs13_23, hs13_24, hs13_25, hs13_26, hinp13, _⟩ _ => by
      have hHtRun := htLaw s₀ p hsig₀ hctr₀ hbase D_LAYERS 0 pos (ansNode frAns) s13
        (by decide) rfl hpos hpc13 hsp13
        (by simpa [htSigBase] using hs13_21) hs13_22 hs13_23 hs13_24 hs13_25 hs13_26 hinp13
      refine (SimRun.bind hHtRun (m₂ := 6) (P₂ := fun _ _ _ => Ppk)
        (fun s14 htRes _ ⟨hinp14, _, _, hmatch14⟩ _ =>
          grouped_phase6 s₀ pk hpk₀ htRes s14 hinp14 hmatch14)).conseq (m₂ := 70006)
        (by unfold D_LAYERS; omega) ?_
      rintro t idealOut c ⟨s14, htRes, cHt, cPk, ⟨_, _, hcyHt, _⟩, _, ⟨hf, hx5, hout, hcyPk⟩, _, rfl⟩ _
      refine ⟨hf, hx5, hout, ?_⟩
      simp only [ExecCost.add, D_LAYERS] at hcyHt ⊢; omega)).conseq (m₂ := 70051) (by omega) ?_
  rintro t idealOut cost ⟨s13, frAns, cFr, cRest, ⟨_, _, _, _, _, _, _, _, _, hcFr⟩, _,
    ⟨hf, hx5, hout, hcyR⟩, _, rfl⟩ _
  rw [hcFr]
  refine ⟨hf, hx5, hout, ?_⟩
  simp only [ExecCost.add]; omega

private theorem grouped_forest (htLaw : HtLaw) (s₀ : MachineState) (pk : PublicKey) (p : ParsedSig)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8*k)) = pk.extractLsb' (64*k) 64)
    (hsig₀ : ∀ k : Fin TOTAL_NODES, SigNodeAt s₀ k.val (p.nodes k))
    (hctr₀ : ∀ (l : Fin D_LAYERS) (b : Nat), b < 3 →
      s₀.getByte (BitVec.ofNat 64 (LAYOUT_SIG+OFF_CTR_HT+3*l.val+b))=(p.ctrsHt l).extractLsb' (8*b) 8)
    (hbase : ∀ l : Fin D_LAYERS, (p.ctrsHt l).toNat%2=0)
    (s7 : MachineState) (mAns : BitVec 256) (posBv : BitVec 43)
    (coords : WctCoords) (hdm : decodeHMsg mAns = some (posBv,coords))
    (hpc7 : s7.pc=0x1078#64) (hsp7 : s7.getReg .x2 = SP_INIT)
    (hdigH : DigValid mAns s7) (hinpH : InputsIntact s₀ s7) :
    SimRun verifyImage s7
      (do
        let roots ← verifyWctLoop posBv.toNat coords p.nodes WCT_K []
        let fr ← hQuery (wireForestRoot posBv.toNat roots)
        match ← verifyHtFast p.nodes p.ctrsHt D_LAYERS posBv.toNat (ansNode fr) with
        | none => pure none
        | some top => if nodeLo top = pk then pure (some ()) else pure none)
      150000 (fun t idealOut cost => fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧ (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
        cost.cycles ≤ 568000) := by
  have hsubPos : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 30)) vrBlkHMsgPos :=
    CodeAt.sub codeAt_verifyTop 30 5 (by rw [verifyTopCode_len]; decide)
  have hjalBwc_code : verifyTopCode[35]? = some 0x51c000ef#32 := rfl
  have hsubWctInit : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 36)) vrBlkWctInit :=
    CodeAt.sub codeAt_verifyTop 36 3 (by rw [verifyTopCode_len]; decide)
  have hsubVwct : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 39)) [0x0210006f#32] :=
    CodeAt.sub codeAt_verifyTop 39 1 (by rw [verifyTopCode_len]; decide)
  have hdm_props : posBv = mAns.extractLsb' 15 43 ∧
      ∀ j : Fin 5, (coords j).1 = (extractRawCoord mAns j).1 ∧
        (coords j).2.val = (extractRawCoord mAns j).2.val := by
    unfold decodeHMsg at hdm
    split_ifs at hdm with h
    · injection hdm with hd
      have h1 : posBv = mAns.extractLsb' 15 43 := (Prod.mk.inj hd).1.symm
      have h2 : coords = fun j => ((extractRawCoord mAns j).1, ⟨(extractRawCoord mAns j).2.val, h.2 j⟩) :=
        (Prod.mk.inj hd).2.symm
      refine ⟨h1, fun j => ?_⟩
      rw [h2]; exact ⟨rfl, rfl⟩
  obtain ⟨hpos_eq, hcoords⟩ := hdm_props
  have hpos_lt : posBv.toNat < 2 ^ 43 := posBv.isLt
  -- 3. vrBlkHMsgPos (5 steps): s10 = (w0 <<< 6) >>> 21 = pos
  have hoblPos : vrSymHMsgPos.res.obligs s7 := by
    simp [Result.obligs, vrSymHMsgPos.res, Oblig.all]
  have hstPos : Steps verifyImage s7 5 5 _ :=
    symRun_reloc vrSymHMsgPos vrIndepHMsgPos hsubPos s7 hpc7 hoblPos
  set s8 := vrSymHMsgPos.res.st.toState s7
    (vrSymHMsgPos.res.pc.eval s7 + (0x1000#64 + BitVec.ofNat 64 (4 * 30) - 0x1000#64))
  have hregs8 : RegsPreserved [.x7, .x26, .x28] s7 s8 := SymState.regsPreserved vrPresHMsgPos s7 _
  have hmem8 : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil vrMemNilHMsgPos s7 _
  have hpc8 : s8.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 35) := by
    simp only [s8, SymState.toState_pc, vrSymHMsgPos.res, E.eval]
    exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 30)) 0x14#64
  have hs7_m0 : s7.getMem 0x1240#64 = mAns.extractLsb' 0 64 := by
    simpa [ADDR_DIG] using hdigH 0 (by decide)
  have hs8_s10 : s8.getReg .x26 = BitVec.ofNat 64 posBv.toNat := by
    have hsh6 : (6#64 : Word).toNat % 64 = 6 := rfl
    have hsh21 : (21#64 : Word).toNat % 64 = 21 := rfl
    simp only [s8, SymState.toState_getReg, vrSymHMsgPos.res, RegFile.get, E.eval, BinOp.eval,
      hs7_m0, hsh6, hsh21]
    rw [hpos_eq]; exact hmsg_pos_extract mAns
  -- 4. jal ra, build_wct_cnt (1 step) + build_wct_cnt (≤ 52500 steps)
  have hfJalBwc : fetch verifyImage s8 = some (.base (.JAL .x1 0x51c#21)) := by
    rw [top_fetch_eq 35 _ hjalBwc_code s8 hpc8, decode_jal_bwc]
  have hstJalBwc := Steps.of_jal_ra hfJalBwc
  set s9 := (s8.setReg .x1 (s8.pc + 4#64)).setPC (s8.pc + signExtend21 0x51c#21)
  have hpc9 : s9.pc = VR_PC_build_wct_cnt := by
    change s8.pc + signExtend21 0x51c#21 = _; rw [hpc8]; decide
  have hs9_ra : s9.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 36) := by
    dsimp only [s9]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc8]; decide
  obtain ⟨kBwc, s10, hkBwc, hstBwc, hpc10, hcnt10, hregs10, hmem10⟩ :=
    buildWctCnt_spec codeAt_buildWctCnt_verify s9 hpc9
  have hpc10' : s10.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 36) := by
    rw [hpc10, hs9_ra]; decide
  -- 5. vrBlkWctInit (3 steps) + jal zero, ver_wct_new (1 step)
  have hstWI : Steps verifyImage s10 3 3 _ :=
    symRun_reloc vrSymWctInit vrIndepWctInit hsubWctInit s10 hpc10' trivial
  set s11 := vrSymWctInit.res.st.toState s10
    (vrSymWctInit.res.pc.eval s10 + (0x1000#64 + BitVec.ofNat 64 (4 * 36) - 0x1000#64))
  have hregs11 : RegsPreserved [.x21, .x22, .x27] s10 s11 := SymState.regsPreserved vrPresWctInit s10 _
  have hmem11 : ∀ a, s11.getMem a = s10.getMem a := SymState.memEq_of_nil vrMemNilWctInit s10 _
  have hpc11_pre : s11.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 39) := by
    simp only [s11, SymState.toState_pc, vrSymWctInit.res, E.eval]; decide
  have hstVwct := Steps.of_jal_zero_at (target := VR_PC_ver_wct_new)
    hsubVwct decode_jal_vwct (by decide) s11 hpc11_pre
  set s11' := s11.setPC VR_PC_ver_wct_new
  have hpc11 : s11'.pc = VR_PC_ver_wct_new := rfl
  have hsp11 : s11'.getReg .x2 = SP_INIT := by
    dsimp only [s11']; rw [MachineState.getReg_setPC, hregs11 .x2 (by decide), hregs10 .x2 (by decide)]
    dsimp only [s9]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hregs8 .x2 (by decide), hsp7]
  have hs11_26 : s11'.getReg .x26 = BitVec.ofNat 64 posBv.toNat := by
    dsimp only [s11']; rw [MachineState.getReg_setPC, hregs11 .x26 (by decide), hregs10 .x26 (by decide)]
    dsimp only [s9]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs8_s10]
  have hmemH_s11 : MemEqOutside buildWctCntMem s7 s11' := fun a ha => by
    dsimp only [s11']; rw [MachineState.getMem_setPC, hmem11 a, hmem10 a ha]
    dsimp only [s9]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem8 a]
  have hinp11 : InputsIntact s₀ s11' :=
    hinpH.of_memEqOutside hmemH_s11 (fun rng hrng => by simp [buildWctCntMem] at hrng; subst hrng; decide)
  have hdig11 : DigValid mAns s11' :=
    hdigH.of_memEqOutside hmemH_s11 (fun rng hrng => by simp [buildWctCntMem] at hrng; subst hrng; omega)
  have hcnt11 : WctCntTableValid s11' := fun m hm sum hs => by
    unfold MachineState.getHalfword; dsimp only [s11']; rw [MachineState.getMem_setPC, hmem11]; exact hcnt10 m hm sum hs
  have hBwcSteps : Steps verifyImage s7 (5 + 1 + kBwc + 3 + 1) (5 + 1 + kBwc + 3 + 1) s11' :=
    Steps.of_eq ((((hstPos.trans hstJalBwc).trans hstBwc).trans hstWI).trans hstVwct) (by omega) (by omega)
  have hWctRun := SimRun.steps_then hBwcSteps
    (verWct_loop s₀ p mAns coords hcoords posBv.toNat hpos_lt hsig₀ WCT_K 0 [] s11' (by decide) rfl rfl hpc11
      hsp11
      (by dsimp only [s11']; rw [MachineState.getReg_setPC]; simp [s11, vrSymWctInit.res, RegFile.get, E.eval, wctSigBase])
      (by dsimp only [s11']; rw [MachineState.getReg_setPC]; simp [s11, vrSymWctInit.res, RegFile.get, E.eval])
      hs11_26
      (by dsimp only [s11']; rw [MachineState.getReg_setPC]; simp [s11, vrSymWctInit.res, RegFile.get, E.eval, hiMaskOf])
      hinp11 hdig11 hcnt11 (fun k hk => by simp at hk))
  let PfrEnd : MachineState → Option Unit → ExecCost → Prop := fun t idealOut cost =>
    fetch verifyImage t = some (.base .ECALL) ∧
    t.getReg .x5 = 1#64 ∧
    (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
    cost.cycles ≤ 450310
  refine (SimRun.bind hWctRun (m₂ := 70051) (P₂ := fun _ _ _ => PfrEnd)
    (fun s12 treeRoots _ ⟨_, ⟨hpc12, hsp12, hs12_21, hs12_26, hs12_27, hlenTR, hinp12, hfroot12, _, _⟩, _, _⟩ _ =>
      grouped_tail htLaw s₀ pk p hpk₀ hsig₀ hctr₀ hbase posBv.toNat hpos_lt treeRoots hlenTR s12
        hpc12 hsp12 hs12_21 hs12_26 hs12_27 hinp12 hfroot12)).conseq (m₂ := 150000)
    (by unfold WCT_K; omega) ?_
  rintro t idealOut c ⟨s12, treeRoots, cWct, cRest,
    ⟨cW, ⟨_, _, _, _, _, _, _, _, _, hcyW⟩, _, rfl⟩, _,
    ⟨hf, hx5, hout, hcyR⟩, _, rfl⟩ _
  refine ⟨hf, hx5, hout, ?_⟩
  simp only [ExecCost.add, WCT_K] at hcyW ⊢; omega



theorem grouped_inner (htLaw : HtLaw) : GroupedVerifyOuter.Inner := by
  intro msg pk sig s₀ hpc₀ hbase₀ hsp₀ hnodes₀ hpk₀ hmsg₀ hctrFts₀ hsigR₀ hctrHt₀ hbaseF hbaseHt
  have hsubHM0 : CodeAt verifyImage 0x1004#64 vrBlkHMsg0 := by
    simpa [vrBlkHMsg0] using CodeAt.sub codeAt_verifyTop 1 26 (by rw [verifyTopCode_len]; decide)
  have hecallHM_code : verifyTopCode[27]? = some 0x00000073#32 := rfl
  unfold verifyFast; dsimp only
  cases hdec : decodeSig (GroupedScheme.baseWire sig) with
  | none => unfold decodeSig at hdec; simp at hdec
  | some p =>
    -- Phase 1 (27 steps): load 28b ctr_fts at 0xDA8, write HBUF[0..64), setup H_msg ecall
    have hoblHM0 : vrSymHMsg0.res.obligs s₀ := by
      simp [Result.obligs, vrSymHMsg0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hbase₀] <;> decide
    have hstHM0 : Steps verifyImage s₀ 26 26 _ :=
      symRun_reloc vrSymHMsg0 vrIndepHMsg0 hsubHM0 s₀ hpc₀ hoblHM0
    set s6 := vrSymHMsg0.res.st.toState s₀ (vrSymHMsg0.res.pc.eval s₀ + (0x1004#64 - 0x1000#64))
    have hregs6 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29] s₀ s6 :=
      SymState.regsPreserved vrPresHMsg0 s₀ _
    have hpc6 : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 27) := by
      simp only [s6, SymState.toState_pc, vrSymHMsg0.res, E.eval]
      rfl
    have hsp6 : s6.getReg .x2 = SP_INIT := by rw [hregs6 .x2 (by decide), hsp₀]; rfl
    have hs6_x5 : s6.getReg .x5 = 0#64 := by simp [s6, vrSymHMsg0.res, RegFile.get, E.eval, hbase₀]
    have hs6_x10 : s6.getReg .x10 = ADDR_HBUF := by simp [s6, vrSymHMsg0.res, RegFile.get, E.eval, hbase₀, ADDR_HBUF]
    have hs6_x11 : s6.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s6, vrSymHMsg0.res, RegFile.get, E.eval, hbase₀]
    have hs6_x12 : s6.getReg .x12 = ADDR_DIG := by simp [s6, vrSymHMsg0.res, RegFile.get, E.eval, hbase₀, ADDR_DIG]
    have hfEcallHM : fetch verifyImage s6 = some (.base .ECALL) := by
      rw [top_fetch_eq 27 _ hecallHM_code s6 hpc6]; rfl
    have hvalidHM : hashArgumentsValid s6 = true :=
      hashArgumentsValid_of s6 ADDR_HBUF ADDR_DIG 1 hs6_x10 hs6_x11 hs6_x12
        (by decide) (by decide) (by decide) (by decide) (by decide)
    have hqueryHM : hashInput s6 = wireHMsg p.ctrFts.toNat p.r msg := by
      rw [hashInput_eq_mkQuery s6 ADDR_HBUF 1 (by decide) hs6_x10 hs6_x11 (by decide) (by decide)]
      unfold wireHMsg
      apply mkQuery_congr; intro j hj
      have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      have hr := hsigR₀ p hdec
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide]
        have hsh17 : (17#64 : Word).toNat % 64 = 17 := rfl
        have hsh36 : (36#64 : Word).toNat % 64 = 36 := rfl
        have hsh32 : (32#64 : Word).toNat % 64 = 32 := rfl
        simp only [s6, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval, hbase₀, BinOp.eval,
          BitVec.reduceEq, hsh17, hsh36, hsh32, ↓reduceIte]
        exact pack_wireHMsg_w0 (s₀.getMem 0xda8#64) p.ctrFts (by
          simpa [LAYOUT_SIG, OFF_CTR_FTS_ALIGN] using hctrFts₀ p hdec)
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval, hbase₀,
          BitVec.reduceEq, ↓reduceIte]
        simpa [LAYOUT_SIG] using hr.1
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval, hbase₀,
          BitVec.reduceEq, ↓reduceIte]
        simpa [LAYOUT_SIG] using hr.2
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval, hbase₀,
          BitVec.reduceEq, ↓reduceIte]
        simpa [LAYOUT_MSG] using hmsg₀ 0 (by decide)
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval, hbase₀,
          BitVec.reduceEq, ↓reduceIte]
        simpa [LAYOUT_MSG] using hmsg₀ 1 (by decide)
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval, hbase₀,
          BitVec.reduceEq, ↓reduceIte]
        simpa [LAYOUT_MSG] using hmsg₀ 2 (by decide)
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval, hbase₀,
          BitVec.reduceEq, ↓reduceIte]
        simpa [LAYOUT_MSG] using hmsg₀ 3 (by decide)
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval, hbase₀,
          Nat.reduceEqDiff, ↓reduceIte]; rfl
    have hinp6 : InputsIntact s₀ s6 := by
      intro a ha
      have hne : ∀ k ∈ ([0x1000#64, 0x1008#64, 0x1010#64, 0x1018#64, 0x1020#64, 0x1028#64,
          0x1030#64, 0x1038#64] : List Word), a ≠ k := by
        intro k hk heq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [heq] at ha; simp at ha)
      simp only [s6, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval, hbase₀]
      simp [hne 0x1000#64 (by simp), hne 0x1008#64 (by simp), hne 0x1010#64 (by simp),
            hne 0x1018#64 (by simp), hne 0x1020#64 (by simp), hne 0x1028#64 (by simp),
            hne 0x1030#64 (by simp), hne 0x1038#64 (by simp)]
    have ha : GroupedHmsgSim.Args s6 := ⟨hpc6,hs6_x5,hs6_x10,hs6_x11,hs6_x12⟩
    have run := SimRun.steps_then hstHM0 (GroupedHmsgSim.search4 s6 p.ctrFts.toNat p.r msg
      ha hqueryHM (hbaseF p hdec) p.ctrFts.isLt)
    let Post : MachineState → Option Unit → ExecCost → Prop := fun t v c =>
      fetch verifyImage t = some (.base .ECALL) ∧ t.getReg .x5=1#64 ∧
      (if t.getReg .x10=0#64 then some () else none) = v ∧ c.cycles≤568000
    refine (SimRun.bind run (m₂ := 150000) (P₂ := fun _ _ _ => Post) ?_).conseq (m₂ := 160000)
      (by decide) ?_
    · rintro t result _ ⟨c,⟨_,hresult⟩,_,rfl⟩ _
      cases result with
      | none =>
        refine (verFail_simRun t hresult).conseq (by decide) ?_
        rintro u v cost ⟨rfl,hf,hx5,hx10,rfl⟩ _
        exact ⟨hf,hx5,by simp [hx10],by decide⟩
      | some result =>
        obtain ⟨ctr,pos,coords⟩ := result
        obtain ⟨hpc,hsp,frame,ans,hd,hdig⟩ := hresult
        exact grouped_forest htLaw s₀ pk p hpk₀ (hnodes₀ p hdec) (hctrHt₀ p hdec) (hbaseHt p hdec)
          t ans pos coords hd hpc (hsp.trans hsp6) hdig (hinp6.trans frame)
    · rintro t out c ⟨_,_,_,_,⟨c1,⟨hc1,_⟩,_,rfl⟩,_,⟨hf,hx,hout,hcy⟩,_,rfl⟩ _
      refine ⟨hf,hx,hout,?_⟩
      simp only [ExecCost.add]
      omega

end ShrincsGolfCandidate.Wct5.Machine.VerifyProof
