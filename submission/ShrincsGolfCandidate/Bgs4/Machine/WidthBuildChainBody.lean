import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftChain
import ShrincsGolfCandidate.Bgs4.Machine.WidthBuildFields
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthBuild
open ShrincsGolf Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Wire Scheme Rv Base Images BuildTree
set_option linter.unusedSimpArgs false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
open private bv_reloc_idx bv_ofNat_toNat_small chainWireM_eq_chainM packHdr0_F_ht hbtIndepSeedOk hbtIndepSavePre0 hbtIndepSavePre1 hbtIndepSaveWsnPre hbtIndepSaveMid0 hbtIndepSaveMid1 hbtIndepSaveJump hbtIndepFullPre hbtPresSeedOk hbtPresSavePre0 hbtPresSavePre1 hbtPresSaveWsnPre hbtPresSaveMid0 hbtPresSaveMid1 hbtPresSaveJump hbtPresFullPre hbtMemNilSeedOk hbtMemNilSavePre1 hbtMemNilSaveWsn hbtMemNilSaveMid0 hbtMemNilSaveMid1 hbtMemNilSaveJump hbtMemNilFullPre decode_lbu_x6_x5_0 decode_lbu_x13_x5_0 hbtSeg0_65 hbtSeg2_3 leafSaveV_hit leafSaveV_miss bv_ofNat_eq_targetLeafWord bv_add_align4 from ShrincsGolfCandidate.Bgs4.Machine.BuildTree

theorem chainBody {image : Image} [WidthLift.Mirror image] {base rcBase wsnBase : Word} [WidthLift.Gate image (base+148#64)] [WidthLift.Gate image (base+496#64)] [WidthLift.Gate image (base+740#64)] [WidthLift.Gate image (rcBase+92#64)]
    (lay : HtBuildTreeLayout image base rcBase wsnBase)
    (layer tree leaf ci maxStep sigBase : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) (sd : Node) (sp : Word)
    (hl : layer < 16) (hlf : leaf < 4096) (hci : ci < 23) (hms : maxStep ≤ 79)
    (htl_lt : ∀ x, targetLeaf = some x → x < 4096)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x2e00 ≤ sp.toNat - 48) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (hsd_hi : nodeHi sd = false)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 53))
    (hsp : s.getReg .x2 = sp - 48#64)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs4 : s.getReg .x20 = targetLeafWord targetLeaf)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 sigBase)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 ci)
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 maxStep)
    (ha4 : s.getReg .x14 = nodeLo0 sd)
    (ha5 : s.getReg .x15 = nodeLo1 sd)
    (hsave : targetLeaf = some leaf →
      sigBase + ci < TOTAL_NODES ∧
      (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (sigBase + ci) / 8))).getLsbD ((sigBase + ci) % 8) = false ∧
      ∃ vf, saveV = some vf ∧ vf ci ≤ maxStep ∧ (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) :
    WidthLift.Run (WidthLift.physical image) s
      (chainWithSave layer tree leaf ci maxStep (leafSaveV targetLeaf saveV leaf) sd) 1500
      (fun t res cost =>
        t.pc = base + BitVec.ofNat 64 (4 * 83) ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved ([.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31]) s t ∧
        HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (sp.toNat - 8, sp.toNat)] s t ∧
        (targetLeaf = none → ∀ a : Word, a.toNat < 0x1000 → t.getMem a = s.getMem a) ∧
        SigPreservedOutside sigBase (sigBase + ci + 1) s t ∧
        (∀ idx < TOTAL_NODES, (targetLeaf = some leaf → idx ≠ sigBase + ci) → SigSlotEq s t idx) ∧
        (targetLeaf = some leaf → ∃ mid, res.2 = some mid ∧ SigNodeAt t (sigBase + ci) mid) ∧
        (targetLeaf ≠ some leaf → res.2 = none) ∧
        cost.steps ≤ 1500 ∧ cost.cycles ≤ 11700) := by
  have hsubSO := HtBuildTreeLayout.seg0_sub lay 53 8 (by decide)
  have hstSO := symRun_reloc hbtSymSeedOk hbtIndepSeedOk hsubSO s hpc trivial
  set s1 := hbtSymSeedOk.res.st.toState s (hbtSymSeedOk.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 53) - 0x1000#64))
  have hregsSO : RegsPreserved [.x7, .x10, .x11, .x16] s s1 := SymState.regsPreserved hbtPresSeedOk s _
  have hmemSO : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hbtMemNilSeedOk s _
  have hs1_16 : s1.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sd) := by
    simp only [s1, SymState.toState_getReg, hbtSymSeedOk.res, RegFile.get, E.eval]
    rw [nodeHiBit, hsd_hi]; rfl
  have hs1_10 : s1.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_F_HT layer leaf ci 0 0 := by
    simp only [s1, SymState.toState_getReg, hbtSymSeedOk.res, RegFile.get, E.eval, BinOp.eval, hs1, hs6, hs8]
    exact packHdr0_F_ht layer leaf ci hl hlf (by omega)
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 tree := by
    simp [s1, hbtSymSeedOk.res, RegFile.get, E.eval, hs2]
  have hs1_14 : s1.getReg .x14 = nodeLo0 sd := by rw [hregsSO .x14 (by decide), ha4]
  have hs1_15 : s1.getReg .x15 = nodeLo1 sd := by rw [hregsSO .x15 (by decide), ha5]
  by_cases hhit : targetLeaf = some leaf
  · -- SAVE PATH: `targetLeaf = some leaf`
    obtain ⟨hidx, hhi0, vf, hvf_eq, hvle, hdig⟩ := hsave hhit
    rw [leafSaveV_hit hhit hvf_eq]; unfold chainWithSave; dsimp only
    set v := vf ci
    set pre := maxStep - v
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 61) := by
      simp only [s1, SymState.toState_pc, hbtSymSeedOk.res, E.eval, CmpOp.eval, hs6, hs4, hhit,
        targetLeafWord, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_idx base 53 8
    have hsp40_eq : (sp - 48#64) + 40#64 = sp - 8#64 := by bv_omega
    have hsp8_nat : (sp - 8#64).toNat = sp.toNat - 8 := by
      rw [BitVec.toNat_sub, show (8#64 : Word).toNat = 8 from rfl]; unfold MEMORY_BYTES at hsp_hi; omega
    have hsubSP0 := HtBuildTreeLayout.seg0_sub lay 61 4 (by decide)
    have hoblSP0 : hbtSymSavePre0.res.obligs s1 := by
      simp only [Result.obligs, hbtSymSavePre0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hregsSO .x2 (by decide), hsp, hsp40_eq]
      exact accessValid_of_nat _ 8 (by rw [hsp8_nat]; omega) (by rw [hsp8_nat]; omega)
    have hstSP0 := symRun_reloc hbtSymSavePre0 hbtIndepSavePre0 hsubSP0 s1 hpc1 hoblSP0
    set s2 := hbtSymSavePre0.res.st.toState s1 (hbtSymSavePre0.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 61) - 0x1000#64))
    have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 65) := by
      simp only [s2, SymState.toState_pc, hbtSymSavePre0.res, E.eval]; exact bv_reloc_idx base 61 4
    have hregsSP0 : RegsPreserved [.x5] s1 s2 := SymState.regsPreserved hbtPresSavePre0 s1 _
    have hmemSP0 : MemEqOutside [(sp.toNat - 8, sp.toNat)] s1 s2 := by
      apply SymState.memEqOutside s1 _
      intro kv hkv a ha
      have h1 := ha (sp.toNat - 8, sp.toNat) (by simp)
      simp only [hbtSymSavePre0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      simp only [Addr.eval, E.eval, BinOp.eval, hregsSO .x2 (by decide), hsp, hsp40_eq]
      intro heq; rw [heq, hsp8_nat] at h1; omega
    have hs2_sp40 : s2.getMem (sp - 8#64) = packHdr0 TAG_CIRCUIT KIND_F_HT layer leaf ci 0 0 := by
      simp only [s2, SymState.toState_getMem, hbtSymSavePre0.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hregsSO .x2 (by decide), hsp, hsp40_eq, ↓reduceIte, hs1_10]
    have hs2_t0 : s2.getReg .x5 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
      simp only [s2, SymState.toState_getReg, hbtSymSavePre0.res, RegFile.get, E.eval, BinOp.eval,
        hregsSO .x24 (by decide), hs8, ADDR_DIGITS]
      exact BitVec.add_comm _ _
    have hflbu1 : fetch image s2 = some (.base (.LBU .x6 .x5 0#12)) := by
      rw [CodeAt.fetch_at lay.hSeg0 65 _ hbtSeg0_65 s2 hpc2, decode_lbu_x6_x5_0]
    have hdig_addr : s2.getReg .x5 + signExtend12 0#12 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
      rw [hs2_t0]; simp [signExtend12]
    have hv_lbu1 : accessValid (s2.getReg .x5 + signExtend12 0#12) 1 = true := by
      rw [hdig_addr]
      exact accessValid_of_nat _ 1 (by
        simp only [ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES]; omega) (by omega)
    have hstLbu1 := Steps.of_lbu hflbu1 hv_lbu1
    set s3 := (s2.setReg .x6 ((s2.getByte (s2.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s2.pc + 4#64)
    have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 66) := by
      change s2.pc + 4#64 = _; rw [hpc2, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 65) + 4#64 = BitVec.ofNat 64 (4 * 66) by decide]
    have hdig_s2 : s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
      rw [hmemSP0.getByte (fun r hr => by simp at hr; rw [hr]; omega) _
        (fun r hr => by
          simp at hr; rw [hr]; left
          simp only [ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
      unfold MachineState.getByte; rw [hmemSO]
    have hs3_t1 : s3.getReg .x6 = BitVec.ofNat 64 v := by
      dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hdig_addr, hdig_s2]
      apply BitVec.eq_of_toNat_eq
      rw [bv_zeroExtend8_toNat, hdig, bv_ofNat_toNat_small (by omega)]
    have hsubSP1 := HtBuildTreeLayout.seg0_sub lay 66 2 (by decide)
    have hstSP1 := symRun_reloc hbtSymSavePre1 hbtIndepSavePre1 hsubSP1 s3 hpc3 trivial
    set s4 := hbtSymSavePre1.res.st.toState s3 (hbtSymSavePre1.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 66) - 0x1000#64))
    have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 68) := by
      simp only [s4, SymState.toState_pc, hbtSymSavePre1.res, E.eval]; exact bv_reloc_idx base 66 2
    have hregs3 : RegsPreserved [.x6] s2 s3 :=
      (setReg_regsPreserved (by decide) s2 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have hregsSP1 : RegsPreserved [.x12, .x13] s3 s4 := SymState.regsPreserved hbtPresSavePre1 s3 _
    have hregs_0_4 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x16] s s4 :=
      (((hregsSO.mono (by decide)).trans (hregsSP0.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregs3.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregsSP1.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hmem_0_4 : MemEqOutside [(sp.toNat - 8, sp.toNat)] s s4 := fun a ha => by
      rw [SymState.memEq_of_nil hbtMemNilSavePre1 s3 _ a]
      change ((s2.setReg _ _).setPC _).getMem a = _
      rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmemSP0 a ha, hmemSO a]
    have hstCall1 := lay.hCallRC1 s4 hpc4
    set s5 := (s4.setReg .x1 (base + BitVec.ofNat 64 (4 * 69))).setPC rcBase
    have hregs_4_5 : RegsPreserved [.x1] s4 s5 :=
      (setReg_regsPreserved (by decide) s4 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have hst_0_5 : Steps image s 16 16 s5 :=
      Steps.of_eq ((((hstSO.trans hstSP0).trans hstLbu1).trans hstSP1).trans hstCall1) rfl rfl
    have hrc1_raw := WidthLiftChain.runChain_spec lay.hRunChain KIND_F_HT layer tree leaf ci 0 pre sd
      (by decide) hl hlf (by omega) (by omega) s5 rfl
      (by rw [hregs_4_5 .x10 (by decide), hregsSP1 .x10 (by decide), hregs3 .x10 (by decide),
              hregsSP0 .x10 (by decide), hs1_10])
      (by rw [hregs_4_5 .x11 (by decide), hregsSP1 .x11 (by decide), hregs3 .x11 (by decide),
              hregsSP0 .x11 (by decide), hs1_11])
      (by rw [hregs_4_5 .x12 (by decide)]; simp [s4, hbtSymSavePre1.res, RegFile.get, E.eval])
      (by rw [hregs_4_5 .x13 (by decide)]
          simp only [s4, SymState.toState_getReg, hbtSymSavePre1.res, RegFile.get, E.eval, BinOp.eval, hs3_t1]
          rw [hregs3 .x27 (by decide), hregsSP0 .x27 (by decide), hregsSO .x27 (by decide), hs11]
          exact bv_ofNat_sub hvle (by omega))
      (by rw [hregs_4_5 .x14 (by decide), hregs_0_4 .x14 (by decide), ha4])
      (by rw [hregs_4_5 .x15 (by decide), hregs_0_4 .x15 (by decide), ha5])
      (by rw [hregs_4_5 .x16 (by decide), hregsSP1 .x16 (by decide), hregs3 .x16 (by decide),
              hregsSP0 .x16 (by decide), hs1_16])
    rw [chainWireM_eq_chainM] at hrc1_raw
    have hrc1 := WidthLift.Mirror.steps_then hst_0_5 hrc1_raw
    refine (WidthLift.Run.bind (m₂ := 30 + 14 + 18 * v)
      (P₂ := fun _ _ c1 t (res : Node × Option Node) c2 =>
        t.pc = base + BitVec.ofNat 64 (4 * 83) ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved ([.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31]) s t ∧
        HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (sp.toNat - 8, sp.toNat)] s t ∧
        (targetLeaf = none → ∀ a : Word, a.toNat < 0x1000 → t.getMem a = s.getMem a) ∧
        SigPreservedOutside sigBase (sigBase + ci + 1) s t ∧
        (∀ idx < TOTAL_NODES, (targetLeaf = some leaf → idx ≠ sigBase + ci) → SigSlotEq s t idx) ∧
        (targetLeaf = some leaf → ∃ mid, res.2 = some mid ∧ SigNodeAt t (sigBase + ci) mid) ∧
        (targetLeaf ≠ some leaf → res.2 = none) ∧
        c1.steps + c2.steps ≤ 1500 ∧ c1.cycles + c2.cycles ≤ 11700)
      hrc1 (fun u1 mid c1 ⟨c1', ⟨hu1_pc, hu1_14, hu1_15, hu1_16, hregsRC1, hmemRC1, hc1'⟩, _, hc1_eq⟩ _ => by
      have hu1_pc' : u1.pc = base + BitVec.ofNat 64 (4 * 69) := by
        rw [hu1_pc]; change ((s4.setReg .x1 _).setPC _).getReg .x1 &&& ~~~1#64 = _
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
        exact bv_add_align4 base lay.hBaseAl 69
      have hregs_0_u1 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31] s u1 :=
        ((hregs_0_4.mono (by decide)).trans (hregs_4_5.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregsRC1.mono (by decide)) (fun _ h => h) (fun _ h => h)
      have hmem_0_u1 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (sp.toNat - 8, sp.toNat)] s u1 := fun a ha => by
        rw [hmemRC1 a (fun r hr => by simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> exact ha _ (by simp))]
        change s4.getMem a = _; exact hmem_0_4 a (fun r hr => by simp at hr; rw [hr]; exact ha _ (by simp))
      have hstWsnPre : Steps image u1 1 1 _ :=
        Steps.of_eq (symRun_reloc hbtSymSaveWsnPre hbtIndepSaveWsnPre lay.hSeg1 u1 hu1_pc' trivial) rfl rfl
      set u2 := hbtSymSaveWsnPre.res.st.toState u1 (hbtSymSaveWsnPre.res.pc.eval u1 + (base + BitVec.ofNat 64 (4 * 69) - 0x1000#64))
      have hpc_u2 : u2.pc = base + BitVec.ofNat 64 (4 * 70) := by
        simp only [u2, SymState.toState_pc, hbtSymSaveWsnPre.res, E.eval]; exact bv_reloc_idx base 69 1
      have hregsWsnPre : RegsPreserved [.x10] u1 u2 := SymState.regsPreserved hbtPresSaveWsnPre u1 _
      have hmemWsnPre : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil hbtMemNilSaveWsn u1 _
      have hstCallWsn := lay.hCallWSN1 u2 hpc_u2
      set u3 := (u2.setReg .x1 (base + BitVec.ofNat 64 (4 * 71))).setPC wsnBase
      have hregs_u2_u3 : RegsPreserved [.x1] u2 u3 :=
        (setReg_regsPreserved (by decide) u2 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      obtain ⟨u4, hstWsn, hu4_pc, hregsWsn, hu4_lo0, hu4_lo1, hu4_bit, hu4_byte⟩ :=
        writeSigNode_spec lay.hWriteSig (sigBase + ci) hidx mid u3 rfl
          (by rw [hregs_u2_u3 .x10 (by decide)]
              simp only [u2, SymState.toState_getReg, hbtSymSaveWsnPre.res, RegFile.get, E.eval, BinOp.eval,
                hregs_0_u1 .x21 (by decide), hs5, hregs_0_u1 .x24 (by decide), hs8]
              exact bv_ofNat_add sigBase ci)
          (by rw [hregs_u2_u3 .x14 (by decide), hregsWsnPre .x14 (by decide), hu1_14])
          (by rw [hregs_u2_u3 .x15 (by decide), hregsWsnPre .x15 (by decide), hu1_15])
          (by rw [hregs_u2_u3 .x16 (by decide), hregsWsnPre .x16 (by decide), hu1_16])
      have hu4_pc' : u4.pc = base + BitVec.ofNat 64 (4 * 71) := by
        rw [hu4_pc]; change ((u2.setReg .x1 _).setPC _).getReg .x1 &&& ~~~1#64 = _
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
        exact bv_add_align4 base lay.hBaseAl 71
      have hhi0_u3 : (u3.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (sigBase + ci) / 8))).getLsbD ((sigBase + ci) % 8) = false := by
        have hb : u3.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (sigBase + ci) / 8)) =
            s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (sigBase + ci) / 8)) := by
          unfold MachineState.getByte
          dsimp only [u3]
          rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmemWsnPre, hmem_0_u1 _ (fun r hr => by
            left; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold LAYOUT_SIG OFF_HI TOTAL_NODES at *; omega)]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl <;> (unfold LAYOUT_SIG OFF_HI TOTAL_NODES at *; omega))]
        rw [hb, hhi0]
      have hu4_sigNode : SigNodeAt u4 (sigBase + ci) mid := by
        refine ⟨hu4_lo0, hu4_lo1, ?_⟩
        rw [hu4_bit ((sigBase + ci) % 8) (Nat.mod_lt _ (by decide)), if_pos rfl, hhi0_u3, Bool.false_or]
      have hregs_u1_u4 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x28] u1 u4 :=
        ((hregsWsnPre.mono (by decide)).trans (hregs_u2_u3.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregsWsn.mono (by decide)) (fun _ h => h) (fun _ h => h)
      have hregs_0_u4 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31] s u4 :=
        hregs_0_u1.trans hregs_u1_u4 (by decide) (by decide)
      have hhigh_u1_u4 : HighMemEqOutside [] u1 u4 :=
        (HighMemEqOutside.of_eq hmemWsnPre).trans ((HighMemEqOutside.of_eq (fun _ => rfl)).trans
          (HighMemEqOutside.of_writeSigNode hidx hu4_byte))
      have hhigh_0_u4 : HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (sp.toNat - 8, sp.toNat)] s u4 :=
        (HighMemEqOutside.of_memEqOutside hmem_0_u1).trans (hhigh_u1_u4.mono (by simp))
      have hsubSM0 := HtBuildTreeLayout.seg2_sub lay 0 3 (by decide)
      have hstSM0 : Steps image u4 3 3 _ :=
        Steps.of_eq (symRun_reloc hbtSymSaveMid0 hbtIndepSaveMid0 hsubSM0 u4 hu4_pc' trivial) rfl rfl
      set u5 := hbtSymSaveMid0.res.st.toState u4 (hbtSymSaveMid0.res.pc.eval u4 + (base + BitVec.ofNat 64 (4 * 71) - 0x1000#64))
      have hpc_u5 : u5.pc = base + BitVec.ofNat 64 (4 * 74) := by
        simp only [u5, SymState.toState_pc, hbtSymSaveMid0.res, E.eval]; exact bv_reloc_idx base 71 3
      have hregsSM0 : RegsPreserved [.x5] u4 u5 := SymState.regsPreserved hbtPresSaveMid0 u4 _
      have hmemSM0 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil hbtMemNilSaveMid0 u4 _
      have hu5_t0 : u5.getReg .x5 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
        simp only [u5, SymState.toState_getReg, hbtSymSaveMid0.res, RegFile.get, E.eval, BinOp.eval,
          hregs_0_u4 .x24 (by decide), hs8, ADDR_DIGITS]
        exact BitVec.add_comm _ _
      have hflbu2 : fetch image u5 = some (.base (.LBU .x13 .x5 0#12)) := by
        rw [CodeAt.fetch_at lay.hSeg2 3 _ hbtSeg2_3 u5 (by rw [hpc_u5, BitVec.add_assoc, bv_ofNat_add]),
          decode_lbu_x13_x5_0]
      have hdig_addr2 : u5.getReg .x5 + signExtend12 0#12 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
        rw [hu5_t0]; simp [signExtend12]
      have hv_lbu2 : accessValid (u5.getReg .x5 + signExtend12 0#12) 1 = true := by
        rw [hdig_addr2]; simpa [hdig_addr] using hv_lbu1
      have hstLbu2 := Steps.of_lbu hflbu2 hv_lbu2
      set u6 := (u5.setReg .x13 ((u5.getByte (u5.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (u5.pc + 4#64)
      have hpc_u6 : u6.pc = base + BitVec.ofNat 64 (4 * 75) := by
        change u5.pc + 4#64 = _; rw [hpc_u5, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 74) + 4#64 = BitVec.ofNat 64 (4 * 75) by decide]
      have hdig_u5 : u5.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
        unfold MachineState.getByte
        set a := ADDR_DIGITS + BitVec.ofNat 64 ci
        have ha : a.toNat = 0x1300 + ci := by simp only [a, ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hal : (alignToDword a).toNat = (0x1300 + ci) / 8 * 8 := by rw [alignToDword_toNat, ha]; omega
        rw [hmemSM0, hhigh_0_u4 (alignToDword a) (by omega) (by omega) (by unfold MEMORY_BYTES; omega) (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl <;> omega)]
      have hu6_a3 : u6.getReg .x13 = BitVec.ofNat 64 v := by
        dsimp only [u6]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hdig_addr2, hdig_u5]
        apply BitVec.eq_of_toNat_eq
        rw [bv_zeroExtend8_toNat, hdig, bv_ofNat_toNat_small (by omega)]
      have hregs_u5_u6 : RegsPreserved [.x13] u5 u6 :=
        (setReg_regsPreserved (by decide) u5 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have hsubSM1 := HtBuildTreeLayout.seg2_sub lay 4 3 (by decide)
      have hu6_x2 : u6.getReg .x2 = sp - 48#64 := by
        rw [hregs_u5_u6 .x2 (by decide), hregsSM0 .x2 (by decide), hregs_0_u4 .x2 (by decide), hsp]
      have hoblSM1 : hbtSymSaveMid1.res.obligs u6 := by
        simp only [Result.obligs, hbtSymSaveMid1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu6_x2, hsp40_eq]
        exact accessValid_of_nat _ 8 (by rw [hsp8_nat]; omega) (by rw [hsp8_nat]; omega)
      have hstSM1 : Steps image u6 3 3 _ :=
        Steps.of_eq (symRun_reloc hbtSymSaveMid1 hbtIndepSaveMid1 hsubSM1 u6 hpc_u6 hoblSM1) rfl rfl
      set u7 := hbtSymSaveMid1.res.st.toState u6 (hbtSymSaveMid1.res.pc.eval u6 + (base + BitVec.ofNat 64 (4 * 75) - 0x1000#64))
      have hpc_u7 : u7.pc = base + BitVec.ofNat 64 (4 * 78) := by
        simp only [u7, SymState.toState_pc, hbtSymSaveMid1.res, E.eval]; exact bv_reloc_idx base 75 3
      have hregsSM1 : RegsPreserved [.x10, .x11, .x12] u6 u7 := SymState.regsPreserved hbtPresSaveMid1 u6 _
      have hmemSM1 : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil hbtMemNilSaveMid1 u6 _
      have hu6_sp40 : u6.getMem (sp - 8#64) = packHdr0 TAG_CIRCUIT KIND_F_HT layer leaf ci 0 0 := by
        dsimp only [u6]
        rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmemSM0]
        rw [hhigh_u1_u4 (sp - 8#64) (by rw [hsp8_nat]; omega) (by rw [hsp8_nat]; omega)
          (by rw [hsp8_nat]; omega) (by simp)]
        rw [hmemRC1 (sp - 8#64) (fun r hr => by
          right; rw [hsp8_nat]; simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> omega)]
        change s4.getMem (sp - 8#64) = _
        rw [SymState.memEq_of_nil hbtMemNilSavePre1 s3 _]
        dsimp only [s3]
        rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs2_sp40]
      have hstCall2 := lay.hCallRC2 u7 hpc_u7
      set u8 := (u7.setReg .x1 (base + BitVec.ofNat 64 (4 * 79))).setPC rcBase
      have hregs_u7_u8 : RegsPreserved [.x1] u7 u8 :=
        (setReg_regsPreserved (by decide) u7 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have hregs_u4_u8 : RegsPreserved [.x1, .x5, .x10, .x11, .x12, .x13] u4 u8 :=
        (((hregsSM0.mono (by decide)).trans (hregs_u5_u6.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregsSM1.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregs_u7_u8.mono (by decide)) (fun _ h => h) (fun _ h => h)
      have hmem_u4_u8 : ∀ a, u8.getMem a = u4.getMem a := fun a => by
        dsimp only [u8]
        rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmemSM1 a]
        dsimp only [u6]
        rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmemSM0 a]
      have hst_u1_u8 : Steps image u1 ((if nodeHi mid then 16 else 6) + 10)
          ((if nodeHi mid then 16 else 6) + 10) u8 :=
        Steps.of_eq ((((((hstWsnPre.trans hstCallWsn).trans hstWsn).trans hstSM0).trans hstLbu2).trans hstSM1).trans hstCall2)
          (by omega) (by omega)
      have hrc2_raw := WidthLiftChain.runChain_spec lay.hRunChain KIND_F_HT layer tree leaf ci pre v mid
        (by decide) hl hlf (by omega) (by omega) u8 rfl
        (by rw [hregs_u7_u8 .x10 (by decide)]
            simp only [u7, SymState.toState_getReg, hbtSymSaveMid1.res, RegFile.get, E.eval, BinOp.eval,
              hu6_x2, hsp40_eq, hu6_sp40])
        (by rw [hregs_u7_u8 .x11 (by decide)]
            simp only [u7, SymState.toState_getReg, hbtSymSaveMid1.res, RegFile.get, E.eval,
              hregs_u5_u6 .x18 (by decide), hregsSM0 .x18 (by decide), hregs_0_u4 .x18 (by decide), hs2])
        (by rw [hregs_u7_u8 .x12 (by decide)]
            simp only [u7, SymState.toState_getReg, hbtSymSaveMid1.res, RegFile.get, E.eval, BinOp.eval,
              hu6_a3, hregs_u5_u6 .x27 (by decide), hregsSM0 .x27 (by decide), hregs_0_u4 .x27 (by decide), hs11]
            exact bv_ofNat_sub hvle (by omega))
        (by rw [hregs_u7_u8 .x13 (by decide), hregsSM1 .x13 (by decide), hu6_a3])
        (by rw [hregs_u4_u8 .x14 (by decide), hregs_u1_u4 .x14 (by decide), hu1_14])
        (by rw [hregs_u4_u8 .x15 (by decide), hregs_u1_u4 .x15 (by decide), hu1_15])
        (by rw [hregs_u4_u8 .x16 (by decide), hregs_u1_u4 .x16 (by decide), hu1_16])
      rw [chainWireM_eq_chainM] at hrc2_raw
      have hrc2 := WidthLift.Mirror.steps_then hst_u1_u8 hrc2_raw
      have hsubJump := HtBuildTreeLayout.seg3_sub lay 0 1 (by decide)
      have hrc2_j := WidthLift.Mirror.then_steps hrc2 (f := fun u9 =>
        hbtSymSaveJump.res.st.toState u9 (hbtSymSaveJump.res.pc.eval u9 + (base + BitVec.ofNat 64 (4 * 79) - 0x1000#64)))
        (k := 1) (cyc := 1)
        (fun u9 _ _ ⟨_, ⟨hu9_pc, _⟩, _, _⟩ _ => by
          have hu9_pc' : u9.pc = base + BitVec.ofNat 64 (4 * 79) := by
            rw [hu9_pc]; change ((u7.setReg .x1 _).setPC _).getReg .x1 &&& ~~~1#64 = _
            rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
            exact bv_add_align4 base lay.hBaseAl 79
          exact Steps.of_eq (symRun_reloc hbtSymSaveJump hbtIndepSaveJump hsubJump u9 hu9_pc' trivial) rfl rfl)
      have hsig_s_u4 : SigPreservedOutside sigBase (sigBase + ci + 1) s u4 := by
        have hlow1 : ∀ a : Word, a.toNat < 0x1000 → u3.getMem a = s.getMem a := fun a ha => by
          change u2.getMem a = _; rw [hmemWsnPre a, hmem_0_u1 a (fun r hr => by
            left; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl <;> omega)]
        exact (SigPreservedOutside.of_low_eq hlow1).trans
          (HbtMemFrame.of_writeSigNode (sp := sp) (tl := leaf) (lo := sigBase) (hi := sigBase + ci + 1)
            hidx (by omega) (by omega) hu4_bit hu4_byte).2.2
      have hslot_s_u4 : ∀ idx' < TOTAL_NODES, idx' ≠ sigBase + ci → SigSlotEq s u4 idx' := by
        intro idx' hidx' hne'
        have hlow1 : SigSlotEq s u3 idx' :=
          ⟨by change u2.getMem _ = _; rw [hmemWsnPre, hmem_0_u1 _ (fun r hr => by
                left; rw [bv_ofNat_toNat_of_lt (by unfold LAYOUT_SIG OFF_NODES TOTAL_NODES at *; omega)]
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl <;> (unfold LAYOUT_SIG OFF_NODES TOTAL_NODES at *; omega))],
           by change u2.getMem _ = _; rw [hmemWsnPre, hmem_0_u1 _ (fun r hr => by
                left; rw [bv_ofNat_toNat_of_lt (by unfold LAYOUT_SIG OFF_NODES TOTAL_NODES at *; omega)]
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl <;> (unfold LAYOUT_SIG OFF_NODES TOTAL_NODES at *; omega))],
           by unfold MachineState.getByte; dsimp only [u3]
              rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmemWsnPre, hmem_0_u1 _ (fun r hr => by
                left; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold LAYOUT_SIG OFF_HI TOTAL_NODES at *; omega)]
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl <;> (unfold LAYOUT_SIG OFF_HI TOTAL_NODES at *; omega))]⟩
        exact hlow1.trans (SigSlotEq.of_writeSigNode hidx hidx' hne' hu4_bit hu4_byte)
      rw [show (do let e ← chainM layer tree leaf ci pre v mid; pure (e, some mid)) =
          (fun e => (e, some mid)) <$> chainM layer tree leaf ci pre v mid by
        simp [map_eq_bind_pure_comp]]
      refine (hrc2_j.map (fun e => (e, some mid))).conseq (m₂ := 30 + 14 + 18 * v) (by split_ifs <;> omega) ?_
      rintro u10 res c2 ⟨e, ⟨u9, c2a, ⟨c2', ⟨hu9_pc, hu9_14, hu9_15, hu9_16, hregsRC2, hmemRC2, hc2'⟩, _, rfl⟩, _, rfl, rfl⟩, rfl⟩ _
      set pcJ := hbtSymSaveJump.res.pc.eval u9 + (base + BitVec.ofNat 64 (4 * 79) - 0x1000#64)
      have hregsJ : RegsPreserved [] u9 (hbtSymSaveJump.res.st.toState u9 pcJ) := SymState.regsPreserved hbtPresSaveJump u9 pcJ
      have hmemJ : ∀ a, (hbtSymSaveJump.res.st.toState u9 pcJ).getMem a = u9.getMem a :=
        SymState.memEq_of_nil hbtMemNilSaveJump u9 pcJ
      have hmem_u4_u10 : MemEqOutside runChainMem u4 (hbtSymSaveJump.res.st.toState u9 pcJ) := fun a ha => by
        rw [hmemJ a, hmemRC2 a ha, hmem_u4_u8 a]
      have hlow_u4_u10 : ∀ a : Word, a.toNat < 0x1000 → (hbtSymSaveJump.res.st.toState u9 pcJ).getMem a = u4.getMem a := fun a ha =>
        hmem_u4_u10 a (fun r hr => by left; simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)
      refine ⟨?_, by rw [hregsJ .x14 (by simp), hu9_14], by rw [hregsJ .x15 (by simp), hu9_15],
        by rw [hregsJ .x16 (by simp), hu9_16],
        ((hregs_0_u4.trans (hregs_u4_u8.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregsRC2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregsJ.mono (by simp)) (fun _ h => h) (fun _ h => h),
        hhigh_0_u4.trans ((HighMemEqOutside.of_memEqOutside hmem_u4_u10).mono (fun r hr => by
          simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl; · exact ⟨(0x1000, 0x1040), by simp, le_rfl, le_rfl⟩
          · exact ⟨(0x1200, 0x1220), by simp, le_rfl, le_rfl⟩)),
        fun hnone => absurd hhit (by rw [hnone]; simp),
        hsig_s_u4.trans (SigPreservedOutside.of_low_eq hlow_u4_u10),
        fun idx' hidx' hne' => (hslot_s_u4 idx' hidx' (hne' hhit)).trans
          (SigSlotEq.of_memEqOutside hmem_u4_u10 (fun r hr => by
            simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl <;> decide) hidx'),
        fun _ => ⟨mid, rfl, (SigSlotEq.of_memEqOutside hmem_u4_u10 (fun r hr => by
          simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> decide) hidx).sigNodeAt hu4_sigNode⟩,
        fun hne => absurd hhit hne,
        ?_, ?_⟩
      · simp only [pcJ, SymState.toState_pc, hbtSymSaveJump.res, E.eval]; exact bv_reloc_idx base 79 4
      · rw [hc1_eq, hc1', hc2']; split_ifs <;> (simp only [ExecCost.add]; omega)
      · rw [hc1_eq, hc1', hc2']; split_ifs <;> (simp only [ExecCost.add]; omega))).conseq (m₂ := 1500) (by omega) ?_
    rintro t res c ⟨u1, mid, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, hc1'⟩, _, rfl⟩, _,
      ⟨hpc', h14, h15, h16, hr, hh, hnone, hsig, hslot, hsv, hnsv, hst2, hcy2⟩, _, rfl⟩ _
    exact ⟨hpc', h14, h15, h16, hr, hh, hnone, hsig, hslot, hsv, hnsv,
      by simp only [ExecCost.add] at hst2 ⊢; omega,
      by simp only [ExecCost.add] at hcy2 ⊢; omega⟩
  · -- FULL CHAIN PATH: `targetLeaf ≠ some leaf`
    rw [leafSaveV_miss hhit]; unfold chainWithSave; dsimp only
    have hne_s4 : BitVec.ofNat 64 leaf ≠ targetLeafWord targetLeaf :=
      fun heq => hhit ((bv_ofNat_eq_targetLeafWord hlf htl_lt).mp heq)
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 80) := by
      simp only [s1, SymState.toState_pc, hbtSymSeedOk.res, E.eval, CmpOp.eval, hs6, hs4,
        bne_iff_ne.mpr hne_s4, ↓reduceIte]
      exact bv_reloc_idx base 53 27
    have hsubFP := HtBuildTreeLayout.seg3_sub lay 1 2 (by decide)
    have hstFP := symRun_reloc hbtSymFullPre hbtIndepFullPre hsubFP s1 hpc1 trivial
    set s2 := hbtSymFullPre.res.st.toState s1 (hbtSymFullPre.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 80) - 0x1000#64))
    have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 82) := by
      simp only [s2, SymState.toState_pc, hbtSymFullPre.res, E.eval]; exact bv_reloc_idx base 80 2
    have hregsFP : RegsPreserved [.x12, .x13] s1 s2 := SymState.regsPreserved hbtPresFullPre s1 _
    have hmemFP : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil hbtMemNilFullPre s1 _
    have hstCall3 := lay.hCallRC3 s2 hpc2
    set s3 := (s2.setReg .x1 (base + BitVec.ofNat 64 (4 * 83))).setPC rcBase
    have hregs_2_3 : RegsPreserved [.x1] s2 s3 :=
      (setReg_regsPreserved (by decide) s2 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have hst_0_3 : Steps image s 11 11 s3 := Steps.of_eq ((hstSO.trans hstFP).trans hstCall3) rfl rfl
    have hrc_raw := WidthLiftChain.runChain_spec lay.hRunChain KIND_F_HT layer tree leaf ci 0 maxStep sd
      (by decide) hl hlf (by omega) (by omega) s3 rfl
      (by rw [hregs_2_3 .x10 (by decide), hregsFP .x10 (by decide), hs1_10])
      (by rw [hregs_2_3 .x11 (by decide), hregsFP .x11 (by decide), hs1_11])
      (by rw [hregs_2_3 .x12 (by decide)]; simp [s2, hbtSymFullPre.res, RegFile.get, E.eval])
      (by rw [hregs_2_3 .x13 (by decide)]
          simp only [s2, SymState.toState_getReg, hbtSymFullPre.res, RegFile.get, E.eval,
            hregsSO .x27 (by decide), hs11])
      (by rw [hregs_2_3 .x14 (by decide), hregsFP .x14 (by decide), hs1_14])
      (by rw [hregs_2_3 .x15 (by decide), hregsFP .x15 (by decide), hs1_15])
      (by rw [hregs_2_3 .x16 (by decide), hregsFP .x16 (by decide), hs1_16])
    rw [chainWireM_eq_chainM] at hrc_raw
    have hrc := (WidthLift.Mirror.steps_then hst_0_3 hrc_raw).map (fun e => (e, (none : Option Node)))
    rw [show (do let e ← chainM layer tree leaf ci 0 maxStep sd; pure (e, (none : Option Node))) =
        (fun e => (e, (none : Option Node))) <$> chainM layer tree leaf ci 0 maxStep sd by
      simp [map_eq_bind_pure_comp]]
    refine hrc.conseq (m₂ := 1500) (by omega) ?_
    rintro t res c ⟨e, ⟨c', ⟨htpc, h14, h15, h16, hregsRC, hmemRC, hc'⟩, _, rfl⟩, rfl⟩ _
    have hmem_s_t : MemEqOutside runChainMem s t := fun a ha => by
      rw [hmemRC a ha]; change s2.getMem a = _; rw [hmemFP a, hmemSO a]
    have hlow : ∀ a : Word, a.toNat < 0x1000 → t.getMem a = s.getMem a := fun a ha =>
      hmem_s_t a (fun r hr => by left; simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)
    refine ⟨?_, h14, h15, h16,
      (((hregsSO.mono (by decide)).trans (hregsFP.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregs_2_3.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregsRC.mono (by decide)) (fun _ h => h) (fun _ h => h),
      (HighMemEqOutside.of_memEqOutside hmem_s_t).mono (fun r hr => by
        simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl; · exact ⟨(0x1000, 0x1040), by simp, le_rfl, le_rfl⟩
        · exact ⟨(0x1200, 0x1220), by simp, le_rfl, le_rfl⟩),
      fun _ => hlow,
      SigPreservedOutside.of_low_eq hlow,
      fun idx' hidx' _ => SigSlotEq.of_memEqOutside hmem_s_t (fun r hr => by
        simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> decide) hidx',
      fun h => absurd h hhit,
      fun _ => rfl,
      by rw [hc']; split_ifs <;> (simp only [ExecCost.add]; omega),
      by rw [hc']; split_ifs <;> (simp only [ExecCost.add]; omega)⟩
    · rw [htpc]; change ((s2.setReg .x1 _).setPC _).getReg .x1 &&& ~~~1#64 = _
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
      exact bv_add_align4 base lay.hBaseAl 83

#print axioms chainBody
end ShrincsGolfCandidate.Bgs4.Machine.WidthBuild
