import ShrincsGolfCandidate.Bgs4.Machine.WidthForestClimb
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Rv Base Wire Codebook Scheme Images
open TablesAndCtrs SigMem CodebookHelpers VerTree Security.FiniteTable VerifyProof
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
open private bv_ofNat_sge_small vrBlkVblPost vrIndepVblPost vrPresVblPost vrMemNilVblPost memEqOutside_mono bv_sub_nat_lt64 verBgsLayerMem from ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
theorem verBgsLayer_climbPost_simRun (chain : Chain) (nodeGate : Gate 0x12fc) (pos layer owner leaf : Nat)
    (cw : BgsDigits) (sigLayer : List Node) (leafAns : BitVec 256) (s9 : MachineState)
    (hpos37 : pos < 2 ^ 37) (hl : layer < BGS_R) (hown_lt : owner < BGS_T)
    (hleaf_lt : leaf < BGS_T) (hsigBound : bgsLayerSigBase layer + (BGS_L + 1) ≤ TOTAL_NODES)
    (hcw_cap : ∀ j : Fin 7, (cw j).val ≤ bgsCap j.val)
    (hpc9 : s9.pc = VR_PC_ver_bgs_climb)
    (hx4 : s9.getReg .x4 = BitVec.ofNat 64 pos)
    (hx8 : s9.getReg .x8 = BitVec.ofNat 64 layer)
    (hx9 : s9.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hx18 : s9.getReg .x18 = BitVec.ofNat 64 owner)
    (_hx19 : s9.getReg .x19 = BitVec.ofNat 64 leaf)
    (hx20 : s9.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase layer))
    (hx21 : s9.getReg .x21 = 0#64)
    (hx22 : s9.getReg .x22 = BitVec.ofNat 64 leaf)
    (hx14 : s9.getReg .x14 = nodeLo0 (ansNode leafAns))
    (hx15 : s9.getReg .x15 = nodeLo1 (ansNode leafAns))
    (hx16 : s9.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNode leafAns)))
    (hsig9 : ∀ j < 7, SigNodeAt s9 (bgsLayerSigBase layer + j) (sigLayer.getD j 0))
    (hccap9 : ∀ j < 7, s9.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = BitVec.ofNat 8 (bgsCap j))
    (hdig9 : ∀ j : Fin 7, (s9.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (cw j).val) :
    WidthLift.Run WidthImages.verifyImage s9 (bgsVerifyOwnerClimbM pos layer owner cw sigLayer BGS_L 0 leaf (ansNode leafAns)) 1690
      (fun t res c =>
        t.pc = (if layer = 0 then 0x1000#64 + BitVec.ofNat 64 (4 * 207) else VR_PC_ver_bgs_layer) ∧
        t.getReg .x8 = (if layer = 0 then 0xffffffffffffffff#64 else BitVec.ofNat 64 (layer - 1)) ∧
        t.getReg .x18 = BitVec.ofNat 64 owner ∧
        t.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase layer + (BGS_L + 1)) ∧
        t.getReg .x23 = nodeLo0 res ∧
        t.getReg .x24 = nodeLo1 res ∧
        t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31] s9 t ∧
        MemEqOutside verBgsLayerMem s9 t ∧
        c.steps ≤ 1690 ∧
        c.cycles ≤ 9610) := by
  have hsubVblPost : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 201)) vrBlkVblPost :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hclimb := WidthVerifyForest.verBgsClimb_simRun chain nodeGate pos layer owner (bgsLayerSigBase layer) cw sigLayer
    hpos37 hl hown_lt hsigBound hcw_cap BGS_L 0 leaf (ansNode leafAns) s9 rfl
    (by unfold BGS_L; simpa [BGS_T] using hleaf_lt)
    (by simp [hpc9, show BGS_L ≠ 0 by decide])
    hx4 hx8 hx9 hx20 hx21 hx22 hx14 hx15 hx16 hsig9 hccap9 hdig9
  rw [← bind_pure (bgsVerifyOwnerClimbM pos layer owner cw sigLayer BGS_L 0 leaf (ansNode leafAns))]
  refine (WidthLift.Run.bind hclimb (m₂ := 6)
    (P₂ := fun _ _ _ t res c =>
      t.pc = (if layer = 0 then 0x1000#64 + BitVec.ofNat 64 (4 * 207) else VR_PC_ver_bgs_layer) ∧
      t.getReg .x8 = (if layer = 0 then 0xffffffffffffffff#64 else BitVec.ofNat 64 (layer - 1)) ∧
      t.getReg .x18 = BitVec.ofNat 64 owner ∧
      t.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase layer + (BGS_L + 1)) ∧
      t.getReg .x23 = nodeLo0 res ∧
      t.getReg .x24 = nodeLo1 res ∧
      t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit res) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31] s9 t ∧
      MemEqOutside verBgsLayerMem s9 t ∧
      c.steps ≤ 6 ∧
      c.cycles ≤ 6)
    (fun s10 root _ ⟨hpc10, hs10_14, hs10_15, hs10_16, hregs10, hmem10, _, _⟩ _ => by
      have hstPost : Steps WidthImages.verifyImage s10 6 6 _ :=
        symRun_reloc vrSymVblPost vrIndepVblPost hsubVblPost s10 hpc10 trivial
      set s11 := vrSymVblPost.res.st.toState s10 (vrSymVblPost.res.pc.eval s10 + (0x1000#64 + BitVec.ofNat 64 (4 * 201) - 0x1000#64))
      have hregs11 : RegsPreserved [.x8, .x20, .x23, .x24, .x25] s10 s11 :=
        SymState.regsPreserved vrPresVblPost s10 _
      have hmem11 : ∀ a, s11.getMem a = s10.getMem a := SymState.memEq_of_nil vrMemNilVblPost s10 _
      have hregs_s9_s11 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31] s9 s11 :=
        hregs10.trans hregs11 (by decide) (by decide)
      have hmem_s9_s11 : MemEqOutside verBgsLayerMem s9 s11 :=
        (memEqOutside_mono hmem10 (by simp [verBgsLayerMem])).trans (fun a _ => hmem11 a)
      have hs10_8 : s10.getReg .x8 = BitVec.ofNat 64 layer := by rw [hregs10 .x8 (by decide), hx8]
      have hs10_20 : s10.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase layer) := by rw [hregs10 .x20 (by decide), hx20]
      have hpc11 : s11.pc = if layer = 0 then 0x1000#64 + BitVec.ofNat 64 (4 * 207) else VR_PC_ver_bgs_layer := by
        simp only [s11, SymState.toState_pc, vrSymVblPost.res, E.eval, CmpOp.eval, BinOp.eval, hs10_8]
        by_cases hl0 : layer = 0
        · simp only [hl0, ↓reduceIte]
          simp only [show BitVec.ofNat 64 0 + 18446744073709551615#64 = 0xffffffffffffffff#64 by decide,
            show (!BitVec.slt 0xffffffffffffffff#64 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 201)) 0x18#64
        · simp only [hl0, ↓reduceIte]
          have hsub : BitVec.ofNat 64 layer + 18446744073709551615#64 = BitVec.ofNat 64 (layer - 1) := by
            rw [show (18446744073709551615#64 : Word) = -1#64 by decide, ← BitVec.sub_eq_add_neg]
            exact bv_sub_nat_lt64 (by omega) (by unfold BGS_R at hl; omega)
          have hslt : (!BitVec.slt (BitVec.ofNat 64 (layer - 1)) 0#64) = true := by
            rw [show (0#64 : Word) = BitVec.ofNat 64 0 by rfl, bv_ofNat_sge_small (by unfold BGS_R at hl; omega) (by decide)]
            simp
          simp only [hsub, hslt, ↓reduceIte, VR_PC_ver_bgs_layer]
          decide
      have hs11_8 : s11.getReg .x8 = if layer = 0 then 0xffffffffffffffff#64 else BitVec.ofNat 64 (layer - 1) := by
        simp only [s11, SymState.toState_getReg, vrSymVblPost.res, RegFile.get, E.eval, BinOp.eval, hs10_8]
        by_cases hl0 : layer = 0
        · simp only [hl0, ↓reduceIte]; decide
        · simp only [hl0, ↓reduceIte]
          rw [show (18446744073709551615#64 : Word) = -1#64 by decide, ← BitVec.sub_eq_add_neg]
          exact bv_sub_nat_lt64 (by omega) (by unfold BGS_R at hl; omega)
      have hs11_18 : s11.getReg .x18 = BitVec.ofNat 64 owner := by
        rw [hregs_s9_s11 .x18 (by decide), hx18]
      have hs11_20 : s11.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase layer + (BGS_L + 1)) := by
        simp only [s11, SymState.toState_getReg, vrSymVblPost.res, RegFile.get, E.eval, BinOp.eval, hs10_20]
        rw [show (7#64 : Word) = BitVec.ofNat 64 (BGS_L + 1) by rfl]
        exact bv_ofNat_add _ _
      have hs11_23 : s11.getReg .x23 = nodeLo0 root := by simp [s11, vrSymVblPost.res, RegFile.get, E.eval, hs10_14]
      have hs11_24 : s11.getReg .x24 = nodeLo1 root := by simp [s11, vrSymVblPost.res, RegFile.get, E.eval, hs10_15]
      have hs11_25 : s11.getReg .x25 = BitVec.ofNat 64 (nodeHiBit root) := by simp [s11, vrSymVblPost.res, RegFile.get, E.eval, hs10_16]
      refine (WidthLift.Run.of_steps_val root hstPost).conseq (by omega) ?_
      rintro t res c ⟨rfl, rfl, rfl⟩ _
      exact ⟨hpc11, hs11_8, hs11_18, hs11_20, hs11_23, hs11_24, hs11_25,
        hregs_s9_s11, hmem_s9_s11, by decide, by decide⟩)).conseq (m₂ := 1690) (by unfold BGS_L; omega) ?_
  rintro t res c ⟨s10, root, c1, c2, ⟨_, _, _, _, _, _, hstCl, hcyCl⟩, _,
    ⟨hpc, hx8', hx18', hx20', hx23', hx24', hx25', hrt, hmt, hst, hcy⟩, _, rfl⟩ _
  exact ⟨hpc, hx8', hx18', hx20', hx23', hx24', hx25', hrt, hmt,
    by simp only [WidthLift.plain,ExecCost.add]; unfold BGS_L at hstCl; omega,
    by simp only [WidthLift.plain,ExecCost.add]; unfold BGS_L at hcyCl; omega⟩
end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
