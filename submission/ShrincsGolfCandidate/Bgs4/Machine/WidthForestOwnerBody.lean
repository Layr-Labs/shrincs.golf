import ShrincsGolfCandidate.Bgs4.Machine.WidthForestOwnerPost
import ShrincsGolfCandidate.Bgs4.Machine.WidthForestOwnerStart
import ShrincsGolfCandidate.Bgs4.Machine.WidthForestLeaf
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Rv Base Wire Codebook Scheme Images
open TablesAndCtrs SigMem CodebookHelpers VerTree Security.FiniteTable VerifyProof
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000
open private bv_ofNat_toNat_small InputsIntact.refl InputsIntact.of_memEqOutside InputsIntact.sigNodeAt vrBlkVblLfPost vrBlkVblPost vrIndepVblLfPost vrPresVblLfPost vrMemNilVblLfPost memEqOutside_mono verBgsClimb_simRun sliceNodes_getD decodeHMsg_fields RanksAt verBgsLayerClob verBgsLayerMem from ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
theorem verBgsLayer_simRun (chain : Chain) (nodeGate : Gate 0x12fc) (leafGate : Gate 0x11ac) (ans : BitVec 256) (gd : GoodDigest) (hdec : decodeHMsg ans = some gd)
    (nodes : Fin TOTAL_NODES → Node) (layer : Nat) (hl : layer < BGS_R)
    (childRoot : Option Node) (s : MachineState)
    (hpc : s.pc = 0x10b4)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 gd.pos.toNat)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase layer))
    (hx27 : s.getReg .x27 = hMsgW1 ans)
    (hchild : match childRoot with
      | none => layer = BGS_R - 1
      | some cr => layer < BGS_R - 1 ∧
          s.getReg .x23 = nodeLo0 cr ∧ s.getReg .x24 = nodeLo1 cr ∧ s.getReg .x25 = BitVec.ofNat 64 (nodeHiBit cr))
    (hnodes : ∀ k : Fin TOTAL_NODES, SigNodeAt s k.val (nodes k))
    (hccap : CCapTableAt s) (hdp : BgsDpTableAt s) (hdigits : ∀ j : Fin 7, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat=(bgsUnrank (gd.ranks ⟨layer,hl⟩) j).val) :
    let owner := if layer = 0 then gd.uIdx.val else if hlt : layer - 1 < BGS_R then (gd.leaves ⟨layer - 1, hlt⟩).val else 0
    let leaf := (gd.leaves ⟨layer, hl⟩).val
    let cw := bgsUnrank (gd.ranks ⟨layer, hl⟩)
    let sigLayer := sliceNodes nodes (bgsLayerSigBase layer) (BGS_L + 1)
    WidthLift.Run WidthImages.verifyImage s (bgsVerifyLayerM gd.pos.toNat layer owner leaf cw childRoot sigLayer) 1900
      (fun t res c =>
        t.pc = (if layer = 0 then 0x1000#64 + BitVec.ofNat 64 (4 * 207) else VR_PC_ver_bgs_layer) ∧
        t.getReg .x8 = (if layer = 0 then 0xffffffffffffffff#64 else BitVec.ofNat 64 (layer - 1)) ∧
        t.getReg .x18 = BitVec.ofNat 64 owner ∧
        t.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase layer + (BGS_L + 1)) ∧
        t.getReg .x23 = nodeLo0 res ∧
        t.getReg .x24 = nodeLo1 res ∧
        t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved verBgsLayerClob s t ∧
        MemEqOutside verBgsLayerMem s t ∧
        c.steps ≤ 1900 ∧
        c.cycles ≤ 10700) := by
  intro owner leaf cw sigLayer
  have hl16 : layer < 16 := by unfold BGS_R at hl; omega
  have hpos37 : gd.pos.toNat < 2 ^ 37 := gd.pos.isLt
  have hleaf_lt : leaf < BGS_T := (gd.leaves ⟨layer, hl⟩).isLt
  have hleaf_4096 : leaf < 4096 := lt_trans hleaf_lt (by decide)
  have hown_lt : owner < BGS_T := by
    have ⟨_, hf_u, hf_lf, _⟩ := decodeHMsg_fields hdec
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
  have hsubLfPost : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 108)) vrBlkVblLfPost :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hsubVblPost : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 201)) vrBlkVblPost :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hrcRun := WidthVerifyForest.verBgsLayer_pre_simRun chain ans gd hdec nodes layer hl s hpc hx4 hx8 hx20 hx27 hnodes hccap hdigits
  rw [bgsVerifyLayerM]
  let PL : MachineState → Node → ExecCost → Prop := fun t res c =>
    t.pc = (if layer = 0 then 0x1000#64 + BitVec.ofNat 64 (4 * 207) else VR_PC_ver_bgs_layer) ∧
    t.getReg .x8 = (if layer = 0 then 0xffffffffffffffff#64 else BitVec.ofNat 64 (layer - 1)) ∧
    t.getReg .x18 = BitVec.ofNat 64 owner ∧
    t.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase layer + (BGS_L + 1)) ∧
    t.getReg .x23 = nodeLo0 res ∧
    t.getReg .x24 = nodeLo1 res ∧
    t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit res) ∧
    RegsPreserved verBgsLayerClob s t ∧
    MemEqOutside verBgsLayerMem s t ∧
    c.steps ≤ 1730 ∧
    c.cycles ≤ 9850
  refine (WidthLift.Run.bind hrcRun (m₂ := 1730) (P₂ := fun _ _ _ => PL)
    (fun s6 gEnd _ ⟨hpc6', hs6_9, hs6_14, hs6_15, hs6_16, hs6_18, hs6_19, hregs_s_s6, hmem_s_s6, hdig6, _, _⟩ _ => by
      have hs6_4  : s6.getReg .x4  = BitVec.ofNat 64 gd.pos.toNat := by rw [hregs_s_s6 .x4  (by decide), hx4]
      have hs6_8  : s6.getReg .x8  = BitVec.ofNat 64 layer := by rw [hregs_s_s6 .x8  (by decide), hx8]
      have hs6_9'  : s6.getReg .x9  = BitVec.ofNat 64 (bgsWord1 gd.pos.toNat 0 owner) := hs6_9
      have hs6_18' : s6.getReg .x18 = BitVec.ofNat 64 owner := hs6_18
      have hs6_19' : s6.getReg .x19 = BitVec.ofNat 64 leaf := by dsimp only [leaf]; exact hs6_19
      have hs6_20 : s6.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase layer) := by rw [hregs_s_s6 .x20 (by decide), hx20]
      have hLeafRun : WidthLift.Run WidthImages.verifyImage s6
          (qQuery (wireBgsLeaf gd.pos.toNat 0 layer owner leaf gEnd childRoot)) 27
          (fun sHash leafAns c =>
            sHash.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 108) ∧
            sHash.getMem 0x1200#64 = nodeLo0 (ansNode leafAns) ∧
            sHash.getMem 0x1208#64 = nodeLo1 (ansNode leafAns) ∧
            sHash.getMem 0x1210#64 = leafAns.extractLsb' 128 64 ∧
            RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s6 sHash ∧
            MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s6 sHash ∧
            c.steps ≤ 27 ∧
            c.cycles ≤ 26 + ORACLE_QUERY_RISCV_CYCLES * (wireBgsLeaf gd.pos.toNat 0 layer owner leaf gEnd childRoot).blocks) := by
        cases childRoot with
        | none =>
          exact WidthVerifyForest.verBgsLayer_leaf_simRun leafGate gd.pos.toNat layer owner leaf gEnd none s6 hl16 hleaf_4096
            hpc6' hs6_8 hs6_9' hs6_14 hs6_15 hs6_16 hs6_19' hchild
        | some cr =>
          exact WidthVerifyForest.verBgsLayer_leaf_simRun leafGate gd.pos.toNat layer owner leaf gEnd (some cr) s6 hl16 hleaf_4096
            hpc6' hs6_8 hs6_9' hs6_14 hs6_15 hs6_16 hs6_19'
            ⟨hchild.1, by rw [hregs_s_s6 .x23 (by decide), hchild.2.1],
              by rw [hregs_s_s6 .x24 (by decide), hchild.2.2.1],
              by rw [hregs_s_s6 .x25 (by decide), hchild.2.2.2]⟩
      -- 7. vrBlkVblLfPost (8 steps) + verBgsClimb_simRun + vrBlkVblPost (6 steps)
      refine (WidthLift.Run.bind hLeafRun (m₂ := 1700)
        (P₂ := fun _ _ _ t res c =>
          t.pc = (if layer = 0 then 0x1000#64 + BitVec.ofNat 64 (4 * 207) else VR_PC_ver_bgs_layer) ∧
          t.getReg .x8 = (if layer = 0 then 0xffffffffffffffff#64 else BitVec.ofNat 64 (layer - 1)) ∧
          t.getReg .x18 = BitVec.ofNat 64 owner ∧
          t.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase layer + (BGS_L + 1)) ∧
          t.getReg .x23 = nodeLo0 res ∧
          t.getReg .x24 = nodeLo1 res ∧
          t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit res) ∧
          RegsPreserved verBgsLayerClob s t ∧
          MemEqOutside verBgsLayerMem s t ∧
          c.steps ≤ 1700 ∧
          c.cycles ≤ 9620)
        (fun sHash leafAns _ ⟨hpcH, hm0, hm8, hm10, hregs_s6_sHash, hmem_s6_sHash, _, _⟩ _ => by
          have hstLfPost : Steps WidthImages.verifyImage sHash 8 8 _ :=
            symRun_reloc vrSymVblLfPost vrIndepVblLfPost hsubLfPost sHash hpcH trivial
          set s9 := vrSymVblLfPost.res.st.toState sHash (vrSymVblLfPost.res.pc.eval sHash + (0x1000#64 + BitVec.ofNat 64 (4 * 108) - 0x1000#64))
          have hregs9 : RegsPreserved [.x6, .x14, .x15, .x16, .x21, .x22] sHash s9 :=
            SymState.regsPreserved vrPresVblLfPost sHash _
          have hmem9 : ∀ a, s9.getMem a = sHash.getMem a := SymState.memEq_of_nil vrMemNilVblLfPost sHash _
          have hs9_14 : s9.getReg .x14 = nodeLo0 (ansNode leafAns) := by
            simp only [s9, SymState.toState_getReg, vrSymVblLfPost.res, RegFile.get, E.eval, hm0]
          have hs9_15 : s9.getReg .x15 = nodeLo1 (ansNode leafAns) := by
            simp only [s9, SymState.toState_getReg, vrSymVblLfPost.res, RegFile.get, E.eval, hm8]
          have hs9_16 : s9.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNode leafAns)) := by
            simp only [s9, SymState.toState_getReg, vrSymVblLfPost.res, RegFile.get, E.eval, hm10]
            exact nodeHiBit_eq_and1 leafAns
          have hregs_s6_s9 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x21, .x22] s6 s9 :=
            hregs_s6_sHash.trans hregs9 (by decide) (by decide)
          have hregs_s_s9 : RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x18, .x19, .x21, .x22, .x28, .x29, .x30, .x31] s s9 :=
            hregs_s_s6.trans hregs_s6_s9 (by decide) (by decide)
          have hmem_s_s9 : MemEqOutside verBgsLayerMem s s9 :=
            (hmem_s_s6.trans (memEqOutside_mono hmem_s6_sHash (by simp [verBgsLayerMem]))).trans (fun a _ => hmem9 a)
          have hmem_s6_s9 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s6 s9 :=
            hmem_s6_sHash.trans (fun a _ => hmem9 a)
          have hdig9 : ∀ j : Fin 7, (s9.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (cw j).val := by
            intro j
            have hhal : ∀ rng ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)), rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
              intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl <;> decide
            have heq := hmem_s6_s9.getByte hhal (ADDR_DIGITS + BitVec.ofNat 64 j.val) (fun rng hrng => by
              have hj7 : j.val < 7 := j.isLt
              rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add,
                  bv_ofNat_toNat_small (n := 0x1300 + j.val) (by omega)]
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl <;> omega)
            rw [heq]; exact hdig6 j
          have hdisj_s_s9 : ∀ rng ∈ verBgsLayerMem, 0x1000 ≤ rng.1 := by
            intro rng hrng; simp only [verBgsLayerMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl <;> decide
          have hhal_s_s9 : ∀ rng ∈ verBgsLayerMem, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
            intro rng hrng; simp only [verBgsLayerMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl <;> decide
          have hsig9 : ∀ j < 7, SigNodeAt s9 (bgsLayerSigBase layer + j) (sigLayer.getD j 0) := by
            intro j hj
            have hlt : bgsLayerSigBase layer + j < TOTAL_NODES := by unfold BGS_L at hsigBound; omega
            exact InputsIntact.sigNodeAt (InputsIntact.of_memEqOutside (InputsIntact.refl s) hmem_s_s9 hdisj_s_s9) hlt (hsig_slice j hj)
          have hccap9 : ∀ j < 7, s9.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = BitVec.ofNat 8 (bgsCap j) := by
            intro j hj
            have heq := hmem_s_s9.getByte hhal_s_s9 (ADDR_CCAP + BitVec.ofNat 64 j) (fun rng hrng => by
              rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add,
                  bv_ofNat_toNat_small (n := 0x1320 + j) (by omega)]
              simp only [verBgsLayerMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl | rfl <;> omega)
            rw [heq]; exact hccap j hj
          have hpc9 : s9.pc = VR_PC_ver_bgs_climb := by
            simp only [s9, SymState.toState_pc, vrSymVblLfPost.res, E.eval]
            exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 108)) 0x20#64
          have hcw_cap : ∀ j : Fin 7, (cw j).val ≤ bgsCap j.val := fun j => bgsUnrank_cap (gd.ranks ⟨layer, hl⟩) j
          have hs9_9  : s9.getReg .x9  = BitVec.ofNat 64 (bgsWord1 gd.pos.toNat 0 owner) := by rw [hregs_s6_s9 .x9  (by decide), hs6_9']
          have hs9_18 : s9.getReg .x18 = BitVec.ofNat 64 owner := by rw [hregs_s6_s9 .x18 (by decide), hs6_18']
          have hs9_19 : s9.getReg .x19 = BitVec.ofNat 64 leaf := by rw [hregs_s6_s9 .x19 (by decide), hs6_19']
          have hs9_21 : s9.getReg .x21 = 0#64 := by simp [s9, vrSymVblLfPost.res, RegFile.get, E.eval]
          have hs9_22 : s9.getReg .x22 = BitVec.ofNat 64 leaf := by
            simp [s9, vrSymVblLfPost.res, RegFile.get, E.eval]
            exact (hregs_s6_sHash .x19 (by decide)).trans hs6_19'
          have hcp := WidthVerifyForest.verBgsLayer_climbPost_simRun chain nodeGate gd.pos.toNat layer owner leaf cw sigLayer leafAns s9
            hpos37 hl hown_lt hleaf_lt hsigBound hcw_cap hpc9
            (by rw [hregs_s_s9 .x4 (by decide), hx4])
            (by rw [hregs_s_s9 .x8 (by decide), hx8])
            hs9_9 hs9_18 hs9_19
            (by rw [hregs_s_s9 .x20 (by decide), hx20])
            hs9_21 hs9_22 hs9_14 hs9_15 hs9_16 hsig9 hccap9 hdig9
          refine (WidthLift.Run.steps_then hstLfPost hcp).conseq (m₂ := 1700) (by omega) ?_
          rintro t res c ⟨cCp, ⟨hpc, hx8', hx18', hx20', hx23', hx24', hx25', hrt, hmt, hstCp, hcyCp⟩, _, rfl⟩ _
          exact ⟨hpc, hx8', hx18', hx20', hx23', hx24', hx25',
            hregs_s_s9.trans hrt (by decide) (by decide),
            hmem_s_s9.trans hmt,
            by simp only [WidthLift.plain,ExecCost.add]; omega,
            by simp only [WidthLift.plain,ExecCost.add]; omega⟩)).conseq (m₂ := 1730) (by omega) ?_
      rintro t res c ⟨sHash, leafAns, c1, c2, ⟨_, _, _, _, _, _, hstH, hcyH⟩, _,
        ⟨hpc, hx8', hx18', hx20', hx23', hx24', hx25', hrt, hmt, hst, hcy⟩, _, rfl⟩ _
      exact ⟨hpc, hx8', hx18', hx20', hx23', hx24', hx25', hrt, hmt,
        by simp only [WidthLift.plain,ExecCost.add]; omega,
        by simp only [WidthLift.plain,ExecCost.add, blocks_wireBgsLeaf, ORACLE_QUERY_RISCV_CYCLES] at *; omega⟩)).conseq
    (m₂ := 1900) (by omega) ?_
  rintro t res c ⟨s6, gEnd, c1, c2, ⟨_, _, _, _, _, _, _, _, _, _, hstRc, hcyRc⟩, _,
    ⟨hpc, hx8', hx18', hx20', hx23', hx24', hx25', hrt, hmt, hst, hcy⟩, _, rfl⟩ _
  exact ⟨hpc, hx8', hx18', hx20', hx23', hx24', hx25', hrt, hmt,
    by simp only [WidthLift.plain,ExecCost.add]; omega,
    by simp only [WidthLift.plain,ExecCost.add]; omega⟩
end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
