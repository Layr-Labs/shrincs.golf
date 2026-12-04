import ShrincsGolfCandidate.Bgs4.Machine.WidthForestLayers
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Rv Base Wire Codebook Scheme Images
open TablesAndCtrs SigMem CodebookHelpers VerTree Security.FiniteTable VerifyProof WidthVerifyInterface
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
open private vrBlkUInit vrIndepUInit vrPresUInit vrMemNilUInit verBgsLayerClob verBgsLayerMem memEqOutside_mono sliceNodes_getD sliceNodes_len from ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
theorem logical (ans : BitVec 256) (gd : GoodDigest) (hdec : decodeHMsg ans = some gd)
    (sig : WidthWire.Short) (pk : PublicKey) (s : MachineState)
    (hpc : s.pc = VR_PC_ver_bgs_layer)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 gd.pos.toNat)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 (BGS_R - 1))
    (hx20 : s.getReg .x20 = 0#64)
    (hx27 : s.getReg .x27 = hMsgW1 ans)
    (view : HtInputs sig pk [] s) (tables : Tables ans s) :
    let nodes := (WidthPublic.parsed (WidthFlags.forest gd) sig).nodes
    WidthLift.Run WidthImages.verifyImage s (bgsVerifyFtsM gd nodes) 23314
      (fun t res c =>
        t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 254) ∧
        t.getReg .x23 = nodeLo0 res ∧
        t.getReg .x24 = nodeLo1 res ∧
        t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved verBgsLayerClob s t ∧
        HtInputs sig pk (WidthFlags.forest gd) t ∧
                c.cycles ≤ 94684) := by
  intro nodes
  have hsubUInit : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 207)) vrBlkUInit :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hlays := layers ans gd hdec sig pk BGS_R le_rfl none s
    (by simp [hpc, BGS_R]) (fun _ => hx8) (fun h => absurd h (by unfold BGS_R; decide))
    hx4 (by simpa [BGS_R] using hx20) hx27 rfl (by change HtInputs sig pk [] s; exact view) tables
  rw [bgsVerifyFtsM]
  dsimp only []
  refine (WidthLift.Run.bind hlays (m₂ := 330)
    (P₂ := fun _ _ _ t res c =>
      t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 254) ∧
      t.getReg .x23 = nodeLo0 res ∧
      t.getReg .x24 = nodeLo1 res ∧
      t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit res) ∧
      RegsPreserved verBgsLayerClob s t ∧
      HtInputs sig pk (WidthFlags.forest gd) t ∧
      c.cycles ≤ 1300)
    (fun s1 owner0Root _ ⟨hpc1, hs1_18, hs1_20, hs1_23, hs1_24, hs1_25, hrt1, hmt1, v1, _⟩ _ => by
      have hstUInit : Steps WidthImages.verifyImage s1 2 2 _ :=
        symRun_reloc vrSymUInit vrIndepUInit hsubUInit s1 hpc1 trivial
      set s2 := vrSymUInit.res.st.toState s1 (vrSymUInit.res.pc.eval s1 + (0x1000#64 + BitVec.ofNat 64 (4 * 207) - 0x1000#64))
      have hregs2 : RegsPreserved [.x8, .x19] s1 s2 := SymState.regsPreserved vrPresUInit s1 _
      have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil vrMemNilUInit s1 _
      have hpc2 : s2.pc = VR_PC_ver_u_loop := by
        simp only [s2, SymState.toState_pc, vrSymUInit.res, E.eval, VR_PC_ver_u_loop]
        decide
      have input1 : HtInputs sig pk (WidthFlags.forest gd) s1 := by simpa [rowFlags] using v1
      have hsig2 : ∀ i < BGS_U, SigNodeAt s2 (BGS_OTREE_SIG_BASE+i)
          ((sliceNodes nodes BGS_OTREE_SIG_BASE BGS_U).getD i 0) := by
        intro i hi
        have bound : BGS_OTREE_SIG_BASE+BGS_U≤TOTAL_NODES := by decide
        rw [sliceNodes_getD nodes _ _ i hi bound]
        have hm := WidthVerifyNodes.all_nodes input1 ⟨BGS_OTREE_SIG_BASE+i,by omega⟩
        exact ⟨by rw [hmem2];exact hm.1,by rw [hmem2];exact hm.2.1,
          by unfold MachineState.getByte;rw [hmem2];exact hm.2.2⟩
      have hu := WidthVerifyForest.verU_loop_simRun authGate gd.pos.toNat gd.pos.isLt (sliceNodes nodes BGS_OTREE_SIG_BASE BGS_U)
        (sliceNodes_len nodes _ _) BGS_U 0 gd.uIdx.val owner0Root s2 (by omega)
        (by unfold BGS_U; exact lt_of_lt_of_le gd.uIdx.isLt (by decide : BGS_O ≤ 2 ^ 6))
        (by simp [hpc2, BGS_U])
        (by rw [hregs2 .x4 (by decide), hrt1 .x4 (by decide), hx4])
        (by simp [s2, vrSymUInit.res, RegFile.get, E.eval])
        (by simp [s2, vrSymUInit.res, RegFile.get, E.eval, hs1_18])
        (by rw [hregs2 .x20 (by decide), hs1_20])
        (by rw [hregs2 .x23 (by decide), hs1_23])
        (by rw [hregs2 .x24 (by decide), hs1_24])
        (by rw [hregs2 .x25 (by decide), hs1_25])
        hsig2
      refine (WidthLift.Run.steps_then hstUInit hu).conseq (m₂ := 330) (by unfold BGS_U; omega) ?_
      rintro t res c ⟨cU, ⟨htpc, ht23, ht24, ht25, hrtU, hmtU, hstU, hcyU⟩, _, rfl⟩ _
      have hrtU' : RegsPreserved verBgsLayerClob s1 t :=
        hregs2.trans hrtU (by decide) (by decide)
      have hmtU' : MemEqOutside verBgsLayerMem s1 t :=
        (show MemEqOutside verBgsLayerMem s1 s2 from fun a _ => hmem2 a).trans (memEqOutside_mono hmtU (by simp [verBgsLayerMem]))
      exact ⟨htpc, ht23, ht24, ht25, hrt1.trans hrtU' (fun _ h => h) (fun _ h => h),
        move (frames_of_local hmtU') input1 (flags_local hmtU' (fields input1)),
        by simp only [WidthLift.plain,ExecCost.add]; unfold BGS_U at hcyU; omega⟩)).conseq (m₂ := 23314) (by unfold BGS_R; omega) ?_
  rintro t res c ⟨s1, _, c1, c2, ⟨_, _, _, _, _, _, _, _, _, hcy1⟩, _,
    ⟨htpc, ht23, ht24, ht25, hrt, vf, hcy2⟩, _, rfl⟩ _
  exact ⟨htpc, ht23, ht24, ht25, hrt, vf,
    by simp only [WidthLift.plain,ExecCost.add]; unfold BGS_R at hcy1; omega⟩


end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
