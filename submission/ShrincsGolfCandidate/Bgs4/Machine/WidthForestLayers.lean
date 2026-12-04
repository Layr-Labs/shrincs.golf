import ShrincsGolfCandidate.Bgs4.Machine.WidthForestOwner
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Rv Base Wire Codebook Scheme Images
open TablesAndCtrs SigMem CodebookHelpers VerTree Security.FiniteTable VerifyProof WidthVerifyInterface
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
open private verBgsLayerClob bgsVerifyLayersM_zero bgsVerifyLayersM_succ from ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
theorem layers (ans : BitVec 256) (gd : GoodDigest) (hdec : decodeHMsg ans = some gd)
    (sig : WidthWire.Short) (pk : PublicKey) :
    let nodes := (WidthPublic.parsed (WidthFlags.forest gd) sig).nodes
    ∀ (rem : Nat), rem ≤ BGS_R →
    ∀ (childRoot : Option Node) (s : MachineState),
      s.pc = (if rem = 0 then 0x1000#64 + BitVec.ofNat 64 (4 * 207) else VR_PC_ver_bgs_layer) →
      (0 < rem → s.getReg .x8 = BitVec.ofNat 64 (rem - 1)) →
      (rem = 0 → s.getReg .x18 = BitVec.ofNat 64 gd.uIdx.val) →
      s.getReg .x4 = BitVec.ofNat 64 gd.pos.toNat →
      s.getReg .x20 = BitVec.ofNat 64 ((BGS_R - rem) * (BGS_L + 1)) →
      s.getReg .x27 = hMsgW1 ans →
      (match childRoot with
       | none => rem = BGS_R
       | some cr => rem < BGS_R ∧
           s.getReg .x23 = nodeLo0 cr ∧ s.getReg .x24 = nodeLo1 cr ∧ s.getReg .x25 = BitVec.ofNat 64 (nodeHiBit cr)) →
      HtInputs sig pk (rowFlags gd rem) s → Tables ans s →
      WidthLift.Run WidthImages.verifyImage s (bgsVerifyLayersM gd nodes rem childRoot) (2873 * rem)
        (fun t res c =>
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 207) ∧
          t.getReg .x18 = BitVec.ofNat 64 gd.uIdx.val ∧
          t.getReg .x20 = BitVec.ofNat 64 BGS_OTREE_SIG_BASE ∧
          t.getReg .x23 = nodeLo0 res ∧
          t.getReg .x24 = nodeLo1 res ∧
          t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit res) ∧
          RegsPreserved verBgsLayerClob s t ∧
          DataEq s t ∧
          HtInputs sig pk (rowFlags gd 0) t ∧
          c.cycles ≤ 11673 * rem) := by
  intro nodes rem
  induction rem with
  | zero =>
    intro _ childRoot s hpc _ h18 _ hx20 _ hchild view _
    simp only [↓reduceIte] at hpc
    cases childRoot with
    | none => simp [BGS_R] at hchild
    | some cr =>
      obtain ⟨_, h23, h24, h25⟩ := hchild
      rw [bgsVerifyLayersM_zero]
      refine (WidthLift.Run.of_steps_val cr (Steps.refl s)).conseq (by omega) ?_
      rintro t res c ⟨rfl, rfl, rfl⟩ _
      exact ⟨hpc, h18 rfl, by simpa [BGS_R, BGS_L, BGS_OTREE_SIG_BASE] using hx20,
        h23, h24, h25, RegsPreserved.refl _ _, MemEqOutside.refl _ _, view, by simp⟩
  | succ rem ih =>
    intro hrem childRoot s hpc hx8 _ hx4 hx20 hx27 hchild view tables
    have hpc' : s.pc = VR_PC_ver_bgs_layer := by simpa using hpc
    have hx8' : s.getReg .x8 = BitVec.ofNat 64 rem := by simpa using hx8 (by omega)
    have hsig_eq : (BGS_R - (rem + 1)) * (BGS_L + 1) = bgsLayerSigBase rem := by
      unfold bgsLayerSigBase BGS_R BGS_L; omega
    have hlay' : WidthLift.Run WidthImages.verifyImage s
        (bgsVerifyLayerM gd.pos.toNat rem
          (if rem = 0 then gd.uIdx.val else if hlt : rem - 1 < BGS_R then (gd.leaves ⟨rem - 1, hlt⟩).val else 0)
          (gd.leaves ⟨rem, by omega⟩).val (bgsUnrank (gd.ranks ⟨rem, by omega⟩))
          childRoot (sliceNodes nodes (bgsLayerSigBase rem) (BGS_L + 1)))
        2873
        (fun t res c =>
          t.pc = (if rem = 0 then 0x1000#64 + BitVec.ofNat 64 (4 * 207) else VR_PC_ver_bgs_layer) ∧
          t.getReg .x8 = (if rem = 0 then 0xffffffffffffffff#64 else BitVec.ofNat 64 (rem - 1)) ∧
          t.getReg .x18 = BitVec.ofNat 64 (if rem = 0 then gd.uIdx.val else if hlt : rem - 1 < BGS_R then (gd.leaves ⟨rem - 1, hlt⟩).val else 0) ∧
          t.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase rem + (BGS_L + 1)) ∧
          t.getReg .x23 = nodeLo0 res ∧
          t.getReg .x24 = nodeLo1 res ∧
          t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit res) ∧
          RegsPreserved verBgsLayerClob s t ∧
          DataEq s t ∧
          HtInputs sig pk (rowFlags gd rem) t ∧
          c.cycles ≤ 11673) := by
      cases childRoot with
      | none =>
        exact runOwner ans gd hdec sig pk ⟨rem,by omega⟩ none s hpc' hx4 hx8'
          (hsig_eq ▸ hx20) hx27 (Nat.succ.inj (by simpa [BGS_R] using hchild))
          view tables
      | some cr =>
        exact runOwner ans gd hdec sig pk ⟨rem,by omega⟩ (some cr) s hpc' hx4 hx8'
          (hsig_eq ▸ hx20) hx27 ⟨by change rem<BGS_R-1; have := hchild.1; omega, hchild.2.1, hchild.2.2.1, hchild.2.2.2⟩
          view tables
    rw [bgsVerifyLayersM_succ]
    simp only [show rem < BGS_R by omega, ↓reduceDIte]
    let PLay : MachineState → Node → ExecCost → Prop := fun t res c =>
      t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 207) ∧
      t.getReg .x18 = BitVec.ofNat 64 gd.uIdx.val ∧
      t.getReg .x20 = BitVec.ofNat 64 BGS_OTREE_SIG_BASE ∧
      t.getReg .x23 = nodeLo0 res ∧
      t.getReg .x24 = nodeLo1 res ∧
      t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit res) ∧
      RegsPreserved verBgsLayerClob s t ∧
      DataEq s t ∧
      HtInputs sig pk (rowFlags gd 0) t ∧
      c.cycles ≤ 11673 * rem
    refine (WidthLift.Run.bind hlay' (m₂ := 2873 * rem) (P₂ := fun _ _ _ => PLay)
      (fun s1 nr _ ⟨hpc1, hx8_1, hx18_1, hx20_1, hx23_1, hx24_1, hx25_1, hrt1, hmt1, v1, _⟩ _ => by
        have hsig1 : bgsLayerSigBase rem + (BGS_L + 1) = (BGS_R - rem) * (BGS_L + 1) := by
          unfold bgsLayerSigBase BGS_R BGS_L at *; omega
        have h18_rec : rem = 0 → s1.getReg .x18 = BitVec.ofNat 64 gd.uIdx.val := fun hrem0 => by
          simpa [hrem0] using hx18_1
        have hrec := ih (by omega) (some nr) s1 hpc1
          (fun _ => by have hne0 : rem ≠ 0 := (by omega); simp only [hne0, ↓reduceIte] at hx8_1; exact hx8_1)
          h18_rec
          (by rw [hrt1 .x4 (by decide), hx4])
          (by rw [hx20_1, hsig1])
          (by rw [hrt1 .x27 (by decide), hx27])
          ⟨by omega, hx23_1, hx24_1, hx25_1⟩ v1 (tables_move hmt1 tables)
        exact hrec.conseq le_rfl (fun t res c ⟨htpc, ht18, ht20, ht23, ht24, ht25, hrt2, hmt2, hst, hcy⟩ _ =>
          ⟨htpc, ht18, ht20, ht23, ht24, ht25, hrt1.trans hrt2 (fun _ h => h) (fun _ h => h),
            hmt1.trans hmt2, hst, hcy⟩))).conseq (m₂ := 2873 * (rem + 1)) (by omega) ?_
    rintro t res c ⟨s1, nr, c1, c2, ⟨_, _, _, _, _, _, _, _, _, hst1, hcy1⟩, _,
      ⟨htpc, ht18, ht20, ht23, ht24, ht25, hrt, hmt, vf, hcy2⟩, _, rfl⟩ _
    exact ⟨htpc, ht18, ht20, ht23, ht24, ht25, hrt, hmt, vf,
      by simp only [ExecCost.add]; omega⟩
end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
