import ShrincsGolfCandidate.Bgs4.Machine.SignProof
import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftRun
import ShrincsGolfCandidate.Bgs4.Machine.WidthImages
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthOwnerLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Wire Codebook Scheme Rv Images Base TablesAndCtrs SigMem SignProof
open private MemAlignedEqOutside.mono LowMemEq.of_memEqOutside MemAlignedEqOutside.of_memEqOutside SigPrefixInv.of_lowMemEq aligned_preserves_getByte bgsBuildOwnerClob bgsBuildOwnerMem bgsCurPtr bgsCurPtr_accessValid bgsCurPtr_toNat_range bgsCurRange bgsNextPtr bgsNextPtr_disj_curRange bgsTauClob bgsWord1_eq_or sgBlkBgsTauMv sgBlkBgsTauPost sgBlkBgsTauPre sgIndepBgsTauMv sgIndepBgsTauPost sgIndepBgsTauPre sgMemNilBgsTauMv sgMemNilBgsTauPre sgPresBgsTauMv sgPresBgsTauPost sgPresBgsTauPre SigPrefixInv.append_block MemAlignedEqOutside.trans from ShrincsGolfCandidate.Bgs4.Machine.SignProof
set_option maxRecDepth 9000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
theorem run
    (ownerSteps ownerCycles : Nat)
    (hBuildOwner : ∀ (skSeed : BitVec 128) (pos layer owner sigBase : Nat)
        (rNext : Option (List Node)) (targetLeaf : Option Nat) (cw : Option BgsDigits)
        (rNextPtr : Word) (s : MachineState),
      pos < 2 ^ 37 → layer < BGS_R → owner < BGS_T →
      (∀ rs, rNext = some rs → rs.length = BGS_T ∧ RootBufAt rNextPtr rs s ∧
        (rNextPtr = ADDR_RNEXT ∨ rNextPtr = ADDR_RCUR)) →
      (rNext = none → rNextPtr = 0#64) →
      (∀ tl, targetLeaf = some tl → tl < BGS_T ∧ sigBase + 7 ≤ TOTAL_NODES ∧
        (∃ d, cw = some d ∧ (∀ j : Fin 7, (d j).val ≤ bgsCap j.val) ∧
          ∀ j : Fin 7, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (d j).val) ∧
        (∀ idx, sigBase ≤ idx → idx < sigBase + 7 →
          (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))).getLsbD (idx % 8) = false)) →
      s.pc = SG_PC_bgs_build_owner →
      s.getReg .x2 = SP_INIT →
      s.getReg .x8 = BitVec.ofNat 64 layer →
      s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) →
      s.getReg .x18 = rNextPtr →
      s.getReg .x19 = (match targetLeaf with | none => 0xffffffffffffffff#64 | some tl => BitVec.ofNat 64 tl) →
      s.getReg .x20 = BitVec.ofNat 64 sigBase →
      s.getMem 16#64 = skSeed.extractLsb' 0 64 →
      s.getMem 24#64 = skSeed.extractLsb' 64 64 →
      CCapTableAt s →
      WidthLift.Run WidthImages.signImage s (bgsOwnerTreeM skSeed pos layer owner rNext targetLeaf cw) ownerSteps
        (fun t res cost =>
          t.pc = s.getReg .x1 &&& ~~~1#64 ∧
          t.getReg .x14 = nodeLo0 res.1 ∧
          t.getReg .x15 = nodeLo1 res.1 ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
          RegsPreserved bgsBuildOwnerClob s t ∧
          MemAlignedEqOutside ((0x0050, 0x0c00) :: bgsBuildOwnerMem) s t ∧
          (targetLeaf = none → SigOutsidePreserved 0 0 s t) ∧
          (∀ tl, targetLeaf = some tl →
            res.2.length = 7 ∧
            SigOutsidePreserved sigBase (sigBase + 7) s t ∧
            (∀ j (hj : j < res.2.length), SigNodeAt t (sigBase + j) res.2[j])) ∧
          cost.steps ≤ ownerSteps ∧ cost.cycles ≤ ownerCycles))
    (skSeed r : BitVec 128) (pos layer openOwner targetLeaf : Nat)
    (cw : BgsDigits) (rNext : Option (List Node)) (prevSig : List Node)
    (hpos : pos < 2 ^ 37) (hlayer : layer < BGS_R)
    (hopen : openOwner < BGS_T) (htlf : targetLeaf < BGS_T)
    (hcw_cap : ∀ j : Fin 7, (cw j).val ≤ bgsCap j.val)
    (hrNext_none : layer = 7 ↔ rNext = none) :
    ∀ (rem gp : Nat) (roots saved : List Node) (s : MachineState),
      1 ≤ rem → gp + rem = BGS_T → (hroots : roots.length = gp) →
      (if openOwner < gp then saved.length = 7 else saved = []) →
      s.pc = SG_PC_sign_bgs_tau →
      s.getReg .x2 = SP_INIT →
      s.getReg .x3 = BitVec.ofNat 64 gp →
      s.getReg .x4 = BitVec.ofNat 64 pos →
      s.getReg .x8 = BitVec.ofNat 64 layer →
      s.getReg .x18 = bgsNextPtr layer →
      s.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase layer) →
      s.getReg .x21 = bgsCurPtr layer →
      s.getReg .x22 = BitVec.ofNat 64 openOwner →
      s.getReg .x23 = BitVec.ofNat 64 targetLeaf →
      s.getReg .x24 = BitVec.ofNat 64 BGS_T →
      CCapTableAt s →
      (∀ j : Fin 7, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (cw j).val) →
      (∀ rs, rNext = some rs → rs.length = BGS_T ∧ RootBufAt (bgsNextPtr layer) rs s) →
      (∀ k (hk : k < gp),
        let nd := roots.reverse[k]'(by simp [hroots, hk])
        s.getMem (bgsCurPtr layer + BitVec.ofNat 64 (32 * k)) = nodeLo0 nd ∧
        s.getMem (bgsCurPtr layer + BitVec.ofNat 64 (32 * k + 8)) = nodeLo1 nd ∧
        s.getMem (bgsCurPtr layer + BitVec.ofNat 64 (32 * k + 16)) = BitVec.ofNat 64 (nodeHiBit nd)) →
      SigPrefixInv skSeed r (bgsLayerSigBase layer + (if openOwner < gp then 7 else 0))
        (if openOwner < gp then prevSig ++ saved else prevSig) s →
      WidthLift.Run WidthImages.signImage s
        (bgsBuildLayerOwnersM skSeed pos layer rNext openOwner targetLeaf cw rem roots saved)
        ((ownerSteps + 15) * rem)
        (fun t res cost =>
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 99) ∧
          res.1.length = BGS_T ∧
          res.2.length = 7 ∧
          RootBufAt (bgsCurPtr layer) res.1 t ∧
          SigPrefixInv skSeed r (bgsLayerSigBase layer + 7) (prevSig ++ res.2) t ∧
          RegsPreserved bgsTauClob s t ∧
          MemAlignedEqOutside ((0x0050, 0x0c00) :: bgsCurRange layer :: bgsBuildOwnerMem) s t ∧
          cost.steps ≤ (ownerSteps + 15) * rem ∧
          cost.cycles ≤ (ownerCycles + 15) * rem) := by
  have hsubPre : CodeAt WidthImages.signImage SG_PC_sign_bgs_tau sgBlkBgsTauPre := CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hsubMv : CodeAt WidthImages.signImage (0x1000#64 + BitVec.ofNat 64 (4 * 90)) sgBlkBgsTauMv :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hsubPost : CodeAt WidthImages.signImage (0x1000#64 + BitVec.ofNat 64 (4 * 92)) sgBlkBgsTauPost :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hjal_bo : signTopCode[91]? = some 0x175000ef#32 := rfl
  have hsh48 : (48#64 : Word).toNat % 64 = 48 := rfl
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have hsb_le : bgsLayerSigBase layer + 7 ≤ TOTAL_NODES := by
    unfold BGS_R at hlayer; unfold bgsLayerSigBase BGS_R BGS_L TOTAL_NODES; omega
  have hbo_al : ∀ rng ∈ ((0x0050, 0x0c00) :: bgsBuildOwnerMem), rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
    intro rng hrng
    simp only [bgsBuildOwnerMem, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rem' ih =>
    intro gp roots saved s _ hrem hroots hsaved_inv hpc hsp hgp htp hlay hs2 hs4 hs5 hs6 hs7 hs8
      hccap hdig hrNext hdone hsig
    have howner_eq : BGS_T - (rem' + 1) = gp := by omega
    have hgp_lt : gp < BGS_T := by omega
    -- 1. sgBlkBgsTauPre (4 steps) + optional sgBlkBgsTauMv (1 step) + jal ra, bgs_build_owner (1 step)
    have hstPre : Steps WidthImages.signImage s 4 4 _ :=
      symRun_reloc sgSymBgsTauPre sgIndepBgsTauPre hsubPre s hpc trivial
    set s1 := sgSymBgsTauPre.res.st.toState s
      (sgSymBgsTauPre.res.pc.eval s + (SG_PC_sign_bgs_tau - 0x1000#64))
    have hregs1 : RegsPreserved [.x9, .x19] s s1 := SymState.regsPreserved sgPresBgsTauPre s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil sgMemNilBgsTauPre s _
    have hs1_x9 : s1.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 gp) := by
      simp only [s1, SymState.toState_getReg, sgSymBgsTauPre.res, RegFile.get, E.eval, BinOp.eval,
        hgp, htp, hsh48]
      exact bgsWord1_eq_or pos gp hpos hgp_lt
    have hSetup : ∃ (kPre : Nat) (s2 : MachineState),
        kPre ≤ 6 ∧ Steps WidthImages.signImage s kPre kPre s2 ∧
        s2.pc = SG_PC_bgs_build_owner ∧
        s2.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 92) ∧
        s2.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 gp) ∧
        s2.getReg .x19 = (if gp = openOwner then BitVec.ofNat 64 targetLeaf else 0xffffffffffffffff#64) ∧
        RegsPreserved [.x1, .x9, .x19] s s2 ∧
        (∀ a, s2.getMem a = s.getMem a) := by
      by_cases hmatch : gp = openOwner
      · have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 90) := by
          simp only [s1, SymState.toState_pc, sgSymBgsTauPre.res, E.eval, CmpOp.eval, hgp, hs6,
            hmatch, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc0 SG_PC_sign_bgs_tau 0x10#64
        have hstMv : Steps WidthImages.signImage s1 1 1 _ :=
          symRun_reloc sgSymBgsTauMv sgIndepBgsTauMv hsubMv s1 hpc1 trivial
        set s1b := sgSymBgsTauMv.res.st.toState s1
          (sgSymBgsTauMv.res.pc.eval s1 + (0x1000#64 + BitVec.ofNat 64 (4 * 90) - 0x1000#64))
        have hpc1b : s1b.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 91) := by
          simp only [s1b, SymState.toState_pc, sgSymBgsTauMv.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 90)) 4#64
        have hregs1b : RegsPreserved [.x19] s1 s1b := SymState.regsPreserved sgPresBgsTauMv s1 _
        have hmem1b : ∀ a, s1b.getMem a = s1.getMem a := SymState.memEq_of_nil sgMemNilBgsTauMv s1 _
        have hfJal : fetch WidthImages.signImage s1b = some (.base (.JAL .x1 0x974#21)) := by
          exact (CodeAt.fetch_at (CodeAt.of_take (by decide) (by decide) (by decide) (by decide) : CodeAt WidthImages.signImage 0x116c#64 [0x175000ef#32]) 0 _ rfl s1b (by simpa using hpc1b)).trans rfl
        have hstJal := Steps.of_jal_ra hfJal
        set s2 := (s1b.setReg .x1 (s1b.pc + 4#64)).setPC (s1b.pc + signExtend21 0x974#21)
        refine ⟨6, s2, by omega, Steps.of_eq ((hstPre.trans hstMv).trans hstJal) rfl rfl,
          by change s1b.pc + signExtend21 0x974#21 = _; rw [hpc1b]; decide,
          by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc1b]; decide,
          by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
               hregs1b .x9 (by decide), hs1_x9],
          by rw [if_pos hmatch]; dsimp only [s2]
             rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
             simp only [s1b, SymState.toState_getReg, sgSymBgsTauMv.res, RegFile.get, E.eval,
               hregs1 .x23 (by decide), hs7],
          (hregs1.trans hregs1b (fun _ h => h) (by decide)).trans
            ((setReg_regsPreserved (clob := [.x1]) (by decide) s1b _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp))
            (by decide) (by decide),
          fun a => by dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1b a, hmem1 a]⟩
      · have hne : BitVec.ofNat 64 gp ≠ BitVec.ofNat 64 openOwner := by
          intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by unfold BGS_T at hgp_lt; omega),
              bv_ofNat_toNat_of_lt (by unfold BGS_T at hopen; omega)] at this; exact hmatch this
        have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 91) := by
          simp only [s1, SymState.toState_pc, sgSymBgsTauPre.res, E.eval, CmpOp.eval, hgp, hs6,
            bne_iff_ne.mpr hne, ↓reduceIte]
          exact bv_reloc_pc0 SG_PC_sign_bgs_tau 0x14#64
        have hfJal : fetch WidthImages.signImage s1 = some (.base (.JAL .x1 0x974#21)) := by
          exact (CodeAt.fetch_at (CodeAt.of_take (by decide) (by decide) (by decide) (by decide) : CodeAt WidthImages.signImage 0x116c#64 [0x175000ef#32]) 0 _ rfl s1 (by simpa using hpc1)).trans rfl
        have hstJal := Steps.of_jal_ra hfJal
        set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x974#21)
        refine ⟨5, s2, by omega, Steps.of_eq (hstPre.trans hstJal) rfl rfl,
          by change s1.pc + signExtend21 0x974#21 = _; rw [hpc1]; decide,
          by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc1]; decide,
          by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_x9],
          by rw [if_neg hmatch]; dsimp only [s2]
             rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
             simp [s1, sgSymBgsTauPre.res, RegFile.get, E.eval],
          hregs1.trans
            ((setReg_regsPreserved (clob := [.x1]) (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp))
            (by decide) (by decide),
          fun a => by dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1 a]⟩
    obtain ⟨kPre, s2, hkPre, hstSetup, hpc2, hs2_ra, hs2_x9, hs2_x19, hregs_s_s2, hmem_s_s2⟩ := hSetup
    have hs2_byte : ∀ a, s2.getByte a = s.getByte a := fun a => by
      unfold MachineState.getByte; rw [hmem_s_s2]
    -- 2. Call bgs_build_owner
    have hBO := hBuildOwner skSeed pos layer gp (bgsLayerSigBase layer) rNext
      (if gp = openOwner then some targetLeaf else none)
      (if gp = openOwner then some cw else none)
      (bgsNextPtr layer) s2 hpos hlayer hgp_lt
      (fun rs hrs => by
        obtain ⟨hrslen, hrbuf⟩ := hrNext rs hrs
        refine ⟨hrslen, ⟨hrbuf.1, fun i hi => ?_⟩, ?_⟩
        · have hb := hrbuf.2 i hi
          rw [hmem_s_s2, hmem_s_s2, hmem_s_s2]; exact hb
        · have hne7 : layer ≠ 7 := fun h7 => by have h0 := hrNext_none.mp h7; rw [h0] at hrs; cases hrs
          unfold bgsNextPtr; rw [if_neg hne7]; split_ifs <;> simp)
      (fun hnone => by
        have h7 : layer = 7 := hrNext_none.mpr hnone
        simp [bgsNextPtr, h7])
      (fun tl htl => by
        by_cases hmatch : gp = openOwner
        · rw [if_pos hmatch] at htl; injection htl with htleq; subst htleq
          refine ⟨htlf, hsb_le, ⟨cw, by rw [if_pos hmatch], hcw_cap, fun j => by rw [hs2_byte]; exact hdig j⟩, ?_⟩
          intro idx hlo hhi
          rw [hs2_byte]
          have hnotlt : ¬ openOwner < gp := by omega
          simp only [hnotlt, ↓reduceIte, Nat.add_zero] at hsig
          exact hsig.hhiZero idx (by omega) (by omega)
        · rw [if_neg hmatch] at htl; cases htl)
      hpc2
      (by rw [hregs_s_s2 .x2 (by decide), hsp])
      (by rw [hregs_s_s2 .x8 (by decide), hlay])
      hs2_x9
      (by rw [hregs_s_s2 .x18 (by decide), hs2])
      (by by_cases hmatch : gp = openOwner <;> simp [hmatch, hs2_x19])
      (by rw [hregs_s_s2 .x20 (by decide), hs4])
      (by rw [hmem_s_s2, hsig.hsk0])
      (by rw [hmem_s_s2, hsig.hsk1])
      (fun j hj => by rw [hs2_byte]; exact hccap j hj)
    have hRunBO := WidthLift.Run.steps_then hstSetup hBO
    unfold bgsBuildLayerOwnersM
    simp only [howner_eq]
    refine (WidthLift.Run.bind hRunBO
      (m₂ := 7 + (ownerSteps + 15) * rem')
      (P₂ := fun _ _ _ (t : MachineState) (res : List Node × List Node) (c : ExecCost) =>
        t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 99) ∧
        res.1.length = BGS_T ∧
        res.2.length = 7 ∧
        RootBufAt (bgsCurPtr layer) res.1 t ∧
        SigPrefixInv skSeed r (bgsLayerSigBase layer + 7) (prevSig ++ res.2) t ∧
        RegsPreserved bgsTauClob s t ∧
        MemAlignedEqOutside ((0x0050, 0x0c00) :: bgsCurRange layer :: bgsBuildOwnerMem) s t ∧
        c.steps ≤ 7 + (ownerSteps + 15) * rem' ∧
        c.cycles ≤ 7 + (ownerCycles + 15) * rem')
      (fun s3 boRes c1 ⟨_, ⟨hs3_pc, hs3_14, hs3_15, hs3_16, hregsBO, hmaBO, hsigNone, hsigSome, _, _⟩, _, _⟩ _ => by
        have hpc3 : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 92) := by
          rw [hs3_pc, hs2_ra]; decide
        have hregs_s_s3 : RegsPreserved (.x1 :: .x9 :: .x19 :: bgsBuildOwnerClob) s s3 :=
          hregs_s_s2.trans hregsBO (by decide) (by decide)
        have hs3_x3 : s3.getReg .x3 = BitVec.ofNat 64 gp := by rw [hregs_s_s3 .x3 (by decide), hgp]
        have hs3_x21 : s3.getReg .x21 = bgsCurPtr layer := by rw [hregs_s_s3 .x21 (by decide), hs5]
        have hs3_x24 : s3.getReg .x24 = BitVec.ofNat 64 BGS_T := by rw [hregs_s_s3 .x24 (by decide), hs8]
        -- 3. sgBlkBgsTauPost (7 steps): store root at s5 + 32*gp, gp += 1, blt gp, s8
        have hwr_base : bgsCurPtr layer + (BitVec.ofNat 64 gp <<< 5) =
            bgsCurPtr layer + BitVec.ofNat 64 (32 * gp) := by
          rw [bv_ofNat_shl]; congr 2; omega
        have hwr_off : ∀ off : Nat, (bgsCurPtr layer + (BitVec.ofNat 64 gp <<< 5)) + BitVec.ofNat 64 off =
            bgsCurPtr layer + BitVec.ofNat 64 (32 * gp + off) := fun off => by
          rw [hwr_base, BitVec.add_assoc, bv_ofNat_add]
        have hoblPost : sgSymBgsTauPost.res.obligs s3 := by
          have hv0 : accessValid (bgsCurPtr layer + (BitVec.ofNat 64 gp <<< 5)) 8 = true := by
            rw [hwr_base]; exact bgsCurPtr_accessValid layer (32 * gp) (by unfold BGS_T at hgp_lt; omega) (by omega)
          have hv8 : accessValid (bgsCurPtr layer + (BitVec.ofNat 64 gp <<< 5) + 8#64) 8 = true := by
            rw [hwr_off 8]; exact bgsCurPtr_accessValid layer _ (by unfold BGS_T at hgp_lt; omega) (by omega)
          have hv16 : accessValid (bgsCurPtr layer + (BitVec.ofNat 64 gp <<< 5) + 16#64) 8 = true := by
            rw [hwr_off 16]; exact bgsCurPtr_accessValid layer _ (by unfold BGS_T at hgp_lt; omega) (by omega)
          simp only [Result.obligs, sgSymBgsTauPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            BinOp.eval, hs3_x21, hs3_x3, hsh5, BitVec.add_zero, hv0, hv8, hv16]
          decide
        have hstPost : Steps WidthImages.signImage s3 7 7 _ :=
          symRun_reloc sgSymBgsTauPost sgIndepBgsTauPost hsubPost s3 hpc3 hoblPost
        set s4 := sgSymBgsTauPost.res.st.toState s3
          (sgSymBgsTauPost.res.pc.eval s3 + (0x1000#64 + BitVec.ofNat 64 (4 * 92) - 0x1000#64))
        have hregsPost : RegsPreserved [.x3, .x5] s3 s4 := SymState.regsPreserved sgPresBgsTauPost s3 _
        have hregs_s_s4 : RegsPreserved bgsTauClob s s4 :=
          hregs_s_s3.trans hregsPost (by decide) (by decide)
        have hmemPost_ne : ∀ a : Word,
            a ≠ bgsCurPtr layer + BitVec.ofNat 64 (32 * gp) →
            a ≠ bgsCurPtr layer + BitVec.ofNat 64 (32 * gp + 8) →
            a ≠ bgsCurPtr layer + BitVec.ofNat 64 (32 * gp + 16) →
            s4.getMem a = s3.getMem a := fun a h0 h8 h16 => by
          simp only [s4, SymState.toState_getMem, sgSymBgsTauPost.res, memEval, Addr.eval, E.eval,
            BinOp.eval, hs3_x21, hs3_x3, hsh5, BitVec.add_zero, hwr_base, BitVec.add_assoc,
            bv_ofNat_add, h0, h8, h16, ↓reduceIte]
        have hmemPost_out : MemEqOutside [bgsCurRange layer] s3 s4 := by
          intro a ha
          have h1 := ha (bgsCurRange layer) (by simp)
          apply hmemPost_ne
          · intro h; rw [h] at h1; have hr := bgsCurPtr_toNat_range layer (32 * gp) (by unfold BGS_T at hgp_lt; omega); omega
          · intro h; rw [h] at h1; have hr := bgsCurPtr_toNat_range layer (32 * gp + 8) (by unfold BGS_T at hgp_lt; omega); omega
          · intro h; rw [h] at h1; have hr := bgsCurPtr_toNat_range layer (32 * gp + 16) (by unfold BGS_T at hgp_lt; omega); omega
        have hma_s_s3 : MemAlignedEqOutside ((0x0050, 0x0c00) :: bgsBuildOwnerMem) s s3 :=
          fun a hal hlt hr => (hmaBO a hal hlt hr).trans (hmem_s_s2 a)
        have hma_s_s4 : MemAlignedEqOutside ((0x0050, 0x0c00) :: bgsCurRange layer :: bgsBuildOwnerMem) s s4 := by
          have m1 : MemAlignedEqOutside ((0x0050, 0x0c00) :: bgsCurRange layer :: bgsBuildOwnerMem) s s3 :=
            MemAlignedEqOutside.mono hma_s_s3 (fun r' hr' a ha => by
              simp only [List.mem_cons] at hr'
              rcases hr' with rfl | hr'
              · exact ha _ (by simp)
              · exact ha _ (by simp [hr']))
          have m2 : MemAlignedEqOutside ((0x0050, 0x0c00) :: bgsCurRange layer :: bgsBuildOwnerMem) s3 s4 :=
            MemAlignedEqOutside.mono (MemAlignedEqOutside.of_memEqOutside hmemPost_out) (fun r' hr' a ha => by
              simp at hr'; subst hr'; exact ha _ (by simp))
          exact MemAlignedEqOutside.trans m1 m2
        have hlowPost : LowMemEq s3 s4 := LowMemEq.of_memEqOutside hmemPost_out (fun r' hr' => by
          simp [bgsCurRange] at hr'; subst hr'; split_ifs <;> decide)
        -- Updated signature invariant at s4
        set saved' := if gp = openOwner then boRes.2 else saved
        have hsaved'_inv : (if openOwner < gp + 1 then saved'.length = 7 else saved' = []) := by
          by_cases hmatch : gp = openOwner
          · subst hmatch
            have hlt1 : gp < gp + 1 := by omega
            simp only [saved', ↓reduceIte, hlt1]
            exact (hsigSome targetLeaf (by simp)).1
          · have hiff : (openOwner < gp + 1) ↔ (openOwner < gp) := by omega
            simp only [saved', hmatch, ↓reduceIte, hiff]
            exact hsaved_inv
        have hsig4 : SigPrefixInv skSeed r (bgsLayerSigBase layer + (if openOwner < gp + 1 then 7 else 0))
            (if openOwner < gp + 1 then prevSig ++ saved' else prevSig) s4 := by
          apply SigPrefixInv.of_lowMemEq _ hlowPost
          by_cases hmatch : gp = openOwner
          · subst hmatch
            have hnotlt : ¬ gp < gp := Nat.lt_irrefl gp
            have hlt1 : gp < gp + 1 := by omega
            simp only [hnotlt, ↓reduceIte, Nat.add_zero] at hsig
            simp only [saved', ↓reduceIte, hlt1]
            obtain ⟨hlen7, hpres, hnodes7⟩ := hsigSome targetLeaf (by simp)
            have hsig2 := SigPrefixInv.of_lowMemEq hsig (fun a _ => hmem_s_s2 a)
            exact SigPrefixInv.append_block hsig2 hsb_le hlen7 hpres hnodes7
          · have hiff : (openOwner < gp + 1) ↔ (openOwner < gp) := by omega
            simp only [saved', hmatch, ↓reduceIte, hiff]
            have hpres0 : SigOutsidePreserved 0 0 s2 s3 := hsigNone (by simp [hmatch])
            have hsig2 := SigPrefixInv.of_lowMemEq hsig (fun a _ => hmem_s_s2 a)
            have hpres_n : SigOutsidePreserved (bgsLayerSigBase layer + if openOwner < gp then 7 else 0)
                (bgsLayerSigBase layer + (if openOwner < gp then 7 else 0) + 0) s2 s3 :=
              ⟨hpres0.1, hpres0.2.1, hpres0.2.2.1, hpres0.2.2.2.1,
               fun idx hidx _ => hpres0.2.2.2.2 idx hidx (Or.inr (Nat.zero_le _))⟩
            simpa using SigPrefixInv.append_block hsig2 (k := 0) (extra := []) (by have := hsig2.hn; omega) rfl hpres_n (fun _ hj => nomatch hj)
        -- Updated root-buffer invariant at s4
        have hcur_ne_off : ∀ (k1 o1 k2 o2 : Nat), k1 < BGS_T → k2 < BGS_T → o1 < 24 → o2 < 24 →
            32 * k1 + o1 ≠ 32 * k2 + o2 →
            bgsCurPtr layer + BitVec.ofNat 64 (32 * k1 + o1) ≠ bgsCurPtr layer + BitVec.ofNat 64 (32 * k2 + o2) := by
          intro k1 o1 k2 o2 hk1 hk2 ho1 ho2 hne heq
          have h1 := congrArg BitVec.toNat heq
          unfold bgsCurPtr at h1
          split_ifs at h1
          · rw [show ADDR_RCUR = BitVec.ofNat 64 0x2000 by rfl, bv_ofNat_add, bv_ofNat_add,
                bv_ofNat_toNat_of_lt (by unfold BGS_T at hk1; omega),
                bv_ofNat_toNat_of_lt (by unfold BGS_T at hk2; omega)] at h1; omega
          · rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add, bv_ofNat_add,
                bv_ofNat_toNat_of_lt (by unfold BGS_T at hk1; omega),
                bv_ofNat_toNat_of_lt (by unfold BGS_T at hk2; omega)] at h1; omega
        have hwr_eq :
            s4.getMem (bgsCurPtr layer + BitVec.ofNat 64 (32 * gp)) = nodeLo0 boRes.1 ∧
            s4.getMem (bgsCurPtr layer + BitVec.ofNat 64 (32 * gp + 8)) = nodeLo1 boRes.1 ∧
            s4.getMem (bgsCurPtr layer + BitVec.ofNat 64 (32 * gp + 16)) = BitVec.ofNat 64 (nodeHiBit boRes.1) := by
          have h08 := hcur_ne_off gp 0 gp 8 hgp_lt hgp_lt (by omega) (by omega) (by omega)
          have h016 := hcur_ne_off gp 0 gp 16 hgp_lt hgp_lt (by omega) (by omega) (by omega)
          have h816 := hcur_ne_off gp 8 gp 16 hgp_lt hgp_lt (by omega) (by omega) (by omega)
          simp only [Nat.add_zero] at h08 h016
          refine ⟨?_, ?_, ?_⟩
          · simp only [s4, SymState.toState_getMem, sgSymBgsTauPost.res, memEval, Addr.eval, E.eval,
              BinOp.eval, hs3_x21, hs3_x3, hsh5, BitVec.add_zero, hwr_base, BitVec.add_assoc,
              show (8#64 : Word) = BitVec.ofNat 64 8 from rfl,
              show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add,
              h08, h016, ↓reduceIte, hs3_14]
          · simp only [s4, SymState.toState_getMem, sgSymBgsTauPost.res, memEval, Addr.eval, E.eval,
              BinOp.eval, hs3_x21, hs3_x3, hsh5, BitVec.add_zero, hwr_base, BitVec.add_assoc,
              show (8#64 : Word) = BitVec.ofNat 64 8 from rfl,
              show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add,
              h816, ↓reduceIte, hs3_15]
          · simp only [s4, SymState.toState_getMem, sgSymBgsTauPost.res, memEval, Addr.eval, E.eval,
              BinOp.eval, hs3_x21, hs3_x3, hsh5, BitVec.add_zero, hwr_base, BitVec.add_assoc,
              show (8#64 : Word) = BitVec.ofNat 64 8 from rfl,
              show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add,
              ↓reduceIte, hs3_16]
        have hdone4 : ∀ k (hk : k < gp + 1),
            let nd := (boRes.1 :: roots).reverse[k]'(by simp [hroots, hk])
            s4.getMem (bgsCurPtr layer + BitVec.ofNat 64 (32 * k)) = nodeLo0 nd ∧
            s4.getMem (bgsCurPtr layer + BitVec.ofNat 64 (32 * k + 8)) = nodeLo1 nd ∧
            s4.getMem (bgsCurPtr layer + BitVec.ofNat 64 (32 * k + 16)) = BitVec.ofNat 64 (nodeHiBit nd) := by
          intro k hk
          by_cases hkl : k < gp
          · have hget : (boRes.1 :: roots).reverse[k]'(by simp [hroots, hk]) =
                roots.reverse[k]'(by simp [hroots, hkl]) := by
              simp only [List.reverse_cons]; exact List.getElem_append_left (by simp [hroots, hkl])
            dsimp only; rw [hget]
            have hkeep_cur : ∀ off : Nat, off < 24 → off % 8 = 0 →
                s4.getMem (bgsCurPtr layer + BitVec.ofNat 64 (32 * k + off)) =
                  s.getMem (bgsCurPtr layer + BitVec.ofNat 64 (32 * k + off)) := fun off hoff hal => by
              rw [hmemPost_ne _
                (by simpa using hcur_ne_off k off gp 0 (by omega) hgp_lt hoff (by omega) (by omega))
                (hcur_ne_off k off gp 8 (by omega) hgp_lt hoff (by omega) (by omega))
                (hcur_ne_off k off gp 16 (by omega) hgp_lt hoff (by omega) (by omega))]
              have hr := bgsCurPtr_toNat_range layer (32 * k + off) (by unfold BGS_T at hgp_lt; omega)
              apply hma_s_s3
              · unfold bgsCurPtr; split_ifs
                · rw [show ADDR_RCUR = BitVec.ofNat 64 0x2000 by rfl, bv_ofNat_add,
                      bv_ofNat_toNat_of_lt (by unfold BGS_T at hgp_lt; omega)]; omega
                · rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add,
                      bv_ofNat_toNat_of_lt (by unfold BGS_T at hgp_lt; omega)]; omega
              · unfold bgsCurRange at hr; split_ifs at hr <;> omega
              · intro r' hr'
                simp only [bgsBuildOwnerMem, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hr'
                unfold bgsCurRange at hr
                rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> (split_ifs at hr <;> omega)
            have hd := hdone k hkl
            have h0 := hkeep_cur 0 (by omega) rfl
            simp only [Nat.add_zero] at h0
            exact ⟨h0.trans hd.1, (hkeep_cur 8 (by omega) rfl).trans hd.2.1, (hkeep_cur 16 (by omega) rfl).trans hd.2.2⟩
          · have hkeq : k = gp := by omega
            subst hkeq
            have hget : (boRes.1 :: roots).reverse[k]'(by simp [hroots]) = boRes.1 := by
              simp only [List.reverse_cons]; rw [List.getElem_append_right (by simp [hroots])]; simp [hroots]
            dsimp only; rw [hget]; exact hwr_eq
        have hslt : BitVec.slt (BitVec.ofNat 64 gp + 1#64) (BitVec.ofNat 64 BGS_T) =
            decide (gp + 1 < BGS_T) := by
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
          exact bv_ofNat_slt (by unfold BGS_T at hgp_lt; omega) (by unfold BGS_T; decide)
        cases rem' with
        | zero =>
          have hge : ¬ (gp + 1 < BGS_T) := by omega
          have hpc4 : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 99) := by
            simp only [s4, SymState.toState_pc, sgSymBgsTauPost.res, E.eval, CmpOp.eval, BinOp.eval,
              hs3_x3, hs3_x24, hslt, hge, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 92)) 0x1c#64
          have hopen_lt : openOwner < gp + 1 := by omega
          simp only [hopen_lt, ↓reduceIte] at hsaved'_inv hsig4
          unfold bgsBuildLayerOwnersM
          refine (WidthLift.Run.of_steps_val ((boRes.1 :: roots).reverse, saved') hstPost).conseq (by omega) ?_
          rintro t res c ⟨rfl, rfl, rfl⟩ _
          refine ⟨hpc4, by simp [hroots]; omega, hsaved'_inv,
            ⟨by simp [hroots]; unfold BGS_T at hrem; omega, fun i hi => by simpa using hdone4 i (by simp [hroots] at hi; omega)⟩,
            hsig4, hregs_s_s4, hma_s_s4, by dsimp; omega, by dsimp; omega⟩
        | succ rem'' =>
          have hlt : gp + 1 < BGS_T := by omega
          have hpc4 : s4.pc = SG_PC_sign_bgs_tau := by
            simp only [s4, SymState.toState_pc, sgSymBgsTauPost.res, E.eval, CmpOp.eval, BinOp.eval,
              hs3_x3, hs3_x24, hslt, hlt, decide_true, ↓reduceIte]
            decide
          have hkeep_low_tbl : ∀ a : Word, 0x1300 ≤ a.toNat → a.toNat < 0x1380 → s4.getByte a = s.getByte a := by
            intro a ha1 ha2
            have hb4 : s4.getByte a = s3.getByte a := by
              unfold MachineState.getByte
              rw [hmemPost_out (alignToDword a) (fun r' hr' => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'
                left; rw [alignToDword_toNat]; unfold bgsCurRange; split_ifs <;> omega)]
            rw [hb4]
            exact aligned_preserves_getByte hma_s_s3 hbo_al a (by omega) (fun r' hr' => by
              simp only [bgsBuildOwnerMem, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hr'
              rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
          have hccap4 : CCapTableAt s4 := fun j hj => by
            rw [hkeep_low_tbl _
              (by rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
              (by rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)]
            exact hccap j hj
          have hdig4 : ∀ j : Fin 7, (s4.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (cw j).val := fun j => by
            rw [hkeep_low_tbl _
              (by rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
              (by rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)]
            exact hdig j
          have hrNext4 : ∀ rs, rNext = some rs → rs.length = BGS_T ∧ RootBufAt (bgsNextPtr layer) rs s4 := by
            intro rs hrs
            have hne7 : layer ≠ 7 := fun h7 => by have h0 := hrNext_none.mp h7; rw [h0] at hrs; cases hrs
            have hlt7 : layer < 7 := by unfold BGS_R at hlayer; omega
            obtain ⟨hrslen, hrbuf⟩ := hrNext rs hrs
            refine ⟨hrslen, ⟨hrbuf.1, fun i hi => ?_⟩⟩
            have hkeep_rn : ∀ off : Nat, off < 24 → off % 8 = 0 →
                s4.getMem (bgsNextPtr layer + BitVec.ofNat 64 (32 * i + off)) =
                  s.getMem (bgsNextPtr layer + BitVec.ofNat 64 (32 * i + off)) := fun off hoff hal => by
              have hdisj := bgsNextPtr_disj_curRange layer hlt7 (32 * i + off) (by unfold BGS_T at hrslen; omega)
              have htoNat : (bgsNextPtr layer + BitVec.ofNat 64 (32 * i + off)).toNat % 8 = 0 ∧
                  0x1800 ≤ (bgsNextPtr layer + BitVec.ofNat 64 (32 * i + off)).toNat ∧
                  (bgsNextPtr layer + BitVec.ofNat 64 (32 * i + off)).toNat < 0x2800 := by
                unfold bgsNextPtr; rw [if_neg hne7]; split_ifs
                · rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add,
                      bv_ofNat_toNat_of_lt (by unfold BGS_T at hrslen; omega)]
                  exact ⟨by omega, by omega, by unfold BGS_T at hrslen; omega⟩
                · rw [show ADDR_RCUR = BitVec.ofNat 64 0x2000 by rfl, bv_ofNat_add,
                      bv_ofNat_toNat_of_lt (by unfold BGS_T at hrslen; omega)]
                  exact ⟨by omega, by omega, by unfold BGS_T at hrslen; omega⟩
              exact hma_s_s4 _ htoNat.1 (by omega) (fun r' hr' => by
                simp only [bgsBuildOwnerMem, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hr'
                rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · right; omega
                · exact hdisj
                · right; omega
                · right; omega
                · right; omega
                · left; omega
                · left; omega)
            have hb := hrbuf.2 i hi
            have h0 := hkeep_rn 0 (by omega) rfl
            simp only [Nat.add_zero] at h0
            exact ⟨h0.trans hb.1, (hkeep_rn 8 (by omega) rfl).trans hb.2.1, (hkeep_rn 16 (by omega) rfl).trans hb.2.2⟩
          have hrec := ih (gp + 1) (boRes.1 :: roots) saved' s4
            (by omega) (by omega) (by simp [hroots]) hsaved'_inv hpc4
            (by rw [hregs_s_s4 .x2 (by decide), hsp])
            (by simp only [s4, SymState.toState_getReg, sgSymBgsTauPost.res, RegFile.get, E.eval, BinOp.eval,
                  hs3_x3, bv_ofNat_add])
            (by rw [hregs_s_s4 .x4 (by decide), htp])
            (by rw [hregs_s_s4 .x8 (by decide), hlay])
            (by rw [hregs_s_s4 .x18 (by decide), hs2])
            (by rw [hregs_s_s4 .x20 (by decide), hs4])
            (by rw [hregs_s_s4 .x21 (by decide), hs5])
            (by rw [hregs_s_s4 .x22 (by decide), hs6])
            (by rw [hregs_s_s4 .x23 (by decide), hs7])
            (by rw [hregs_s_s4 .x24 (by decide), hs8])
            hccap4 hdig4 hrNext4 hdone4 hsig4
          refine (WidthLift.Run.steps_then hstPost hrec).conseq (by omega) ?_
          rintro t res c ⟨c', ⟨htpc, ht1, ht2, hrb, htsig, hregs', hma', hst', hcy'⟩, _, rfl⟩ _
          exact ⟨htpc, ht1, ht2, hrb, htsig,
            hregs_s_s4.trans hregs' (fun _ h => h) (fun _ h => h),
            MemAlignedEqOutside.trans hma_s_s4 hma',
            by simp [WidthLift.plain,ExecCost.add]; omega,
            by simp [WidthLift.plain,ExecCost.add]; omega⟩)).conseq (by rw [Nat.mul_succ]; omega) ?_
    rintro t res cost ⟨s3, boRes, c1, c2, ⟨cBO, ⟨_, _, _, _, _, _, _, _, hstBO, hcyBO⟩, _, rfl⟩, _,
      ⟨htpc, ht1, ht2, hrb, htsig, hregs, hma, hst2, hcy2⟩, _, rfl⟩ _
    exact ⟨htpc, ht1, ht2, hrb, htsig, hregs, hma,
      by simp only [WidthLift.plain,ExecCost.add]; rw [Nat.mul_succ]; omega,
      by simp only [WidthLift.plain,ExecCost.add]; rw [Nat.mul_succ]; omega⟩


#print axioms run
end ShrincsGolfCandidate.Bgs4.Machine.WidthOwnerLoop
