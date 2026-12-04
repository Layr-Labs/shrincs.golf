import ShrincsGolfCandidate.Wct5.Machine.GroupedVerifyBase
import ShrincsGolfCandidate.Wct5.Machine.GroupedWotsTrial
import ShrincsGolfCandidate.Wct5.GroupedFast

namespace ShrincsGolfCandidate.Wct5.Machine.VerifyProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Wire
open ShrincsGolfCandidate.Wct5.Codebook
open ShrincsGolfCandidate.Wct5.Scheme
open ShrincsGolfCandidate.Wct5.Machine.Rv
open ShrincsGolfCandidate.Wct5.Machine.Images
open ShrincsGolfCandidate.Wct5.Machine.Helpers
open ShrincsGolfCandidate.Wct5.Machine.CodebookHelpers
open ShrincsGolfCandidate.Wct5.Machine.VerTree

set_option maxRecDepth 2000

open ShrincsGolfCandidate.Wct5.Machine.GroupedWotsSearch
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def GroupedTrialBound : Prop :=
  ∀ (s : MachineState) (l tree leaf start : Nat) (cur : Node), start % 2 = 0 → start < 2^24 →
    HashState s l tree leaf start cur →
    SimRun verifyImage s (Scheme.searchLoop (fun c => wireHWots l tree leaf c cur) (decodeWots l) 2 start)
      (160*2) (fun t value c => c.cycles ≤ 420*2 ∧ match value with
        | some (i,d) => Hit s t l tree leaf i cur d
        | none => t.pc = 0x12cc#64 ∧ InputFrame s t)

theorem verHt_loop_fast_of_trial (search : GroupedTrialBound) (s₀ : MachineState) (p : ParsedSig)
    (hsig₀ : ∀ k : Fin TOTAL_NODES, SigNodeAt s₀ k.val (p.nodes k))
    (hctr₀ : ∀ (l : Fin D_LAYERS) (b : Nat), b < 3 →
      s₀.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l.val + b)) =
        (p.ctrsHt l).extractLsb' (8 * b) 8)
    (hbase : ∀ l : Fin D_LAYERS, (p.ctrsHt l).toNat % 2 = 0) :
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
      SimRun verifyImage s (GroupedFast.verifyHtFast p.nodes p.ctrsHt rem remPos curRoot) (14000 * rem)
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
              t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit topRoot)) := by
  have hsubH0 : CodeAt verifyImage VR_PC_ver_ht_loop vrBlkHtH0 := by
    simpa [vrBlkHtH0, VR_PC_ver_ht_loop] using CodeAt.sub codeAt_verifyTop 115 3 (by rw [verifyTopCode_len]; decide)
  have hsubH1 : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 118)) vrBlkHtH1 :=
    CodeAt.sub codeAt_verifyTop 118 1 (by rw [verifyTopCode_len]; decide)
  have hsubAddr : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 119)) vrBlkHtAddr :=
    CodeAt.sub codeAt_verifyTop 119 10 (by rw [verifyTopCode_len]; decide)
  have hsubHdr : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 132)) vrBlkHtHdr :=
    CodeAt.sub codeAt_verifyTop 132 13 (by rw [verifyTopCode_len]; decide)
  have hsubBuf : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 145)) vrBlkHtBuf :=
    CodeAt.sub codeAt_verifyTop 145 14 (by rw [verifyTopCode_len]; decide)
  have hsubCP : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 162)) vrBlkHtCallP :=
    CodeAt.sub codeAt_verifyTop 162 2 (by rw [verifyTopCode_len]; decide)
  have hsubPost : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 165)) vrBlkHtPost :=
    CodeAt.sub codeAt_verifyTop 165 7 (by rw [verifyTopCode_len]; decide)
  have hlbu0_code : verifyTopCode[129]? = some 0x0002c303#32 := rfl
  have hlbu1_code : verifyTopCode[130]? = some 0x0012c383#32 := rfl
  have hlbu2_code : verifyTopCode[131]? = some 0x0022ce03#32 := rfl
  have hecall_code : verifyTopCode[159]? = some 0x00000073#32 := rfl
  have hjal_dw_code : verifyTopCode[160]? = some 0x6d0000ef#32 := rfl
  have hjal_vt_code : verifyTopCode[164]? = some 0x75c000ef#32 := rfl
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rem' ih =>
    intro l remPos curRoot s _ hlrem hremPos hpc hsp hs21 hs22 hs23 hs24 hs25 hs26 hinp
    have hllt : l < D_LAYERS := by unfold D_LAYERS at *; omega
    have hl_eq : D_LAYERS - (rem' + 1) = l := by omega
    set hl := htHeight l
    have hhl_rng : hl = 8 ∨ hl = 9 := by unfold hl htHeight; split_ifs <;> simp
    have hhl_mod64 : (BitVec.ofNat 64 hl).toNat % 64 = hl := by
      rw [bv_ofNat_toNat_small (by omega)]; omega
    -- 1. Set s3 = hl (3 or 4 steps)
    have hstH0 : Steps verifyImage s 3 3 _ := symRun_reloc vrSymHtH0 vrIndepHtH0 hsubH0 s hpc trivial
    set s1 := vrSymHtH0.res.st.toState s (vrSymHtH0.res.pc.eval s + (VR_PC_ver_ht_loop - 0x1000#64))
    have hregs1 : RegsPreserved [.x5, .x19] s s1 := SymState.regsPreserved vrPresHtH0 s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilHtH0 s _
    have hslt2 : BitVec.slt (BitVec.ofNat 64 l) 3#64 = decide (l < 3) :=
      bv_ofNat_slt_small (by unfold D_LAYERS at hllt; omega) (by decide)
    have hStepH : ∃ (kH : Nat) (s2 : MachineState),
        kH ≤ 1 ∧ Steps verifyImage s1 kH kH s2 ∧
        s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 119) ∧
        s2.getReg .x19 = BitVec.ofNat 64 hl ∧
        RegsPreserved [.x5, .x19] s s2 ∧
        (∀ a, s2.getMem a = s.getMem a) := by
      by_cases hl2 : l < 3
      · have hhl9 : hl = 9 := by simp [hl, htHeight, hl2]
        have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 118) := by
          simp only [s1, SymState.toState_pc, vrSymHtH0.res, E.eval, CmpOp.eval, hs22, hslt2, hl2,
            decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc0 VR_PC_ver_ht_loop 0xc#64
        have hstH1 : Steps verifyImage s1 1 1 _ := symRun_reloc vrSymHtH1 vrIndepHtH1 hsubH1 s1 hpc1 trivial
        set s2 := vrSymHtH1.res.st.toState s1
          (vrSymHtH1.res.pc.eval s1 + (0x1000#64 + BitVec.ofNat 64 (4 * 118) - 0x1000#64))
        refine ⟨1, s2, le_rfl, hstH1, ?_, ?_,
          hregs1.trans (SymState.regsPreserved vrPresHtH1 s1 _) (fun _ h => h) (by decide),
          fun a => (SymState.memEq_of_nil vrMemNilHtH1 s1 _ a).trans (hmem1 a)⟩
        · simp only [s2, SymState.toState_pc, vrSymHtH1.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 118)) 4#64
        · rw [hhl9]; simp [s2, vrSymHtH1.res, RegFile.get, E.eval]
      · have hhl8 : hl = 8 := by simp [hl, htHeight, hl2]
        have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 119) := by
          simp only [s1, SymState.toState_pc, vrSymHtH0.res, E.eval, CmpOp.eval, hs22, hslt2, hl2,
            decide_false, Bool.not_false, ↓reduceIte]
          exact bv_reloc_pc0 VR_PC_ver_ht_loop 0x10#64
        refine ⟨0, s1, by omega, Steps.refl _, hpc1, ?_, hregs1, hmem1⟩
        rw [hhl8]; simp [s1, vrSymHtH0.res, RegFile.get, E.eval]
    obtain ⟨kH, s2, hkH, hstH1, hpc2, hs2_19, hregs_s_s2, hmem2⟩ := hStepH
    -- 2. vrBlkHtAddr (10 steps): s4 = leaf, s2 = tree, x5 = 0xDAE + 3*l
    have hstAddr : Steps verifyImage s2 10 10 _ := symRun_reloc vrSymHtAddr vrIndepHtAddr hsubAddr s2 hpc2 trivial
    set s3 := vrSymHtAddr.res.st.toState s2
      (vrSymHtAddr.res.pc.eval s2 + (0x1000#64 + BitVec.ofNat 64 (4 * 119) - 0x1000#64))
    have hregs3 : RegsPreserved [.x5, .x6, .x18, .x20] s2 s3 := SymState.regsPreserved vrPresHtAddr s2 _
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil vrMemNilHtAddr s2 _ a).trans (hmem2 a)
    have hpc3 : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 129) := by
      simp only [s3, SymState.toState_pc, vrSymHtAddr.res, E.eval]
      exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 119)) 0x28#64
    set leaf := remPos % 2 ^ hl
    set tree := remPos / 2 ^ hl
    have hs2_22 : s2.getReg .x22 = BitVec.ofNat 64 l := by rw [hregs_s_s2 .x22 (by decide), hs22]
    have hs2_26 : s2.getReg .x26 = BitVec.ofNat 64 remPos := by rw [hregs_s_s2 .x26 (by decide), hs26]
    have hs3_s4 : s3.getReg .x20 = BitVec.ofNat 64 leaf := by
      simp only [s3, SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval,
        hs2_19, hs2_26, hhl_mod64]
      exact bv_and_two_pow_sub_one hremPos (by omega)
    have hs3_s2 : s3.getReg .x18 = BitVec.ofNat 64 tree := by
      simp only [s3, SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval,
        hs2_19, hs2_26, hhl_mod64]
      exact bv_ofNat_shr (lt_trans hremPos (by decide))
    have hs3_x5 : s3.getReg .x5 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l) := by
      have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
      simp only [s3, SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval,
        hs2_22, hsh1]
      rw [bv_ofNat_shl, bv_ofNat_add, show (0xdae#64 : Word) = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT) by decide,
          bv_ofNat_add]
      congr 1; omega
    -- 3. Three LBU steps for 3-byte ctrL
    set lFin : Fin D_LAYERS := ⟨l, hllt⟩
    have ha0 : s3.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 0) := by
      rw [hs3_x5]; simp [signExtend12]
    have ha1 : s3.getReg .x5 + signExtend12 1#12 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 1) := by
      rw [hs3_x5, show signExtend12 1#12 = BitVec.ofNat 64 1 by decide, bv_ofNat_add]
    have ha2 : s3.getReg .x5 + signExtend12 2#12 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 2) := by
      rw [hs3_x5, show signExtend12 2#12 = BitVec.ofNat 64 2 by decide, bv_ofNat_add]
    have hval_b : ∀ b < 3, accessValid (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + b)) 1 = true := fun b hb =>
      accessValid_of_nat _ 1
        (by rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_CTR_HT, D_LAYERS] at hllt ⊢; omega)]
            simp [LAYOUT_SIG, OFF_CTR_HT, MEMORY_BYTES, D_LAYERS] at hllt ⊢; omega) (by omega)
    have hflbu0 : fetch verifyImage s3 = some (.base (.LBU .x6 .x5 0#12)) := by
      rw [top_fetch_eq 129 _ hlbu0_code s3 hpc3, decode_lbu_x6_x5_0]
    have hstLbu0 := Steps.of_lbu hflbu0 (by rw [ha0]; exact hval_b 0 (by decide))
    set s4 := (s3.setReg .x6 ((s3.getByte (s3.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s3.pc + 4#64)
    have hpc4 : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 130) := by
      change s3.pc + 4#64 = _; rw [hpc3, BitVec.add_assoc]; rfl
    have hs4_x5 : s4.getReg .x5 = s3.getReg .x5 := by
      dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    have hflbu1 : fetch verifyImage s4 = some (.base (.LBU .x7 .x5 1#12)) := by
      rw [top_fetch_eq 130 _ hlbu1_code s4 hpc4, decode_lbu_x7_x5_1]
    have hstLbu1 := Steps.of_lbu hflbu1 (by rw [hs4_x5, ha1]; exact hval_b 1 (by decide))
    set s5 := (s4.setReg .x7 ((s4.getByte (s4.getReg .x5 + signExtend12 1#12)).zeroExtend 64)).setPC (s4.pc + 4#64)
    have hpc5 : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 131) := by
      change s4.pc + 4#64 = _; rw [hpc4, BitVec.add_assoc]; rfl
    have hs5_x5 : s5.getReg .x5 = s3.getReg .x5 := by
      dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs4_x5]
    have hflbu2 : fetch verifyImage s5 = some (.base (.LBU .x28 .x5 2#12)) := by
      rw [top_fetch_eq 131 _ hlbu2_code s5 hpc5, decode_lbu_x28_x5_2]
    have hstLbu2 := Steps.of_lbu hflbu2 (by rw [hs5_x5, ha2]; exact hval_b 2 (by decide))
    set s6 := (s5.setReg .x28 ((s5.getByte (s5.getReg .x5 + signExtend12 2#12)).zeroExtend 64)).setPC (s5.pc + 4#64)
    have hpc6 : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 132) := by
      change s5.pc + 4#64 = _; rw [hpc5, BitVec.add_assoc]; rfl
    have hmem6 : ∀ a, s6.getMem a = s.getMem a := fun a => by
      dsimp only [s6, s5, s4]
      simp only [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3 a]
    have hbyte_ctr : ∀ b < 3, s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + b)) =
        (p.ctrsHt lFin).extractLsb' (8 * b) 8 := fun b hb => by
      rw [hinp.getByte _ (by rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_CTR_HT, D_LAYERS] at hllt ⊢; omega)]
                             simp [LAYOUT_SIG, OFF_CTR_HT, D_LAYERS] at hllt ⊢; omega)]
      exact hctr₀ lFin b hb
    have hs6_x6 : s6.getReg .x6 = ((p.ctrsHt lFin).extractLsb' 0 8).zeroExtend 64 := by
      dsimp only [s6, s5, s4]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), ha0]
      have hg : s3.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 0)) =
          s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 0)) := by
        unfold MachineState.getByte; rw [hmem3]
      rw [hg, hbyte_ctr 0 (by decide)]
    have hs6_x7 : s6.getReg .x7 = ((p.ctrsHt lFin).extractLsb' 8 8).zeroExtend 64 := by
      dsimp only [s6, s5]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs4_x5, ha1]
      have hg : s4.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 1)) =
          s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 1)) := by
        unfold MachineState.getByte; dsimp only [s4]
        rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3]
      rw [hg, hbyte_ctr 1 (by decide)]
    have hs6_x28 : s6.getReg .x28 = ((p.ctrsHt lFin).extractLsb' 16 8).zeroExtend 64 := by
      dsimp only [s6]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs5_x5, ha2]
      have hg : s5.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 2)) =
          s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 2)) := by
        unfold MachineState.getByte; dsimp only [s5, s4]
        simp only [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3]
      rw [hg, hbyte_ctr 2 (by decide)]
    have hregs_s3_s6 : RegsPreserved [.x6, .x7, .x28] s3 s6 := by
      have r4 : RegsPreserved [.x6] s3 s4 :=
        (setReg_regsPreserved (by decide) s3 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have r5 : RegsPreserved [.x7] s4 s5 :=
        (setReg_regsPreserved (by decide) s4 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have r6 : RegsPreserved [.x28] s5 s6 :=
        (setReg_regsPreserved (by decide) s5 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have r45 : RegsPreserved [.x6, .x7] s3 s5 := r4.trans r5 (by decide) (by decide)
      exact r45.trans r6 (by decide) (by decide)
    have hregs_s_s6 : RegsPreserved [.x5, .x6, .x7, .x18, .x19, .x20, .x28] s s6 := by
      have r23 : RegsPreserved [.x5, .x6, .x18, .x19, .x20] s s3 := hregs_s_s2.trans hregs3 (by decide) (by decide)
      exact r23.trans hregs_s3_s6 (by decide) (by decide)
    -- 4. vrBlkHtHdr (13 steps) + vrBlkHtBuf (14 steps)
    have hstHdr : Steps verifyImage s6 13 13 _ := symRun_reloc vrSymHtHdr vrIndepHtHdr hsubHdr s6 hpc6 trivial
    set s7 := vrSymHtHdr.res.st.toState s6
      (vrSymHtHdr.res.pc.eval s6 + (0x1000#64 + BitVec.ofNat 64 (4 * 132) - 0x1000#64))
    have hregs7 : RegsPreserved [.x5, .x6, .x7, .x28] s6 s7 := SymState.regsPreserved vrPresHtHdr s6 _
    have hmem7 : ∀ a, s7.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil vrMemNilHtHdr s6 _ a).trans (hmem6 a)
    have hpc7 : s7.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 145) := by
      simp only [s7, SymState.toState_pc, vrSymHtHdr.res, E.eval]
      exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 132)) 0x34#64
    have hs7_x5 : s7.getReg .x5 = BitVec.ofNat 64 (
        TAG_H_WOTS + (l % 16) * 2 ^ 8 + (leaf % 4096) * 2 ^ 12 +
        ((p.ctrsHt lFin).toNat % 2 ^ 24) * 2 ^ 24 + nodeHiBit curRoot * 2 ^ 48) := by
      have hsh8 : (8#64 : Word).toNat % 64 = 8 := rfl
      have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
      have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
      have hsh24 : (24#64 : Word).toNat % 64 = 24 := rfl
      have hsh48 : (48#64 : Word).toNat % 64 = 48 := rfl
      have hs6_22 : s6.getReg .x22 = BitVec.ofNat 64 l := by rw [hregs_s_s6 .x22 (by decide), hs22]
      have hs6_20 : s6.getReg .x20 = BitVec.ofNat 64 leaf := by rw [hregs_s3_s6 .x20 (by decide), hs3_s4]
      have hs6_25 : s6.getReg .x25 = BitVec.ofNat 64 (nodeHiBit curRoot) := by rw [hregs_s_s6 .x25 (by decide), hs25]
      simp only [s7, SymState.toState_getReg, vrSymHtHdr.res, RegFile.get, E.eval, BinOp.eval,
        hs6_x6, hs6_x7, hs6_x28, hs6_22, hs6_20, hs6_25, hsh8, hsh12, hsh16, hsh24, hsh48]
      rw [bv_combine_u24 (p.ctrsHt lFin)]
      have hleaf_lt : leaf < 4096 := by
        have h1 : remPos % 2 ^ hl < 2 ^ hl := Nat.mod_lt _ (Nat.two_pow_pos hl)
        dsimp only [leaf]
        rcases hhl_rng with h | h <;> (rw [h] at h1 ⊢; omega)
      exact pack_wireHWots_w0 l leaf (p.ctrsHt lFin).toNat curRoot
        (by unfold D_LAYERS at hllt; omega) hleaf_lt (p.ctrsHt lFin).isLt
    have hstBuf : Steps verifyImage s7 14 14 _ := symRun_reloc vrSymHtBuf vrIndepHtBuf hsubBuf s7 hpc7 trivial
    set s8 := vrSymHtBuf.res.st.toState s7
      (vrSymHtBuf.res.pc.eval s7 + (0x1000#64 + BitVec.ofNat 64 (4 * 145) - 0x1000#64))
    have hregs8 : RegsPreserved [.x5, .x6, .x10, .x11, .x12] s7 s8 := SymState.regsPreserved vrPresHtBuf s7 _
    have hpc8 : s8.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 159) := by
      simp only [s8, SymState.toState_pc, vrSymHtBuf.res, E.eval]
      exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 145)) 0x38#64
    have hregs_s_s8 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x18, .x19, .x20, .x28] s s8 := by
      have r67 : RegsPreserved [.x5, .x6, .x7, .x18, .x19, .x20, .x28] s s7 :=
        hregs_s_s6.trans hregs7 (by decide) (by decide)
      exact r67.trans hregs8 (by decide) (by decide)
    have hs7_18 : s7.getReg .x18 = BitVec.ofNat 64 tree := by
      rw [hregs7 .x18 (by decide), hregs_s3_s6 .x18 (by decide), hs3_s2]
    have hs7_23 : s7.getReg .x23 = nodeLo0 curRoot := by
      rw [hregs7 .x23 (by decide), hregs_s_s6 .x23 (by decide), hs23]
    have hs7_24 : s7.getReg .x24 = nodeLo1 curRoot := by
      rw [hregs7 .x24 (by decide), hregs_s_s6 .x24 (by decide), hs24]
    have hs8_x5 : s8.getReg .x5 = 0#64 := by simp [s8, vrSymHtBuf.res, RegFile.get, E.eval]
    have hs8_x10 : s8.getReg .x10 = ADDR_HBUF := by simp [s8, vrSymHtBuf.res, RegFile.get, E.eval, ADDR_HBUF]
    have hs8_x11 : s8.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s8, vrSymHtBuf.res, RegFile.get, E.eval]
    have hs8_x12 : s8.getReg .x12 = ADDR_HOUT := by simp [s8, vrSymHtBuf.res, RegFile.get, E.eval, ADDR_HOUT]
    have hfEcall : fetch verifyImage s8 = some (.base .ECALL) := by
      rw [top_fetch_eq 159 _ hecall_code s8 hpc8, decode_ecall]
    have hvalid : hashArgumentsValid s8 = true :=
      hashArgumentsValid_of s8 ADDR_HBUF ADDR_HOUT 1 hs8_x10 hs8_x11 hs8_x12
        le_rfl (by decide) (by decide) (by decide) (by decide)
    have hquery : hashInput s8 = wireHWots l tree leaf (p.ctrsHt lFin).toNat curRoot := by
      rw [hashInput_eq_mkQuery s8 ADDR_HBUF 1 le_rfl hs8_x10 hs8_x11 (by decide) (by decide)]
      unfold wireHWots
      apply mkQuery_congr; intro j hj
      have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide]
        simp only [s8, SymState.toState_getMem, vrSymHtBuf.res, memEval, Addr.eval, E.eval,
          BitVec.reduceEq, hs7_x5, ↓reduceIte]
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide]
        simp only [s8, SymState.toState_getMem, vrSymHtBuf.res, memEval, Addr.eval, E.eval,
          BitVec.reduceEq, Nat.reduceEqDiff, hs7_18, ↓reduceIte]
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide]
        simp only [s8, SymState.toState_getMem, vrSymHtBuf.res, memEval, Addr.eval, E.eval,
          BitVec.reduceEq, Nat.reduceEqDiff, hs7_23, ↓reduceIte]
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide]
        simp only [s8, SymState.toState_getMem, vrSymHtBuf.res, memEval, Addr.eval, E.eval,
          BitVec.reduceEq, Nat.reduceEqDiff, hs7_24, ↓reduceIte]
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide]
        simp only [s8, SymState.toState_getMem, vrSymHtBuf.res, memEval, Addr.eval, E.eval,
          BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide]
        simp only [s8, SymState.toState_getMem, vrSymHtBuf.res, memEval, Addr.eval, E.eval,
          BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide]
        simp only [s8, SymState.toState_getMem, vrSymHtBuf.res, memEval, Addr.eval, E.eval,
          BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 by decide]
        simp only [s8, SymState.toState_getMem, vrSymHtBuf.res, memEval, Addr.eval, E.eval,
          Nat.reduceEqDiff, ↓reduceIte]; rfl
    have hinp8 : InputsIntact s₀ s8 := by
      intro a ha
      have hne : ∀ k ∈ ([0x1000#64, 0x1008#64, 0x1010#64, 0x1018#64, 0x1020#64, 0x1028#64,
          0x1030#64, 0x1038#64] : List Word), a ≠ k := by
        intro k hk heq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [heq] at ha; simp at ha)
      have hm : s8.getMem a = s7.getMem a := by
        simp only [s8, SymState.toState_getMem, vrSymHtBuf.res, memEval, Addr.eval, E.eval]
        simp [hne 0x1000#64 (by simp), hne 0x1008#64 (by simp), hne 0x1010#64 (by simp),
              hne 0x1018#64 (by simp), hne 0x1020#64 (by simp), hne 0x1028#64 (by simp),
              hne 0x1030#64 (by simp), hne 0x1038#64 (by simp)]
      rw [hm, hmem7 a, hinp a ha]
    have hPreSteps : Steps verifyImage s (3 + kH + 10 + 1 + 1 + 1 + 13 + 14) (3 + kH + 10 + 1 + 1 + 1 + 13 + 14) s8 :=
      Steps.of_eq (((((((hstH0.trans hstH1).trans hstAddr).trans hstLbu0).trans hstLbu1).trans hstLbu2).trans hstHdr).trans hstBuf)
        (by omega) (by omega)

    have hInit : HashState s8 l tree leaf (p.ctrsHt lFin).toNat curRoot :=
      ⟨hpc8,hs8_x5,hs8_x10,hs8_x11,hs8_x12,words_of_query hs8_x10 hs8_x11 hquery,by rw [hregs_s_s8 .x22 (by decide),hs22],hllt⟩
    have hPreSearch := SimRun.steps_then hPreSteps
      (search s8 l tree leaf (p.ctrsHt lFin).toNat curRoot (hbase lFin) (p.ctrsHt lFin).isLt hInit)
    unfold GroupedFast.verifyHtFast
    simp only [hl_eq]
    let Pht2 : MachineState → Option Node → ExecCost → Prop := fun t res c =>
      InputsIntact s₀ t ∧
      c.steps ≤ 12400 + 14000 * rem' ∧
      c.cycles ≤ 86000 + 90000 * rem' ∧
      match res with
      | none => t.pc = VR_PC_ver_fail
      | some topRoot =>
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 172) ∧
          t.getReg .x23 = nodeLo0 topRoot ∧
          t.getReg .x24 = nodeLo1 topRoot ∧
          t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit topRoot)
    refine (SimRun.bind hPreSearch (m₂ := 12400 + 14000 * rem') (P₂ := fun _ _ _ => Pht2)
      (fun s11 found _ ⟨_, ⟨_, post⟩, _, _⟩ _ => by
      cases found with
      | none =>
        obtain ⟨hpc11, hf⟩ := post
        have hi11 : InputsIntact s₀ s11 := fun a ha => (hf a ha).trans (hinp8 a ha)
        refine (SimRun.of_steps_val (none : Option Node) (Steps.refl (image := verifyImage) s11)).conseq
          (m₂ := 12400 + 14000 * rem') (by omega) ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        exact ⟨hi11, by simp, by simp, hpc11⟩
      | some win =>
        obtain ⟨i,vHt⟩ := win
        have hpc11 : s11.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 162) := post.pc
        have hregs_s8_s11 := post.regs
        have hinp11 : InputsIntact s₀ s11 := fun a ha => (post.frame a ha).trans (hinp8 a ha)
        -- vrBlkHtCallP (2 steps) + jal ra, ver_tree_l (1 step)
        have hstCP : Steps verifyImage s11 2 2 _ := symRun_reloc vrSymHtCallP vrIndepHtCallP hsubCP s11 hpc11 trivial
        set s12 := vrSymHtCallP.res.st.toState s11
          (vrSymHtCallP.res.pc.eval s11 + (0x1000#64 + BitVec.ofNat 64 (4 * 162) - 0x1000#64))
        have hregs12 : RegsPreserved [.x8, .x9] s11 s12 := SymState.regsPreserved vrPresHtCallP s11 _
        have hmem12 : ∀ a, s12.getMem a = s11.getMem a := SymState.memEq_of_nil vrMemNilHtCallP s11 _
        have hpc12 : s12.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 164) := by
          simp only [s12, SymState.toState_pc, vrSymHtCallP.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 162)) 8#64
        have hfJalVt : fetch verifyImage s12 = some (.base (.JAL .x1 0x75c#21)) := by
          rw [top_fetch_eq 164 _ hjal_vt_code s12 hpc12, decode_jal_vt2]
        have hstJalVt := Steps.of_jal_ra hfJalVt
        set s13 := (s12.setReg .x1 (s12.pc + 4#64)).setPC (s12.pc + signExtend21 0x75c#21)
        have hpc13 : s13.pc = VR_PC_ver_tree_l := by
          change s12.pc + signExtend21 0x75c#21 = _; rw [hpc12]; decide
        have hs13_ra : s13.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 165) := by
          dsimp only [s13]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc12]; decide
        have hregs_s11_s13 : RegsPreserved [.x1, .x8, .x9] s11 s13 := by
          have r13 : RegsPreserved [.x1] s12 s13 :=
            (setReg_regsPreserved (by decide) s12 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
          exact hregs12.trans r13 (by decide) (by decide)
        have hregs_s8_s13 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x28, .x29, .x30, .x31] s8 s13 :=
          hregs_s8_s11.trans hregs_s11_s13 (by decide) (by decide)
        have hinp13 : InputsIntact s₀ s13 := fun a ha => by
          dsimp only [s13]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem12 a, hinp11 a ha]
        have hPrepSteps : Steps verifyImage s11 3 3 s13 := hstCP.trans hstJalVt
        -- Call verTreeL_spec!
        set vf : Nat → Nat := htVf vHt
        set chains := sliceNodes p.nodes (htSigBase l) (htL l)
        set auth := sliceNodes p.nodes (htSigBase l + htL l) hl
        have hchainsLen : chains.length = leafL false l := by simp [chains, sliceNodes, leafL]
        have hauthLen : auth.length = hl := by simp [auth, sliceNodes]
        have hvalidW : wotsValid l vHt := post.valid
        have hsumV : (∑ i ∈ Finset.range (leafL false l), vf i) = htV l := by
          simpa [leafL, vf] using htVf_sum hvalidW
        have hleaf_lt : leaf < 4096 := by
          have h1 : remPos % 2 ^ hl < 2 ^ hl := Nat.mod_lt _ (Nat.two_pow_pos hl)
          dsimp only [leaf]
          rcases hhl_rng with h | h <;> (rw [h] at h1 ⊢; omega)
        have hsigBound : htSigBase l + leafL false l + hl ≤ TOTAL_NODES := by
          simpa [leafL] using htSigBase_bound l hllt
        have hvt := verTreeL_spec l tree hl leaf (htSigBase l) vf chains auth
          (by unfold D_LAYERS at hllt; omega) (by omega) (by omega) hleaf_lt
          hchainsLen hauthLen hsigBound
          (fun ci hci => by
            simp only [leafL] at hci ⊢
            simpa [vf, leafMaxStep] using htVf_le hvalidW ci hci)
          s13 hpc13
          (by dsimp only [s13]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
              simp [s12, vrSymHtCallP.res, RegFile.get, E.eval])
          (by dsimp only [s13]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
              simp [s12, vrSymHtCallP.res, RegFile.get, E.eval, hregs_s8_s11 .x22 (by decide),
                hregs_s_s8 .x22 (by decide), hs22])
          (by rw [hregs_s8_s13 .x18 (by decide), hregs8 .x18 (by decide), hs7_18])
          (by rw [hregs_s8_s13 .x19 (by decide), hregs8 .x19 (by decide), hregs7 .x19 (by decide),
                  hregs_s3_s6 .x19 (by decide), hregs3 .x19 (by decide), hs2_19])
          (by rw [hregs_s8_s13 .x20 (by decide), hregs8 .x20 (by decide), hregs7 .x20 (by decide),
                  hregs_s3_s6 .x20 (by decide), hs3_s4])
          (by rw [hregs_s8_s13 .x21 (by decide), hregs_s_s8 .x21 (by decide), hs21])
          (by rw [hregs_s8_s13 .x2 (by decide), hregs_s_s8 .x2 (by decide), hsp]; exact sp_init_al)
          (by rw [hregs_s8_s13 .x2 (by decide), hregs_s_s8 .x2 (by decide), hsp]; exact sp_init_lo)
          (by rw [hregs_s8_s13 .x2 (by decide), hregs_s_s8 .x2 (by decide), hsp]; exact sp_init_hi)
          (fun ci hci => by
            simp only [leafL, Bool.false_eq_true, ↓reduceIte] at hci
            have hci21 : ci < 21 := by unfold htL at hci; split_ifs at hci <;> omega
            have hgb : s13.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s11.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
              unfold MachineState.getByte; dsimp only [s13]
              rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem12]
            rw [hgb, post.values ⟨ci, hci21⟩ hci]; simp [vf, htVf, hci21])
          (fun i hi => by
            have hilt : i < htL l := by
              rw [hchainsLen] at hi
              simpa [leafL, Bool.false_eq_true, ↓reduceIte] using hi
            have hklt : htSigBase l + i < TOTAL_NODES := by
              have := htSigBase_bound l hllt; omega
            convert hinp13.sigNodeAt hklt (hsig₀ ⟨htSigBase l + i, hklt⟩) using 1
            simp [chains, sliceNodes, hklt])
          (fun i hi => by
            have hilt : i < hl := by omega
            have hklt : htSigBase l + htL l + i < TOTAL_NODES := by
              have := htSigBase_bound l hllt; omega
            rw [hchainsLen]
            simp only [leafL, Bool.false_eq_true, ↓reduceIte]
            convert hinp13.sigNodeAt hklt (hsig₀ ⟨htSigBase l + htL l + i, hklt⟩) using 1
            simp [auth, sliceNodes, hklt])
        have hVtRun := SimRun.steps_then hPrepSteps hvt
        let PhtTail : MachineState → Option Node → ExecCost → Prop := fun t res c =>
          InputsIntact s₀ t ∧
          c.steps ≤ 7 + 14000 * rem' ∧
          c.cycles ≤ 7 + 90000 * rem' ∧
          match res with
          | none => t.pc = VR_PC_ver_fail
          | some topRoot =>
              t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 172) ∧
              t.getReg .x23 = nodeLo0 topRoot ∧
              t.getReg .x24 = nodeLo1 topRoot ∧
              t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit topRoot)
        refine (SimRun.bind hVtRun (m₂ := 7 + 14000 * rem') (P₂ := fun _ _ _ => PhtTail)
          (fun s14 nextRoot cVt ⟨cV,
            ⟨hpc14, hs14_14, hs14_15, hs14_16, hs14_21, hregs14, hmem14, hstV, hcyV, _, _⟩, _, _⟩ _ => by
          have hpc14' : s14.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 165) := by
            rw [hpc14, hs13_ra]; decide
          have hs13_sp : s13.getReg .x2 = SP_INIT := by
            rw [hregs_s8_s13 .x2 (by decide), hregs_s_s8 .x2 (by decide), hsp]
          rw [hs13_sp] at hmem14
          have hinp14 : InputsIntact s₀ s14 :=
            hinp13.of_memEqOutside hmem14 (fun rng hrng => by
              simp only [verTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl | rfl | rfl <;> ((try rw [sp_init_toNat]); decide))
          -- vrBlkHtPost (7 steps)
          have hstPost : Steps verifyImage s14 7 7 _ :=
            symRun_reloc vrSymHtPost vrIndepHtPost hsubPost s14 hpc14' trivial
          set s15 := vrSymHtPost.res.st.toState s14
            (vrSymHtPost.res.pc.eval s14 + (0x1000#64 + BitVec.ofNat 64 (4 * 165) - 0x1000#64))
          have hregs15 : RegsPreserved [.x5, .x22, .x23, .x24, .x25, .x26] s14 s15 :=
            SymState.regsPreserved vrPresHtPost s14 _
          have hmem15 : ∀ a, s15.getMem a = s14.getMem a := SymState.memEq_of_nil vrMemNilHtPost s14 _
          have hinp15 : InputsIntact s₀ s15 := fun a ha => (hmem15 a).trans (hinp14 a ha)
          have hs14_22 : s14.getReg .x22 = BitVec.ofNat 64 l := by
            rw [hregs14 .x22 (by decide), hregs_s8_s13 .x22 (by decide), hregs_s_s8 .x22 (by decide), hs22]
          have hs14_18 : s14.getReg .x18 = BitVec.ofNat 64 tree := by
            rw [hregs14 .x18 (by decide), hregs_s8_s13 .x18 (by decide), hregs8 .x18 (by decide), hs7_18]
          have hs15_23 : s15.getReg .x23 = nodeLo0 nextRoot := by
            simp [s15, vrSymHtPost.res, RegFile.get, E.eval, hs14_14]
          have hs15_24 : s15.getReg .x24 = nodeLo1 nextRoot := by
            simp [s15, vrSymHtPost.res, RegFile.get, E.eval, hs14_15]
          have hs15_25 : s15.getReg .x25 = BitVec.ofNat 64 (nodeHiBit nextRoot) := by
            simp [s15, vrSymHtPost.res, RegFile.get, E.eval, hs14_16]
          have hslt : BitVec.slt (BitVec.ofNat 64 l + 1#64) 5#64 = decide (l + 1 < 5) := by
            rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add,
                show (5#64 : Word) = BitVec.ofNat 64 5 by rfl]
            exact bv_ofNat_slt_small (by unfold D_LAYERS at hllt; omega) (by decide)
          cases rem' with
          | zero =>
            have hl5 : l + 1 = 5 := by unfold D_LAYERS at hlrem; omega
            have hpc15 : s15.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 172) := by
              simp only [s15, SymState.toState_pc, vrSymHtPost.res, E.eval, CmpOp.eval, BinOp.eval,
                hs14_22, hslt, hl5, show ¬ (5 < 5) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 165)) 0x1c#64
            unfold GroupedFast.verifyHtFast
            refine (SimRun.of_steps_val (some nextRoot) hstPost).conseq (m₂ := 7 + 14000 * 0) (by omega) ?_
            rintro t res c ⟨rfl, rfl, rfl⟩ _
            exact ⟨hinp15, by simp, by simp, hpc15, hs15_23, hs15_24, hs15_25⟩
          | succ rem'' =>
            have hlt5 : l + 1 < 5 := by unfold D_LAYERS at hlrem; omega
            have hpc15 : s15.pc = VR_PC_ver_ht_loop := by
              simp only [s15, SymState.toState_pc, vrSymHtPost.res, E.eval, CmpOp.eval, BinOp.eval,
                hs14_22, hslt, hlt5, decide_true, ↓reduceIte, VR_PC_ver_ht_loop]
              decide
            have htree_lt : tree < 2 ^ 43 := lt_of_le_of_lt (Nat.div_le_self remPos _) hremPos
            have hrec := ih (l + 1) tree nextRoot s15 (by omega) (by omega) htree_lt hpc15
              (by rw [hregs15 .x2 (by decide), hregs14 .x2 (by decide), hs13_sp])
              (by rw [hregs15 .x21 (by decide), hs14_21]
                  simp only [leafL, Bool.false_eq_true, ↓reduceIte]
                  change BitVec.ofNat 64 (htSigBase l + htL l + htHeight l) = BitVec.ofNat 64 (htSigBase (l + 1))
                  rw [htSigBase_step l hllt])
              (by simp only [s15, SymState.toState_getReg, vrSymHtPost.res, RegFile.get, E.eval, BinOp.eval,
                    hs14_22, bv_ofNat_add])
              hs15_23 hs15_24 hs15_25
              (by simp [s15, vrSymHtPost.res, RegFile.get, E.eval, hs14_18])
              hinp15
            refine (SimRun.steps_then hstPost hrec).conseq (m₂ := 7 + 14000 * (rem'' + 1)) le_rfl ?_
            rintro t res c ⟨c', ⟨htinp, hst', hcy', hmatch⟩, _, rfl⟩ _
            exact ⟨htinp, by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, hmatch⟩)).conseq
          (m₂ := 12400 + 14000 * rem') (by
            have hV_le : htV l ≤ 508 := by unfold htV; split_ifs <;> omega
            rw [hsumV]; unfold verTreeMaxSteps; simp only [Bool.false_eq_true, ↓reduceIte]
            rcases hhl_rng with h | h <;> (rw [h]; omega)) ?_
        rintro t res c ⟨s14, nextRoot, cVt, cTail, ⟨cV, ⟨_, _, _, _, _, _, _, hstV, hcyV, _, _⟩, _, rfl⟩, _,
          ⟨htinp, hstT, hcyT, hmatch⟩, _, rfl⟩ _
        have hV_le : htV l ≤ 508 := by unfold htV; split_ifs <;> omega
        rw [hsumV] at hstV hcyV
        unfold verTreeMaxSteps at hstV
        unfold verTreeMaxCycles at hcyV
        simp only [Bool.false_eq_true, ↓reduceIte] at hstV hcyV
        refine ⟨htinp, ?_, ?_, hmatch⟩
        · simp only [ExecCost.add] at *; rcases hhl_rng with h | h <;> (rw [h] at hstV; omega)
        · simp only [ExecCost.add] at *; rcases hhl_rng with h | h <;> (rw [h] at hcyV; omega))).conseq
      (m₂ := 14000 * (rem' + 1)) (by omega) ?_
    rintro t res cost ⟨s11, found, c1, c2, ⟨cS, ⟨hcS, _⟩, hsS, rfl⟩, _,
      ⟨htinp, hst2, hcy2, hmatch⟩, _, rfl⟩ _
    refine ⟨htinp, ?_, ?_, hmatch⟩
    · simp only [ExecCost.add] at *; omega
    · simp only [ExecCost.add] at *; omega

theorem verHt_loop_fast (s₀ : MachineState) (p : ParsedSig)
    (hsig₀ : ∀ k : Fin TOTAL_NODES, SigNodeAt s₀ k.val (p.nodes k))
    (hctr₀ : ∀ (l : Fin D_LAYERS) (b : Nat), b < 3 →
      s₀.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l.val + b)) =
        (p.ctrsHt l).extractLsb' (8 * b) 8)
    (hbase : ∀ l : Fin D_LAYERS, (p.ctrsHt l).toNat % 2 = 0) :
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
      SimRun verifyImage s (GroupedFast.verifyHtFast p.nodes p.ctrsHt rem remPos curRoot) (14000 * rem)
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
              t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit topRoot)) :=
  verHt_loop_fast_of_trial GroupedWotsTrial.search s₀ p hsig₀ hctr₀ hbase

end ShrincsGolfCandidate.Wct5.Machine.VerifyProof
