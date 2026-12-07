import ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignMid
import ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR0
import ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignMerkle

/-!
# `M167_2832` BGS-CC FTS Signing Proof (`BgsSignProof.lean`)

Top-level theorem `bgsSign_spec` (`SG_PC_bgs_sign`, `0..177`) matching `Scheme.bgsSignFtsM skSeed gd`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.BgsSignProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.BgsBuildOwnerProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignMid
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR0
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignMerkle

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private def bsMkInitBlk : List (BitVec 32) := (CODE_bgs_sign.drop 88).take 6
shrincs_block bsMkInitSym := symRun {} bsMkInitBlk 0x1000#64 12
private theorem bsIndepMkInit : allPcIndep bsMkInitBlk = true := rfl
private theorem bsPresMkInit  : regFilePreserved [.x5, .x20, .x21, .x22, .x24] bsMkInitSym.res.st.regs = true := rfl
private theorem bsMemMkInit   : bsMkInitSym.res.st.mem = [] := rfl

/-- Full specification of `bgs_sign` (`SG_PC_bgs_sign`): matches `Scheme.bgsSignFtsM skSeed gd`. -/
theorem bgsSign_spec {image : Image} (hc : BgsSignCode image)
    (skSeed : BitVec 128) (gd : GoodDigest) (carry sp : Word)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0xf0200 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_sign)
    (hro : RodataAt s) (hsk : SkSeedInMem s skSeed) (hdm : DecodedHMsgAt s gd carry)
    (hsp : s.getReg .x2 = sp) :
    SimRun image s (bgsSignFtsM skSeed gd) 26060000
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        RegsPreserved callerClob s t ∧
        t.getReg .x2 = sp ∧
        t.getReg .x10 = nodeLo0 res.1.1 ∧
        t.getReg .x11 = nodeLo1 res.1.1 ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res.1.1) ∧
        t.getReg .x13 = nodeLo0 res.1.2 ∧
        t.getReg .x14 = nodeLo1 res.1.2 ∧
        t.getReg .x15 = BitVec.ofNat 64 (nodeHiBit res.1.2) ∧
        NodeAt t ADDR_NARR res.2.1 ∧
        NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 5)) 46 res.2.2.1 ∧
        NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 134)) 4 res.2.2.2 ∧
        MemEqOutside (bgsSignRange sp) s t ∧
        c.steps ≤ 26060000 ∧
        c.cycles ≤ 117000000) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfff720 := rfl
  have hpos : gd.posNat < 2 ^ 40 := by have := htPosToNat_lt gd.htPos; dsimp only [GoodDigest.posNat]; omega
  set base := SG_PC_bgs_sign
  set sp' := sp + 0xffffffffffffffb0#64
  have hsp'_n : sp'.toNat = sp.toNat - 80 := by
    have h := sp80_neg_off_toNat sp 0xffffffffffffffb0#64 0 hspLo rfl (by decide)
    dsimp only [sp']; omega
  have hsp'8 : sp'.toNat % 8 = 0 := by omega
  have hsp'Lo : 0xf0100 ≤ sp'.toNat := by omega
  have hsp'Hi : sp'.toNat ≤ RODATA_LO := by omega
  obtain ⟨s1, hstP, hs1pc, hs1pr, hs1_sp, hs1_8, hs1_9, hs1_fr, hs1m⟩ :=
    bs_prologue hc sp hsp8 hspLo hspHi s hpc hsp
  have hs1ro : RodataAt s1 := hro.of_memEqOutside hs1m (fun r hr => by simp at hr; subst hr; omega)
  have hs1sk : SkSeedInMem s1 skSeed := hsk.of_memEqOutside hs1m
    (fun r hr => by simp at hr; subst hr; left; omega) (fun r hr => by simp at hr; subst hr; left; omega)
  have hs1dm : DecodedHMsgAt s1 gd carry := hdm.of_memEqOutside hs1m (fun r hr => by simp at hr; subst hr; right; omega)
  have hr11 := SimRun.steps_then hstP (bs_r11_spec hc skSeed gd carry sp' hsp'8 hsp'Lo hsp'Hi s1 hs1pc hs1sk hs1ro hs1dm hs1_sp hs1_8)
  have hw_p : ∀ r ∈ [(sp.toNat - 80, sp.toNat)], ∃ r' ∈ bgsSignRange sp, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2 := by
    intro r hr; simp at hr; subst hr; unfold bgsSignRange
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))), by omega, le_rfl⟩
  have hw_r11 : ∀ r ∈ bsRoundFullRange sp' ADDR_BGS_ROWA 11, ∃ r' ∈ bgsSignRange sp, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2 := by
    intro r hr; unfold bsRoundFullRange bsRoundRange at hr; simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
    unfold bgsSignRange; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩
    · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), le_rfl, le_rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), by omega, le_rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))), by decide, by decide⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))), by omega, le_rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))), by omega, by omega⟩
  have hw_mid : ∀ r ∈ bsMidRange sp' 10, ∃ r' ∈ bgsSignRange sp, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2 := by
    intro r hr; unfold bsMidRange at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    unfold bgsSignRange; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), by omega, by omega⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))), le_rfl, by omega⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))), by omega, le_rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))), by omega, by omega⟩
  have hw_r0 : ∀ r ∈ bsRoundFullRange sp' ADDR_BGS_TOP 0, ∃ r' ∈ bgsSignRange sp, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2 := by
    intro r hr; unfold bsRoundFullRange bsRoundRange at hr; simp only [show ¬(0 = 11) by decide, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
    unfold bgsSignRange; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩
    · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), by omega, by omega⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))), by decide, by decide⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))), by omega, le_rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))), by omega, by omega⟩
  unfold bgsSignFtsM
  have h1 := hr11.bind
    (ideal₂ := fun r11 =>
      bgsBuildMiddleRoundsM skSeed gd 10 r11.1 r11.2.2 >>= fun rMid =>
      bgsBuildRoundOwnersM skSeed gd.posNat 0 16 gd.uInit.val (gd.leaf 0) rMid.1 (gd.roundDigits 0) 16 [] none [] >>= fun r0 =>
      bgsMerkleReduceM gd.posNat (BGS_U_LOG - 1) 0 gd.uInit.val r0.1 [] >>= fun rM =>
        let topSib := rM.1.getD ((gd.uInit.val / 2 ^ (BGS_U_LOG - 1)) ^^^ 1) 0
        pure ((rM.1.getD 0 0, rM.1.getD 1 0), r11.2.1.getD 0, r0.2.2 ++ rMid.2, rM.2 ++ [topSib]))
    (m₂ := 24615010 + (180200 + (7 + 3 * 520 + 28)))
    (P₂ := fun _ _ _ t res c2 =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s t ∧ t.getReg .x2 = sp ∧
      t.getReg .x10 = nodeLo0 res.1.1 ∧ t.getReg .x11 = nodeLo1 res.1.1 ∧ t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res.1.1) ∧
      t.getReg .x13 = nodeLo0 res.1.2 ∧ t.getReg .x14 = nodeLo1 res.1.2 ∧ t.getReg .x15 = BitVec.ofNat 64 (nodeHiBit res.1.2) ∧
      NodeAt t ADDR_NARR res.2.1 ∧
      NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 5)) 46 res.2.2.1 ∧
      NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 134)) 4 res.2.2.2 ∧
      MemEqOutside (bgsSignRange sp) s t ∧
      c2.steps ≤ 24615010 + 180200 + 7 + 3 * 520 + 28 ∧
      c2.cycles ≤ 108840010 + 865000 + 7 + 3 * (550 + 8 * ORACLE_QUERY_RISCV_CYCLES) + 28)
    (fun s2 r11 _ hP2 _ => by
      obtain ⟨c2', ⟨hs2pc, hs2pr1, hs2m1, hs2r11, ⟨g11, hg11, hs2g11⟩, hs2e11, _, _⟩, _, rfl⟩ := hP2
      have hs2m_s : MemEqOutside (bgsSignRange sp) s s2 := (hs1m.sgWeaken hw_p).trans (hs2m1.sgWeaken hw_r11)
      have hs2fr : bsFrameSaved s s2 sp' := bsFrameSaved_of_memEq (by omega) hs1_fr hs2m1 (fun r hr => by
        unfold bsRoundFullRange bsRoundRange at hr; simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_BGS_ROWA]; try omega))
      have hs2ro : RodataAt s2 := hs1ro.of_memEqOutside hs2m1 (fun r hr => by
        unfold bsRoundFullRange bsRoundRange at hr; simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_BGS_ROWA]; try omega))
      have hs2sk : SkSeedInMem s2 skSeed := hs1sk.of_memEqOutside hs2m1
        (fun r hr => by unfold bsRoundFullRange bsRoundRange at hr; simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_BGS_ROWA]; try omega))
        (fun r hr => by unfold bsRoundFullRange bsRoundRange at hr; simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_BGS_ROWA]; try omega))
      have hs2dm : DecodedHMsgAt s2 gd carry := hs1dm.of_memEqOutside hs2m1 (fun r hr => by
        unfold bsRoundFullRange bsRoundRange at hr; simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_BGS_ROWA]; try omega))
      have hmid := bs_mid_rounds_spec hc skSeed gd carry sp' r11.1 r11.2.2 hsp'8 hsp'Lo hsp'Hi s2 hs2pc
        hs2sk hs2ro hs2dm hs2r11 hs2e11
        ((hs2pr1 .x2 (by decide)).trans hs1_sp) ((hs2pr1 .x8 (by decide)).trans hs1_8) ((hs2pr1 .x9 (by decide)).trans hs1_9)
      have h2 := hmid.bind
        (ideal₂ := fun rMid =>
          bgsBuildRoundOwnersM skSeed gd.posNat 0 16 gd.uInit.val (gd.leaf 0) rMid.1 (gd.roundDigits 0) 16 [] none [] >>= fun r0 =>
          bgsMerkleReduceM gd.posNat (BGS_U_LOG - 1) 0 gd.uInit.val r0.1 [] >>= fun rM =>
            let topSib := rM.1.getD ((gd.uInit.val / 2 ^ (BGS_U_LOG - 1)) ^^^ 1) 0
            pure ((rM.1.getD 0 0, rM.1.getD 1 0), r11.2.1.getD 0, r0.2.2 ++ rMid.2, rM.2 ++ [topSib]))
        (m₂ := 180200 + (7 + 3 * 520 + 28))
        (P₂ := fun _ _ _ t res c3 =>
          t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s t ∧ t.getReg .x2 = sp ∧
          t.getReg .x10 = nodeLo0 res.1.1 ∧ t.getReg .x11 = nodeLo1 res.1.1 ∧ t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res.1.1) ∧
          t.getReg .x13 = nodeLo0 res.1.2 ∧ t.getReg .x14 = nodeLo1 res.1.2 ∧ t.getReg .x15 = BitVec.ofNat 64 (nodeHiBit res.1.2) ∧
          NodeAt t ADDR_NARR res.2.1 ∧
          NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 5)) 46 res.2.2.1 ∧
          NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 134)) 4 res.2.2.2 ∧
          MemEqOutside (bgsSignRange sp) s t ∧
          c3.steps ≤ 180200 + 7 + 3 * 520 + 28 ∧
          c3.cycles ≤ 865000 + 7 + 3 * (550 + 8 * ORACLE_QUERY_RISCV_CYCLES) + 28)
        (fun s3 rMid _ hP3 _ => by
          obtain ⟨hs3pc, hs3pr2, hs3_8, hs3m2, hs3r1, hs3eMid, _, _⟩ := hP3
          have hs3m_s : MemEqOutside (bgsSignRange sp) s s3 := hs2m_s.trans (hs3m2.sgWeaken hw_mid)
          have hs3fr : bsFrameSaved s s3 sp' := bsFrameSaved_of_memEq (by omega) hs2fr hs3m2 (fun r hr => by
            unfold bsMidRange at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
          have hs3ro : RodataAt s3 := hs2ro.of_memEqOutside hs3m2 (fun r hr => by
            unfold bsMidRange at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
          have hs3sk : SkSeedInMem s3 skSeed := hs2sk.of_memEqOutside hs3m2
            (fun r hr => by unfold bsMidRange at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
            (fun r hr => by unfold bsMidRange at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
          have hs3dm : DecodedHMsgAt s3 gd carry := hs2dm.of_memEqOutside hs3m2 (fun r hr => by
            unfold bsMidRange at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
          have hs3g11 : NodeAt s3 ADDR_NARR g11 := hs2g11.of_memEqOutside hs3m2
            (fun r hr => by unfold bsMidRange at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_NARR]; try omega))
            (fun r hr => by unfold bsMidRange at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_NARR]; try omega))
            (fun r hr => by unfold bsMidRange at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_NARR]; try omega))
          have hr0 := bs_r0_spec hc skSeed gd carry sp' rMid.1 hsp'8 hsp'Lo hsp'Hi s3 hs3pc hs3sk hs3ro hs3dm hs3r1
            ((hs3pr2 .x2 (by decide)).trans ((hs2pr1 .x2 (by decide)).trans hs1_sp)) hs3_8
          have h3 := hr0.bind
            (ideal₂ := fun r0 =>
              bgsMerkleReduceM gd.posNat (BGS_U_LOG - 1) 0 gd.uInit.val r0.1 [] >>= fun rM =>
                let topSib := rM.1.getD ((gd.uInit.val / 2 ^ (BGS_U_LOG - 1)) ^^^ 1) 0
                pure ((rM.1.getD 0 0, rM.1.getD 1 0), r11.2.1.getD 0, r0.2.2 ++ rMid.2, rM.2 ++ [topSib]))
            (m₂ := 7 + 3 * 520 + 28)
            (P₂ := fun _ _ _ t res c4 =>
              t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s t ∧ t.getReg .x2 = sp ∧
              t.getReg .x10 = nodeLo0 res.1.1 ∧ t.getReg .x11 = nodeLo1 res.1.1 ∧ t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res.1.1) ∧
              t.getReg .x13 = nodeLo0 res.1.2 ∧ t.getReg .x14 = nodeLo1 res.1.2 ∧ t.getReg .x15 = BitVec.ofNat 64 (nodeHiBit res.1.2) ∧
              NodeAt t ADDR_NARR res.2.1 ∧
              NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 5)) 46 res.2.2.1 ∧
              NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 134)) 4 res.2.2.2 ∧
              MemEqOutside (bgsSignRange sp) s t ∧
              c4.steps ≤ 7 + 3 * 520 + 28 ∧
              c4.cycles ≤ 7 + 3 * (550 + 8 * ORACLE_QUERY_RISCV_CYCLES) + 28)
            (fun s4 r0 _ hP4 _ => by
              obtain ⟨hs4pc, hs4pr3, hs4_18, hs4_23, hs4m3, hs4top, hs4e0, _, _⟩ := hP4
              have hs4m_s : MemEqOutside (bgsSignRange sp) s s4 := hs3m_s.trans (hs4m3.sgWeaken hw_r0)
              have hs4fr : bsFrameSaved s s4 sp' := bsFrameSaved_of_memEq (by omega) hs3fr hs4m3 (fun r hr => by
                unfold bsRoundFullRange bsRoundRange at hr; simp only [show ¬(0 = 11) by decide, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_BGS_TOP]; try omega))
              have hs4dm : DecodedHMsgAt s4 gd carry := hs3dm.of_memEqOutside hs4m3 (fun r hr => by
                unfold bsRoundFullRange bsRoundRange at hr; simp only [show ¬(0 = 11) by decide, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_BGS_TOP]; try omega))
              have hs4g11 : NodeAt s4 ADDR_NARR g11 := hs3g11.of_memEqOutside hs4m3
                (fun r hr => by unfold bsRoundFullRange bsRoundRange at hr; simp only [show ¬(0 = 11) by decide, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_NARR, ADDR_BGS_TOP]; try omega))
                (fun r hr => by unfold bsRoundFullRange bsRoundRange at hr; simp only [show ¬(0 = 11) by decide, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_NARR, ADDR_BGS_TOP]; try omega))
                (fun r hr => by unfold bsRoundFullRange bsRoundRange at hr; simp only [show ¬(0 = 11) by decide, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_NARR, ADDR_BGS_TOP]; try omega))
              have hs4e46 : NodeArrayAt s4 (ADDR_NARR + BitVec.ofNat 64 (32 * 5)) 46 (r0.2.2 ++ rMid.2) := by
                have heMid4 := hs3eMid.of_memEqOutside hs4m3 (by decide) (fun r hr => by
                  unfold bsRoundFullRange bsRoundRange at hr; simp only [show ¬(0 = 11) by decide, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_NARR, ADDR_BGS_TOP]; try omega))
                have haddr : ADDR_NARR + BitVec.ofNat 64 (32 * 5) + BitVec.ofNat 64 (32 * 4) = ADDR_NARR + BitVec.ofNat 64 (32 * 9) := by decide
                exact nodeArrayAt_append hs4e0 (by rw [haddr]; exact heMid4)
              have hblkMI := symRun_reloc bsMkInitSym bsIndepMkInit (CodeAt.sub hc.bgsSign 88 6 (by decide)) s4 hs4pc (by trivial)
              set s5 := bsMkInitSym.res.st.toState s4 (bsMkInitSym.res.pc.eval s4 + ((base + 0x160#64) - 0x1000#64))
              have hs5pc : s5.pc = base + 0x178#64 := by
                rw [SymState.toState_pc]; dsimp only [bsMkInitSym.res, E.eval]
                exact bv_reloc_off base 0x160#64 0x1018#64 0x178#64 (by decide)
              have hs5pr4 : RegsPreserved [.x5, .x20, .x21, .x22, .x24] s4 s5 := regsPreserved_of_sym bsPresMkInit s4 _
              have hs5m4 : MemEqOutside [] s4 s5 := memEqOutside_of_sym_empty bsMemMkInit s4 _
              have hs5_22 : s5.getReg .x22 = ADDR_NARR + BitVec.ofNat 64 (32 * 134) := by rw [SymState.toState_getReg]; rfl
              have hs5_24 : s5.getReg .x24 = BitVec.ofNat 64 gd.posNat := by
                rw [SymState.toState_getReg]; dsimp only [bsMkInitSym.res, RegFile.get, E.eval, Addr.eval]
                simpa [ADDR_POS] using hs4dm.1
              have hmk := bs_mk_lvl_spec hc gd.posNat gd.uInit.val hpos gd.uInit.isLt 3 r0.1 [] le_rfl hs4top.1 rfl s5 hs5pc
                (hs4top.of_memEqOutside hs5m4 (by decide) (by simp))
                (nodeArrayAt_nil s5 _)
                ((hs5pr4 .x18 (by simp)).trans hs4_18)
                (by rw [SymState.toState_getReg]; rfl) (by rw [SymState.toState_getReg]; rfl)
                hs5_22 ((hs5pr4 .x23 (by simp)).trans hs4_23) hs5_24
              have hmk_f := (SimRun.steps_then hblkMI hmk).map (fun rM =>
                let topSib := rM.1.getD ((gd.uInit.val / 2 ^ (BGS_U_LOG - 1)) ^^^ 1) 0
                ((rM.1.getD 0 0, rM.1.getD 1 0), r11.2.1.getD 0, r0.2.2 ++ rMid.2, rM.2 ++ [topSib]))
              have hfin := hmk_f.then_steps_var (M := 28)
                (Q := fun t res c4 =>
                  t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s t ∧ t.getReg .x2 = sp ∧
                  t.getReg .x10 = nodeLo0 res.1.1 ∧ t.getReg .x11 = nodeLo1 res.1.1 ∧ t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res.1.1) ∧
                  t.getReg .x13 = nodeLo0 res.1.2 ∧ t.getReg .x14 = nodeLo1 res.1.2 ∧ t.getReg .x15 = BitVec.ofNat 64 (nodeHiBit res.1.2) ∧
                  NodeAt t ADDR_NARR res.2.1 ∧
                  NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 5)) 46 res.2.2.1 ∧
                  NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 134)) 4 res.2.2.2 ∧
                  MemEqOutside (bgsSignRange sp) s t ∧
                  c4.steps ≤ 7 + 3 * 520 + 28 ∧
                  c4.cycles ≤ 7 + 3 * (550 + 8 * ORACLE_QUERY_RISCV_CYCLES) + 28)
                (fun s6 res c6 hP6 _ => by
                  obtain ⟨rM, ⟨c6', ⟨hs6pc, hs6pr5, hs6m5, hs6top2, hs6auth3, hst6, hcyc6⟩, _, rfl⟩, rfl⟩ := hP6
                  have hs6_keep : ∀ r, r ∈ [.x2, .x3, .x4, .x25, .x26, .x27] → s6.getReg r = s1.getReg r := fun r hr => by
                    rcases (by revert hr; cases r <;> decide : r = .x2 ∨ r = .x3 ∨ r = .x4 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27)
                      with rfl | rfl | rfl | rfl | rfl | rfl <;>
                      exact (hs6pr5 _ (by decide)).trans ((hs5pr4 _ (by simp)).trans ((hs4pr3 _ (by decide)).trans ((hs3pr2 _ (by decide)).trans (hs2pr1 _ (by decide)))))
                  have hs6m5_s : MemEqOutside (bgsSignRange sp) s4 s6 := (sgMemEq_nil_weaken hs5m4).trans (hs6m5.sgWeaken (by
                    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; unfold bgsSignRange
                    rcases hr with rfl | rfl | rfl
                    · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
                    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))), le_rfl, by omega⟩
                    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))), by omega, by omega⟩))
                  have hs6fr : bsFrameSaved s s6 sp' :=
                    bsFrameSaved_of_memEq (by omega) (bsFrameSaved_of_memEq (by omega) hs4fr hs5m4 (by simp)) hs6m5
                      (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                      rcases hr with rfl | rfl | rfl <;> omega)
                  obtain ⟨t, hstE, htpc, htpr, htsp, ht10, ht11, ht12, ht13, ht14, ht15, htsib, htm6⟩ :=
                    bs_epilogue hc sp sp' gd.uInit.val rM.1 s s6 rfl hsp hsp8 hspLo hspHi gd.uInit.isLt hs6pc
                      ((hs6_keep .x2 (by simp)).trans hs1_sp)
                      ((hs6_keep .x3 (by simp)).trans (hs1pr .x3 (by simp)))
                      ((hs6_keep .x4 (by simp)).trans (hs1pr .x4 (by simp)))
                      ((hs6pr5 .x18 (by decide)).trans ((hs5pr4 .x18 (by simp)).trans hs4_18))
                      ((hs6pr5 .x22 (by decide)).trans hs5_22)
                      ((hs6pr5 .x23 (by decide)).trans ((hs5pr4 .x23 (by simp)).trans hs4_23))
                      ((hs6_keep .x25 (by simp)).trans (hs1pr .x25 (by simp)))
                      ((hs6_keep .x26 (by simp)).trans (hs1pr .x26 (by simp)))
                      ((hs6_keep .x27 (by simp)).trans (hs1pr .x27 (by simp)))
                      hs6top2 hs6fr
                  have htm_s4t : MemEqOutside [(0x1000, 0x1060), (0x2000 + 32 * 134, 0x2000 + 32 * 138), (0x5c000, 0x5c200)] s4 t :=
                    ((sgMemEq_nil_weaken hs5m4).trans (hs6m5.sgWeaken (by
                      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                      rcases hr with rfl | rfl | rfl
                      · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
                      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, by omega⟩
                      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), le_rfl, le_rfl⟩))).trans
                    (htm6.sgWeaken (by intro r hr; simp at hr; subst hr
                                       exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by omega, by omega⟩))
                  have htm_all : MemEqOutside (bgsSignRange sp) s t :=
                    (hs4m_s.trans hs6m5_s).trans (htm6.sgWeaken (by
                      intro r hr; simp at hr; subst hr; unfold bgsSignRange
                      exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))), by omega, by omega⟩))
                  have htg11 : NodeAt t ADDR_NARR (r11.2.1.getD 0) := by
                    rw [hg11]; exact hs4g11.of_memEqOutside htm_s4t
                      (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (simp [ADDR_NARR]; try omega))
                      (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (simp [ADDR_NARR]; try omega))
                      (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (simp [ADDR_NARR]; try omega))
                  have hte46 : NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 5)) 46 (r0.2.2 ++ rMid.2) :=
                    hs4e46.of_memEqOutside htm_s4t (by decide)
                      (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (simp [ADDR_NARR]; try omega))
                  have htm4 : NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 134)) 4
                      (rM.2 ++ [rM.1.getD ((gd.uInit.val / 2 ^ (BGS_U_LOG - 1)) ^^^ 1) 0]) := by
                    have ha3 := hs6auth3.of_memEqOutside htm6 (by decide) (fun r hr => by simp at hr; subst hr; right; decide)
                    have haddr : ADDR_NARR + BitVec.ofNat 64 (32 * 134) + BitVec.ofNat 64 (32 * 3) = ADDR_NARR + BitVec.ofNat 64 (32 * 137) := by decide
                    exact nodeArrayAt_append ha3 (nodeArrayAt_singleton (by rw [haddr]; exact htsib))
                  refine ⟨28, 28, t, le_rfl, hstE, htpc, htpr, htsp, ht10, ht11, ht12, ht13, ht14, ht15,
                    htg11, hte46, htm4, htm_all,
                    by dsimp only [ExecCost.add, bsMkInitSym.res] at *; omega,
                    by dsimp only [ExecCost.add, bsMkInitSym.res] at *; omega⟩)
              rw [bind_pure_eq_map]
              simpa [BGS_U_LOG] using hfin.conseq (by dsimp only [bsMkInitSym.res]; omega) (fun _ _ _ h _ => h))
          refine h3.conseq le_rfl ?_
          rintro t res c ⟨_, r0, c1, c2, ⟨_, _, _, _, _, _, _, hst1, hcyc1⟩, _,
            ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hst2, hcyc2⟩, _, rfl⟩ _
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
            by dsimp only [ExecCost.add] at *; omega, by dsimp only [ExecCost.add] at *; omega⟩)
      refine h2.conseq le_rfl ?_
      rintro t res c ⟨_, rMid, c1, c2, ⟨_, _, _, _, _, _, hst1, hcyc1⟩, _,
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hst2, hcyc2⟩, _, rfl⟩ _
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
        by dsimp only [ExecCost.add] at *; omega, by dsimp only [ExecCost.add] at *; omega⟩)
  refine h1.conseq (m₂ := 26060000) (by omega) ?_
  rintro t res c ⟨_, r11, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, hst1, hcyc1⟩, _, rfl⟩, _,
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hst2, hcyc2⟩, _, rfl⟩ _
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    by dsimp only [ExecCost.add] at *; omega,
    by dsimp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES] at *; omega⟩

end ShrincsGolfCandidate.M167_2832.Machine.BgsSignProof
