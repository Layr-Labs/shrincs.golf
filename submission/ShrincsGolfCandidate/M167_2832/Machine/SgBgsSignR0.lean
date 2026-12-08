import ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11

/-!
# `M167_2832` BGS Sign Round 0 Proof (`SgBgsSignR0.lean`)

Phase 3 of `bgs_sign` (`76..102`, `+0x130` → `+0x19c`): round 0 (`16` owners → `ADDR_BGS_TOP`,
writing edges to `NARR[5..8]`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR0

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

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private def bsR0PreBlk   : List (BitVec 32) := (CODE_bgs_sign.drop 76).take 6
private def bsR0PostUBlk : List (BitVec 32) := (CODE_bgs_sign.drop 83).take 9
private def bsR0LoopABlk : List (BitVec 32) := (CODE_bgs_sign.drop 92).take 5
private def bsR0ActBlk   : List (BitVec 32) := (CODE_bgs_sign.drop 97).take 1
private def bsR0LoopBBlk : List (BitVec 32) := (CODE_bgs_sign.drop 98).take 2
private def bsR0LoopCBlk : List (BitVec 32) := (CODE_bgs_sign.drop 101).take 2

shrincs_block bsR0PreSym   := symRun {} bsR0PreBlk   0x1000#64 10
shrincs_block bsR0PostUSym := symRun {} bsR0PostUBlk 0x1000#64 14
shrincs_block bsR0LoopASym := symRun {} bsR0LoopABlk 0x1000#64 8
shrincs_block bsR0ActSym   := symRun {} bsR0ActBlk   0x1000#64 4
shrincs_block bsR0LoopBSym := symRun {} bsR0LoopBBlk 0x1000#64 4
shrincs_block bsR0LoopCSym := symRun {} bsR0LoopCBlk 0x1000#64 4

private theorem bsIndepR0Pre   : allPcIndep bsR0PreBlk   = true := rfl
private theorem bsIndepR0PostU : allPcIndep bsR0PostUBlk = true := rfl
private theorem bsIndepR0LoopA : allPcIndep bsR0LoopABlk = true := rfl
private theorem bsIndepR0Act   : allPcIndep bsR0ActBlk   = true := rfl
private theorem bsIndepR0LoopB : allPcIndep bsR0LoopBBlk = true := rfl
private theorem bsIndepR0LoopC : allPcIndep bsR0LoopCBlk = true := rfl

private theorem bsPresR0Pre   : regFilePreserved [.x5, .x10, .x11, .x12] bsR0PreSym.res.st.regs = true := rfl
private theorem bsPresR0PostU : regFilePreserved [.x5, .x18, .x19, .x20, .x21, .x23] bsR0PostUSym.res.st.regs = true := rfl
private theorem bsPresR0LoopA : regFilePreserved [.x10, .x11, .x12, .x13] bsR0LoopASym.res.st.regs = true := rfl
private theorem bsPresR0Act   : regFilePreserved [.x13] bsR0ActSym.res.st.regs = true := rfl
private theorem bsPresR0LoopB : regFilePreserved [.x14] bsR0LoopBSym.res.st.regs = true := rfl
private theorem bsPresR0LoopC : regFilePreserved [.x20] bsR0LoopCSym.res.st.regs = true := rfl

private theorem bsMemR0Pre   : bsR0PreSym.res.st.mem   = [] := rfl
private theorem bsMemR0PostU : bsR0PostUSym.res.st.mem = [] := rfl
private theorem bsMemR0LoopA : bsR0LoopASym.res.st.mem = [] := rfl
private theorem bsMemR0Act   : bsR0ActSym.res.st.mem   = [] := rfl
private theorem bsMemR0LoopB : bsR0LoopBSym.res.st.mem = [] := rfl
private theorem bsMemR0LoopC : bsR0LoopCSym.res.st.mem = [] := rfl

private theorem bs_r0_loop_spec {image : Image} (hc : BgsSignCode image)
    (skSeed : BitVec 128) (gd : GoodDigest) (carry : Word) (sp' : Word)
    (roots1 : List Node)
    (hsp8 : sp'.toNat % 8 = 0) (hspLo : 0xf0100 ≤ sp'.toNat) (hspHi : sp'.toNat ≤ RODATA_LO) :
    ∀ (rem : Nat) (roots : List Node) (gdAcc : Option Node) (edsAcc : List Node)
      (hrem : rem ≤ 16) (hlen : roots.length = 16 - rem) (s : MachineState),
      s.pc = SG_PC_bgs_sign + (if rem = 0 then 0x19c#64 else 0x170#64) →
      SkSeedInMem s skSeed →
      RodataAt s →
      DecodedHMsgAt s gd carry →
      BgsDigsInMem s (gd.roundDigits 0) 4 →
      NodeArrayAt s ADDR_BGS_ROWA 512 roots1 →
      NodeArrayAt s ADDR_BGS_TOP (16 - rem) roots.reverse →
      (gd.uInit.val < 16 - rem → NodeArrayAt s (ADDR_NARR + BitVec.ofNat 64 (32 * 5)) 4 edsAcc) →
      s.getReg .x2  = sp' →
      s.getReg .x8  = ADDR_BGS_ROWA →
      s.getReg .x18 = BitVec.ofNat 64 gd.uInit.val →
      s.getReg .x19 = BitVec.ofNat 64 (gd.leaf 0) →
      s.getReg .x20 = BitVec.ofNat 64 (16 - rem) →
      s.getReg .x21 = 16#64 →
      s.getReg .x23 = ADDR_BGS_TOP →
      SimRun image s
        (bgsBuildRoundOwnersM skSeed gd.posNat 0 16 gd.uInit.val (gd.leaf 0) roots1 (gd.roundDigits 0)
          rem roots gdAcc edsAcc)
        (rem * 11212)
        (fun t res c =>
          t.pc = SG_PC_bgs_sign + 0x19c#64 ∧
          RegsPreserved bsOwClob s t ∧
          MemEqOutside (bsRoundRange sp' ADDR_BGS_TOP 0) s t ∧
          NodeArrayAt t ADDR_BGS_TOP 16 res.1 ∧
          NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 5)) 4 res.2.2 ∧
          c.steps ≤ rem * 11212 ∧
          c.cycles ≤ rem * 54012) := by
  have hroLo : RODATA_LO = 0xfff700 := rfl
  have hpos : gd.posNat < 2 ^ 40 := by have := htPosToNat_lt gd.htPos; dsimp only [GoodDigest.posNat]; omega
  have hu_lt : gd.uInit.val < 16 := gd.uInit.isLt
  have hlf0 : gd.leaf 0 < 16 := by simpa [bgsRoundL] using gd_leaf_lt gd 0 (by decide)
  set base := SG_PC_bgs_sign
  intro rem
  induction rem with
  | zero =>
    intro roots gdAcc edsAcc _ hlen s hpc _ _ _ _ _ harr heds _ _ _ _ _ _ _
    simp only [Nat.sub_zero, ↓reduceIte, Nat.zero_mul] at hpc hlen harr heds ⊢
    exact (SimRun.of_steps_val (roots.reverse, gdAcc, edsAcc) (Steps.refl s)).conseq le_rfl (by
      rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
      exact ⟨hpc, fun _ _ => rfl, fun _ _ => rfl, harr, heds hu_lt, le_rfl, le_rfl⟩)
  | succ rem' ih =>
    intro roots gdAcc edsAcc hrem hlen s hpc hsk hro hdm hdigs hnr harr heds hsp h8 h18 h19 h20 h21 h23
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hpc
    set ow := 16 - (rem' + 1)
    have how : ow < 16 := by omega
    set act : Option Nat := if ow = gd.uInit.val then some (gd.leaf 0) else none
    set outPtr : Word := ADDR_BGS_TOP + BitVec.ofNat 64 (32 * ow)
    have hout_n : outPtr.toNat = 0x5c000 + 32 * ow := by
      dsimp only [outPtr, ADDR_BGS_TOP]; rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp; omega
    have hblkA := symRun_reloc bsR0LoopASym bsIndepR0LoopA (CodeAt.sub hc.bgsSign 92 5 (by decide)) s hpc (by trivial)
    set s1 := bsR0LoopASym.res.st.toState s (bsR0LoopASym.res.pc.eval s + ((base + 0x170#64) - 0x1000#64))
    have hs1pr : RegsPreserved [.x10, .x11, .x12, .x13] s s1 := regsPreserved_of_sym bsPresR0LoopA s _
    have hs1m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty bsMemR0LoopA s _
    obtain ⟨stAct, cycAct, s2, hstAct, hstAct_le, hcycAct_le, hs2pc, hs2pr1, hs2m1, hs2_13⟩ :
        ∃ stAct cycAct s2, Steps image s1 stAct cycAct s2 ∧ stAct ≤ 1 ∧ cycAct ≤ 1 ∧
          s2.pc = base + 0x188#64 ∧ RegsPreserved [.x13] s1 s2 ∧ MemEqOutside [] s1 s2 ∧
          s2.getReg .x13 = optActiveWord act := by
      by_cases heq : ow = gd.uInit.val
      · have hs1pc : s1.pc = base + 0x184#64 := by
          rw [SymState.toState_pc]; dsimp only [bsR0LoopASym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [h20, h18, heq]; exact bne_self_eq_false _)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x170#64 0x1014#64 0x184#64 (by decide)
        have hblkAct := symRun_reloc bsR0ActSym bsIndepR0Act (CodeAt.sub hc.bgsSign 97 1 (by decide)) s1 hs1pc (by trivial)
        set s2 := bsR0ActSym.res.st.toState s1 (bsR0ActSym.res.pc.eval s1 + ((base + 0x184#64) - 0x1000#64))
        refine ⟨_, _, s2, hblkAct, by dsimp only [bsR0ActSym.res]; decide, by dsimp only [bsR0ActSym.res]; decide,
          by rw [SymState.toState_pc]; dsimp only [bsR0ActSym.res, E.eval]; exact bv_reloc_off base 0x184#64 0x1004#64 0x188#64 (by decide),
          regsPreserved_of_sym bsPresR0Act s1 _, memEqOutside_of_sym_empty bsMemR0Act s1 _,
          by rw [SymState.toState_getReg]; dsimp only [bsR0ActSym.res, RegFile.get, E.eval]
             rw [hs1pr .x19 (by simp), h19, optActiveWord_ite, if_pos heq]⟩
      · have hne : BitVec.ofNat 64 ow ≠ BitVec.ofNat 64 gd.uInit.val := fun h => heq (by
          have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact this)
        refine ⟨0, 0, s1, Steps.refl s1, by omega, by omega,
          by rw [SymState.toState_pc]; dsimp only [bsR0LoopASym.res]
             rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [h20, h18]; simp [hne])]
             dsimp only [E.eval]; exact bv_reloc_off base 0x170#64 0x1018#64 0x188#64 (by decide),
          fun _ _ => rfl, fun _ _ => rfl,
          by rw [SymState.toState_getReg]; dsimp only [bsR0LoopASym.res, RegFile.get, E.eval]
             rw [optActiveWord_ite, if_neg heq]⟩
    have hblkB := symRun_reloc bsR0LoopBSym bsIndepR0LoopB (CodeAt.sub hc.bgsSign 98 2 (by decide)) s2 hs2pc (by trivial)
    set s3 := bsR0LoopBSym.res.st.toState s2 (bsR0LoopBSym.res.pc.eval s2 + ((base + 0x188#64) - 0x1000#64))
    have hs3pc : s3.pc = base + 0x190#64 := by
      rw [SymState.toState_pc]; dsimp only [bsR0LoopBSym.res, E.eval]
      exact bv_reloc_off base 0x188#64 0x1008#64 0x190#64 (by decide)
    have hs3pr2 : RegsPreserved [.x14] s2 s3 := regsPreserved_of_sym bsPresR0LoopB s2 _
    have hs3m2 : MemEqOutside [] s2 s3 := memEqOutside_of_sym_empty bsMemR0LoopB s2 _
    have hjal := bs_jal hc.bgsSign 100 0x9edff0ef#32 0x1ff9ec#21 rfl rfl s3 hs3pc
    set s4 := (s3.setReg .x1 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 0x1ff9ec#21)
    have hs4pc : s4.pc = SG_PC_bgs_build_owner := by dsimp only [s4, MachineState.setPC]; rw [hs3pc]; decide
    have hs4_ra : s4.getReg .x1 = base + 0x194#64 := by
      dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs3pc]; decide
    have hs4pr : RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x14] s s4 := by
      intro r hr
      have hr' : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact hr
      dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr'.1.symm]
      exact (hs3pr2 r (by simp [hr'.2.2.2.2.2])).trans ((hs2pr1 r (by simp [hr'.2.2.2.2.1])).trans
        (hs1pr r (by simp [hr'.2.1, hr'.2.2.1, hr'.2.2.2.1, hr'.2.2.2.2.1])))
    have hs4m : MemEqOutside [] s s4 :=
      (hs1m.trans hs2m1).trans (hs3m2.trans (fun _ _ => by dsimp only [s4]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]))
    have hpre_st := ((hblkA.trans hstAct).trans hblkB).trans hjal
    have hbbo := bgsBuildOwner_spec hc.toBgsOwnerCode skSeed gd.posNat 0 ow roots1 act (gd.roundDigits 0)
      ADDR_BGS_ROWA outPtr sp' hpos (by decide) (by omega)
      (fun al hal => by dsimp only [act] at hal; split_ifs at hal; simp at hal; subst hal; simpa [bgsRoundL] using hlf0)
      (gd_roundDigits_le gd 0 (by decide)) (fun _ => by decide)
      (by rw [hout_n]; omega) (by rw [hout_n]; omega) (by rw [hout_n]; unfold bboOutLen; split_ifs <;> omega)
      (fun h => absurd rfl h)
      hsp8 hspLo hspHi s4 hs4pc
      (hro.of_memEqOutside hs4m (by simp))
      (hsk.of_memEqOutside hs4m (by simp) (by simp))
      ((hs4m ADDR_POS (by simp)).trans hdm.1)
      (fun _ => hnr.of_memEqOutside hs4m (by decide) (by simp))
      (fun _ => hdigs.of_memEqOutside (by decide) hs4m (by simp))
      ((hs4pr .x2 (by decide)).trans hsp)
      (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hs3pr2 .x10 (by simp), hs2pr1 .x10 (by simp), SymState.toState_getReg]; rfl)
      (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hs3pr2 .x11 (by simp), hs2pr1 .x11 (by simp), SymState.toState_getReg]
          dsimp only [bsR0LoopASym.res, RegFile.get, E.eval]; exact h20)
      (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hs3pr2 .x12 (by simp), hs2pr1 .x12 (by simp), SymState.toState_getReg]
          dsimp only [bsR0LoopASym.res, RegFile.get, E.eval]; exact h8)
      (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hs3pr2 .x13 (by simp)]; exact hs2_13)
      (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            SymState.toState_getReg]; dsimp only [bsR0LoopBSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [sh_5, hs2pr1 .x23 (by simp), hs1pr .x23 (by simp), h23,
              hs2pr1 .x20 (by simp), hs1pr .x20 (by simp), h20]
          exact bv_outptr_eq ADDR_BGS_TOP ow (by omega))
    have hrun1 := SimRun.steps_then hpre_st hbbo
    have hbind := hrun1.bind
      (ideal₂ := fun rO =>
        bgsBuildRoundOwnersM skSeed gd.posNat 0 16 gd.uInit.val (gd.leaf 0) roots1 (gd.roundDigits 0)
          rem' (rO.1.reverse ++ roots) (if ow = gd.uInit.val then rO.2.1 else gdAcc) (if ow = gd.uInit.val then rO.2.2 else edsAcc))
      (m₂ := 2 + rem' * 11212)
      (P₂ := fun _ _ _ t res c2 =>
        t.pc = base + 0x19c#64 ∧
        RegsPreserved bsOwClob s t ∧
        MemEqOutside (bsRoundRange sp' ADDR_BGS_TOP 0) s t ∧
        NodeArrayAt t ADDR_BGS_TOP 16 res.1 ∧
        NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 5)) 4 res.2.2 ∧
        c2.steps ≤ 2 + rem' * 11212 ∧
        c2.cycles ≤ 2 + rem' * 54012)
      (fun s5 rO _ hP5 _ => by
        obtain ⟨c5', ⟨hs5pc, hs5pr4, _, hs5m4, hs5out, _, hs5ed, _, _⟩, _, rfl⟩ := hP5
        have hs5pc' : s5.pc = base + 0x194#64 := by rw [hs5pc, hs4_ra]; decide
        have hs5pr : RegsPreserved bsOwClob s s5 :=
          (hs4pr.sgWeaken (by decide)).sgComp (hs5pr4.sgWeaken (by decide))
        have hs5m_bbo : MemEqOutside (bboRange sp' outPtr 0 act.isSome) s s5 :=
          (sgMemEq_nil_weaken hs4m).trans hs5m4
        have hs5m_rnd : MemEqOutside (bsRoundRange sp' ADDR_BGS_TOP 0) s s5 :=
          hs5m_bbo.sgWeaken (bboRange_sub_bsRoundRange sp' ADDR_BGS_TOP outPtr 0 ow 16 act.isSome rfl how
            (by rw [hout_n]; simp [ADDR_BGS_TOP]))
        have hblkC := symRun_reloc bsR0LoopCSym bsIndepR0LoopC (CodeAt.sub hc.bgsSign 101 2 (by decide)) s5 hs5pc' (by trivial)
        set s6 := bsR0LoopCSym.res.st.toState s5 (bsR0LoopCSym.res.pc.eval s5 + ((base + 0x194#64) - 0x1000#64))
        have hs6pr5 : RegsPreserved [.x20] s5 s6 := regsPreserved_of_sym bsPresR0LoopC s5 _
        have hs6m5 : MemEqOutside [] s5 s6 := memEqOutside_of_sym_empty bsMemR0LoopC s5 _
        have hs5_20 : s5.getReg .x20 = BitVec.ofNat 64 ow := (hs5pr4 .x20 (by decide)).trans ((hs4pr .x20 (by decide)).trans h20)
        have hs5_21 : s5.getReg .x21 = 16#64 := (hs5pr4 .x21 (by decide)).trans ((hs4pr .x21 (by decide)).trans h21)
        have hs6_20 : s6.getReg .x20 = BitVec.ofNat 64 (16 - rem') := by
          rw [SymState.toState_getReg]; dsimp only [bsR0LoopCSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hs5_20]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl,
            bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hs6pc : s6.pc = base + (if rem' = 0 then 0x19c#64 else 0x170#64) := by
          rw [SymState.toState_pc]; dsimp only [bsR0LoopCSym.res]
          by_cases hr0 : rem' = 0
          · rw [if_pos hr0, sgEval_ite_false (by
              dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs5_20, hs5_21]
              have : (BitVec.ofNat 64 ow + 1#64).toNat = 16 := by
                rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp; omega
              simp [BitVec.ult, this])]
            dsimp only [E.eval]; exact bv_reloc_off base 0x194#64 0x1008#64 0x19c#64 (by decide)
          · rw [if_neg hr0, sgEval_ite_true (by
              dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs5_20, hs5_21]
              have : (BitVec.ofNat 64 ow + 1#64).toNat = ow + 1 := by
                rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp; omega
              simp [BitVec.ult, this]; omega)]
            dsimp only [E.eval]; exact bv_reloc_off base 0x194#64 0x0fdc#64 0x170#64 (by decide)
        have hs6m_rnd : MemEqOutside (bsRoundRange sp' ADDR_BGS_TOP 0) s s6 :=
          hs5m_rnd.trans (sgMemEq_nil_weaken hs6m5)
        have hs6m_bbo : MemEqOutside (bboRange sp' outPtr 0 act.isSome) s s6 :=
          hs5m_bbo.trans (sgMemEq_nil_weaken hs6m5)
        have hs6pr : RegsPreserved bsOwClob s s6 := hs5pr.sgComp (hs6pr5.sgWeaken (by decide))
        have hs6out : NodeArrayAt s6 outPtr 1 rO.1 := by
          have h := hs5out.of_memEqOutside hs6m5 (by rw [hout_n]; unfold bboTopLen; simp [MEMORY_BYTES]; omega) (by simp)
          simpa [bboTopLen] using h
        have hs6arr : NodeArrayAt s6 ADDR_BGS_TOP (16 - rem') (rO.1.reverse ++ roots).reverse := by
          rw [List.reverse_append, List.reverse_reverse, show 16 - rem' = ow + 1 by omega]
          have harr_old : NodeArrayAt s6 ADDR_BGS_TOP ow roots.reverse :=
            harr.of_memEqOutside hs6m_bbo (by simp [ADDR_BGS_TOP, MEMORY_BYTES]; omega)
              (fun r hr => by
                unfold bboRange at hr; simp only [show ¬(0 = 11) by decide, ↓reduceIte] at hr
                split_ifs at hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                · rcases hr with rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_BGS_TOP, bboOutLen]; try omega)
                · rcases hr with rfl | rfl | rfl | rfl <;> (simp [ADDR_BGS_TOP, bboOutLen]; try omega))
          exact nodeArrayAt_append harr_old hs6out
        have hs6eds : gd.uInit.val < 16 - rem' →
            NodeArrayAt s6 (ADDR_NARR + BitVec.ofNat 64 (32 * 5)) 4 (if ow = gd.uInit.val then rO.2.2 else edsAcc) := by
          intro hlt
          by_cases heq : ow = gd.uInit.val
          · rw [if_pos heq]
            have hed : NodeArrayAt s5 (ADDR_NARR + BitVec.ofNat 64 (32 * 5)) 4 rO.2.2 := by
              simpa [bgsRoundL] using hs5ed (by dsimp only [act]; rw [if_pos heq]; rfl)
            exact hed.of_memEqOutside hs6m5 (by decide) (by simp)
          · rw [if_neg heq]
            have haF : act.isSome = false := by dsimp only [act]; rw [if_neg heq]; rfl
            exact (heds (by omega)).of_memEqOutside hs6m_bbo (by decide)
              (fun r hr => by unfold bboRange at hr; rw [haF] at hr; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                              rcases hr with rfl | rfl | rfl | rfl <;> (simp [ADDR_NARR, bboOutLen]; try omega))
        have hrec := ih (rO.1.reverse ++ roots) (if ow = gd.uInit.val then rO.2.1 else gdAcc)
          (if ow = gd.uInit.val then rO.2.2 else edsAcc) (by omega) (by simp [hlen, hs6out.1]; omega) s6 hs6pc
          (hsk.of_memEqOutside hs6m_rnd
            (fun r hr => by unfold bsRoundRange at hr; simp only [show ¬(0 = 11) by decide, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_BGS_TOP]; try omega))
            (fun r hr => by unfold bsRoundRange at hr; simp only [show ¬(0 = 11) by decide, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_BGS_TOP]; try omega)))
          (hro.of_memEqOutside hs6m_rnd
            (fun r hr => by unfold bsRoundRange at hr; simp only [show ¬(0 = 11) by decide, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_BGS_TOP]; try omega)))
          (hdm.of_memEqOutside hs6m_rnd
            (fun r hr => by unfold bsRoundRange at hr; simp only [show ¬(0 = 11) by decide, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_BGS_TOP]; try omega)))
          (hdigs.of_memEqOutside (by decide) hs6m_rnd
            (fun r hr => by unfold bsRoundRange at hr; simp only [show ¬(0 = 11) by decide, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_BGS_TOP]; try omega)))
          (hnr.of_memEqOutside hs6m_rnd (by decide)
            (fun r hr => by unfold bsRoundRange at hr; simp only [show ¬(0 = 11) by decide, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl <;> (simp [ADDR_BGS_TOP, ADDR_BGS_ROWA]; try omega)))
          hs6arr hs6eds
          ((hs6pr .x2 (by decide)).trans hsp) ((hs6pr .x8 (by decide)).trans h8)
          ((hs6pr .x18 (by decide)).trans h18) ((hs6pr .x19 (by decide)).trans h19)
          hs6_20 ((hs6pr .x21 (by decide)).trans h21) ((hs6pr .x23 (by decide)).trans h23)
        exact (SimRun.steps_then hblkC hrec).conseq (by dsimp only [bsR0LoopCSym.res]; omega) (by
          rintro t res c ⟨c', ⟨htpc, htpr, htm, htarr, hted, hst', hcyc'⟩, _, rfl⟩ _
          exact ⟨htpc, hs6pr.sgComp htpr, hs6m_rnd.trans htm, htarr, hted,
            by dsimp only [ExecCost.add, bsR0LoopCSym.res] at *; omega,
            by dsimp only [ExecCost.add, bsR0LoopCSym.res] at *; omega⟩))
    refine hbind.conseq (m₂ := (rem' + 1) * 11212)
      (by simp only [bsR0LoopASym.res, bsR0LoopBSym.res, bboMaxSteps, show ¬(0 = 11) by decide, ↓reduceIte]; omega) ?_
    rintro t res c ⟨_, rO, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, hst1, hcyc1⟩, _, rfl⟩, _,
      ⟨htpc, htpr, htm, htarr, hted, hst2, hcyc2⟩, _, rfl⟩ _
    exact ⟨htpc, htpr, htm, htarr, hted,
      by simp only [ExecCost.add, bsR0LoopASym.res, bsR0LoopBSym.res, bboMaxSteps, show ¬(0 = 11) by decide, ↓reduceIte] at *; omega,
      by simp only [ExecCost.add, bsR0LoopASym.res, bsR0LoopBSym.res, bboMaxCycles, show ¬(0 = 11) by decide, ↓reduceIte] at *; omega⟩

/-- Full round 0 (`76..102`, `+0x130` → `+0x19c`): `unrank_cw(0, rk0)` then `16` owners → `ADDR_BGS_TOP`. -/
theorem bs_r0_spec {image : Image} (hc : BgsSignCode image)
    (skSeed : BitVec 128) (gd : GoodDigest) (carry : Word) (sp' : Word)
    (roots1 : List Node)
    (hsp8 : sp'.toNat % 8 = 0) (hspLo : 0xf0100 ≤ sp'.toNat) (hspHi : sp'.toNat ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_sign + 0x130#64)
    (hsk : SkSeedInMem s skSeed) (hro : RodataAt s) (hdm : DecodedHMsgAt s gd carry)
    (hroots1 : NodeArrayAt s ADDR_BGS_ROWA 512 roots1)
    (hsp : s.getReg .x2 = sp') (h8 : s.getReg .x8 = ADDR_BGS_ROWA) :
    SimRun image s
      (bgsBuildRoundOwnersM skSeed gd.posNat 0 16 gd.uInit.val (gd.leaf 0) roots1 (gd.roundDigits 0) 16 [] none [])
      180200
      (fun t res c =>
        t.pc = SG_PC_bgs_sign + 0x19c#64 ∧
        RegsPreserved bsR0Clob s t ∧
        t.getReg .x18 = BitVec.ofNat 64 gd.uInit.val ∧
        t.getReg .x23 = ADDR_BGS_TOP ∧
        MemEqOutside (bsRoundFullRange sp' ADDR_BGS_TOP 0) s t ∧
        NodeArrayAt t ADDR_BGS_TOP 16 res.1 ∧
        NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 5)) 4 res.2.2 ∧
        c.steps ≤ 180200 ∧
        c.cycles ≤ 865000) := by
  set base := SG_PC_bgs_sign
  have hblk0 := symRun_reloc bsR0PreSym bsIndepR0Pre (CodeAt.sub hc.bgsSign 76 6 (by decide)) s hpc (by trivial)
  set s1 := bsR0PreSym.res.st.toState s (bsR0PreSym.res.pc.eval s + ((base + 0x130#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x148#64 := by
    rw [SymState.toState_pc]; dsimp only [bsR0PreSym.res, E.eval]
    exact bv_reloc_off base 0x130#64 0x1018#64 0x148#64 (by decide)
  have hs1pr : RegsPreserved [.x5, .x10, .x11, .x12] s s1 := regsPreserved_of_sym bsPresR0Pre s _
  have hs1m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty bsMemR0Pre s _
  have hjal := bs_jal hc.bgsSign 82 0x429000ef#32 0xc28#21 rfl rfl s1 hs1pc
  set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0xc28#21)
  have hs2pc : s2.pc = SG_PC_cw_wsearch := by dsimp only [s2, MachineState.setPC]; rw [hs1pc]; decide
  have hs2_ra : s2.getReg .x1 = base + 0x14c#64 := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1pc]; decide
  have hs2m : MemEqOutside [] s s2 :=
    hs1m.trans (fun _ _ => by dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg])
  obtain ⟨stU, cycU, s3, hstU, hcycU, hs3pc, hs3pr2, hs3m2, hs3digs⟩ :=
    wUnrankCw_spec_SG (outPtr := ADDR_BGS_DIGS) hc 0 (gd.rank 0) (by decide) (by simpa [bgsShapeIdx] using gd_rank_lt gd 0 (by decide))
      (by decide) (by decide) s2 hs2pc (hro.of_memEqOutside hs2m (by simp))
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            SymState.toState_getReg]; rfl)
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            SymState.toState_getReg]; dsimp only [bsR0PreSym.res, RegFile.get, E.eval, Addr.eval]
          simpa [ADDR_BGS_RK] using hdm.2.2.2.2.2.2 0 (by decide))
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            SymState.toState_getReg]; rfl)
  have hstU_le : stU ≤ 700 := le_trans (steps_le_cycles hstU) hcycU
  have hs3pc' : s3.pc = base + 0x14c#64 := by rw [hs3pc, hs2_ra]; decide
  have hs3m_d : MemEqOutside [(0x1240, 0x1260)] s s3 :=
    (sgMemEq_nil_weaken hs2m).trans (hs3m2.sgWeaken (by intro r hr; simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by decide, by decide⟩))
  have hs3dm : DecodedHMsgAt s3 gd carry := hdm.of_memEqOutside hs3m_d (by intro r hr; simp at hr; subst hr; right; decide)
  have hblkP := symRun_reloc bsR0PostUSym bsIndepR0PostU (CodeAt.sub hc.bgsSign 83 9 (by decide)) s3 hs3pc' (by trivial)
  set s4 := bsR0PostUSym.res.st.toState s3 (bsR0PostUSym.res.pc.eval s3 + ((base + 0x14c#64) - 0x1000#64))
  have hs4pc : s4.pc = base + 0x170#64 := by
    rw [SymState.toState_pc]; dsimp only [bsR0PostUSym.res, E.eval]
    exact bv_reloc_off base 0x14c#64 0x1024#64 0x170#64 (by decide)
  have hs4pr3 : RegsPreserved [.x5, .x18, .x19, .x20, .x21, .x23] s3 s4 := regsPreserved_of_sym bsPresR0PostU s3 _
  have hs4m3 : MemEqOutside [] s3 s4 := memEqOutside_of_sym_empty bsMemR0PostU s3 _
  have hs4m_d : MemEqOutside [(0x1240, 0x1260)] s s4 := hs3m_d.trans (sgMemEq_nil_weaken hs4m3)
  have hs4pr : RegsPreserved bsR0Clob s s4 := by
    intro r hr
    have hnot1 : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x20 ∧ r ≠ .x21 ∧ r ≠ .x23 := by
      simp only [bsR0Clob, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; tauto
    have hnotU : r ∉ unrankCwClob := by revert hr; cases r <;> decide
    rw [hs4pr3 r (by simp [hnot1]), hs3pr2 r hnotU]
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hnot1.1.symm]
    exact hs1pr r (by simp [hnot1])
  have hs4digs : BgsDigsInMem s4 (gd.roundDigits 0) 4 := by
    refine ⟨by change (unrankRec shape0 0 BGS_E0 (BgsCode.idx0 gd.rk0.val)).length = 4
               unfold unrankRec; simp [shape0]; unfold unrankRec; simp [shape0]
               unfold unrankRec; simp [shape0]; unfold unrankRec; simp [shape0]
               unfold unrankRec; simp [shape0],
            fun d hd => by rw [hs4m3 _ (by simp)]; have h := hs3digs d hd
                           have heq : unrankRec (bgsShapeOf 0) 0 (bgsShapeOf 0).E (wIdx 0 (gd.rank 0)) = gd.roundDigits 0 :=
                             gd_roundDigits_eq gd 0 (by decide)
                           rwa [heq] at h⟩
  have hs4_18 : s4.getReg .x18 = BitVec.ofNat 64 gd.uInit.val := by
    rw [SymState.toState_getReg]; dsimp only [bsR0PostUSym.res, RegFile.get, E.eval, Addr.eval]
    simpa [ADDR_UINIT] using hs3dm.2.2.2.1
  have hs4_23 : s4.getReg .x23 = ADDR_BGS_TOP := by rw [SymState.toState_getReg]; rfl
  have hloop := bs_r0_loop_spec hc skSeed gd carry sp' roots1 hsp8 hspLo hspHi 16 [] none [] le_rfl rfl s4 hs4pc
    (hsk.of_memEqOutside hs4m_d (by intro r hr; simp at hr; subst hr; left; omega) (by intro r hr; simp at hr; subst hr; left; omega))
    (hro.of_memEqOutside hs4m_d (by intro r hr; simp at hr; subst hr; decide))
    (hs3dm.of_memEqOutside hs4m3 (by simp)) hs4digs
    (hroots1.of_memEqOutside hs4m_d (by decide) (by intro r hr; simp at hr; subst hr; left; decide))
    (nodeArrayAt_nil s4 ADDR_BGS_TOP) (fun h => by omega)
    ((hs4pr .x2 (by decide)).trans hsp) ((hs4pr .x8 (by decide)).trans h8)
    hs4_18
    (by rw [SymState.toState_getReg]; dsimp only [bsR0PostUSym.res, RegFile.get, E.eval, Addr.eval]
        simpa [ADDR_LEAVES] using hs3dm.2.2.2.2.1 0 (by decide))
    (by rw [SymState.toState_getReg]; rfl) (by rw [SymState.toState_getReg]; rfl) hs4_23
  exact (SimRun.steps_then (((hblk0.trans hjal).trans hstU).trans hblkP) hloop).conseq
    (by dsimp only [bsR0PreSym.res, bsR0PostUSym.res]; omega) (by
      rintro t res c ⟨c', ⟨htpc, htpr, htm, htarr, hted, hst', hcyc'⟩, _, rfl⟩ _
      exact ⟨htpc, hs4pr.sgComp (htpr.sgWeaken (by decide)),
        (htpr .x18 (by decide)).trans hs4_18, (htpr .x23 (by decide)).trans hs4_23,
        (hs4m_d.sgWeaken (by intro r hr; simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩)).trans
          (htm.sgWeaken (by intro r hr; exact ⟨_, List.mem_cons_of_mem _ hr, le_rfl, le_rfl⟩)),
        htarr, hted,
        by dsimp only [ExecCost.add, bsR0PreSym.res, bsR0PostUSym.res] at *; omega,
        by dsimp only [ExecCost.add, bsR0PreSym.res, bsR0PostUSym.res] at *; omega⟩)

end ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR0
