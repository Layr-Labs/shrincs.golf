import ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11

/-!
# `M167_2832` BGS Sign Middle Rounds Proof (`SgBgsSignMid.lean`)

Phase 2 of `bgs_sign` (`39..75`, `+0x9c` → `+0x130`): middle rounds `10..1` ping-ponging
between `ADDR_BGS_ROWA` and `ADDR_BGS_ROWB` and writing edges to `NARR[9..48]`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignMid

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

private def bsMidInitBlk  : List (BitVec 32) := (CODE_bgs_sign.drop 39).take 1
private def bsMidPreBlk   : List (BitVec 32) := (CODE_bgs_sign.drop 40).take 8
private def bsMidPostUBlk : List (BitVec 32) := (CODE_bgs_sign.drop 49).take 11
private def bsMidOwABlk   : List (BitVec 32) := (CODE_bgs_sign.drop 60).take 5
private def bsMidOwActBlk : List (BitVec 32) := (CODE_bgs_sign.drop 65).take 1
private def bsMidOwBBlk   : List (BitVec 32) := (CODE_bgs_sign.drop 66).take 2
private def bsMidOwCBlk   : List (BitVec 32) := (CODE_bgs_sign.drop 69).take 2
private def bsMidSwapBlk  : List (BitVec 32) := (CODE_bgs_sign.drop 71).take 5

shrincs_block bsMidInitSym  := symRun {} bsMidInitBlk  0x1000#64 4
shrincs_block bsMidPreSym   := symRun {} bsMidPreBlk   0x1000#64 12
shrincs_block bsMidPostUSym := symRun {} bsMidPostUBlk 0x1000#64 16
shrincs_block bsMidOwASym   := symRun {} bsMidOwABlk   0x1000#64 8
shrincs_block bsMidOwActSym := symRun {} bsMidOwActBlk 0x1000#64 4
shrincs_block bsMidOwBSym   := symRun {} bsMidOwBBlk   0x1000#64 4
shrincs_block bsMidOwCSym   := symRun {} bsMidOwCBlk   0x1000#64 4
shrincs_block bsMidSwapSym  := symRun {} bsMidSwapBlk  0x1000#64 8

private theorem bsIndepMidInit  : allPcIndep bsMidInitBlk  = true := rfl
private theorem bsIndepMidPre   : allPcIndep bsMidPreBlk   = true := rfl
private theorem bsIndepMidPostU : allPcIndep bsMidPostUBlk = true := rfl
private theorem bsIndepMidOwA   : allPcIndep bsMidOwABlk   = true := rfl
private theorem bsIndepMidOwAct : allPcIndep bsMidOwActBlk = true := rfl
private theorem bsIndepMidOwB   : allPcIndep bsMidOwBBlk   = true := rfl
private theorem bsIndepMidOwC   : allPcIndep bsMidOwCBlk   = true := rfl
private theorem bsIndepMidSwap  : allPcIndep bsMidSwapBlk  = true := rfl

private theorem bsPresMidInit  : regFilePreserved [.x22] bsMidInitSym.res.st.regs = true := rfl
private theorem bsPresMidPre   : regFilePreserved [.x5, .x6, .x10, .x11, .x12] bsMidPreSym.res.st.regs = true := rfl
private theorem bsPresMidPostU : regFilePreserved [.x5, .x6, .x18, .x19, .x20, .x21] bsMidPostUSym.res.st.regs = true := rfl
private theorem bsPresMidOwA   : regFilePreserved [.x10, .x11, .x12, .x13] bsMidOwASym.res.st.regs = true := rfl
private theorem bsPresMidOwAct : regFilePreserved [.x13] bsMidOwActSym.res.st.regs = true := rfl
private theorem bsPresMidOwB   : regFilePreserved [.x14] bsMidOwBSym.res.st.regs = true := rfl
private theorem bsPresMidOwC   : regFilePreserved [.x20] bsMidOwCSym.res.st.regs = true := rfl
private theorem bsPresMidSwap  : regFilePreserved [.x5, .x8, .x9, .x22] bsMidSwapSym.res.st.regs = true := rfl

private theorem bsMemMidInit  : bsMidInitSym.res.st.mem  = [] := rfl
private theorem bsMemMidPre   : bsMidPreSym.res.st.mem   = [] := rfl
private theorem bsMemMidPostU : bsMidPostUSym.res.st.mem = [] := rfl
private theorem bsMemMidOwA   : bsMidOwASym.res.st.mem   = [] := rfl
private theorem bsMemMidOwAct : bsMidOwActSym.res.st.mem = [] := rfl
private theorem bsMemMidOwB   : bsMidOwBSym.res.st.mem   = [] := rfl
private theorem bsMemMidOwC   : bsMidOwCSym.res.st.mem   = [] := rfl
private theorem bsMemMidSwap  : bsMidSwapSym.res.st.mem  = [] := rfl

private theorem bs_mid_ow_spec {image : Image} (hc : BgsSignCode image)
    (skSeed : BitVec 128) (gd : GoodDigest) (carry : Word) (sp' nrBase crBase : Word)
    (ri : Nat) (nextRoots : List Node)
    (hri1 : 1 ≤ ri) (hri10 : ri ≤ 10)
    (hping : (nrBase = ADDR_BGS_ROWA ∧ crBase = ADDR_BGS_ROWB) ∨ (nrBase = ADDR_BGS_ROWB ∧ crBase = ADDR_BGS_ROWA))
    (hsp8 : sp'.toNat % 8 = 0) (hspLo : 0xf0100 ≤ sp'.toNat) (hspHi : sp'.toNat ≤ RODATA_LO) :
    ∀ (rem : Nat) (roots : List Node) (gdAcc : Option Node) (edsAcc : List Node)
      (hrem : rem ≤ 256) (hlen : roots.length = 2 * (256 - rem)) (s : MachineState),
      s.pc = SG_PC_bgs_sign + (if rem = 0 then 0x11c#64 else 0xf0#64) →
      SkSeedInMem s skSeed →
      RodataAt s →
      DecodedHMsgAt s gd carry →
      BgsDigsInMem s (gd.roundDigits ri) 4 →
      NodeArrayAt s nrBase 512 nextRoots →
      NodeArrayAt s crBase (2 * (256 - rem)) roots.reverse →
      (gd.owner ri < 256 - rem → NodeArrayAt s (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + 4 * ri))) 4 edsAcc) →
      s.getReg .x2  = sp' →
      s.getReg .x8  = nrBase →
      s.getReg .x9  = crBase →
      s.getReg .x18 = BitVec.ofNat 64 (gd.owner ri) →
      s.getReg .x19 = BitVec.ofNat 64 (gd.leaf ri) →
      s.getReg .x20 = BitVec.ofNat 64 (256 - rem) →
      s.getReg .x21 = 256#64 →
      s.getReg .x22 = BitVec.ofNat 64 ri →
      SimRun image s
        (bgsBuildRoundOwnersM skSeed gd.posNat ri 256 (gd.owner ri) (gd.leaf ri) nextRoots (gd.roundDigits ri)
          rem roots gdAcc edsAcc)
        (rem * 9612)
        (fun t res c =>
          t.pc = SG_PC_bgs_sign + 0x11c#64 ∧
          RegsPreserved bsOwClob s t ∧
          MemEqOutside (bsRoundRange sp' crBase ri) s t ∧
          NodeArrayAt t crBase 512 res.1 ∧
          NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + 4 * ri))) 4 res.2.2 ∧
          c.steps ≤ rem * 9612 ∧
          c.cycles ≤ rem * 42512) := by
  have hroLo : RODATA_LO = 0xfff700 := rfl
  have hpos : gd.posNat < 2 ^ 40 := by have := htPosToNat_lt gd.htPos; dsimp only [GoodDigest.posNat]; omega
  have how_op : gd.owner ri < 256 := gd_owner_lt gd ri
  have hri11 : ri ≠ 11 := by omega
  have hri0  : ri ≠ 0  := by omega
  have hL4 : bgsRoundL ri = 4 := by simp [bgsRoundL, hri11]
  have hsh1 : bgsShapeIdx ri = 1 := by simp [bgsShapeIdx, hri0, hri11]
  have hlf_op : gd.leaf ri < 16 := by simpa [hL4] using gd_leaf_lt gd ri (by omega)
  have hbase_bd : (nrBase.toNat % 8 = 0 ∧ 0x80000 ≤ nrBase.toNat ∧ nrBase.toNat + 32 * 512 ≤ 0x88000) ∧
      (crBase.toNat % 8 = 0 ∧ 0x80000 ≤ crBase.toNat ∧ crBase.toNat + 32 * 512 ≤ 0x88000) ∧
      (nrBase.toNat + 32 * 512 ≤ crBase.toNat ∨ crBase.toNat + 32 * 512 ≤ nrBase.toNat) := by
    rcases hping with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  set base := SG_PC_bgs_sign
  intro rem
  induction rem with
  | zero =>
    intro roots gdAcc edsAcc _ hlen s hpc _ _ _ _ _ harr heds _ _ _ _ _ _ _ _
    simp only [Nat.sub_zero, ↓reduceIte, Nat.zero_mul, Nat.reduceMul] at hpc hlen harr heds ⊢
    exact (SimRun.of_steps_val (roots.reverse, gdAcc, edsAcc) (Steps.refl s)).conseq le_rfl (by
      rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
      exact ⟨hpc, fun _ _ => rfl, fun _ _ => rfl, harr, heds how_op, le_rfl, le_rfl⟩)
  | succ rem' ih =>
    intro roots gdAcc edsAcc hrem hlen s hpc hsk hro hdm hdigs hnr harr heds hsp h8 h9 h18 h19 h20 h21 h22
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hpc
    set ow := 256 - (rem' + 1)
    have how : ow < 256 := by omega
    set act : Option Nat := if ow = gd.owner ri then some (gd.leaf ri) else none
    set outPtr : Word := crBase + BitVec.ofNat 64 (32 * (2 * ow))
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    have hout_n : outPtr.toNat = crBase.toNat + 32 * (2 * ow) := by
      dsimp only [outPtr]; rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hblkA := symRun_reloc bsMidOwASym bsIndepMidOwA (CodeAt.sub hc.bgsSign 60 5 (by decide)) s hpc (by trivial)
    set s1 := bsMidOwASym.res.st.toState s (bsMidOwASym.res.pc.eval s + ((base + 0xf0#64) - 0x1000#64))
    have hs1pr : RegsPreserved [.x10, .x11, .x12, .x13] s s1 := regsPreserved_of_sym bsPresMidOwA s _
    have hs1m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty bsMemMidOwA s _
    obtain ⟨stAct, cycAct, s2, hstAct, hstAct_le, hcycAct_le, hs2pc, hs2pr1, hs2m1, hs2_13⟩ :
        ∃ stAct cycAct s2, Steps image s1 stAct cycAct s2 ∧ stAct ≤ 1 ∧ cycAct ≤ 1 ∧
          s2.pc = base + 0x108#64 ∧ RegsPreserved [.x13] s1 s2 ∧ MemEqOutside [] s1 s2 ∧
          s2.getReg .x13 = optActiveWord act := by
      by_cases heq : ow = gd.owner ri
      · have hs1pc : s1.pc = base + 0x104#64 := by
          rw [SymState.toState_pc]; dsimp only [bsMidOwASym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [h20, h18, heq]; exact bne_self_eq_false _)]
          dsimp only [E.eval]; exact bv_reloc_off base 0xf0#64 0x1014#64 0x104#64 (by decide)
        have hblkAct := symRun_reloc bsMidOwActSym bsIndepMidOwAct (CodeAt.sub hc.bgsSign 65 1 (by decide)) s1 hs1pc (by trivial)
        set s2 := bsMidOwActSym.res.st.toState s1 (bsMidOwActSym.res.pc.eval s1 + ((base + 0x104#64) - 0x1000#64))
        refine ⟨_, _, s2, hblkAct, by dsimp only [bsMidOwActSym.res]; decide, by dsimp only [bsMidOwActSym.res]; decide,
          by rw [SymState.toState_pc]; dsimp only [bsMidOwActSym.res, E.eval]; exact bv_reloc_off base 0x104#64 0x1004#64 0x108#64 (by decide),
          regsPreserved_of_sym bsPresMidOwAct s1 _, memEqOutside_of_sym_empty bsMemMidOwAct s1 _,
          by rw [SymState.toState_getReg]; dsimp only [bsMidOwActSym.res, RegFile.get, E.eval]
             rw [hs1pr .x19 (by simp), h19, optActiveWord_ite, if_pos heq]⟩
      · have hne : BitVec.ofNat 64 ow ≠ BitVec.ofNat 64 (gd.owner ri) := fun h => heq (by
          have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact this)
        refine ⟨0, 0, s1, Steps.refl s1, by omega, by omega,
          by rw [SymState.toState_pc]; dsimp only [bsMidOwASym.res]
             rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [h20, h18]; simp [hne])]
             dsimp only [E.eval]; exact bv_reloc_off base 0xf0#64 0x1018#64 0x108#64 (by decide),
          fun _ _ => rfl, fun _ _ => rfl,
          by rw [SymState.toState_getReg]; dsimp only [bsMidOwASym.res, RegFile.get, E.eval]
             rw [optActiveWord_ite, if_neg heq]⟩
    have hblkB := symRun_reloc bsMidOwBSym bsIndepMidOwB (CodeAt.sub hc.bgsSign 66 2 (by decide)) s2 hs2pc (by trivial)
    set s3 := bsMidOwBSym.res.st.toState s2 (bsMidOwBSym.res.pc.eval s2 + ((base + 0x108#64) - 0x1000#64))
    have hs3pc : s3.pc = base + 0x110#64 := by
      rw [SymState.toState_pc]; dsimp only [bsMidOwBSym.res, E.eval]
      exact bv_reloc_off base 0x108#64 0x1008#64 0x110#64 (by decide)
    have hs3pr2 : RegsPreserved [.x14] s2 s3 := regsPreserved_of_sym bsPresMidOwB s2 _
    have hs3m2 : MemEqOutside [] s2 s3 := memEqOutside_of_sym_empty bsMemMidOwB s2 _
    have hjal := bs_jal hc.bgsSign 68 0xa6dff0ef#32 0x1ffa6c#21 rfl rfl s3 hs3pc
    set s4 := (s3.setReg .x1 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 0x1ffa6c#21)
    have hs4pc : s4.pc = SG_PC_bgs_build_owner := by dsimp only [s4, MachineState.setPC]; rw [hs3pc]; decide
    have hs4_ra : s4.getReg .x1 = base + 0x114#64 := by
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
    have hbbo := bgsBuildOwner_spec hc.toBgsOwnerCode skSeed gd.posNat ri ow nextRoots act (gd.roundDigits ri)
      nrBase outPtr sp' hpos (by omega) how
      (fun al hal => by dsimp only [act] at hal; split_ifs at hal; simp at hal; subst hal; simpa [hL4] using hlf_op)
      (gd_roundDigits_le gd ri (by omega)) (fun _ => by have := hbase_bd.1; omega)
      (by rw [hout_n]; omega) (by rw [hout_n]; omega) (by rw [hout_n]; unfold bboOutLen; split_ifs <;> omega)
      (fun _ => by rw [hout_n]; omega)
      hsp8 hspLo hspHi s4 hs4pc
      (hro.of_memEqOutside hs4m (by simp))
      (hsk.of_memEqOutside hs4m (by simp) (by simp))
      ((hs4m ADDR_POS (by simp)).trans hdm.1)
      (fun _ => hnr.of_memEqOutside hs4m (by simp [MEMORY_BYTES]; omega) (by simp))
      (fun _ => by rw [hsh1]; exact hdigs.of_memEqOutside (by decide) hs4m (by simp))
      ((hs4pr .x2 (by decide)).trans hsp)
      (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hs3pr2 .x10 (by simp), hs2pr1 .x10 (by simp), SymState.toState_getReg]
          dsimp only [bsMidOwASym.res, RegFile.get, E.eval]; exact h22)
      (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hs3pr2 .x11 (by simp), hs2pr1 .x11 (by simp), SymState.toState_getReg]
          dsimp only [bsMidOwASym.res, RegFile.get, E.eval]; exact h20)
      (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hs3pr2 .x12 (by simp), hs2pr1 .x12 (by simp), SymState.toState_getReg]
          dsimp only [bsMidOwASym.res, RegFile.get, E.eval]; exact h8)
      (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hs3pr2 .x13 (by simp)]; exact hs2_13)
      (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            SymState.toState_getReg]; dsimp only [bsMidOwBSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [sh_6, hs2pr1 .x9 (by simp), hs1pr .x9 (by simp), h9,
              hs2pr1 .x20 (by simp), hs1pr .x20 (by simp), h20]
          exact bv_outptr6_eq crBase ow how)
    have hrun1 := SimRun.steps_then hpre_st hbbo
    have hbind := hrun1.bind
      (ideal₂ := fun rO =>
        bgsBuildRoundOwnersM skSeed gd.posNat ri 256 (gd.owner ri) (gd.leaf ri) nextRoots (gd.roundDigits ri)
          rem' (rO.1.reverse ++ roots) (if ow = gd.owner ri then rO.2.1 else gdAcc) (if ow = gd.owner ri then rO.2.2 else edsAcc))
      (m₂ := 2 + rem' * 9612)
      (P₂ := fun _ _ _ t res c2 =>
        t.pc = base + 0x11c#64 ∧
        RegsPreserved bsOwClob s t ∧
        MemEqOutside (bsRoundRange sp' crBase ri) s t ∧
        NodeArrayAt t crBase 512 res.1 ∧
        NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + 4 * ri))) 4 res.2.2 ∧
        c2.steps ≤ 2 + rem' * 9612 ∧
        c2.cycles ≤ 2 + rem' * 42512)
      (fun s5 rO _ hP5 _ => by
        obtain ⟨c5', ⟨hs5pc, hs5pr4, _, hs5m4, hs5out, _, hs5ed, _, _⟩, _, rfl⟩ := hP5
        have hs5pc' : s5.pc = base + 0x114#64 := by rw [hs5pc, hs4_ra]; decide
        have hs5pr : RegsPreserved bsOwClob s s5 :=
          (hs4pr.sgWeaken (by decide)).sgComp (hs5pr4.sgWeaken (by decide))
        have hs5m_bbo : MemEqOutside (bboRange sp' outPtr ri act.isSome) s s5 :=
          (sgMemEq_nil_weaken hs4m).trans hs5m4
        have hs5m_rnd : MemEqOutside (bsRoundRange sp' crBase ri) s s5 :=
          hs5m_bbo.sgWeaken (bboRange_sub_bsRoundRange sp' crBase outPtr ri ow 256 act.isSome (by simp [hri0]) how
            (by rw [hout_n, if_neg hri0]; omega))
        have hblkC := symRun_reloc bsMidOwCSym bsIndepMidOwC (CodeAt.sub hc.bgsSign 69 2 (by decide)) s5 hs5pc' (by trivial)
        set s6 := bsMidOwCSym.res.st.toState s5 (bsMidOwCSym.res.pc.eval s5 + ((base + 0x114#64) - 0x1000#64))
        have hs6pr5 : RegsPreserved [.x20] s5 s6 := regsPreserved_of_sym bsPresMidOwC s5 _
        have hs6m5 : MemEqOutside [] s5 s6 := memEqOutside_of_sym_empty bsMemMidOwC s5 _
        have hs5_20 : s5.getReg .x20 = BitVec.ofNat 64 ow := (hs5pr4 .x20 (by decide)).trans ((hs4pr .x20 (by decide)).trans h20)
        have hs5_21 : s5.getReg .x21 = 256#64 := (hs5pr4 .x21 (by decide)).trans ((hs4pr .x21 (by decide)).trans h21)
        have hs6_20 : s6.getReg .x20 = BitVec.ofNat 64 (256 - rem') := by
          rw [SymState.toState_getReg]; dsimp only [bsMidOwCSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hs5_20]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl,
            bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hs6pc : s6.pc = base + (if rem' = 0 then 0x11c#64 else 0xf0#64) := by
          rw [SymState.toState_pc]; dsimp only [bsMidOwCSym.res]
          by_cases hr0 : rem' = 0
          · rw [if_pos hr0, sgEval_ite_false (by
              dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs5_20, hs5_21]
              have : (BitVec.ofNat 64 ow + 1#64).toNat = 256 := by
                rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp; omega
              simp [BitVec.ult, this])]
            dsimp only [E.eval]; exact bv_reloc_off base 0x114#64 0x1008#64 0x11c#64 (by decide)
          · rw [if_neg hr0, sgEval_ite_true (by
              dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs5_20, hs5_21]
              have : (BitVec.ofNat 64 ow + 1#64).toNat = ow + 1 := by
                rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp; omega
              simp [BitVec.ult, this]; omega)]
            dsimp only [E.eval]; exact bv_reloc_off base 0x114#64 0x0fdc#64 0xf0#64 (by decide)
        have hs6m_rnd : MemEqOutside (bsRoundRange sp' crBase ri) s s6 :=
          hs5m_rnd.trans (sgMemEq_nil_weaken hs6m5)
        have hs6m_bbo : MemEqOutside (bboRange sp' outPtr ri act.isSome) s s6 :=
          hs5m_bbo.trans (sgMemEq_nil_weaken hs6m5)
        have hs6pr : RegsPreserved bsOwClob s s6 := hs5pr.sgComp (hs6pr5.sgWeaken (by decide))
        have hs6out : NodeArrayAt s6 outPtr 2 rO.1 := by
          have h := hs5out.of_memEqOutside hs6m5 (by rw [hout_n, hms]; unfold bboTopLen; split_ifs <;> omega) (by simp)
          simpa [bboTopLen, hri0] using h
        have hs6arr : NodeArrayAt s6 crBase (2 * (256 - rem')) (rO.1.reverse ++ roots).reverse := by
          rw [List.reverse_append, List.reverse_reverse, show 2 * (256 - rem') = 2 * ow + 2 by omega]
          have harr_old : NodeArrayAt s6 crBase (2 * ow) roots.reverse :=
            harr.of_memEqOutside hs6m_bbo (by simp [MEMORY_BYTES]; omega)
              (fun r hr => by
                unfold bboRange at hr; rw [if_neg hri11] at hr
                split_ifs at hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                · rcases hr with rfl | rfl | rfl | rfl | rfl <;> (try simp only [bboOutLen, hri0, ↓reduceIte]) <;> omega
                · rcases hr with rfl | rfl | rfl | rfl <;> (try simp only [bboOutLen, hri0, ↓reduceIte]) <;> omega)
          exact nodeArrayAt_append harr_old hs6out
        have hs6eds : gd.owner ri < 256 - rem' →
            NodeArrayAt s6 (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + 4 * ri))) 4 (if ow = gd.owner ri then rO.2.2 else edsAcc) := by
          intro hlt
          by_cases heq : ow = gd.owner ri
          · rw [if_pos heq]
            have hed : NodeArrayAt s5 (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + 4 * ri))) 4 rO.2.2 := by
              simpa [hL4] using hs5ed (by dsimp only [act]; rw [if_pos heq]; rfl)
            exact hed.of_memEqOutside hs6m5 (by rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_NARR, MEMORY_BYTES]; omega) (by simp)
          · rw [if_neg heq]
            have haF : act.isSome = false := by dsimp only [act]; rw [if_neg heq]; rfl
            exact (heds (by omega)).of_memEqOutside hs6m_bbo
              (by rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_NARR, MEMORY_BYTES]; omega)
              (fun r hr => by unfold bboRange at hr; rw [haF] at hr; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                              rcases hr with rfl | rfl | rfl | rfl <;> (rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_NARR, bboOutLen, hri0]; try omega))
        have hrec := ih (rO.1.reverse ++ roots) (if ow = gd.owner ri then rO.2.1 else gdAcc)
          (if ow = gd.owner ri then rO.2.2 else edsAcc) (by omega) (by simp [hlen, hs6out.1]; omega) s6 hs6pc
          (hsk.of_memEqOutside hs6m_rnd
            (fun r hr => by unfold bsRoundRange at hr; simp only [hri11, hri0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
            (fun r hr => by unfold bsRoundRange at hr; simp only [hri11, hri0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega))
          (hro.of_memEqOutside hs6m_rnd
            (fun r hr => by unfold bsRoundRange at hr; simp only [hri11, hri0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega))
          (hdm.of_memEqOutside hs6m_rnd
            (fun r hr => by unfold bsRoundRange at hr; simp only [hri11, hri0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega))
          (hdigs.of_memEqOutside (by decide) hs6m_rnd
            (fun r hr => by unfold bsRoundRange at hr; simp only [hri11, hri0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega))
          (hnr.of_memEqOutside hs6m_rnd (by simp [MEMORY_BYTES]; omega)
            (fun r hr => by unfold bsRoundRange at hr; simp only [hri11, hri0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega))
          hs6arr hs6eds
          ((hs6pr .x2 (by decide)).trans hsp) ((hs6pr .x8 (by decide)).trans h8)
          ((hs6pr .x9 (by decide)).trans h9) ((hs6pr .x18 (by decide)).trans h18)
          ((hs6pr .x19 (by decide)).trans h19) hs6_20
          ((hs6pr .x21 (by decide)).trans h21) ((hs6pr .x22 (by decide)).trans h22)
        exact (SimRun.steps_then hblkC hrec).conseq (by dsimp only [bsMidOwCSym.res]; omega) (by
          rintro t res c ⟨c', ⟨htpc, htpr, htm, htarr, hted, hst', hcyc'⟩, _, rfl⟩ _
          exact ⟨htpc, hs6pr.sgComp htpr, hs6m_rnd.trans htm, htarr, hted,
            by dsimp only [ExecCost.add, bsMidOwCSym.res] at *; omega,
            by dsimp only [ExecCost.add, bsMidOwCSym.res] at *; omega⟩))
    refine hbind.conseq (m₂ := (rem' + 1) * 9612)
      (by dsimp only [bsMidOwASym.res, bsMidOwBSym.res, bboMaxSteps]; simp [hri11, hri0]; omega) ?_
    rintro t res c ⟨_, rO, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, hst1, hcyc1⟩, _, rfl⟩, _,
      ⟨htpc, htpr, htm, htarr, hted, hst2, hcyc2⟩, _, rfl⟩ _
    exact ⟨htpc, htpr, htm, htarr, hted,
      by dsimp only [ExecCost.add, bsMidOwASym.res, bsMidOwBSym.res, bboMaxSteps] at *; simp [hri11, hri0] at hst1; omega,
      by dsimp only [ExecCost.add, bsMidOwASym.res, bsMidOwBSym.res, bboMaxCycles] at *; simp [hri11, hri0] at hcyc1; omega⟩

private theorem bs_mid_loop_spec {image : Image} (hc : BgsSignCode image)
    (skSeed : BitVec 128) (gd : GoodDigest) (carry : Word) (sp' : Word)
    (hsp8 : sp'.toNat % 8 = 0) (hspLo : 0xf0100 ≤ sp'.toNat) (hspHi : sp'.toNat ≤ RODATA_LO) :
    ∀ (rem : Nat) (nrBase crBase : Word) (nextRoots edgesAcc : List Node)
      (hrem : rem ≤ 10)
      (hping : (nrBase = ADDR_BGS_ROWA ∧ crBase = ADDR_BGS_ROWB) ∨ (nrBase = ADDR_BGS_ROWB ∧ crBase = ADDR_BGS_ROWA))
      (s : MachineState),
      s.pc = SG_PC_bgs_sign + (if rem = 0 then 0x130#64 else 0xa0#64) →
      SkSeedInMem s skSeed →
      RodataAt s →
      DecodedHMsgAt s gd carry →
      NodeArrayAt s nrBase 512 nextRoots →
      NodeArrayAt s (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + 4 * (rem + 1)))) (4 * (10 - rem) + 2) edgesAcc →
      s.getReg .x2  = sp' →
      s.getReg .x8  = nrBase →
      s.getReg .x9  = crBase →
      s.getReg .x22 = BitVec.ofNat 64 rem →
      SimRun image s
        (bgsBuildMiddleRoundsM skSeed gd rem nextRoots edgesAcc)
        (rem * 2461500)
        (fun t res c =>
          t.pc = SG_PC_bgs_sign + 0x130#64 ∧
          RegsPreserved bsMidClob s t ∧
          t.getReg .x8 = (if rem % 2 = 0 then nrBase else crBase) ∧
          MemEqOutside (bsMidRange sp' rem) s t ∧
          NodeArrayAt t (if rem % 2 = 0 then nrBase else crBase) 512 res.1 ∧
          NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 9)) 42 res.2 ∧
          c.steps ≤ rem * 2461500 ∧
          c.cycles ≤ rem * 10884000) := by
  have hroLo : RODATA_LO = 0xfff700 := rfl
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set base := SG_PC_bgs_sign
  intro rem
  induction rem with
  | zero =>
    intro nrBase crBase nextRoots edgesAcc _ _ s hpc _ _ _ hnr heds _ h8 _ _
    simp only [↓reduceIte, Nat.zero_mod, Nat.zero_mul] at hpc heds ⊢
    exact (SimRun.of_steps_val (nextRoots, edgesAcc) (Steps.refl s)).conseq le_rfl (by
      rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
      exact ⟨hpc, fun _ _ => rfl, h8, fun _ _ => rfl, hnr, heds, le_rfl, le_rfl⟩)
  | succ rem' ih =>
    intro nrBase crBase nextRoots edgesAcc hrem hping s hpc hsk hro hdm hnr heds hsp h8 h9 h22
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hpc
    set ri := rem' + 1
    have hri1 : 1 ≤ ri := by omega
    have hri10 : ri ≤ 10 := by omega
    have hri0 : ri ≠ 0 := by omega
    have hri11 : ri ≠ 11 := by omega
    have hsh1 : bgsShapeIdx ri = 1 := by simp [bgsShapeIdx, hri0, hri11]
    have hcr_bd : 0x80000 ≤ crBase.toNat ∧ crBase.toNat + 64 * 256 ≤ 0x88000 := by
      rcases hping with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hblk0 := symRun_reloc bsMidPreSym bsIndepMidPre (CodeAt.sub hc.bgsSign 40 8 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, bsMidPreSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [sh_3, h22, BitVec.add_comm _ 4576#64, bv_ri8_eq ADDR_BGS_RK ri (by omega)]
          exact bgsAccessValid8
            (by rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_BGS_RK]; omega)
            (by rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_BGS_RK]))
    set s1 := bsMidPreSym.res.st.toState s (bsMidPreSym.res.pc.eval s + ((base + 0xa0#64) - 0x1000#64))
    have hs1pc : s1.pc = base + 0xc0#64 := by
      rw [SymState.toState_pc]; dsimp only [bsMidPreSym.res, E.eval]
      exact bv_reloc_off base 0xa0#64 0x1020#64 0xc0#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x10, .x11, .x12] s s1 := regsPreserved_of_sym bsPresMidPre s _
    have hs1m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty bsMemMidPre s _
    have hjal := bs_jal hc.bgsSign 48 0x4b1000ef#32 0xcb0#21 rfl rfl s1 hs1pc
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0xcb0#21)
    have hs2pc : s2.pc = SG_PC_cw_wsearch := by dsimp only [s2, MachineState.setPC]; rw [hs1pc]; decide
    have hs2_ra : s2.getReg .x1 = base + 0xc4#64 := by
      dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1pc]; decide
    have hs2m : MemEqOutside [] s s2 :=
      hs1m.trans (fun _ _ => by dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg])
    obtain ⟨stU, cycU, s3, hstU, hcycU, hs3pc, hs3pr2, hs3m2, hs3digs⟩ :=
      wUnrankCw_spec_SG (outPtr := ADDR_BGS_DIGS) hc 1 (gd.rank ri) (by decide)
        (by rw [← hsh1]; exact gd_rank_lt gd ri (by omega))
        (by decide) (by decide) s2 hs2pc (hro.of_memEqOutside hs2m (by simp))
        (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              SymState.toState_getReg]; rfl)
        (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              SymState.toState_getReg]; dsimp only [bsMidPreSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
            rw [sh_3, h22, BitVec.add_comm _ 4576#64, bv_ri8_eq ADDR_BGS_RK ri (by omega)]; exact hdm.2.2.2.2.2.2 ri (by omega))
        (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              SymState.toState_getReg]; rfl)
    have hstU_le : stU ≤ 700 := le_trans (steps_le_cycles hstU) hcycU
    have hs3pc' : s3.pc = base + 0xc4#64 := by rw [hs3pc, hs2_ra]; decide
    have hs3m_d : MemEqOutside [(0x1240, 0x1260)] s s3 :=
      (sgMemEq_nil_weaken hs2m).trans (hs3m2.sgWeaken (by intro r hr; simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by decide, by decide⟩))
    have hs3dm : DecodedHMsgAt s3 gd carry := hdm.of_memEqOutside hs3m_d (by intro r hr; simp at hr; subst hr; right; decide)
    have hs3_22 : s3.getReg .x22 = BitVec.ofNat 64 ri := by
      rw [hs3pr2 .x22 (by decide)]; dsimp only [s2]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1pr .x22 (by simp), h22]
    have hblkP := symRun_reloc bsMidPostUSym bsIndepMidPostU (CodeAt.sub hc.bgsSign 49 11 (by decide)) s3 hs3pc'
      (by dsimp only [Result.obligs, Oblig.all, bsMidPostUSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [sh_3, hs3_22, BitVec.add_comm _ 4480#64, BitVec.add_comm _ 4384#64,
            bv_ri8_eq ADDR_OWNERS ri (by omega), bv_ri8_eq ADDR_LEAVES ri (by omega)]
          exact ⟨bgsAccessValid8
                   (by rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_LEAVES]; omega)
                   (by rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_LEAVES]),
                 bgsAccessValid8
                   (by rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_OWNERS]; omega)
                   (by rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_OWNERS])⟩)
    set s4 := bsMidPostUSym.res.st.toState s3 (bsMidPostUSym.res.pc.eval s3 + ((base + 0xc4#64) - 0x1000#64))
    have hs4pc : s4.pc = base + 0xf0#64 := by
      rw [SymState.toState_pc]; dsimp only [bsMidPostUSym.res, E.eval]
      exact bv_reloc_off base 0xc4#64 0x102c#64 0xf0#64 (by decide)
    have hs4pr3 : RegsPreserved [.x5, .x6, .x18, .x19, .x20, .x21] s3 s4 := regsPreserved_of_sym bsPresMidPostU s3 _
    have hs4m3 : MemEqOutside [] s3 s4 := memEqOutside_of_sym_empty bsMemMidPostU s3 _
    have hs4m_d : MemEqOutside [(0x1240, 0x1260)] s s4 := hs3m_d.trans (sgMemEq_nil_weaken hs4m3)
    have hs4pr : RegsPreserved bsRoundClob s s4 := by
      intro r hr
      have hnot1 : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x20 ∧ r ≠ .x21 := by
        simp only [bsRoundClob, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; tauto
      have hnotU : r ∉ unrankCwClob := by revert hr; cases r <;> decide
      rw [hs4pr3 r (by simp [hnot1]), hs3pr2 r hnotU]
      dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hnot1.1.symm]
      exact hs1pr r (by simp [hnot1])
    have hs4digs : BgsDigsInMem s4 (gd.roundDigits ri) 4 := by
      refine ⟨by have h := gd_roundDigits_eq gd ri (by omega); rw [hsh1] at h; rw [← h]
                 change (unrankRec shapeM 0 shapeM.E (BgsCode.idxM (gd.rank ri))).length = 4
                 unfold unrankRec; simp [shapeM]; unfold unrankRec; simp [shapeM]
                 unfold unrankRec; simp [shapeM]; unfold unrankRec; simp [shapeM]
                 unfold unrankRec; simp [shapeM],
              fun d hd => by rw [hs4m3 _ (by simp)]; have h := hs3digs d hd
                             have heq := gd_roundDigits_eq gd ri (by omega); rw [hsh1] at heq; rwa [heq] at h⟩
    have hpre_st := ((hblk0.trans hjal).trans hstU).trans hblkP
    have how_run := bs_mid_ow_spec hc skSeed gd carry sp' nrBase crBase ri nextRoots hri1 hri10 hping
      hsp8 hspLo hspHi 256 [] none [] le_rfl rfl s4 hs4pc
      (hsk.of_memEqOutside hs4m_d (by intro r hr; simp at hr; subst hr; left; omega) (by intro r hr; simp at hr; subst hr; left; omega))
      (hro.of_memEqOutside hs4m_d (by intro r hr; simp at hr; subst hr; decide))
      (hs3dm.of_memEqOutside hs4m3 (by simp)) hs4digs
      (hnr.of_memEqOutside hs4m_d (by rcases hping with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
        (by intro r hr; simp at hr; subst hr; left; rcases hping with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide))
      (nodeArrayAt_nil s4 crBase) (fun h => by omega)
      ((hs4pr .x2 (by decide)).trans hsp) ((hs4pr .x8 (by decide)).trans h8) ((hs4pr .x9 (by decide)).trans h9)
      (by rw [SymState.toState_getReg]; dsimp only [bsMidPostUSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
          rw [sh_3, hs3_22, BitVec.add_comm _ 4480#64, bv_ri8_eq ADDR_OWNERS ri (by omega)]; exact hs3dm.2.2.2.2.2.1 ri (by omega))
      (by rw [SymState.toState_getReg]; dsimp only [bsMidPostUSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
          rw [sh_3, hs3_22, BitVec.add_comm _ 4384#64, bv_ri8_eq ADDR_LEAVES ri (by omega)]; exact hs3dm.2.2.2.2.1 ri (by omega))
      (by rw [SymState.toState_getReg]; rfl) (by rw [SymState.toState_getReg]; rfl)
      ((hs4pr .x22 (by decide)).trans h22)
    have hrun1 := SimRun.steps_then hpre_st how_run
    have hbind := hrun1.bind
      (ideal₂ := fun rR => bgsBuildMiddleRoundsM skSeed gd rem' rR.1 (rR.2.2 ++ edgesAcc))
      (m₂ := 5 + rem' * 2461500)
      (P₂ := fun _ _ _ t res c2 =>
        t.pc = base + 0x130#64 ∧
        RegsPreserved bsMidClob s t ∧
        t.getReg .x8 = (if (rem' + 1) % 2 = 0 then nrBase else crBase) ∧
        MemEqOutside (bsMidRange sp' (rem' + 1)) s t ∧
        NodeArrayAt t (if (rem' + 1) % 2 = 0 then nrBase else crBase) 512 res.1 ∧
        NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 9)) 42 res.2 ∧
        c2.steps ≤ 5 + rem' * 2461500 ∧
        c2.cycles ≤ 5 + rem' * 10884000)
      (fun s5 rR _ hP5 _ => by
        obtain ⟨c5', ⟨hs5pc, hs5pr4, hs5m4, hs5cr, hs5ed, _, _⟩, _, rfl⟩ := hP5
        have hs5pr : RegsPreserved bsRoundClob s s5 := hs4pr.sgComp (hs5pr4.sgWeaken (by decide))
        have hs5_8  : s5.getReg .x8  = nrBase := (hs5pr .x8 (by decide)).trans h8
        have hs5_9  : s5.getReg .x9  = crBase := (hs5pr .x9 (by decide)).trans h9
        have hs5_22 : s5.getReg .x22 = BitVec.ofNat 64 ri := (hs5pr .x22 (by decide)).trans h22
        have hblkSw := symRun_reloc bsMidSwapSym bsIndepMidSwap (CodeAt.sub hc.bgsSign 71 5 (by decide)) s5 hs5pc (by trivial)
        set s6 := bsMidSwapSym.res.st.toState s5 (bsMidSwapSym.res.pc.eval s5 + ((base + 0x11c#64) - 0x1000#64))
        have hs6pr5 : RegsPreserved [.x5, .x8, .x9, .x22] s5 s6 := regsPreserved_of_sym bsPresMidSwap s5 _
        have hs6m5 : MemEqOutside [] s5 s6 := memEqOutside_of_sym_empty bsMemMidSwap s5 _
        have hs6pr : RegsPreserved bsMidClob s s6 :=
          (hs5pr.sgWeaken (by decide)).sgComp (hs6pr5.sgWeaken (by decide))
        have hs6_8 : s6.getReg .x8 = crBase := by
          rw [SymState.toState_getReg]; dsimp only [bsMidSwapSym.res, RegFile.get, E.eval]; exact hs5_9
        have hs6_9 : s6.getReg .x9 = nrBase := by
          rw [SymState.toState_getReg]; dsimp only [bsMidSwapSym.res, RegFile.get, E.eval]; exact hs5_8
        have hs6_22 : s6.getReg .x22 = BitVec.ofNat 64 rem' := by
          rw [SymState.toState_getReg]; dsimp only [bsMidSwapSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hs5_22]; apply BitVec.eq_of_toNat_eq
          rw [show (0xffffffffffffffff#64 : Word) = -(1#64) from rfl, ← BitVec.sub_eq_add_neg,
            BitVec.toNat_sub_of_le (by rw [BitVec.le_def, bv_ofNat_toNat_of_lt (by omega)]; simp; omega),
            bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; simp; omega
        have hs6pc : s6.pc = base + (if rem' = 0 then 0x130#64 else 0xa0#64) := by
          rw [SymState.toState_pc]; dsimp only [bsMidSwapSym.res]
          have hsub_eq : s5.getReg .x22 + 0xffffffffffffffff#64 = BitVec.ofNat 64 rem' := by
            rw [← hs6_22, SymState.toState_getReg]; rfl
          by_cases hr0 : rem' = 0
          · rw [if_pos hr0, sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hsub_eq, hr0]; rfl)]
            dsimp only [E.eval]; exact bv_reloc_off base 0x11c#64 0x1014#64 0x130#64 (by decide)
          · have hne0 : BitVec.ofNat 64 rem' ≠ 0#64 := fun h => hr0 (by
              have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simpa using this)
            rw [if_neg hr0, sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hsub_eq]; simp [hne0])]
            dsimp only [E.eval]; exact bv_reloc_off base 0x11c#64 0x0f84#64 0xa0#64 (by decide)
        have hs6m_one : MemEqOutside (bsRoundFullRange sp' crBase ri) s s6 :=
          (hs4m_d.sgWeaken (by intro r hr; simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩)).trans
            ((hs5m4.sgWeaken (by intro r hr; exact ⟨_, List.mem_cons_of_mem _ hr, le_rfl, le_rfl⟩)).trans
              (sgMemEq_nil_weaken hs6m5))
        have hs6m_mid : MemEqOutside (bsMidRange sp' (rem' + 1)) s s6 := hs6m_one.sgWeaken (by
          intro r hr; unfold bsRoundFullRange bsRoundRange at hr; simp only [hri11, hri0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
          unfold bsMidRange
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩
          · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), by omega, by omega⟩
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), hcr_bd.1, hcr_bd.2⟩
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))), le_rfl, le_rfl⟩
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))), le_rfl, le_rfl⟩)
        have hs6eds_old : NodeArrayAt s6 (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + 4 * (ri + 1)))) (4 * (10 - ri) + 2) edgesAcc :=
          heds.of_memEqOutside hs6m_one
            (by rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_NARR, MEMORY_BYTES]; omega)
            (fun r hr => by
              unfold bsRoundFullRange bsRoundRange at hr; simp only [hri11, hri0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
                (rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_NARR]; try omega))
        have hs6eds_new : NodeArrayAt s6 (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + 4 * ri))) (4 * (10 - rem') + 2) (rR.2.2 ++ edgesAcc) := by
          have hed5 := hs5ed.of_memEqOutside hs6m5
            (by rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_NARR, MEMORY_BYTES]; omega) (by simp)
          have haddr : ADDR_NARR + BitVec.ofNat 64 (32 * (5 + 4 * ri)) + BitVec.ofNat 64 (32 * 4) =
              ADDR_NARR + BitVec.ofNat 64 (32 * (5 + 4 * (ri + 1))) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega
          rw [show 4 * (10 - rem') + 2 = 4 + (4 * (10 - ri) + 2) by omega]
          exact nodeArrayAt_append hed5 (by rw [haddr]; exact hs6eds_old)
        have hping' : (crBase = ADDR_BGS_ROWA ∧ nrBase = ADDR_BGS_ROWB) ∨
            (crBase = ADDR_BGS_ROWB ∧ nrBase = ADDR_BGS_ROWA) :=
          hping.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)
        have hrec := ih crBase nrBase rR.1 (rR.2.2 ++ edgesAcc) (by omega) hping' s6 hs6pc
          (hsk.of_memEqOutside hs6m_mid
            (fun r hr => by unfold bsMidRange at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
            (fun r hr => by unfold bsMidRange at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega))
          (hro.of_memEqOutside hs6m_mid
            (fun r hr => by unfold bsMidRange at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega))
          (hdm.of_memEqOutside hs6m_mid
            (fun r hr => by unfold bsMidRange at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega))
          (hs5cr.of_memEqOutside hs6m5 (by simp [MEMORY_BYTES]; omega) (by simp))
          hs6eds_new
          ((hs6pr .x2 (by decide)).trans hsp) hs6_8 hs6_9 hs6_22
        have hpar : (if rem' % 2 = 0 then crBase else nrBase) = (if (rem' + 1) % 2 = 0 then nrBase else crBase) := by
          split_ifs <;> first | rfl | omega
        exact (SimRun.steps_then hblkSw hrec).conseq (by dsimp only [bsMidSwapSym.res]; omega) (by
          rintro t res c ⟨c', ⟨htpc, htpr, ht8, htm, htarr, hted, hst', hcyc'⟩, _, rfl⟩ _
          rw [hpar] at ht8 htarr
          exact ⟨htpc, hs6pr.sgComp htpr, ht8,
            hs6m_mid.trans (htm.sgWeaken (by
              intro r hr; unfold bsMidRange at hr ⊢; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
              · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩
              · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), le_rfl, by omega⟩
              · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), le_rfl, le_rfl⟩
              · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))), le_rfl, le_rfl⟩
              · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))), le_rfl, le_rfl⟩)),
            htarr, hted,
            by dsimp only [ExecCost.add, bsMidSwapSym.res] at *; omega,
            by dsimp only [ExecCost.add, bsMidSwapSym.res] at *; omega⟩))
    refine hbind.conseq (m₂ := (rem' + 1) * 2461500)
      (by dsimp only [bsMidPreSym.res, bsMidPostUSym.res]; omega) ?_
    rintro t res c ⟨_, rR, c1, c2, ⟨c1', ⟨_, _, _, _, _, hst1, hcyc1⟩, _, rfl⟩, _,
      ⟨htpc, htpr, ht8, htm, htarr, hted, hst2, hcyc2⟩, _, rfl⟩ _
    exact ⟨htpc, htpr, ht8, htm, htarr, hted,
      by dsimp only [ExecCost.add, bsMidPreSym.res, bsMidPostUSym.res] at *; omega,
      by dsimp only [ExecCost.add, bsMidPreSym.res, bsMidPostUSym.res] at *; omega⟩

/-- Full middle rounds `10..1` (`39..75`, `+0x9c` → `+0x130`). -/
theorem bs_mid_rounds_spec {image : Image} (hc : BgsSignCode image)
    (skSeed : BitVec 128) (gd : GoodDigest) (carry : Word) (sp' : Word)
    (roots11 eds11 : List Node)
    (hsp8 : sp'.toNat % 8 = 0) (hspLo : 0xf0100 ≤ sp'.toNat) (hspHi : sp'.toNat ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_sign + 0x9c#64)
    (hsk : SkSeedInMem s skSeed) (hro : RodataAt s) (hdm : DecodedHMsgAt s gd carry)
    (hroots : NodeArrayAt s ADDR_BGS_ROWA 512 roots11)
    (heds11 : NodeArrayAt s (ADDR_NARR + BitVec.ofNat 64 (32 * 49)) 2 eds11)
    (hsp : s.getReg .x2 = sp') (h8 : s.getReg .x8 = ADDR_BGS_ROWA) (h9 : s.getReg .x9 = ADDR_BGS_ROWB) :
    SimRun image s
      (bgsBuildMiddleRoundsM skSeed gd 10 roots11 eds11)
      24615010
      (fun t res c =>
        t.pc = SG_PC_bgs_sign + 0x130#64 ∧
        RegsPreserved bsMidClob s t ∧
        t.getReg .x8 = ADDR_BGS_ROWA ∧
        MemEqOutside (bsMidRange sp' 10) s t ∧
        NodeArrayAt t ADDR_BGS_ROWA 512 res.1 ∧
        NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 9)) 42 res.2 ∧
        c.steps ≤ 24615010 ∧
        c.cycles ≤ 108840010) := by
  set base := SG_PC_bgs_sign
  have hblk := symRun_reloc bsMidInitSym bsIndepMidInit (CodeAt.sub hc.bgsSign 39 1 (by decide)) s hpc (by trivial)
  set s1 := bsMidInitSym.res.st.toState s (bsMidInitSym.res.pc.eval s + ((base + 0x9c#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0xa0#64 := by
    rw [SymState.toState_pc]; dsimp only [bsMidInitSym.res, E.eval]
    exact bv_reloc_off base 0x9c#64 0x1004#64 0xa0#64 (by decide)
  have hs1pr : RegsPreserved [.x22] s s1 := regsPreserved_of_sym bsPresMidInit s _
  have hs1m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty bsMemMidInit s _
  have hloop := bs_mid_loop_spec hc skSeed gd carry sp' hsp8 hspLo hspHi
    10 ADDR_BGS_ROWA ADDR_BGS_ROWB roots11 eds11 le_rfl (Or.inl ⟨rfl, rfl⟩) s1 hs1pc
    (hsk.of_memEqOutside hs1m (by simp) (by simp))
    (hro.of_memEqOutside hs1m (by simp))
    (hdm.of_memEqOutside hs1m (by simp))
    (hroots.of_memEqOutside hs1m (by decide) (by simp))
    (heds11.of_memEqOutside hs1m (by decide) (by simp))
    ((hs1pr .x2 (by simp)).trans hsp) ((hs1pr .x8 (by simp)).trans h8) ((hs1pr .x9 (by simp)).trans h9)
    (by rw [SymState.toState_getReg]; rfl)
  exact (SimRun.steps_then hblk hloop).conseq (by dsimp only [bsMidInitSym.res]; omega) (by
    rintro t res c ⟨c', ⟨htpc, htpr, ht8, htm, htarr, hted, hst', hcyc'⟩, _, rfl⟩ _
    exact ⟨htpc, (hs1pr.sgWeaken (by decide)).sgComp htpr, ht8, (sgMemEq_nil_weaken hs1m).trans htm,
      htarr, hted, by dsimp only [ExecCost.add, bsMidInitSym.res] at *; omega,
      by dsimp only [ExecCost.add, bsMidInitSym.res] at *; omega⟩)

end ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignMid
