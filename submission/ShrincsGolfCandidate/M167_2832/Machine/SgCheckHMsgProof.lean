import ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof

/-!
# `M167_2832` Sign `check_hmsg` Specification (`SgCheckHMsgProof.lean`)

Proves `checkHMsg_spec` (`CODE_check_hmsg`, 40 insns) matching `hMsgCond`,
`hMsgGateVal % HMSG_T_MSG`, `lf3`, and `lf2`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgCheckHMsgProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ============================================================================
    SECTION 2: `check_hmsg` (40 insns) — Exact match to `hMsgCond`, `carry_msg`, `lf3`, `lf2`
    ============================================================================ -/

private def chm0    : List (BitVec 32) := CODE_check_hmsg.take 6
private def chm1    : List (BitVec 32) := (CODE_check_hmsg.drop 6).take 3
private def chm2    : List (BitVec 32) := (CODE_check_hmsg.drop 9).take 2
private def chm3    : List (BitVec 32) := (CODE_check_hmsg.drop 11).take 9
private def chm4    : List (BitVec 32) := (CODE_check_hmsg.drop 20).take 15
private def chmFail : List (BitVec 32) := (CODE_check_hmsg.drop 36).take 1

shrincs_block chm0Sym    := symRun {} chm0    0x1000#64 12
shrincs_block chm1Sym    := symRun {} chm1    0x1000#64 6
shrincs_block chm2Sym    := symRun {} chm2    0x1000#64 6
shrincs_block chm3Sym    := symRun {} chm3    0x1000#64 12
shrincs_block chm4Sym    := symRun {} chm4    0x1000#64 20
shrincs_block chmFailSym := symRun {} chmFail 0x1000#64 4

private theorem chmIndep0 : allPcIndep chm0 = true := rfl
private theorem chmIndep1 : allPcIndep chm1 = true := rfl
private theorem chmIndep2 : allPcIndep chm2 = true := rfl
private theorem chmIndep3 : allPcIndep chm3 = true := rfl
private theorem chmIndep4 : allPcIndep chm4 = true := rfl
private theorem chmIndepF : allPcIndep chmFail = true := rfl

def checkHMsgClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

theorem checkHMsgClob_sub_callerClob : ∀ r, r ∈ checkHMsgClob → r ∈ callerClob := by
  have h : ∀ x ∈ checkHMsgClob, x ∈ callerClob := by decide
  exact h

private theorem chmPres0 : regFilePreserved checkHMsgClob chm0Sym.res.st.regs = true := rfl
private theorem chmPres1 : regFilePreserved checkHMsgClob chm1Sym.res.st.regs = true := rfl
private theorem chmPres2 : regFilePreserved checkHMsgClob chm2Sym.res.st.regs = true := rfl
private theorem chmPres3 : regFilePreserved checkHMsgClob chm3Sym.res.st.regs = true := rfl
private theorem chmPres4 : regFilePreserved checkHMsgClob chm4Sym.res.st.regs = true := rfl
private theorem chmPresF : regFilePreserved checkHMsgClob chmFailSym.res.st.regs = true := rfl

private theorem chmMem0 : chm0Sym.res.st.mem = [] := rfl
private theorem chmMem1 : chm1Sym.res.st.mem = [] := rfl
private theorem chmMem2 : chm2Sym.res.st.mem = [] := rfl
private theorem chmMem3 : chm3Sym.res.st.mem = [] := rfl
private theorem chmMem4 : chm4Sym.res.st.mem = [] := rfl
private theorem chmMemF : chmFailSym.res.st.mem = [] := rfl

private theorem chm_fail_exit {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_check_hmsg) (s : MachineState) (hpc : s.pc = base + 0x90#64) :
    ∃ t, Steps image s 2 2 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved checkHMsgClob s t ∧
      MemEqOutside [] s t ∧
      t.getReg .x10 = 0#64 := by
  have hblkF := symRun_reloc chmFailSym chmIndepF (CodeAt.sub hcode 36 1 (by decide)) s hpc
    (by trivial)
  set s1 := chmFailSym.res.st.toState s (chmFailSym.res.pc.eval s + ((base + 0x90#64) - 0x1000#64))
  have hs1_pc : s1.pc = base + 0x94#64 := by
    rw [SymState.toState_pc]; dsimp only [chmFailSym.res, E.eval]
    exact bv_reloc_off base 0x90#64 0x1004#64 0x94#64 (by decide)
  have hret := Steps.of_ret hcode 37 rfl s1 hs1_pc
  set t := s1.setPC (s1.getReg .x1 &&& ~~~1#64)
  refine ⟨t, hblkF.trans hret, ?_,
    (regsPreserved_of_sym chmPresF s _).sgComp (fun _ _ => rfl),
    (memEqOutside_of_sym_empty chmMemF s _).trans (fun _ _ => rfl), ?_⟩
  · change s1.getReg .x1 &&& ~~~1#64 = s.getReg .x1 &&& ~~~1#64
    rw [regsPreserved_of_sym chmPresF s _ .x1 (by simp [checkHMsgClob])]
  · rfl

/-- Full specification of `check_hmsg` (`CODE_check_hmsg`, 40 insns). -/
theorem checkHMsg_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_check_hmsg)
    (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (hro : RodataAt s) (hout : HOutAt s ans) :
    ∃ st cyc t, Steps image s st cyc t ∧
      cyc ≤ 65 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved checkHMsgClob s t ∧
      MemEqOutside [] s t ∧
      (if hMsgCond ans then
        t.getReg .x10 = 1#64 ∧
        t.getReg .x11 = BitVec.ofNat 64 (hMsgGateVal ans % HMSG_T_MSG) ∧
        t.getReg .x12 = BitVec.ofNat 64 (mkGoodDigestOfAns ans).lf3.val ∧
        t.getReg .x13 = BitVec.ofNat 64 (mkGoodDigestOfAns ans).lf2.val
      else
        t.getReg .x10 = 0#64) := by
  have hc := hro.hmsgConsts
  have hbase_ro : (0xfff920#64 : Word) = DATA_BASE + RO_HMSG_CONSTS := by decide
  have hbase_ho : (0x1040#64 : Word) = ADDR_HOUT := by decide
  have hw0' : s.getMem (4096#64 + 64#64) = hMsgW0 ans := hout.1
  have hw1' : s.getMem (4096#64 + 72#64) = hMsgW1 ans := hout.2.1
  have hw2' : s.getMem (4096#64 + 80#64) = hMsgW2 ans := hout.2.2.1
  have hw3' : s.getMem (4096#64 + 88#64) = hMsgW3 ans := hout.2.2.2
  have hro_c0' : s.getMem (16777216#64 + 18446744073709549856#64) = BitVec.ofNat 64 HMSG_M1_LIM := hc.1
  have hro_c1' : s.getMem (16777216#64 + 18446744073709549864#64) = BitVec.ofNat 64 HMSG_M2_LIM := hc.2.1
  have hro_c2' : s.getMem (16777216#64 + 18446744073709549872#64) = BitVec.ofNat 64 HMSG_M1_BASE := hc.2.2.1
  have hro_c3' : s.getMem (16777216#64 + 18446744073709549880#64) = BitVec.ofNat 64 HMSG_NM5 := hc.2.2.2.1
  have hro_c4' : s.getMem (16777216#64 + 18446744073709549888#64) = BitVec.ofNat 64 HMSG_Q2 := hc.2.2.2.2.1
  have hro_c5' : s.getMem (16777216#64 + 18446744073709549896#64) = BitVec.ofNat 64 HMSG_GATE_LIM := hc.2.2.2.2.2.1
  have hro_c6' : s.getMem (16777216#64 + 18446744073709549904#64) = BitVec.ofNat 64 HMSG_T_MSG := hc.2.2.2.2.2.2.1
  have hro_c7' : s.getMem (16777216#64 + 18446744073709549912#64) = BitVec.ofNat 64 HMSG_POS_ODD := hc.2.2.2.2.2.2.2
  -- Block 0: 0..7 (rem54 < M1_LIM)
  have hblk0 := symRun_reloc chm0Sym chmIndep0 (CodeAt.sub hcode 0 6 (by decide)) s
    (by rw [hpc]; simp)
    (by dsimp only [Result.obligs, Oblig.all, chm0Sym.res, Oblig.holds, Addr.eval, E.eval]; try decide)
  set s1 := chm0Sym.res.st.toState s (chm0Sym.res.pc.eval s + ((base + 0#64) - 0x1000#64))
  have hs1_mem : MemEqOutside [] s s1 := memEqOutside_of_sym_empty chmMem0 s _
  have hs1_pres : RegsPreserved checkHMsgClob s s1 := regsPreserved_of_sym chmPres0 s _
  have hs1_5 : s1.getReg .x5 = 0x1000#64 := rfl
  have hs1_6 : s1.getReg .x6 = 0x1000000#64 := by
    rw [SymState.toState_getReg]; dsimp only [chm0Sym.res, RegFile.get, E.eval]
  have hs1_14 : s1.getReg .x14 = BitVec.ofNat 64 (hMsgRem54 ans) := by
    rw [SymState.toState_getReg]; dsimp only [chm0Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [sh_10, show (0x1048#64 : Word) = ADDR_HOUT + 8#64 from rfl, hout.2.1]
    apply BitVec.eq_of_toNat_eq
    rw [bv_shr_toNat, bv_ofNat_toNat_of_lt (by
      have := (hMsgW1 ans).isLt; unfold hMsgRem54; omega)]; rfl
  have hs1_7 : s1.getReg .x7 = BitVec.ofNat 64 HMSG_M1_LIM := by
    rw [SymState.toState_getReg]; dsimp only [chm0Sym.res, RegFile.get, E.eval]
    rw [hbase_ro, hc.1]
  have hrem54_lt64 : hMsgRem54 ans < 2 ^ 64 := by
    have := (hMsgW1 ans).isLt; unfold hMsgRem54; omega
  have hc0_iff : (!BitVec.ult (s.getMem 0x1048#64 >>> 10) (s.getMem 0xfff920#64)) = true ↔
      ¬ (hMsgRem54 ans < HMSG_M1_LIM) := by
    have h1 : s.getMem 0x1048#64 >>> 10 = BitVec.ofNat 64 (hMsgRem54 ans) := hs1_14
    have h2 : s.getMem 0xfff920#64 = BitVec.ofNat 64 HMSG_M1_LIM := hs1_7
    rw [bv_not_ult_iff, h1, h2, bv_ofNat_toNat_of_lt hrem54_lt64,
      bv_ofNat_toNat_of_lt (by decide)]; omega
  by_cases h0 : hMsgRem54 ans < HMSG_M1_LIM
  · -- Passed gate 0 -> Block 1 (8..10): w2 < M2_LIM
    have hs1_pc : s1.pc = base + 0x18#64 := by
      rw [SymState.toState_pc]; dsimp only [chm0Sym.res]
      rw [sgEval_ite_false (Bool.eq_false_iff.mpr (by
        dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [ne_eq, sh_10, hc0_iff]; exact not_not.mpr h0))]
      dsimp only [E.eval]; rw [BitVec.add_zero]
      exact bv_reloc_pc0 base 0x18#64
    have hblk1 := symRun_reloc chm1Sym chmIndep1 (CodeAt.sub hcode 6 3 (by decide)) s1 hs1_pc
      (by
        dsimp only [Result.obligs, Oblig.all, chm1Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs1_5, hs1_6]; decide)
    set s2 := chm1Sym.res.st.toState s1 (chm1Sym.res.pc.eval s1 + ((base + 0x18#64) - 0x1000#64))
    have hs2_mem : MemEqOutside [] s s2 := hs1_mem.trans (memEqOutside_of_sym_empty chmMem1 s1 _)
    have hs2_pres : RegsPreserved checkHMsgClob s s2 := hs1_pres.sgComp (regsPreserved_of_sym chmPres1 s1 _)
    have hs2_5 : s2.getReg .x5 = 0x1000#64 := by
      rw [SymState.toState_getReg]; dsimp only [chm1Sym.res, RegFile.get, E.eval]; exact hs1_5
    have hs2_6 : s2.getReg .x6 = 0x1000000#64 := by
      rw [SymState.toState_getReg]; dsimp only [chm1Sym.res, RegFile.get, E.eval]; exact hs1_6
    have hs2_14 : s2.getReg .x14 = BitVec.ofNat 64 (hMsgRem54 ans) := by
      rw [SymState.toState_getReg]; dsimp only [chm1Sym.res, RegFile.get, E.eval]; exact hs1_14
    have hs2_15 : s2.getReg .x15 = hMsgW2 ans := by
      rw [SymState.toState_getReg]; dsimp only [chm1Sym.res, RegFile.get, E.eval, BinOp.eval]
      rw [hs1_5, hs1_mem _ (by simp), hw2']
    have hs2_28 : s2.getReg .x28 = BitVec.ofNat 64 HMSG_M2_LIM := by
      rw [SymState.toState_getReg]; dsimp only [chm1Sym.res, RegFile.get, E.eval, BinOp.eval]
      rw [hs1_6, hs1_mem _ (by simp), hro_c1']
    have hc1_iff : (!BitVec.ult (s1.getMem (s1.getReg .x5 + 80#64)) (s1.getMem (s1.getReg .x6 + 18446744073709549864#64))) = true ↔
        ¬ ((hMsgW2 ans).toNat < HMSG_M2_LIM) := by
      have h1 : s1.getMem (s1.getReg .x5 + 80#64) = hMsgW2 ans := hs2_15
      have h2 : s1.getMem (s1.getReg .x6 + 18446744073709549864#64) = BitVec.ofNat 64 HMSG_M2_LIM := hs2_28
      rw [bv_not_ult_iff, h1, h2, bv_ofNat_toNat_of_lt (by decide)]; omega
    by_cases h1 : (hMsgW2 ans).toNat < HMSG_M2_LIM
    · -- Passed gate 1 -> Block 2 (11..12): w3 < M2_LIM
      have hs2_pc : s2.pc = base + 0x24#64 := by
        rw [SymState.toState_pc]; dsimp only [chm1Sym.res]
        rw [sgEval_ite_false (Bool.eq_false_iff.mpr (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [ne_eq, hc1_iff]; exact not_not.mpr h1))]
        dsimp only [E.eval]
        exact bv_reloc_off base 0x18#64 0x100c#64 0x24#64 (by decide)
      have hblk2 := symRun_reloc chm2Sym chmIndep2 (CodeAt.sub hcode 9 2 (by decide)) s2 hs2_pc
        (by
          dsimp only [Result.obligs, Oblig.all, chm2Sym.res, Oblig.holds, Addr.eval, E.eval]
          rw [hs2_5]; decide)
      set s3 := chm2Sym.res.st.toState s2 (chm2Sym.res.pc.eval s2 + ((base + 0x24#64) - 0x1000#64))
      have hs3_mem : MemEqOutside [] s s3 := hs2_mem.trans (memEqOutside_of_sym_empty chmMem2 s2 _)
      have hs3_pres : RegsPreserved checkHMsgClob s s3 := hs2_pres.sgComp (regsPreserved_of_sym chmPres2 s2 _)
      have hs3_5 : s3.getReg .x5 = 0x1000#64 := by
        rw [SymState.toState_getReg]; dsimp only [chm2Sym.res, RegFile.get, E.eval]; exact hs2_5
      have hs3_6 : s3.getReg .x6 = 0x1000000#64 := by
        rw [SymState.toState_getReg]; dsimp only [chm2Sym.res, RegFile.get, E.eval]; exact hs2_6
      have hs3_14 : s3.getReg .x14 = BitVec.ofNat 64 (hMsgRem54 ans) := by
        rw [SymState.toState_getReg]; dsimp only [chm2Sym.res, RegFile.get, E.eval]; exact hs2_14
      have hs3_15 : s3.getReg .x15 = hMsgW2 ans := by
        rw [SymState.toState_getReg]; dsimp only [chm2Sym.res, RegFile.get, E.eval]; exact hs2_15
      have hs3_16 : s3.getReg .x16 = hMsgW3 ans := by
        rw [SymState.toState_getReg]; dsimp only [chm2Sym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hs2_5, hs2_mem _ (by simp), hw3']
      have hc2_iff : (!BitVec.ult (s2.getMem (s2.getReg .x5 + 88#64)) (s2.getReg .x28)) = true ↔
          ¬ ((hMsgW3 ans).toNat < HMSG_M2_LIM) := by
        have h1 : s2.getMem (s2.getReg .x5 + 88#64) = hMsgW3 ans := hs3_16
        rw [bv_not_ult_iff, h1, hs2_28, bv_ofNat_toNat_of_lt (by decide)]; omega
      by_cases h2 : (hMsgW3 ans).toNat < HMSG_M2_LIM
      · -- Passed gate 2 -> Block 3 (13..21): G < GATE_LIM
        have hs3_pc : s3.pc = base + 0x2c#64 := by
          rw [SymState.toState_pc]; dsimp only [chm2Sym.res]
          rw [sgEval_ite_false (Bool.eq_false_iff.mpr (by
            dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [ne_eq, hc2_iff]; exact not_not.mpr h2))]
          dsimp only [E.eval]
          exact bv_reloc_off base 0x24#64 0x1008#64 0x2c#64 (by decide)
        have hblk3 := symRun_reloc chm3Sym chmIndep3 (CodeAt.sub hcode 11 9 (by decide)) s3 hs3_pc
          (by
            dsimp only [Result.obligs, Oblig.all, chm3Sym.res, Oblig.holds, Addr.eval, E.eval]
            rw [hs3_6]; decide)
        set s4 := chm3Sym.res.st.toState s3 (chm3Sym.res.pc.eval s3 + ((base + 0x2c#64) - 0x1000#64))
        have hs4_mem : MemEqOutside [] s s4 := hs3_mem.trans (memEqOutside_of_sym_empty chmMem3 s3 _)
        have hs4_pres : RegsPreserved checkHMsgClob s s4 := hs3_pres.sgComp (regsPreserved_of_sym chmPres3 s3 _)
        have hq1_lt : hMsgRem54 ans / HMSG_M1_BASE < HMSG_Q1 := by
          have hlim : HMSG_M1_LIM = HMSG_Q1 * HMSG_M1_BASE := rfl
          rw [hlim, Nat.mul_comm] at h0
          exact (Nat.div_lt_iff_lt_mul (by decide : 0 < HMSG_M1_BASE)).mpr h0
        have hq2_lt : (hMsgW2 ans).toNat / HMSG_NM5 < HMSG_Q2 := by
          have hlim : HMSG_M2_LIM = HMSG_Q2 * HMSG_NM5 := rfl
          rw [hlim, Nat.mul_comm] at h1
          exact (Nat.div_lt_iff_lt_mul (by decide : 0 < HMSG_NM5)).mpr h1
        have hG_lt64 : hMsgGateVal ans < 2 ^ 64 := by
          unfold hMsgGateVal
          have hm : (hMsgRem54 ans / HMSG_M1_BASE) * HMSG_Q2 ≤ (HMSG_Q1 - 1) * HMSG_Q2 :=
            Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hq1_lt)
          have hb : (HMSG_Q1 - 1) * HMSG_Q2 + HMSG_Q2 < 2 ^ 64 := by decide
          exact lt_trans (Nat.add_lt_add_of_le_of_lt hm hq2_lt) hb
        have hs4_30 : s4.getReg .x30 = BitVec.ofNat 64 (hMsgGateVal ans) := by
          rw [SymState.toState_getReg]; dsimp only [chm3Sym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hs3_14, hs3_6, hs3_15, hs3_mem _ (by simp), hs3_mem _ (by simp), hs3_mem _ (by simp),
            hro_c2', hro_c3', hro_c4']
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_mul,
            rv64_divu_toNat _ _ (by decide), rv64_divu_toNat _ _ (by decide),
            bv_ofNat_toNat_of_lt hrem54_lt64, bv_ofNat_toNat_of_lt (by decide),
            bv_ofNat_toNat_of_lt (by decide), bv_ofNat_toNat_of_lt (by decide),
            bv_ofNat_toNat_of_lt hG_lt64]
          unfold hMsgGateVal at hG_lt64 ⊢
          have hmul_lt : (hMsgRem54 ans / HMSG_M1_BASE) * HMSG_Q2 < 2 ^ 64 :=
            lt_of_le_of_lt (Nat.le_add_right _ _) hG_lt64
          rw [Nat.mod_eq_of_lt hmul_lt, Nat.mod_eq_of_lt hG_lt64]
        have hs4_28 : s4.getReg .x28 = BitVec.ofNat 64 HMSG_GATE_LIM := by
          rw [SymState.toState_getReg]; dsimp only [chm3Sym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hs3_6, hs3_mem _ (by simp), hro_c5']
        have hs4_5 : s4.getReg .x5 = 0x1000#64 := by
          rw [SymState.toState_getReg]; dsimp only [chm3Sym.res, RegFile.get, E.eval]; exact hs3_5
        have hs4_6 : s4.getReg .x6 = 0x1000000#64 := by
          rw [SymState.toState_getReg]; dsimp only [chm3Sym.res, RegFile.get, E.eval]; exact hs3_6
        have hs4_14 : s4.getReg .x14 = BitVec.ofNat 64 (hMsgRem54 ans) := by
          rw [SymState.toState_getReg]; dsimp only [chm3Sym.res, RegFile.get, E.eval]; exact hs3_14
        have hs4_29 : s4.getReg .x29 = BitVec.ofNat 64 HMSG_M1_BASE := by
          rw [SymState.toState_getReg]; dsimp only [chm3Sym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hs3_6, hs3_mem _ (by simp), hro_c2']
        have hc3_iff : (!BitVec.ult (s4.getReg .x30) (s4.getReg .x28)) = true ↔
            ¬ (hMsgGateVal ans < HMSG_GATE_LIM) := by
          rw [bv_not_ult_iff, hs4_30, hs4_28, bv_ofNat_toNat_of_lt hG_lt64,
            bv_ofNat_toNat_of_lt (by decide)]; omega
        by_cases h3 : hMsgGateVal ans < HMSG_GATE_LIM
        · -- ALL 4 gates passed! Block 4 (22..36) + ret (37)
          have hcond : hMsgCond ans := ⟨h0, h1, h2, h3⟩
          have hs4_pc : s4.pc = base + 0x50#64 := by
            rw [SymState.toState_pc]; dsimp only [chm3Sym.res]
            rw [sgEval_ite_false (Bool.eq_false_iff.mpr (by
              change (!BitVec.ult (s4.getReg .x30) (s4.getReg .x28)) ≠ true
              rw [ne_eq, hc3_iff]; exact not_not.mpr h3))]
            dsimp only [E.eval]
            exact bv_reloc_off base 0x2c#64 0x1024#64 0x50#64 (by decide)
          have hblk4 := symRun_reloc chm4Sym chmIndep4 (CodeAt.sub hcode 20 15 (by decide)) s4 hs4_pc
            (by
              dsimp only [Result.obligs, Oblig.all, chm4Sym.res, Oblig.holds, Addr.eval, E.eval]
              rw [hs4_5, hs4_6]; decide)
          set s5 := chm4Sym.res.st.toState s4 (chm4Sym.res.pc.eval s4 + ((base + 0x50#64) - 0x1000#64))
          have hs5_pc : s5.pc = base + 0x8c#64 := by
            rw [SymState.toState_pc]; dsimp only [chm4Sym.res, E.eval]
            exact bv_reloc_off base 0x50#64 0x103c#64 0x8c#64 (by decide)
          have hret := Steps.of_ret hcode 35 rfl s5 hs5_pc
          set t := s5.setPC (s5.getReg .x1 &&& ~~~1#64)
          have hmem_all : MemEqOutside [] s t :=
            (hs4_mem.trans (memEqOutside_of_sym_empty chmMem4 s4 _)).trans (fun _ _ => rfl)
          have hpres_all : RegsPreserved checkHMsgClob s t :=
            (hs4_pres.sgComp (regsPreserved_of_sym chmPres4 s4 _)).sgComp (fun _ _ => rfl)
          refine ⟨_, _, t, ((((hblk0.trans hblk1).trans hblk2).trans hblk3).trans hblk4).trans hret,
            by decide, ?_, hpres_all, hmem_all, ?_⟩
          · change s5.getReg .x1 &&& ~~~1#64 = s.getReg .x1 &&& ~~~1#64
            rw [(hs4_pres.sgComp (regsPreserved_of_sym chmPres4 s4 _)) .x1 (by simp [checkHMsgClob])]
          · rw [if_pos hcond]; refine ⟨?_, ?_, ?_, ?_⟩
            · rfl
            · change s5.getReg .x11 = _
              rw [SymState.toState_getReg]; dsimp only [chm4Sym.res, RegFile.get, E.eval, BinOp.eval]
              rw [hs4_30, hs4_6, hs4_mem _ (by simp), hro_c6']
              apply BitVec.eq_of_toNat_eq
              rw [rv64_remu_toNat _ _ (by decide), bv_ofNat_toNat_of_lt hG_lt64,
                bv_ofNat_toNat_of_lt (by decide),
                bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
            · change s5.getReg .x12 = _
              rw [SymState.toState_getReg]; dsimp only [chm4Sym.res, RegFile.get, E.eval, BinOp.eval]
              rw [sh_5, sh_19, hs4_14, hs4_29, hs4_6, hs4_5, hs4_mem _ (by simp), hs4_mem _ (by simp),
                hro_c7', hw0']
              have hdiv_eq : rv64_divu (rv64_remu (rv64_remu (BitVec.ofNat 64 (hMsgRem54 ans))
                  (BitVec.ofNat 64 HMSG_M1_BASE)) (BitVec.ofNat 64 HMSG_POS_ODD)) 961#64 =
                  BitVec.ofNat 64 (((hMsgRem54 ans % HMSG_M1_BASE) % HMSG_POS_ODD) / (31 * 31) % 13) := by
                apply BitVec.eq_of_toNat_eq
                rw [rv64_divu_toNat _ _ (by decide), rv64_remu_toNat _ _ (by decide),
                  rv64_remu_toNat _ _ (by decide), bv_ofNat_toNat_of_lt hrem54_lt64,
                  bv_ofNat_toNat_of_lt (by decide), bv_ofNat_toNat_of_lt (by decide),
                  show (961#64 : Word).toNat = 31 * 31 by decide]
                have hpos : (hMsgRem54 ans % HMSG_M1_BASE) % HMSG_POS_ODD < 12493 :=
                  Nat.mod_lt _ (by decide)
                rw [Nat.mod_eq_of_lt (by omega : _ / (31 * 31) < 13),
                  bv_ofNat_toNat_of_lt (by omega)]
              have hlo_eq : (hMsgW0 ans >>> 19) &&& 31#64 = BitVec.ofNat 64 ((hMsgW0 ans).toNat / 2 ^ 19 % 32) := by
                apply BitVec.eq_of_toNat_eq
                rw [show (31#64 : Word) = BitVec.ofNat 64 (2 ^ 5 - 1) from rfl,
                  bv_and_mask_toNat _ 5 (by decide), bv_shr_toNat,
                  bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]; rfl
              rw [hdiv_eq, hlo_eq, BitVec.or_comm]
              have hlo_lt : (hMsgW0 ans).toNat / 2 ^ 19 % 32 < 2 ^ 5 := Nat.mod_lt _ (by decide)
              have hhi_lt : ((hMsgRem54 ans % HMSG_M1_BASE) % HMSG_POS_ODD / (31 * 31) % 13) * 2 ^ 5 < 2 ^ 64 := by
                have : (hMsgRem54 ans % HMSG_M1_BASE) % HMSG_POS_ODD / (31 * 31) % 13 < 13 := Nat.mod_lt _ (by decide)
                omega
              rw [bv_or_shift_eq_add hlo_lt (by decide) hhi_lt]
              congr 1; simp only [mkGoodDigestOfAns, hMsgRem54]; omega
            · change s5.getReg .x13 = _
              rw [SymState.toState_getReg]; dsimp only [chm4Sym.res, RegFile.get, E.eval, BinOp.eval]
              rw [sh_10, hs4_5, hs4_mem _ (by simp), hw0']
              apply BitVec.eq_of_toNat_eq
              rw [show (511#64 : Word) = BitVec.ofNat 64 (2 ^ 9 - 1) from rfl,
                bv_and_mask_toNat _ 9 (by decide), bv_shr_toNat,
                bv_ofNat_toNat_of_lt (lt_trans (mkGoodDigestOfAns ans).lf2.isLt (by decide))]; rfl
        · -- Failed gate 3
          have hcond : ¬ hMsgCond ans := fun h => h3 h.2.2.2
          have hs4_pc : s4.pc = base + 0x90#64 := by
            rw [SymState.toState_pc]; dsimp only [chm3Sym.res]
            rw [sgEval_ite_true (by
              change (!BitVec.ult (s4.getReg .x30) (s4.getReg .x28)) = true
              exact hc3_iff.mpr h3)]
            dsimp only [E.eval]
            exact bv_reloc_off base 0x2c#64 0x1064#64 0x90#64 (by decide)
          obtain ⟨t, hstF, htpc, htpres, htmem, ht10⟩ := chm_fail_exit hcode s4 hs4_pc
          refine ⟨_, _, t, (((hblk0.trans hblk1).trans hblk2).trans hblk3).trans hstF,
            by decide, ?_, hs4_pres.sgComp htpres, hs4_mem.trans htmem, by rw [if_neg hcond]; exact ht10⟩
          rw [htpc, hs4_pres .x1 (by simp [checkHMsgClob])]
      · -- Failed gate 2
        have hcond : ¬ hMsgCond ans := fun h => h2 h.2.2.1
        have hs3_pc : s3.pc = base + 0x90#64 := by
          rw [SymState.toState_pc]; dsimp only [chm2Sym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hc2_iff]; exact h2)]
          dsimp only [E.eval]
          exact bv_reloc_off base 0x24#64 0x106c#64 0x90#64 (by decide)
        obtain ⟨t, hstF, htpc, htpres, htmem, ht10⟩ := chm_fail_exit hcode s3 hs3_pc
        refine ⟨_, _, t, ((hblk0.trans hblk1).trans hblk2).trans hstF,
          by decide, ?_, hs3_pres.sgComp htpres, hs3_mem.trans htmem, by rw [if_neg hcond]; exact ht10⟩
        rw [htpc, hs3_pres .x1 (by simp [checkHMsgClob])]
    · -- Failed gate 1
      have hcond : ¬ hMsgCond ans := fun h => h1 h.2.1
      have hs2_pc : s2.pc = base + 0x90#64 := by
        rw [SymState.toState_pc]; dsimp only [chm1Sym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hc1_iff]; exact h1)]
        dsimp only [E.eval]
        exact bv_reloc_off base 0x18#64 0x1078#64 0x90#64 (by decide)
      obtain ⟨t, hstF, htpc, htpres, htmem, ht10⟩ := chm_fail_exit hcode s2 hs2_pc
      refine ⟨_, _, t, (hblk0.trans hblk1).trans hstF,
        by decide, ?_, hs2_pres.sgComp htpres, hs2_mem.trans htmem, by rw [if_neg hcond]; exact ht10⟩
      rw [htpc, hs2_pres .x1 (by simp [checkHMsgClob])]
  · -- Failed gate 0
    have hcond : ¬ hMsgCond ans := fun h => h0 h.1
    have hs1_pc : s1.pc = base + 0x90#64 := by
      rw [SymState.toState_pc]; dsimp only [chm0Sym.res]
      rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [sh_10, hc0_iff]; exact h0)]
      dsimp only [E.eval]; rw [BitVec.add_zero]
      exact bv_reloc_pc0 base 0x90#64
    obtain ⟨t, hstF, htpc, htpres, htmem, ht10⟩ := chm_fail_exit hcode s1 hs1_pc
    refine ⟨_, _, t, hblk0.trans hstF,
      by decide, ?_, hs1_pres.sgComp htpres, hs1_mem.trans htmem, by rw [if_neg hcond]; exact ht10⟩
    rw [htpc, hs1_pres .x1 (by simp [checkHMsgClob])]


end ShrincsGolfCandidate.M167_2832.Machine.SgCheckHMsgProof
