import ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankL

/-!
# `M167_2832` WOTS+C MitM Right-Half Unranking Loop (`SgWotsUnrankR.lean`)

Proves the right-half (`uwm_R_i`, insns `174..212`) lexicographic unranking loop of
`CODE_unrank_wots_mitm_SG`, matching `WotsCode.unrankAtMost` bit-for-bit.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankR

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsSplitBsearch
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankSplit
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankL

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Section 1: Basic Blocks for Right-Half Loop (`174..212`) -/

private def uwmRHd     : List (BitVec 32) := (CODE_unrank_wots_mitm_SG.drop 152).take 1
private def uwmRD0     : List (BitVec 32) := (CODE_unrank_wots_mitm_SG.drop 154).take 1
private def uwmRDb0    : List (BitVec 32) := (CODE_unrank_wots_mitm_SG.drop 155).take 1
private def uwmRDb1    : List (BitVec 32) := (CODE_unrank_wots_mitm_SG.drop 156).take 2
private def uwmRDbSub  : List (BitVec 32) := (CODE_unrank_wots_mitm_SG.drop 158).take 2
private def uwmRDbPick : List (BitVec 32) := (CODE_unrank_wots_mitm_SG.drop 160).take 2
private def uwmRDnb0   : List (BitVec 32) := (CODE_unrank_wots_mitm_SG.drop 162).take 2
private def uwmRDnb1   : List (BitVec 32) := (CODE_unrank_wots_mitm_SG.drop 164).take 1
private def uwmRDnb2   : List (BitVec 32) := (CODE_unrank_wots_mitm_SG.drop 165).take 3
private def uwmRDcmp   : List (BitVec 32) := (CODE_unrank_wots_mitm_SG.drop 168).take 1
private def uwmRDsub   : List (BitVec 32) := (CODE_unrank_wots_mitm_SG.drop 169).take 1
private def uwmRDnext  : List (BitVec 32) := (CODE_unrank_wots_mitm_SG.drop 170).take 4
private def uwmRPick   : List (BitVec 32) := (CODE_unrank_wots_mitm_SG.drop 174).take 7

shrincs_block uwmRHdSym     := symRun {} uwmRHd     0x1000#64 16
shrincs_block uwmRD0Sym     := symRun {} uwmRD0     0x1000#64 4
shrincs_block uwmRDb0Sym    := symRun {} uwmRDb0    0x1000#64 4
shrincs_block uwmRDb1Sym    := symRun {} uwmRDb1    0x1000#64 6
shrincs_block uwmRDbSubSym  := symRun {} uwmRDbSub  0x1000#64 6
shrincs_block uwmRDbPickSym := symRun {} uwmRDbPick 0x1000#64 6
shrincs_block uwmRDnb0Sym   := symRun {} uwmRDnb0   0x1000#64 6
shrincs_block uwmRDnb1Sym   := symRun {} uwmRDnb1   0x1000#64 4
shrincs_block uwmRDnb2Sym   := symRun {} uwmRDnb2   0x1000#64 8
shrincs_block uwmRDcmpSym   := symRun {} uwmRDcmp   0x1000#64 4
shrincs_block uwmRDsubSym   := symRun {} uwmRDsub   0x1000#64 4
shrincs_block uwmRDnextSym  := symRun {} uwmRDnext  0x1000#64 8
shrincs_block uwmRPickSym   := symRun {} uwmRPick   0x1000#64 12

private theorem uwmIndepRHd     : allPcIndep uwmRHd     = true := rfl
private theorem uwmIndepRD0     : allPcIndep uwmRD0     = true := rfl
private theorem uwmIndepRDb0    : allPcIndep uwmRDb0    = true := rfl
private theorem uwmIndepRDb1    : allPcIndep uwmRDb1    = true := rfl
private theorem uwmIndepRDbSub  : allPcIndep uwmRDbSub  = true := rfl
private theorem uwmIndepRDbPick : allPcIndep uwmRDbPick = true := rfl
private theorem uwmIndepRDnb0   : allPcIndep uwmRDnb0   = true := rfl
private theorem uwmIndepRDnb1   : allPcIndep uwmRDnb1   = true := rfl
private theorem uwmIndepRDnb2   : allPcIndep uwmRDnb2   = true := rfl
private theorem uwmIndepRDcmp   : allPcIndep uwmRDcmp   = true := rfl
private theorem uwmIndepRDsub   : allPcIndep uwmRDsub   = true := rfl
private theorem uwmIndepRDnext  : allPcIndep uwmRDnext  = true := rfl
private theorem uwmIndepRPick   : allPcIndep uwmRPick   = true := rfl

def uwmRClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x26, .x28, .x29]
private def uwmRDClob : List Reg := [.x5, .x6, .x11, .x14, .x26, .x28, .x29]

private theorem uwmPresRHd     : regFilePreserved [.x5, .x6, .x7, .x13, .x14] uwmRHdSym.res.st.regs     = true := rfl
private theorem uwmPresRD0     : regFilePreserved []                          uwmRD0Sym.res.st.regs     = true := rfl
private theorem uwmPresRDb0    : regFilePreserved []                          uwmRDb0Sym.res.st.regs    = true := rfl
private theorem uwmPresRDb1    : regFilePreserved [.x28]                      uwmRDb1Sym.res.st.regs    = true := rfl
private theorem uwmPresRDbSub  : regFilePreserved [.x26]                      uwmRDbSubSym.res.st.regs  = true := rfl
private theorem uwmPresRDbPick : regFilePreserved [.x11]                      uwmRDbPickSym.res.st.regs = true := rfl
private theorem uwmPresRDnb0   : regFilePreserved [.x28]                      uwmRDnb0Sym.res.st.regs   = true := rfl
private theorem uwmPresRDnb1   : regFilePreserved []                          uwmRDnb1Sym.res.st.regs   = true := rfl
private theorem uwmPresRDnb2   : regFilePreserved [.x28, .x29]                uwmRDnb2Sym.res.st.regs   = true := rfl
private theorem uwmPresRDcmp   : regFilePreserved []                          uwmRDcmpSym.res.st.regs   = true := rfl
private theorem uwmPresRDsub   : regFilePreserved [.x26]                      uwmRDsubSym.res.st.regs   = true := rfl
private theorem uwmPresRDnext  : regFilePreserved [.x5, .x6, .x14]            uwmRDnextSym.res.st.regs  = true := rfl
private theorem uwmPresRPick   : regFilePreserved [.x10, .x12, .x29]          uwmRPickSym.res.st.regs   = true := rfl

private theorem uwmMemRHd     : uwmRHdSym.res.st.mem     = [] := rfl
private theorem uwmMemRD0     : uwmRD0Sym.res.st.mem     = [] := rfl
private theorem uwmMemRDb0    : uwmRDb0Sym.res.st.mem    = [] := rfl
private theorem uwmMemRDb1    : uwmRDb1Sym.res.st.mem    = [] := rfl
private theorem uwmMemRDbSub  : uwmRDbSubSym.res.st.mem  = [] := rfl
private theorem uwmMemRDbPick : uwmRDbPickSym.res.st.mem = [] := rfl
private theorem uwmMemRDnb0   : uwmRDnb0Sym.res.st.mem   = [] := rfl
private theorem uwmMemRDnb1   : uwmRDnb1Sym.res.st.mem   = [] := rfl
private theorem uwmMemRDnb2   : uwmRDnb2Sym.res.st.mem   = [] := rfl
private theorem uwmMemRDcmp   : uwmRDcmpSym.res.st.mem   = [] := rfl
private theorem uwmMemRDsub   : uwmRDsubSym.res.st.mem   = [] := rfl
private theorem uwmMemRDnext  : uwmRDnextSym.res.st.mem  = [] := rfl

/-! ### Section 5: Right-Half Inner Digit Loop (`uwm_R_d`, insns `186..205`) -/

private theorem uwm_R_d_loop {image : Image} {base dpBase : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm_SG)
    (w V k max_c rem_s : Nat) (hw2 : 2 ≤ w) (hw54 : w ≤ 65) (hV : V ≤ 560)
    (hk10 : k ≤ 10) (hc1 : max_c ≤ 1) (hsV : rem_s ≤ V)
    (hbaseLo : 0x10000 ≤ dpBase.toNat) (hbaseHi : dpBase.toNat ≤ 0x30000) (hbase8 : dpBase.toNat % 8 = 0) :
    ∀ (rem_d d r : Nat), d + rem_d = w → r < dpAtMostSeg w (w - 2) k max_c rem_s d w →
    ∀ (s : MachineState),
      s.pc = base + 0x268#64 →
      Dp0TableAt s dpBase 11 w V →
      s.getReg .x22 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x13 = BitVec.ofNat 64 k →
      s.getReg .x11 = BitVec.ofNat 64 max_c →
      s.getReg .x14 = BitVec.ofNat 64 d →
      s.getReg .x26 = BitVec.ofNat 64 r →
      s.getReg .x5 = dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (rem_s - d)) →
      (0 < k → s.getReg .x6 = dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * (rem_s - d)) - BitVec.ofNat 64 (8 * (w - 2))) →
      let res := unrankAtMostFind w (w - 2) k max_c rem_s r d
      let nc := if res.1 = w - 2 then max_c - 1 else max_c
      ∃ st cyc t,
        Steps image s st cyc t ∧
        cyc ≤ 18 * rem_d ∧
        t.pc = base + 0x2b8#64 ∧
        RegsPreserved uwmRDClob s t ∧
        MemEqOutside [] s t ∧
        res.1 < w ∧ res.1 ≤ rem_s ∧ nc ≤ 1 ∧ res.2 < dpAtMost w (w - 2) k nc (rem_s - res.1) ∧
        t.getReg .x14 = BitVec.ofNat 64 res.1 ∧
        t.getReg .x11 = BitVec.ofNat 64 nc ∧
        t.getReg .x26 = BitVec.ofNat 64 res.2 := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  intro rem_d; induction rem_d with
  | zero =>
    intro d r hdw hr; have : d = w := by omega
    subst this; unfold dpAtMostSeg at hr; simp at hr
  | succ rem_d' ih =>
    intro d r hdw hr s hpc hdp h22 h13 h11 h14 h26 h5 h6
    have hd_lt : d < w := by omega
    rw [segAtMost_succ w (w - 2) k max_c rem_s d w hd_lt] at hr
    have hds : d ≤ rem_s := by
      by_contra hlt; push Not at hlt
      rw [if_neg (by omega), Nat.zero_add, segAtMost_zero_above w (w - 2) k max_c rem_s (d + 1) w (by omega)] at hr; omega
    rw [if_pos hds] at hr
    set b := w - 2
    set cnt := if d = b then (if max_c = 0 then 0 else dpAtMost w b k (max_c - 1) (rem_s - d))
               else dpAtMost w b k max_c (rem_s - d)
    have hcnt64 : cnt < 2 ^ 64 := by
      dsimp only [cnt]; split_ifs
      · decide
      · exact lt_trans (dpAtMost_lt_pow63 hw2 hw54 (by omega : k ≤ 11)) (by decide)
      · exact lt_trans (dpAtMost_lt_pow63 hw2 hw54 (by omega : k ≤ 11)) (by decide)
    have hr64 : r < 2 ^ 64 := by
      have hseg_le : dpAtMostSeg w b k max_c rem_s d w ≤ dpAtMost w b (k + 1) max_c rem_s := by
        rw [← segAtMost_full w b k max_c rem_s hc1]; unfold dpAtMostSeg
        exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (Nat.zero_le d))
      have htot : dpAtMost w b (k + 1) max_c rem_s < 2 ^ 64 :=
        lt_trans (dpAtMost_lt_pow63 hw2 hw54 (by omega)) (by decide)
      rw [segAtMost_succ w b k max_c rem_s d w hd_lt, if_pos hds] at hseg_le; omega
    have hdo_next : ∀ (sN : MachineState), ¬ r < cnt → sN.pc = base + 0x2a8#64 →
        RegsPreserved uwmRDClob s sN → MemEqOutside [] s sN →
        sN.getReg .x26 = BitVec.ofNat 64 (r - cnt) →
        sN.getReg .x11 = BitVec.ofNat 64 max_c →
        sN.getReg .x14 = BitVec.ofNat 64 d →
        sN.getReg .x5 = s.getReg .x5 →
        sN.getReg .x6 = s.getReg .x6 →
        let res := unrankAtMostFind w b k max_c rem_s r d
        let nc := if res.1 = b then max_c - 1 else max_c
        ∃ st cyc t,
          Steps image sN st cyc t ∧ cyc ≤ 4 + 18 * rem_d' ∧ t.pc = base + 0x2b8#64 ∧
          RegsPreserved uwmRDClob sN t ∧ MemEqOutside [] sN t ∧
          res.1 < w ∧ res.1 ≤ rem_s ∧ nc ≤ 1 ∧ res.2 < dpAtMost w b k nc (rem_s - res.1) ∧
          t.getReg .x14 = BitVec.ofNat 64 res.1 ∧ t.getReg .x11 = BitVec.ofNat 64 nc ∧
          t.getReg .x26 = BitVec.ofNat 64 res.2 := by
      intro sN hrc hNpc hNpr hNm hN26 hN11 hN14 hN5 hN6
      have hr' : r - cnt < dpAtMostSeg w b k max_c rem_s (d + 1) w := by omega
      have hds1 : d + 1 ≤ rem_s := by
        by_contra hlt; push Not at hlt
        rw [segAtMost_zero_above w b k max_c rem_s (d + 1) w (by omega)] at hr'; omega
      have hblkNx := symRun_reloc uwmRDnextSym uwmIndepRDnext (CodeAt.sub hcode 170 4 (by decide)) sN hNpc (by trivial)
      set sM := uwmRDnextSym.res.st.toState sN (uwmRDnextSym.res.pc.eval sN + ((base + 0x2a8#64) - 0x1000#64))
      have hsMpc : sM.pc = base + 0x268#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmRDnextSym.res, E.eval]
        exact bv_reloc_off base 0x2a8#64 0xfc0#64 0x268#64 (by decide)
      have hsMm : MemEqOutside [] sN sM := memEqOutside_of_sym_empty uwmMemRDnext sN _
      have hsMpr : RegsPreserved [.x5, .x6, .x14] sN sM := regsPreserved_of_sym uwmPresRDnext sN _
      have hsM_dp : Dp0TableAt sM dpBase 11 w V := hdp.of_memEqOutside (hNm.trans hsMm) le_rfl (by omega) (by omega) (by simp)
      have hsM_14 : sM.getReg .x14 = BitVec.ofNat 64 (d + 1) := by
        rw [SymState.toState_getReg]; dsimp only [uwmRDnextSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hN14, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      have hsM_5 : sM.getReg .x5 = dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (rem_s - (d + 1))) := by
        rw [SymState.toState_getReg]; dsimp only [uwmRDnextSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hN5, h5, BitVec.add_assoc, show (0xfffffffffffffff8#64 : Word) = -BitVec.ofNat 64 8 from rfl,
          ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) (by omega)]
        apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
      have hsM_6 : 0 < k → sM.getReg .x6 = dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * (rem_s - (d + 1))) - BitVec.ofNat 64 (8 * b) := by
        intro hk0
        rw [SymState.toState_getReg]; dsimp only [uwmRDnextSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hN6, h6 hk0, sub_add_eq_add_sub, BitVec.add_assoc, show (0xfffffffffffffff8#64 : Word) = -BitVec.ofNat 64 8 from rfl,
          ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) (by omega)]
        apply congrArg (· - BitVec.ofNat 64 (8 * b)); apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
      obtain ⟨stR, cycR, t, hstR, hcycR, htpc, htpr, htm, hlt_w, hle_s, hnc1, hr2, ht14, ht11, ht26⟩ :=
        ih (d + 1) (r - cnt) (by omega) hr' sM hsMpc hsM_dp
          ((hsMpr .x22 (by simp)).trans ((hNpr .x22 (by simp [uwmRDClob])).trans h22))
          ((hsMpr .x13 (by simp)).trans ((hNpr .x13 (by simp [uwmRDClob])).trans h13))
          ((hsMpr .x11 (by simp)).trans hN11) hsM_14 ((hsMpr .x26 (by simp)).trans hN26) hsM_5 hsM_6
      have hstep_eq : unrankAtMostFind w b k max_c rem_s r d = unrankAtMostFind w b k max_c rem_s (r - cnt) (d + 1) := by
        rw [unrankAtMostFind, if_pos hd_lt, if_pos hds, if_neg hrc]
      refine ⟨_, _, t, hblkNx.trans hstR, by dsimp only [uwmRDnextSym.res]; omega, htpc,
        (hsMpr.sgWeaken (by decide)).sgComp htpr, hsMm.trans htm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simpa only [hstep_eq]
    -- Start: RD0 (186: bne a4, s6, uwm_R_not_b)
    have hblk0 := symRun_reloc uwmRD0Sym uwmIndepRD0 (CodeAt.sub hcode 154 1 (by decide)) s hpc (by trivial)
    set s1 := uwmRD0Sym.res.st.toState s (uwmRD0Sym.res.pc.eval s + ((base + 0x268#64) - 0x1000#64))
    have hs1m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty uwmMemRD0 s _
    have hs1pr : RegsPreserved [] s s1 := regsPreserved_of_sym uwmPresRD0 s _
    by_cases hdb : d = b
    · have hs1pc : s1.pc = base + 0x26c#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmRD0Sym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [h14, h22, hdb]; simp)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x268#64 0x1004#64 0x26c#64 (by decide)
      have hblkB0 := symRun_reloc uwmRDb0Sym uwmIndepRDb0 (CodeAt.sub hcode 155 1 (by decide)) s1 hs1pc (by trivial)
      set s2 := uwmRDb0Sym.res.st.toState s1 (uwmRDb0Sym.res.pc.eval s1 + ((base + 0x26c#64) - 0x1000#64))
      have hs2m : MemEqOutside [] s s2 := hs1m.trans (memEqOutside_of_sym_empty uwmMemRDb0 s1 _)
      have hs2pr : RegsPreserved [] s s2 := hs1pr.sgComp (regsPreserved_of_sym uwmPresRDb0 s1 _)
      by_cases hc0 : max_c = 0
      · have hcnt0 : cnt = 0 := by simp [cnt, hdb, hc0]
        have hs2pc : s2.pc = base + 0x2a8#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmRDb0Sym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs1pr .x11 (by simp), h11, hc0]; decide)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x26c#64 0x103c#64 0x2a8#64 (by decide)
        obtain ⟨stN, cycN, t, hstN, hcycN, htpc, htpr, htm, h1, h2, h3, h4, h5t, h6t, h7t⟩ :=
          hdo_next s2 (by omega) hs2pc (hs2pr.sgWeaken (by simp)) hs2m
            (by rw [hs2pr .x26 (by simp), h26, hcnt0, Nat.sub_zero])
            ((hs2pr .x11 (by simp)).trans h11) ((hs2pr .x14 (by simp)).trans h14)
            (hs2pr .x5 (by simp)) (hs2pr .x6 (by simp))
        exact ⟨_, _, t, (hblk0.trans hblkB0).trans hstN, by dsimp only [uwmRD0Sym.res, uwmRDb0Sym.res]; omega,
          htpc, (hs2pr.sgWeaken (by simp)).sgComp htpr, hs2m.trans htm, h1, h2, h3, h4, h5t, h6t, h7t⟩
      · have hc1eq : max_c = 1 := by omega
        have hcnt_eq : cnt = dpCnt w b k 0 (rem_s - d) := by simp [cnt, hdb, hc1eq, dpAtMost]
        have hs2pc : s2.pc = base + 0x270#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmRDb0Sym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs1pr .x11 (by simp), h11, hc1eq]; decide)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x26c#64 0x1004#64 0x270#64 (by decide)
        have hblkB1 := symRun_reloc uwmRDb1Sym uwmIndepRDb1 (CodeAt.sub hcode 156 2 (by decide)) s2 hs2pc
          (by dsimp only [Result.obligs, Oblig.all, uwmRDb1Sym.res, Oblig.holds, Addr.eval, E.eval]
              rw [hs2pr .x5 (by simp), h5, BitVec.add_zero]
              exact dp_t0_valid hbaseLo hbaseHi hbase8 (by omega : k ≤ 11) (by omega))
        set s3 := uwmRDb1Sym.res.st.toState s2 (uwmRDb1Sym.res.pc.eval s2 + ((base + 0x270#64) - 0x1000#64))
        have hs3m : MemEqOutside [] s s3 := hs2m.trans (memEqOutside_of_sym_empty uwmMemRDb1 s2 _)
        have hs3pr : RegsPreserved [.x28] s s3 := (hs2pr.sgWeaken (by simp)).sgComp (regsPreserved_of_sym uwmPresRDb1 s2 _)
        have hs2_ld : s2.getMem (s2.getReg .x5) = BitVec.ofNat 64 cnt := by
          rw [hs2m _ (by simp), hs2pr .x5 (by simp), h5, hcnt_eq]
          exact (hdp k (by omega : k ≤ 11)).2 (rem_s - d) (by unfold dp0RowLen; omega)
        have hs3_28 : s3.getReg .x28 = BitVec.ofNat 64 cnt := by
          rw [SymState.toState_getReg]; dsimp only [uwmRDb1Sym.res, RegFile.get, E.eval, Addr.eval]; exact hs2_ld
        have hult : BitVec.ult (s2.getReg .x26) (s2.getMem (s2.getReg .x5)) = true ↔ r < cnt := by
          rw [bv_ult_iff, hs2pr .x26 (by simp), h26, hs2_ld, bv_ofNat_toNat_of_lt hr64, bv_ofNat_toNat_of_lt hcnt64]
        by_cases hrc : r < cnt
        · have hs3pc : s3.pc = base + 0x280#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmRDb1Sym.res]
            rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, Addr.eval]; exact hult.mpr hrc)]
            dsimp only [E.eval]; exact bv_reloc_off base 0x270#64 0x1010#64 0x280#64 (by decide)
          have hblkPk := symRun_reloc uwmRDbPickSym uwmIndepRDbPick (CodeAt.sub hcode 160 2 (by decide)) s3 hs3pc (by trivial)
          set t := uwmRDbPickSym.res.st.toState s3 (uwmRDbPickSym.res.pc.eval s3 + ((base + 0x280#64) - 0x1000#64))
          have htpc : t.pc = base + 0x2b8#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmRDbPickSym.res, E.eval]
            exact bv_reloc_off base 0x280#64 0x1038#64 0x2b8#64 (by decide)
          have htpr3 : RegsPreserved [.x11] s3 t := regsPreserved_of_sym uwmPresRDbPick s3 _
          have hres : unrankAtMostFind w b k max_c rem_s r d = (d, r) := by
            rw [unrankAtMostFind, if_pos hd_lt, if_pos hds, if_pos hrc]
          refine ⟨_, _, t, ((hblk0.trans hblkB0).trans hblkB1).trans hblkPk,
            by dsimp only [uwmRD0Sym.res, uwmRDb0Sym.res, uwmRDb1Sym.res, uwmRDbPickSym.res]; omega,
            htpc, (hs3pr.sgWeaken (by decide)).sgComp (htpr3.sgWeaken (by decide)),
            hs3m.trans (memEqOutside_of_sym_empty uwmMemRDbPick s3 _),
            by rw [hres]; exact hd_lt, by rw [hres]; exact hds, by rw [hres, if_pos hdb]; omega,
            by rw [hres, if_pos hdb]; dsimp only; rw [hc1eq, Nat.sub_self, dpAtMost, if_pos rfl, ← hcnt_eq]; exact hrc,
            by rw [hres]; exact (htpr3 .x14 (by simp)).trans ((hs3pr .x14 (by simp)).trans h14),
            by rw [hres, if_pos hdb, hc1eq, Nat.sub_self]
               rw [SymState.toState_getReg]; rfl,
            by rw [hres]; exact (htpr3 .x26 (by simp)).trans ((hs3pr .x26 (by simp)).trans h26)⟩
        · have hs3pc : s3.pc = base + 0x278#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmRDb1Sym.res]
            rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, Addr.eval]; exact Bool.eq_false_iff.mpr (mt hult.mp hrc))]
            dsimp only [E.eval]; exact bv_reloc_off base 0x270#64 0x1008#64 0x278#64 (by decide)
          have hblkSb := symRun_reloc uwmRDbSubSym uwmIndepRDbSub (CodeAt.sub hcode 158 2 (by decide)) s3 hs3pc (by trivial)
          set s4 := uwmRDbSubSym.res.st.toState s3 (uwmRDbSubSym.res.pc.eval s3 + ((base + 0x278#64) - 0x1000#64))
          have hs4pc : s4.pc = base + 0x2a8#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmRDbSubSym.res, E.eval]
            exact bv_reloc_off base 0x278#64 0x1030#64 0x2a8#64 (by decide)
          have hs4pr3 : RegsPreserved [.x26] s3 s4 := regsPreserved_of_sym uwmPresRDbSub s3 _
          have hs4pr : RegsPreserved uwmRDClob s s4 := (hs3pr.sgWeaken (by decide)).sgComp (hs4pr3.sgWeaken (by decide))
          have hs4m : MemEqOutside [] s s4 := hs3m.trans (memEqOutside_of_sym_empty uwmMemRDbSub s3 _)
          have hs4_26 : s4.getReg .x26 = BitVec.ofNat 64 (r - cnt) := by
            rw [SymState.toState_getReg]; dsimp only [uwmRDbSubSym.res, RegFile.get, E.eval, BinOp.eval]
            rw [hs3pr .x26 (by simp), h26, hs3_28, bv_ofNat_sub (by omega) hr64]
          obtain ⟨stN, cycN, t, hstN, hcycN, htpc, htpr, htm, h1, h2, h3, h4, h5t, h6t, h7t⟩ :=
            hdo_next s4 hrc hs4pc hs4pr hs4m hs4_26
              ((hs4pr3 .x11 (by simp)).trans ((hs3pr .x11 (by simp)).trans h11))
              ((hs4pr3 .x14 (by simp)).trans ((hs3pr .x14 (by simp)).trans h14))
              ((hs4pr3 .x5 (by simp)).trans (hs3pr .x5 (by simp)))
              ((hs4pr3 .x6 (by simp)).trans (hs3pr .x6 (by simp)))
          exact ⟨_, _, t, (((hblk0.trans hblkB0).trans hblkB1).trans hblkSb).trans hstN,
            by dsimp only [uwmRD0Sym.res, uwmRDb0Sym.res, uwmRDb1Sym.res, uwmRDbSubSym.res]; omega,
            htpc, hs4pr.sgComp htpr, hs4m.trans htm, h1, h2, h3, h4, h5t, h6t, h7t⟩
    · -- d ≠ b: branch to uwm_R_not_b (+0x308)
      have hs1pc : s1.pc = base + 0x288#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmRD0Sym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [h14, h22, bne_iff_ne, ne_eq]
                                exact sg_bv_ofNat_ne (by omega) (by omega) hdb)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x268#64 0x1020#64 0x288#64 (by decide)
      have hcnt_nb : cnt = dpAtMost w b k max_c (rem_s - d) := by simp [cnt, hdb]
      have hblkNb0 := symRun_reloc uwmRDnb0Sym uwmIndepRDnb0 (CodeAt.sub hcode 162 2 (by decide)) s1 hs1pc
        (by dsimp only [Result.obligs, Oblig.all, uwmRDnb0Sym.res, Oblig.holds, Addr.eval, E.eval]
            rw [hs1pr .x5 (by simp), h5, BitVec.add_zero]
            exact dp_t0_valid hbaseLo hbaseHi hbase8 (by omega : k ≤ 11) (by omega))
      set s2 := uwmRDnb0Sym.res.st.toState s1 (uwmRDnb0Sym.res.pc.eval s1 + ((base + 0x288#64) - 0x1000#64))
      have hs2m : MemEqOutside [] s s2 := hs1m.trans (memEqOutside_of_sym_empty uwmMemRDnb0 s1 _)
      have hs2pr : RegsPreserved [.x28] s s2 := (hs1pr.sgWeaken (by simp)).sgComp (regsPreserved_of_sym uwmPresRDnb0 s1 _)
      have hs2_28 : s2.getReg .x28 = BitVec.ofNat 64 (dpCnt w b k 0 (rem_s - d)) := by
        rw [SymState.toState_getReg]; dsimp only [uwmRDnb0Sym.res, RegFile.get, E.eval, Addr.eval]
        rw [hs1m _ (by simp), hs1pr .x5 (by simp), h5]
        exact (hdp k (by omega : k ≤ 11)).2 (rem_s - d) (by unfold dp0RowLen; omega)
      -- Common uwm_R_cmp (+0x320) finisher when t3 = BitVec.ofNat 64 cnt
      have hdo_cmp : ∀ (sC : MachineState), sC.pc = base + 0x2a0#64 →
          RegsPreserved [.x28, .x29] s sC → MemEqOutside [] s sC → sC.getReg .x28 = BitVec.ofNat 64 cnt →
          let res := unrankAtMostFind w b k max_c rem_s r d
          let nc := if res.1 = b then max_c - 1 else max_c
          ∃ st cyc t,
            Steps image sC st cyc t ∧ cyc ≤ 6 + 18 * rem_d' ∧ t.pc = base + 0x2b8#64 ∧
            RegsPreserved uwmRDClob sC t ∧ MemEqOutside [] sC t ∧
            res.1 < w ∧ res.1 ≤ rem_s ∧ nc ≤ 1 ∧ res.2 < dpAtMost w b k nc (rem_s - res.1) ∧
            t.getReg .x14 = BitVec.ofNat 64 res.1 ∧ t.getReg .x11 = BitVec.ofNat 64 nc ∧
            t.getReg .x26 = BitVec.ofNat 64 res.2 := by
        intro sC hCpc hCpr hCm hC28
        have hblkCp := symRun_reloc uwmRDcmpSym uwmIndepRDcmp (CodeAt.sub hcode 168 1 (by decide)) sC hCpc (by trivial)
        set sD := uwmRDcmpSym.res.st.toState sC (uwmRDcmpSym.res.pc.eval sC + ((base + 0x2a0#64) - 0x1000#64))
        have hsDm : MemEqOutside [] sC sD := memEqOutside_of_sym_empty uwmMemRDcmp sC _
        have hsDpr : RegsPreserved [] sC sD := regsPreserved_of_sym uwmPresRDcmp sC _
        have hult : BitVec.ult (sC.getReg .x26) (sC.getReg .x28) = true ↔ r < cnt := by
          rw [bv_ult_iff, hCpr .x26 (by simp), h26, hC28, bv_ofNat_toNat_of_lt hr64, bv_ofNat_toNat_of_lt hcnt64]
        by_cases hrc : r < cnt
        · have hsDpc : sD.pc = base + 0x2b8#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmRDcmpSym.res]
            rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; exact hult.mpr hrc)]
            dsimp only [E.eval]; exact bv_reloc_off base 0x2a0#64 0x1018#64 0x2b8#64 (by decide)
          have hres : unrankAtMostFind w b k max_c rem_s r d = (d, r) := by
            rw [unrankAtMostFind, if_pos hd_lt, if_pos hds, if_pos hrc]
          refine ⟨_, _, sD, hblkCp, by dsimp only [uwmRDcmpSym.res]; omega, hsDpc,
            hsDpr.sgWeaken (by simp), hsDm,
            by rw [hres]; exact hd_lt, by rw [hres]; exact hds, by rw [hres, if_neg hdb]; exact hc1,
            by rw [hres, if_neg hdb]; dsimp only; rw [← hcnt_nb]; exact hrc,
            by rw [hres]; exact (hsDpr .x14 (by simp)).trans ((hCpr .x14 (by simp)).trans h14),
            by rw [hres, if_neg hdb]; exact (hsDpr .x11 (by simp)).trans ((hCpr .x11 (by simp)).trans h11),
            by rw [hres]; exact (hsDpr .x26 (by simp)).trans ((hCpr .x26 (by simp)).trans h26)⟩
        · have hsDpc : sD.pc = base + 0x2a4#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmRDcmpSym.res]
            rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; exact Bool.eq_false_iff.mpr (mt hult.mp hrc))]
            dsimp only [E.eval]; exact bv_reloc_off base 0x2a0#64 0x1004#64 0x2a4#64 (by decide)
          have hblkSb := symRun_reloc uwmRDsubSym uwmIndepRDsub (CodeAt.sub hcode 169 1 (by decide)) sD hsDpc (by trivial)
          set sE := uwmRDsubSym.res.st.toState sD (uwmRDsubSym.res.pc.eval sD + ((base + 0x2a4#64) - 0x1000#64))
          have hsEpc : sE.pc = base + 0x2a8#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmRDsubSym.res, E.eval]
            exact bv_reloc_off base 0x2a4#64 0x1004#64 0x2a8#64 (by decide)
          have hsEprD : RegsPreserved [.x26] sD sE := regsPreserved_of_sym uwmPresRDsub sD _
          have hsEprC : RegsPreserved [.x26] sC sE := (hsDpr.sgWeaken (by simp)).sgComp hsEprD
          have hsEmC : MemEqOutside [] sC sE := hsDm.trans (memEqOutside_of_sym_empty uwmMemRDsub sD _)
          have hsE_26 : sE.getReg .x26 = BitVec.ofNat 64 (r - cnt) := by
            rw [SymState.toState_getReg]; dsimp only [uwmRDsubSym.res, RegFile.get, E.eval, BinOp.eval]
            rw [hsDpr .x26 (by simp), hsDpr .x28 (by simp), hCpr .x26 (by simp), h26, hC28, bv_ofNat_sub (by omega) hr64]
          obtain ⟨stN, cycN, t, hstN, hcycN, htpc, htpr, htm, h1, h2, h3, h4, h5t, h6t, h7t⟩ :=
            hdo_next sE hrc hsEpc ((hCpr.sgWeaken (by decide)).sgComp (hsEprC.sgWeaken (by decide))) (hCm.trans hsEmC) hsE_26
              ((hsEprC .x11 (by simp)).trans ((hCpr .x11 (by simp)).trans h11))
              ((hsEprC .x14 (by simp)).trans ((hCpr .x14 (by simp)).trans h14))
              ((hsEprC .x5 (by simp)).trans (hCpr .x5 (by simp)))
              ((hsEprC .x6 (by simp)).trans (hCpr .x6 (by simp)))
          exact ⟨_, _, t, (hblkCp.trans hblkSb).trans hstN,
            by dsimp only [uwmRDcmpSym.res, uwmRDsubSym.res]; omega,
            htpc, (hsEprC.sgWeaken (by decide)).sgComp htpr, hsEmC.trans htm, h1, h2, h3, h4, h5t, h6t, h7t⟩
      by_cases hc0 : max_c = 0
      · have hs2pc : s2.pc = base + 0x2a0#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmRDnb0Sym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs1pr .x11 (by simp), h11, hc0]; decide)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x288#64 0x1018#64 0x2a0#64 (by decide)
        obtain ⟨stC, cycC, t, hstC, hcycC, htpc, htpr, htm, h1, h2, h3, h4, h5t, h6t, h7t⟩ :=
          hdo_cmp s2 hs2pc (hs2pr.sgWeaken (by decide)) hs2m (by rw [hs2_28, hcnt_nb, hc0, dpAtMost, if_pos rfl])
        exact ⟨_, _, t, (hblk0.trans hblkNb0).trans hstC,
          by dsimp only [uwmRD0Sym.res, uwmRDnb0Sym.res]; omega,
          htpc, (hs2pr.sgWeaken (by decide)).sgComp htpr, hs2m.trans htm, h1, h2, h3, h4, h5t, h6t, h7t⟩
      · have hc1eq : max_c = 1 := by omega
        have hs2pc : s2.pc = base + 0x290#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmRDnb0Sym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs1pr .x11 (by simp), h11, hc1eq]; decide)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x288#64 0x1008#64 0x290#64 (by decide)
        have hblkNb1 := symRun_reloc uwmRDnb1Sym uwmIndepRDnb1 (CodeAt.sub hcode 164 1 (by decide)) s2 hs2pc (by trivial)
        set s3 := uwmRDnb1Sym.res.st.toState s2 (uwmRDnb1Sym.res.pc.eval s2 + ((base + 0x290#64) - 0x1000#64))
        have hs3m : MemEqOutside [] s s3 := hs2m.trans (memEqOutside_of_sym_empty uwmMemRDnb1 s2 _)
        have hs3pr : RegsPreserved [.x28] s s3 := hs2pr.sgComp ((regsPreserved_of_sym uwmPresRDnb1 s2 _).sgWeaken (by simp))
        have hs3_28 : s3.getReg .x28 = BitVec.ofNat 64 (dpCnt w b k 0 (rem_s - d)) :=
          ((regsPreserved_of_sym uwmPresRDnb1 s2 _) .x28 (by simp)).trans hs2_28
        by_cases hk0 : k = 0
        · have hs3pc : s3.pc = base + 0x2a0#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmRDnb1Sym.res]
            rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs2pr .x13 (by simp), h13, hk0]; decide)]
            dsimp only [E.eval]; exact bv_reloc_off base 0x290#64 0x1010#64 0x2a0#64 (by decide)
          have hcnt0 : cnt = dpCnt w b 0 0 (rem_s - d) := by
            rw [hcnt_nb, hc1eq, hk0, dpAtMost, if_neg (by decide)]; simp [dpCnt]
          obtain ⟨stC, cycC, t, hstC, hcycC, htpc, htpr, htm, h1, h2, h3, h4, h5t, h6t, h7t⟩ :=
            hdo_cmp s3 hs3pc (hs3pr.sgWeaken (by decide)) hs3m (by rw [hs3_28, hcnt0, hk0])
          exact ⟨_, _, t, ((hblk0.trans hblkNb0).trans hblkNb1).trans hstC,
            by dsimp only [uwmRD0Sym.res, uwmRDnb0Sym.res, uwmRDnb1Sym.res]; omega,
            htpc, (hs3pr.sgWeaken (by decide)).sgComp htpr, hs3m.trans htm, h1, h2, h3, h4, h5t, h6t, h7t⟩
        · have hkpos : 0 < k := by omega
          have hs3pc : s3.pc = base + 0x294#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmRDnb1Sym.res]
            rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs2pr .x13 (by simp), h13]
                                     simp only [beq_eq_false_iff_ne, ne_eq]
                                     exact sg_bv_ofNat_ne (by omega) (by decide) hk0)]
            dsimp only [E.eval]; exact bv_reloc_off base 0x290#64 0x1004#64 0x294#64 (by decide)
          have hblkNb2 := symRun_reloc uwmRDnb2Sym uwmIndepRDnb2 (CodeAt.sub hcode 165 3 (by decide)) s3 hs3pc
            (by dsimp only [Result.obligs, Oblig.all, uwmRDnb2Sym.res, Oblig.holds, Addr.eval, E.eval]
                rw [hs3pr .x6 (by simp), h6 hkpos, BitVec.add_zero]
                exact dp_t1_valid hbaseLo hbaseHi hbase8 hkpos (by omega : k ≤ 11) (by omega) (by omega))
          set s4 := uwmRDnb2Sym.res.st.toState s3 (uwmRDnb2Sym.res.pc.eval s3 + ((base + 0x294#64) - 0x1000#64))
          have hs4pc : s4.pc = base + 0x2a0#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmRDnb2Sym.res, E.eval]
            exact bv_reloc_off base 0x294#64 0x100c#64 0x2a0#64 (by decide)
          have hs4pr : RegsPreserved [.x28, .x29] s s4 :=
            (hs3pr.sgWeaken (by decide)).sgComp (regsPreserved_of_sym uwmPresRDnb2 s3 _)
          have hs4m : MemEqOutside [] s s4 := hs3m.trans (memEqOutside_of_sym_empty uwmMemRDnb2 s3 _)
          have hs4_28 : s4.getReg .x28 = BitVec.ofNat 64 cnt := by
            rw [SymState.toState_getReg]; dsimp only [uwmRDnb2Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
            rw [hs3m _ (by simp), hs3pr .x6 (by simp), hs3pr .x13 (by simp), h6 hkpos, h13, hs3_28,
              dp0_read1_mul hw2 hw54 hV hkpos (by omega) (by omega) hdp, bv_ofNat_add, hcnt_nb, hc1eq]
            unfold dpAtMost; simp only [Nat.one_ne_zero, ↓reduceIte, Nat.add_comm, b]
          obtain ⟨stC, cycC, t, hstC, hcycC, htpc, htpr, htm, h1, h2, h3, h4, h5t, h6t, h7t⟩ :=
            hdo_cmp s4 hs4pc hs4pr hs4m hs4_28
          exact ⟨_, _, t, (((hblk0.trans hblkNb0).trans hblkNb1).trans hblkNb2).trans hstC,
            by dsimp only [uwmRD0Sym.res, uwmRDnb0Sym.res, uwmRDnb1Sym.res, uwmRDnb2Sym.res]; omega,
            htpc, (hs4pr.sgWeaken (by decide)).sgComp htpr, hs4m.trans htm, h1, h2, h3, h4, h5t, h6t, h7t⟩

/-! ### Section 6: Right-Half Outer Loop (`uwm_R_i`, insns `174..212`) -/

/-- Specification of `uwm_R_i` (`base + 0x2b8` → `base + 0x354`): unranks `l1` right-half digits
    into `ADDR_WOTS_DIGS[l0 .. l0 + l1 - 1]` matching `WotsCode.unrankAtMost`. -/
theorem uwm_R_loop {image : Image} {base dpBase : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm_SG)
    (hu11 : CodeAt image (base + 0x1248#64) SgShared.CODE_unr11)
    (w V l0 l1 : Nat) (hw2 : 2 ≤ w) (hw54 : w ≤ 65) (hV : V ≤ 560) (hl0 : l0 ≤ 11) (hl1 : l1 ≤ 11)
    (hbaseLo : 0x10000 ≤ dpBase.toNat) (hbaseHi : dpBase.toNat ≤ 0x30000) (hbase8 : dpBase.toNat % 8 = 0) :
    ∀ (rem i rem_s max_c r : Nat), i + rem = l1 → 0 < rem → rem_s ≤ V → max_c ≤ 1 →
    r < dpAtMost w (w - 2) rem max_c rem_s →
    ∀ (s : MachineState),
      s.pc = base + 0x260#64 →
      Dp0TableAt s dpBase 11 w V →
      s.getReg .x19 = dpBase →
      s.getReg .x20 = BitVec.ofNat 64 l0 →
      s.getReg .x21 = BitVec.ofNat 64 l1 →
      s.getReg .x22 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x27 = ADDR_WOTS_DIGS →
      s.getReg .x10 = BitVec.ofNat 64 rem_s →
      s.getReg .x11 = BitVec.ofNat 64 max_c →
      s.getReg .x12 = BitVec.ofNat 64 i →
      s.getReg .x26 = BitVec.ofNat 64 r →
      ∃ st cyc t,
        Steps image s st cyc t ∧
        cyc ≤ 1200 * rem ∧
        t.pc = base + 0x2d4#64 ∧
        RegsPreserved uwmRClob s t ∧
        MemEqOutside [(0x1260 + 8 * (l0 + i), 0x1260 + 8 * (l0 + l1))] s t ∧
        ∀ j < rem, t.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (l0 + i + j))) =
          BitVec.ofNat 64 ((unrankAtMost w (w - 2) rem max_c rem_s r).getD j 0) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ h; omega
  | succ k ih =>
    intro i rem_s max_c r hir _ hsV hc1 hr s hpc hdp h19 h20 h21 h22 h27 h10 h11 h12 h26
    -- 1. uwmRHd (`174..185`)
    have hblkHd0 := symRun_reloc uwmRHdSym uwmIndepRHd (CodeAt.sub hcode 152 1 (by decide)) s hpc (by trivial)
    set s0 := uwmRHdSym.res.st.toState s (uwmRHdSym.res.pc.eval s + ((base + 0x260#64) - 0x1000#64))
    have hs0pc : s0.pc = base + 0x264#64 := by
      rw [SymState.toState_pc]; dsimp only [uwmRHdSym.res, E.eval]
      exact bv_reloc_off base 0x260#64 0x1004#64 0x264#64 (by decide)
    have hs0m : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemRHd s _
    have hs0pr : RegsPreserved [.x5, .x6, .x7, .x13, .x14] s s0 := regsPreserved_of_sym uwmPresRHd s _
    have hs0_13 : s0.getReg .x13 = s.getReg .x21 - s.getReg .x12 := by rw [SymState.toState_getReg]; rfl
    obtain ⟨s1, hblkU, hs1pcU, _, hs1prU, hs1mU, hU13, hU5, hU6, hU7, hU14⟩ :=
      SgShared2.unr11_call hu11 s0 (off := 0xfe4#21)
        (by rw [CodeAt.fetch_at hcode 153 _ rfl s0 (by rw [hs0pc])]; rfl)
        (by rw [hs0pc, BitVec.add_assoc]; rfl)
        (by rw [hs0pc, BitVec.add_assoc]; exact bv_ret_align hcode 154)
    have hblkHd := hblkHd0.trans hblkU
    have hs1pc : s1.pc = base + 0x268#64 := by rw [hs1pcU, hs0pc, BitVec.add_assoc]; rfl
    have hs1m : MemEqOutside [] s s1 := fun a _ => (hs1mU a).trans (hs0m a)
    have hs1pr : RegsPreserved [.x5, .x6, .x7, .x13, .x14, .x29] s s1 := hs0pr.trans hs1prU (by decide) (by decide)
    have hs0_19 : s0.getReg .x19 = s.getReg .x19 := hs0pr .x19 (by simp)
    have hs0_10 : s0.getReg .x10 = s.getReg .x10 := hs0pr .x10 (by simp)
    have hs0_22 : s0.getReg .x22 = s.getReg .x22 := hs0pr .x22 (by simp)
    have hk_eq : BitVec.ofNat 64 l1 - BitVec.ofNat 64 i + (0xffffffffffffffff#64 : Word) = BitVec.ofNat 64 k := by
      rw [bv_ofNat_sub (by omega) (by omega), show (0xffffffffffffffff#64 : Word) = -BitVec.ofNat 64 1 from rfl,
        ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) (by omega)]
      congr 1; omega
    have hs1_13 : s1.getReg .x13 = BitVec.ofNat 64 k := by
      rw [hU13, hs0_13, h21, h12]; exact hk_eq
    have hk_sh13 : BitVec.ofNat 64 k <<< 13 = BitVec.ofNat 64 (8192 * k) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
    have hs_sh3 : BitVec.ofNat 64 rem_s <<< 3 = BitVec.ofNat 64 (8 * rem_s) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
    have hb_sh3 : BitVec.ofNat 64 (w - 2) <<< 3 = BitVec.ofNat 64 (8 * (w - 2)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
    have hs1_5 : s1.getReg .x5 = dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (rem_s - 0)) := by
      rw [hU5, hs0_13, hs0_19, hs0_10, h19, h21, h12, h10, hk_eq, hk_sh13, hs_sh3, Nat.sub_zero,
        show (512#64 : Word) = BitVec.ofNat 64 512 from rfl, BitVec.add_assoc, bv_ofNat_add, BitVec.add_assoc, bv_ofNat_add]
      apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
    have hs1_6 : 0 < k → s1.getReg .x6 = dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * (rem_s - 0)) - BitVec.ofNat 64 (8 * (w - 2)) := by
      intro hk0
      rw [hU6, hs0_13, hs0_19, hs0_10, hs0_22, h19, h21, h12, h10, h22, hk_eq, hk_sh13, hs_sh3, hb_sh3, Nat.sub_zero,
        show (512#64 : Word) = BitVec.ofNat 64 512 from rfl,
        show (18446744073709543424#64 : Word) = -BitVec.ofNat 64 8192 from rfl, ← BitVec.sub_eq_add_neg,
        BitVec.add_assoc, bv_ofNat_add, BitVec.add_assoc, bv_ofNat_add, add_sub_assoc, bv_ofNat_sub (by omega) (by omega)]
      apply congrArg (· - BitVec.ofNat 64 (8 * (w - 2))); apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
    have hs1_14 : s1.getReg .x14 = BitVec.ofNat 64 0 := by
      rw [hU14]
    -- 2. uwm_R_d_loop (`186..205`)
    have hr_seg : r < dpAtMostSeg w (w - 2) k max_c rem_s 0 w := by rw [segAtMost_full w (w - 2) k max_c rem_s hc1]; exact hr
    obtain ⟨stD, cycD, s2, hstD, hcycD, hs2pc, hs2pr, hs2m, hd_w, hd_s, hnc1, hr2, hs2_14, hs2_11, hs2_26⟩ :=
      uwm_R_d_loop hcode w V k max_c rem_s hw2 hw54 hV (by omega) hc1 hsV hbaseLo hbaseHi hbase8
        w 0 r (Nat.zero_add w) hr_seg s1 hs1pc
        (hdp.of_memEqOutside hs1m le_rfl (by omega) (by omega) (by simp))
        ((hs1pr .x22 (by simp)).trans h22) hs1_13 ((hs1pr .x11 (by simp)).trans h11) hs1_14
        ((hs1pr .x26 (by simp)).trans h26) hs1_5 hs1_6
    set res := unrankAtMostFind w (w - 2) k max_c rem_s r 0
    set nc := if res.1 = w - 2 then max_c - 1 else max_c
    have hpr_s_2 : RegsPreserved uwmRClob s s2 := (hs1pr.sgWeaken (by decide)).sgComp (hs2pr.sgWeaken (by decide))
    have hm_s_2 : MemEqOutside [] s s2 := hs1m.trans hs2m
    have hs2_10 : s2.getReg .x10 = BitVec.ofNat 64 rem_s := (hs2pr .x10 (by simp [uwmRDClob])).trans ((hs1pr .x10 (by simp)).trans h10)
    have hs2_12 : s2.getReg .x12 = BitVec.ofNat 64 i := (hs2pr .x12 (by simp [uwmRDClob])).trans ((hs1pr .x12 (by simp)).trans h12)
    have hs2_20 : s2.getReg .x20 = BitVec.ofNat 64 l0 := (hpr_s_2 .x20 (by simp [uwmRClob])).trans h20
    have hs2_21 : s2.getReg .x21 = BitVec.ofNat 64 l1 := (hpr_s_2 .x21 (by simp [uwmRClob])).trans h21
    have hs2_27 : s2.getReg .x27 = ADDR_WOTS_DIGS := (hpr_s_2 .x27 (by simp [uwmRClob])).trans h27
    -- 3. uwmRPick (`206..212`)
    have hidx_sh3 : (BitVec.ofNat 64 l0 + BitVec.ofNat 64 i) <<< 3 = BitVec.ofNat 64 (8 * (l0 + i)) := by
      rw [bv_ofNat_add]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
    have haddr_nat : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (l0 + i))).toNat = 0x1260 + 8 * (l0 + i) := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_WOTS_DIGS]; omega
    have hblkPk := symRun_reloc uwmRPickSym uwmIndepRPick (CodeAt.sub hcode 174 7 (by decide)) s2 hs2pc
      (by dsimp only [Result.obligs, Oblig.all, uwmRPickSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [sh_3, hs2_20, hs2_12, hs2_27, hidx_sh3, BitVec.add_zero]
          exact accessValid_of_align8 (by rw [haddr_nat]; omega) (by rw [haddr_nat]; omega))
    set s3 := uwmRPickSym.res.st.toState s2 (uwmRPickSym.res.pc.eval s2 + ((base + 0x2b8#64) - 0x1000#64))
    have hs3pr2 : RegsPreserved [.x10, .x12, .x29] s2 s3 := regsPreserved_of_sym uwmPresRPick s2 _
    have hs3pr : RegsPreserved uwmRClob s s3 := hpr_s_2.sgComp (hs3pr2.sgWeaken (by decide))
    have hs3m2 : MemEqOutside [(0x1260 + 8 * (l0 + i), 0x1260 + 8 * (l0 + i) + 8)] s2 s3 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [uwmRPickSym.res] at hkv
      simp only [List.mem_singleton] at hkv; subst hkv
      dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_3, hs2_20, hs2_12, hs2_27, hidx_sh3, BitVec.add_zero]
      intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> (rw [haddr_nat] at h; omega)
    have hs3_get : s3.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (l0 + i))) = BitVec.ofNat 64 res.1 := by
      rw [SymState.toState_getMem]; dsimp only [uwmRPickSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_3, hs2_20, hs2_12, hs2_27, hidx_sh3, BitVec.add_zero])]
      dsimp only [E.eval]; exact hs2_14
    have h12_next : s2.getReg .x12 + 1#64 = BitVec.ofNat 64 (i + 1) := by
      rw [hs2_12, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    have hult_loop : BitVec.ult (s2.getReg .x12 + 1#64) (s2.getReg .x21) = true ↔ i + 1 < l1 := by
      rw [bv_ult_iff, h12_next, hs2_21, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    cases k with
    | zero =>
      have hs3pc : s3.pc = base + 0x2d4#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmRPickSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; exact Bool.eq_false_iff.mpr (mt hult_loop.mp (by omega)))]
        dsimp only [E.eval]; exact bv_reloc_off base 0x2b8#64 0x101c#64 0x2d4#64 (by decide)
      have hm_zero : MemEqOutside [(0x1260 + 8 * (l0 + i), 0x1260 + 8 * (l0 + l1))] s s3 :=
        (sgMemEq_nil_weaken hm_s_2).trans (hs3m2.sgWeaken (by
          intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩))
      refine ⟨_, _, s3, (hblkHd.trans hstD).trans hblkPk,
        by dsimp only [uwmRHdSym.res, uwmRPickSym.res]; omega, hs3pc, hs3pr, hm_zero, ?_⟩
      intro j hj; have hj0 : j = 0 := by omega
      subst hj0; simpa [unrankAtMost, res] using hs3_get
    | succ k' =>
      have hs3pc : s3.pc = base + 0x260#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmRPickSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; exact hult_loop.mpr (by omega))]
        dsimp only [E.eval]; exact bv_reloc_off base 0x2b8#64 0xfa8#64 0x260#64 (by decide)
      have hs3_dp : Dp0TableAt s3 dpBase 11 w V :=
        (hdp.of_memEqOutside hm_s_2 le_rfl (by omega) (by omega) (by simp)).of_memEqOutside hs3m2 le_rfl (by omega) (by omega)
          (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; right; omega)
      have hs3_10 : s3.getReg .x10 = BitVec.ofNat 64 (rem_s - res.1) := by
        rw [SymState.toState_getReg]; dsimp only [uwmRPickSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hs2_10, hs2_14, bv_ofNat_sub hd_s (by omega)]
      have hs3_12 : s3.getReg .x12 = BitVec.ofNat 64 (i + 1) := by
        rw [SymState.toState_getReg]; dsimp only [uwmRPickSym.res, RegFile.get, E.eval, BinOp.eval]; exact h12_next
      obtain ⟨stR, cycR, t, hstR, hcycR, htpc, htpr, htm, htget⟩ :=
        ih (i + 1) (rem_s - res.1) nc res.2 (by omega) (by omega) (by omega) hnc1 hr2 s3 hs3pc hs3_dp
          ((hs3pr .x19 (by simp [uwmRClob])).trans h19) ((hs3pr .x20 (by simp [uwmRClob])).trans h20)
          ((hs3pr .x21 (by simp [uwmRClob])).trans h21) ((hs3pr .x22 (by simp [uwmRClob])).trans h22)
          ((hs3pr .x27 (by simp [uwmRClob])).trans h27)
          hs3_10 ((hs3pr2 .x11 (by simp)).trans hs2_11) hs3_12 ((hs3pr2 .x26 (by simp)).trans hs2_26)
      have hm_all : MemEqOutside [(0x1260 + 8 * (l0 + i), 0x1260 + 8 * (l0 + l1))] s t := by
        have h1 : MemEqOutside [(0x1260 + 8 * (l0 + i), 0x1260 + 8 * (l0 + l1))] s s3 :=
          (sgMemEq_nil_weaken hm_s_2).trans (hs3m2.sgWeaken (by
            intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
            exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩))
        have h2 : MemEqOutside [(0x1260 + 8 * (l0 + i), 0x1260 + 8 * (l0 + l1))] s3 t :=
          htm.sgWeaken (by
            intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
            exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩)
        exact h1.trans h2
      refine ⟨_, _, t, ((hblkHd.trans hstD).trans hblkPk).trans hstR,
        by dsimp only [uwmRHdSym.res, uwmRPickSym.res]; omega, htpc, hs3pr.sgComp htpr, hm_all, ?_⟩
      intro j hj
      cases j with
      | zero =>
        have hpres := htm _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [haddr_nat]; omega)
        simpa [unrankAtMost, res] using hpres.trans hs3_get
      | succ j' =>
        simpa [unrankAtMost, res, nc, show l0 + i + (j' + 1) = l0 + (i + 1) + j' by omega] using htget j' (by omega)


end ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankR
