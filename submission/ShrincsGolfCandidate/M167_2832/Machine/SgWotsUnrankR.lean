import ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankL

/-!
# `M167_2832` WOTS+C MitM Right-Half Unranking Loop (`SgWotsUnrankR.lean`)

Proves the S=2802 `C ∈ {0, 1, 2}` right-half lexicographic unranking loop
(`CODE_SG_unrank_wots_mitm[171]` → `CODE_SG_uwm_R_c2`, 79 insns at `0x3a34` → `0x21fc`),
matching `WotsCode.unrankAtMost` bit-for-bit.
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

/-! ### Section 1: Basic Blocks for `CODE_SG_uwm_R_c2` (`0..78`) -/

private def uwmRInit0    : List (BitVec 32) := CODE_SG_uwm_R_c2.take 3
private def uwmRInit2    : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 3).take 1
private def uwmRInitEnd  : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 4).take 2
private def uwmRHd       : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 6).take 9
-- a1 = 0 (`15..21`)
private def uwmR0Chk     : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 15).take 1
private def uwmR0Body    : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 16).take 2
private def uwmR0Sub     : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 18).take 1
private def uwmR0Next    : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 19).take 3
-- a1 ≥ 1 dispatch (`22..27`)
private def uwmRCpos     : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 22).take 6
-- a1 = 1 (`28..42`)
private def uwmR1Ld0     : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 28).take 2
private def uwmR1K0      : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 30).take 1
private def uwmR1Ld1     : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 31).take 3
private def uwmR1Cmp     : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 34).take 1
private def uwmR1Sub     : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 35).take 1
private def uwmR1Next    : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 36).take 4
private def uwmR1Bcmp    : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 40).take 1
private def uwmR1Bsub    : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 41).take 2
-- a1 = 2 (`43..69`)
private def uwmR2Init    : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 43).take 5
private def uwmR2Ld0     : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 48).take 2
private def uwmR2Ld1     : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 50).take 4
private def uwmR2K2      : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 54).take 1
private def uwmR2Bnd     : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 55).take 1
private def uwmR2Ld2     : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 56).take 3
private def uwmR2Cmp     : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 59).take 1
private def uwmR2Sub     : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 60).take 1
private def uwmR2Next    : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 61).take 5
private def uwmR2Chk     : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 66).take 1
private def uwmR2Bcmp    : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 67).take 1
private def uwmR2Bsub    : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 68).take 2
-- pick & exit (`70..78`)
private def uwmRPickDec  : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 70).take 1
private def uwmRPickKeep : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 71).take 7
private def uwmRExit     : List (BitVec 32) := (CODE_SG_uwm_R_c2.drop 78).take 1

shrincs_block uwmRInit0Sym    := symRun {} uwmRInit0    0x1000#64 6
shrincs_block uwmRInit2Sym    := symRun {} uwmRInit2    0x1000#64 4
shrincs_block uwmRInitEndSym  := symRun {} uwmRInitEnd  0x1000#64 5
shrincs_block uwmRHdSym       := symRun {} uwmRHd       0x1000#64 14
shrincs_block uwmR0ChkSym     := symRun {} uwmR0Chk     0x1000#64 4
shrincs_block uwmR0BodySym    := symRun {} uwmR0Body    0x1000#64 6
shrincs_block uwmR0SubSym     := symRun {} uwmR0Sub     0x1000#64 4
shrincs_block uwmR0NextSym    := symRun {} uwmR0Next    0x1000#64 6
shrincs_block uwmRCposSym     := symRun {} uwmRCpos     0x1000#64 10
shrincs_block uwmR1Ld0Sym     := symRun {} uwmR1Ld0     0x1000#64 6
shrincs_block uwmR1K0Sym      := symRun {} uwmR1K0      0x1000#64 4
shrincs_block uwmR1Ld1Sym     := symRun {} uwmR1Ld1     0x1000#64 8
shrincs_block uwmR1CmpSym     := symRun {} uwmR1Cmp     0x1000#64 4
shrincs_block uwmR1SubSym     := symRun {} uwmR1Sub     0x1000#64 4
shrincs_block uwmR1NextSym    := symRun {} uwmR1Next    0x1000#64 8
shrincs_block uwmR1BcmpSym    := symRun {} uwmR1Bcmp    0x1000#64 4
shrincs_block uwmR1BsubSym    := symRun {} uwmR1Bsub    0x1000#64 6
shrincs_block uwmR2InitSym    := symRun {} uwmR2Init    0x1000#64 10
shrincs_block uwmR2Ld0Sym     := symRun {} uwmR2Ld0     0x1000#64 6
shrincs_block uwmR2Ld1Sym     := symRun {} uwmR2Ld1     0x1000#64 10
shrincs_block uwmR2K2Sym      := symRun {} uwmR2K2      0x1000#64 4
shrincs_block uwmR2BndSym     := symRun {} uwmR2Bnd     0x1000#64 4
shrincs_block uwmR2Ld2Sym     := symRun {} uwmR2Ld2     0x1000#64 8
shrincs_block uwmR2CmpSym     := symRun {} uwmR2Cmp     0x1000#64 4
shrincs_block uwmR2SubSym     := symRun {} uwmR2Sub     0x1000#64 4
shrincs_block uwmR2NextSym    := symRun {} uwmR2Next    0x1000#64 10
shrincs_block uwmR2ChkSym     := symRun {} uwmR2Chk     0x1000#64 4
shrincs_block uwmR2BcmpSym    := symRun {} uwmR2Bcmp    0x1000#64 4
shrincs_block uwmR2BsubSym    := symRun {} uwmR2Bsub    0x1000#64 6
shrincs_block uwmRPickDecSym  := symRun {} uwmRPickDec  0x1000#64 4
shrincs_block uwmRPickKeepSym := symRun {} uwmRPickKeep 0x1000#64 12
shrincs_block uwmRExitSym     := symRun {} uwmRExit     0x1000#64 4

private theorem uwmIndepRInit0    : allPcIndep uwmRInit0    = true := rfl
private theorem uwmIndepRInit2    : allPcIndep uwmRInit2    = true := rfl
private theorem uwmIndepRInitEnd  : allPcIndep uwmRInitEnd  = true := rfl
private theorem uwmIndepRHd       : allPcIndep uwmRHd       = true := rfl
private theorem uwmIndepR0Chk     : allPcIndep uwmR0Chk     = true := rfl
private theorem uwmIndepR0Body    : allPcIndep uwmR0Body    = true := rfl
private theorem uwmIndepR0Sub     : allPcIndep uwmR0Sub     = true := rfl
private theorem uwmIndepR0Next    : allPcIndep uwmR0Next    = true := rfl
private theorem uwmIndepRCpos     : allPcIndep uwmRCpos     = true := rfl
private theorem uwmIndepR1Ld0     : allPcIndep uwmR1Ld0     = true := rfl
private theorem uwmIndepR1K0      : allPcIndep uwmR1K0      = true := rfl
private theorem uwmIndepR1Ld1     : allPcIndep uwmR1Ld1     = true := rfl
private theorem uwmIndepR1Cmp     : allPcIndep uwmR1Cmp     = true := rfl
private theorem uwmIndepR1Sub     : allPcIndep uwmR1Sub     = true := rfl
private theorem uwmIndepR1Next    : allPcIndep uwmR1Next    = true := rfl
private theorem uwmIndepR1Bcmp    : allPcIndep uwmR1Bcmp    = true := rfl
private theorem uwmIndepR1Bsub    : allPcIndep uwmR1Bsub    = true := rfl
private theorem uwmIndepR2Init    : allPcIndep uwmR2Init    = true := rfl
private theorem uwmIndepR2Ld0     : allPcIndep uwmR2Ld0     = true := rfl
private theorem uwmIndepR2Ld1     : allPcIndep uwmR2Ld1     = true := rfl
private theorem uwmIndepR2K2      : allPcIndep uwmR2K2      = true := rfl
private theorem uwmIndepR2Bnd     : allPcIndep uwmR2Bnd     = true := rfl
private theorem uwmIndepR2Ld2     : allPcIndep uwmR2Ld2     = true := rfl
private theorem uwmIndepR2Cmp     : allPcIndep uwmR2Cmp     = true := rfl
private theorem uwmIndepR2Sub     : allPcIndep uwmR2Sub     = true := rfl
private theorem uwmIndepR2Next    : allPcIndep uwmR2Next    = true := rfl
private theorem uwmIndepR2Chk     : allPcIndep uwmR2Chk     = true := rfl
private theorem uwmIndepR2Bcmp    : allPcIndep uwmR2Bcmp    = true := rfl
private theorem uwmIndepR2Bsub    : allPcIndep uwmR2Bsub    = true := rfl
private theorem uwmIndepRPickDec  : allPcIndep uwmRPickDec  = true := rfl
private theorem uwmIndepRPickKeep : allPcIndep uwmRPickKeep = true := rfl
private theorem uwmIndepRExit     : allPcIndep uwmRExit     = true := rfl

def uwmRClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x26, .x28, .x29, .x30, .x31]
private def uwmRDClob : List Reg :=
  [.x5, .x6, .x7, .x11, .x14, .x26, .x28, .x29]
private def uwmRDispClob : List Reg :=
  [.x5, .x6, .x7, .x11, .x14, .x15, .x26, .x28, .x29, .x30, .x31]

private theorem uwmPresRInit0    : regFilePreserved [.x5, .x6]             uwmRInit0Sym.res.st.regs    = true := rfl
private theorem uwmPresRInit2    : regFilePreserved [.x5]                  uwmRInit2Sym.res.st.regs    = true := rfl
private theorem uwmPresRInitEnd  : regFilePreserved [.x11, .x12]           uwmRInitEndSym.res.st.regs  = true := rfl
private theorem uwmPresRHd       : regFilePreserved [.x5, .x6, .x13, .x14] uwmRHdSym.res.st.regs       = true := rfl
private theorem uwmPresR0Chk     : regFilePreserved []                     uwmR0ChkSym.res.st.regs     = true := rfl
private theorem uwmPresR0Body    : regFilePreserved [.x28]                 uwmR0BodySym.res.st.regs    = true := rfl
private theorem uwmPresR0Sub     : regFilePreserved [.x26]                 uwmR0SubSym.res.st.regs     = true := rfl
private theorem uwmPresR0Next    : regFilePreserved [.x5, .x14]            uwmR0NextSym.res.st.regs    = true := rfl
private theorem uwmPresRCpos     : regFilePreserved [.x6, .x30, .x31]      uwmRCposSym.res.st.regs     = true := rfl
private theorem uwmPresR1Ld0     : regFilePreserved [.x28]                 uwmR1Ld0Sym.res.st.regs     = true := rfl
private theorem uwmPresR1K0      : regFilePreserved []                     uwmR1K0Sym.res.st.regs      = true := rfl
private theorem uwmPresR1Ld1     : regFilePreserved [.x28, .x29]           uwmR1Ld1Sym.res.st.regs     = true := rfl
private theorem uwmPresR1Cmp     : regFilePreserved []                     uwmR1CmpSym.res.st.regs     = true := rfl
private theorem uwmPresR1Sub     : regFilePreserved [.x26]                 uwmR1SubSym.res.st.regs     = true := rfl
private theorem uwmPresR1Next    : regFilePreserved [.x5, .x6, .x14]       uwmR1NextSym.res.st.regs    = true := rfl
private theorem uwmPresR1Bcmp    : regFilePreserved []                     uwmR1BcmpSym.res.st.regs    = true := rfl
private theorem uwmPresR1Bsub    : regFilePreserved [.x26]                 uwmR1BsubSym.res.st.regs    = true := rfl
private theorem uwmPresR2Init    : regFilePreserved [.x7, .x15, .x31]      uwmR2InitSym.res.st.regs    = true := rfl
private theorem uwmPresR2Ld0     : regFilePreserved [.x28]                 uwmR2Ld0Sym.res.st.regs     = true := rfl
private theorem uwmPresR2Ld1     : regFilePreserved [.x28, .x29]           uwmR2Ld1Sym.res.st.regs     = true := rfl
private theorem uwmPresR2K2      : regFilePreserved []                     uwmR2K2Sym.res.st.regs      = true := rfl
private theorem uwmPresR2Bnd     : regFilePreserved []                     uwmR2BndSym.res.st.regs     = true := rfl
private theorem uwmPresR2Ld2     : regFilePreserved [.x28, .x29]           uwmR2Ld2Sym.res.st.regs     = true := rfl
private theorem uwmPresR2Cmp     : regFilePreserved []                     uwmR2CmpSym.res.st.regs     = true := rfl
private theorem uwmPresR2Sub     : regFilePreserved [.x26]                 uwmR2SubSym.res.st.regs     = true := rfl
private theorem uwmPresR2Next    : regFilePreserved [.x5, .x6, .x7, .x14]  uwmR2NextSym.res.st.regs    = true := rfl
private theorem uwmPresR2Chk     : regFilePreserved []                     uwmR2ChkSym.res.st.regs     = true := rfl
private theorem uwmPresR2Bcmp    : regFilePreserved []                     uwmR2BcmpSym.res.st.regs    = true := rfl
private theorem uwmPresR2Bsub    : regFilePreserved [.x26]                 uwmR2BsubSym.res.st.regs    = true := rfl
private theorem uwmPresRPickDec  : regFilePreserved [.x11]                 uwmRPickDecSym.res.st.regs  = true := rfl
private theorem uwmPresRPickKeep : regFilePreserved [.x10, .x12, .x29]     uwmRPickKeepSym.res.st.regs = true := rfl
private theorem uwmPresRExit     : regFilePreserved []                     uwmRExitSym.res.st.regs     = true := rfl

private theorem uwmMemRInit0    : uwmRInit0Sym.res.st.mem    = [] := rfl
private theorem uwmMemRInit2    : uwmRInit2Sym.res.st.mem    = [] := rfl
private theorem uwmMemRInitEnd  : uwmRInitEndSym.res.st.mem  = [] := rfl
private theorem uwmMemRHd       : uwmRHdSym.res.st.mem       = [] := rfl
private theorem uwmMemR0Chk     : uwmR0ChkSym.res.st.mem     = [] := rfl
private theorem uwmMemR0Body    : uwmR0BodySym.res.st.mem    = [] := rfl
private theorem uwmMemR0Sub     : uwmR0SubSym.res.st.mem     = [] := rfl
private theorem uwmMemR0Next    : uwmR0NextSym.res.st.mem    = [] := rfl
private theorem uwmMemRCpos     : uwmRCposSym.res.st.mem     = [] := rfl
private theorem uwmMemR1Ld0     : uwmR1Ld0Sym.res.st.mem     = [] := rfl
private theorem uwmMemR1K0      : uwmR1K0Sym.res.st.mem      = [] := rfl
private theorem uwmMemR1Ld1     : uwmR1Ld1Sym.res.st.mem     = [] := rfl
private theorem uwmMemR1Cmp     : uwmR1CmpSym.res.st.mem     = [] := rfl
private theorem uwmMemR1Sub     : uwmR1SubSym.res.st.mem     = [] := rfl
private theorem uwmMemR1Next    : uwmR1NextSym.res.st.mem    = [] := rfl
private theorem uwmMemR1Bcmp    : uwmR1BcmpSym.res.st.mem    = [] := rfl
private theorem uwmMemR1Bsub    : uwmR1BsubSym.res.st.mem    = [] := rfl
private theorem uwmMemR2Init    : uwmR2InitSym.res.st.mem    = [] := rfl
private theorem uwmMemR2Ld0     : uwmR2Ld0Sym.res.st.mem     = [] := rfl
private theorem uwmMemR2Ld1     : uwmR2Ld1Sym.res.st.mem     = [] := rfl
private theorem uwmMemR2K2      : uwmR2K2Sym.res.st.mem      = [] := rfl
private theorem uwmMemR2Bnd     : uwmR2BndSym.res.st.mem     = [] := rfl
private theorem uwmMemR2Ld2     : uwmR2Ld2Sym.res.st.mem     = [] := rfl
private theorem uwmMemR2Cmp     : uwmR2CmpSym.res.st.mem     = [] := rfl
private theorem uwmMemR2Sub     : uwmR2SubSym.res.st.mem     = [] := rfl
private theorem uwmMemR2Next    : uwmR2NextSym.res.st.mem    = [] := rfl
private theorem uwmMemR2Chk     : uwmR2ChkSym.res.st.mem     = [] := rfl
private theorem uwmMemR2Bcmp    : uwmR2BcmpSym.res.st.mem    = [] := rfl
private theorem uwmMemR2Bsub    : uwmR2BsubSym.res.st.mem    = [] := rfl
private theorem uwmMemRPickDec  : uwmRPickDecSym.res.st.mem  = [] := rfl
private theorem uwmMemRExit     : uwmRExitSym.res.st.mem     = [] := rfl

/-! ### Section 2: Inner Digit Loops (`R0_d`, `R1_d`, `R2_d`) -/

/-- `uwm2_R0_d` (`+0x3c` → `+0x11c`): inner digit loop for `max_c = 0`. -/
private theorem uwm_R0_d_loop {image : Image} {base dpBase : Word}
    (hcode : CodeAt image base CODE_SG_uwm_R_c2)
    (w V k rem_s : Nat) (hw2 : 2 ≤ w) (hw66 : w ≤ 66) (hV : V ≤ 560) (hk10 : k ≤ 10) (hsV : rem_s ≤ V)
    (hbaseLo : 0x10000 ≤ dpBase.toNat) (hbaseHi : dpBase.toNat ≤ 0x30000) (hbase8 : dpBase.toNat % 8 = 0) :
    ∀ (rem_d d r : Nat), d + rem_d = w → r < dpAtMostSeg w (w - 2) k 0 rem_s d w →
    ∀ (s : MachineState),
      s.pc = base + 0x3c#64 →
      Dp0TableAt s dpBase 11 w V →
      s.getReg .x22 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x11 = 0#64 →
      s.getReg .x14 = BitVec.ofNat 64 d →
      s.getReg .x26 = BitVec.ofNat 64 r →
      s.getReg .x5 = dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (rem_s - d)) →
      let res := unrankAtMostFind w (w - 2) k 0 rem_s r d
      let nc := if res.1 = w - 2 then 0 else 0
      ∃ st cyc t,
        Steps image s st cyc t ∧ cyc ≤ 7 * rem_d ∧ t.pc = base + 0x11c#64 ∧
        RegsPreserved uwmRDClob s t ∧ MemEqOutside [] s t ∧
        res.1 < w ∧ res.1 ≤ rem_s ∧ res.2 < dpAtMost w (w - 2) k nc (rem_s - res.1) ∧
        t.getReg .x14 = BitVec.ofNat 64 res.1 ∧ t.getReg .x11 = BitVec.ofNat 64 nc ∧
        t.getReg .x26 = BitVec.ofNat 64 res.2 := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  intro rem_d; induction rem_d with
  | zero =>
    intro d r hdw hr
    have : d = w := by omega
    subst this; unfold dpAtMostSeg at hr; simp at hr
  | succ rem_d' ih =>
    intro d r hdw hr s hpc hdp h22 h11 h14 h26 h5
    have hd_lt : d < w := by omega
    rw [segAtMost_succ w (w - 2) k 0 rem_s d w hd_lt] at hr
    have hds : d ≤ rem_s := by
      by_contra hlt; push Not at hlt
      rw [if_neg (by omega), Nat.zero_add, segAtMost_zero_above w (w - 2) k 0 rem_s (d + 1) w (by omega)] at hr; omega
    rw [if_pos hds] at hr
    set b := w - 2
    set cnt := if d = b then 0 else dpAtMost w b k 0 (rem_s - d)
    have hcnt64 : cnt < 2 ^ 64 := by
      dsimp only [cnt]; split_ifs
      · decide
      · exact lt_trans (dpAtMost_lt_pow63 hw2 hw66 (by omega)) (by decide)
    have hr64 : r < 2 ^ 64 := by
      have hseg_le : dpAtMostSeg w b k 0 rem_s d w ≤ dpAtMost w b (k + 1) 0 rem_s := by
        rw [← segAtMost_full w b k 0 rem_s (by decide)]
        exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (Nat.zero_le d))
      have htot : dpAtMost w b (k + 1) 0 rem_s < 2 ^ 64 := lt_trans (dpAtMost_lt_pow63 hw2 hw66 (by omega)) (by decide)
      rw [segAtMost_succ w b k 0 rem_s d w hd_lt, if_pos hds] at hseg_le; omega
    have hdo_next : ∀ (sN : MachineState), ¬ r < cnt → sN.pc = base + 0x4c#64 →
        RegsPreserved uwmRDClob s sN → MemEqOutside [] s sN →
        sN.getReg .x26 = BitVec.ofNat 64 (r - cnt) → sN.getReg .x11 = 0#64 →
        sN.getReg .x14 = BitVec.ofNat 64 d → sN.getReg .x5 = s.getReg .x5 →
        let res := unrankAtMostFind w b k 0 rem_s r d
        let nc := if res.1 = b then 0 else 0
        ∃ st cyc t, Steps image sN st cyc t ∧ cyc ≤ 3 + 7 * rem_d' ∧ t.pc = base + 0x11c#64 ∧
          RegsPreserved uwmRDClob sN t ∧ MemEqOutside [] sN t ∧
          res.1 < w ∧ res.1 ≤ rem_s ∧ res.2 < dpAtMost w b k nc (rem_s - res.1) ∧
          t.getReg .x14 = BitVec.ofNat 64 res.1 ∧ t.getReg .x11 = BitVec.ofNat 64 nc ∧
          t.getReg .x26 = BitVec.ofNat 64 res.2 := by
      intro sN hrc hNpc hNpr hNm hN26 hN11 hN14 hN5
      have hr' : r - cnt < dpAtMostSeg w b k 0 rem_s (d + 1) w := by
        simp only [cnt] at hrc ⊢; simp only [↓reduceIte] at hr; omega
      have hds1 : d + 1 ≤ rem_s := by
        by_contra hlt; push Not at hlt; rw [segAtMost_zero_above w b k 0 rem_s (d + 1) w (by omega)] at hr'; omega
      have hblkNx := symRun_reloc uwmR0NextSym uwmIndepR0Next (CodeAt.sub hcode 19 3 (by decide)) sN hNpc (by trivial)
      set sM := uwmR0NextSym.res.st.toState sN (uwmR0NextSym.res.pc.eval sN + ((base + 0x4c#64) - 0x1000#64))
      have hsMpc : sM.pc = base + 0x3c#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmR0NextSym.res, E.eval]
        exact bv_reloc_off base 0x4c#64 0xff0#64 0x3c#64 (by decide)
      have hsMm : MemEqOutside [] sN sM := memEqOutside_of_sym_empty uwmMemR0Next sN _
      have hsMpr : RegsPreserved [.x5, .x14] sN sM := regsPreserved_of_sym uwmPresR0Next sN _
      have hsM_14 : sM.getReg .x14 = BitVec.ofNat 64 (d + 1) := by
        rw [SymState.toState_getReg]; dsimp only [uwmR0NextSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hN14, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      have hsM_5 : sM.getReg .x5 = dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (rem_s - (d + 1))) := by
        rw [SymState.toState_getReg]; dsimp only [uwmR0NextSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hN5, h5, BitVec.add_assoc, show (0xfffffffffffffff8#64 : Word) = -BitVec.ofNat 64 8 from rfl,
          ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) (by omega)]
        apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
      obtain ⟨stR, cycR, t, hstR, hcycR, htpc, htpr, htm, h1, h2, h3, ht14, ht11, ht26⟩ :=
        ih (d + 1) (r - cnt) (by omega) hr' sM hsMpc
          (hdp.of_memEqOutside (hNm.trans hsMm) le_rfl (by omega) (by omega) (by simp))
          ((hsMpr .x22 (by simp)).trans ((hNpr .x22 (by simp [uwmRDClob])).trans h22))
          ((hsMpr .x11 (by simp)).trans hN11)
          hsM_14 ((hsMpr .x26 (by simp)).trans hN26) hsM_5
      have hstep_eq : unrankAtMostFind w b k 0 rem_s r d = unrankAtMostFind w b k 0 rem_s (r - cnt) (d + 1) := by
        rw [unrankAtMostFind, if_pos hd_lt, if_pos hds]
        have hceq : (if d = b then if (0 : Nat) = 0 then 0 else dpAtMost w b k (0 - 1) (rem_s - d)
                     else dpAtMost w b k 0 (rem_s - d)) = cnt := by simp only [cnt, ↓reduceIte]
        dsimp only; rw [hceq, if_neg hrc]
      refine ⟨_, _, t, hblkNx.trans hstR, by dsimp only [uwmR0NextSym.res]; omega, htpc,
        (hsMpr.sgWeaken (by decide)).sgComp htpr, hsMm.trans htm, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simpa only [hstep_eq]
    have hblk0 := symRun_reloc uwmR0ChkSym uwmIndepR0Chk (CodeAt.sub hcode 15 1 (by decide)) s hpc (by trivial)
    set s1 := uwmR0ChkSym.res.st.toState s (uwmR0ChkSym.res.pc.eval s + ((base + 0x3c#64) - 0x1000#64))
    have hs1m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty uwmMemR0Chk s _
    have hs1pr : RegsPreserved [] s s1 := regsPreserved_of_sym uwmPresR0Chk s _
    by_cases hdb : d = b
    · have hcnt0 : cnt = 0 := by simp [cnt, hdb]
      have hs1pc : s1.pc = base + 0x4c#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmR0ChkSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [h14, h22, hdb]; simp)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x3c#64 0x1010#64 0x4c#64 (by decide)
      obtain ⟨stN, cycN, t, hstN, hcycN, htpc, htpr, htm, h1, h2, h3, ht14, ht11, ht26⟩ :=
        hdo_next s1 (by omega) hs1pc (hs1pr.sgWeaken (by simp)) hs1m
          (by rw [hs1pr .x26 (by simp), h26, hcnt0, Nat.sub_zero]) ((hs1pr .x11 (by simp)).trans h11)
          ((hs1pr .x14 (by simp)).trans h14) (hs1pr .x5 (by simp))
      exact ⟨_, _, t, hblk0.trans hstN, by dsimp only [uwmR0ChkSym.res]; omega, htpc,
        (hs1pr.sgWeaken (by simp)).sgComp htpr, hs1m.trans htm, h1, h2, h3, ht14, ht11, ht26⟩
    · have hcnt_eq : cnt = dpCnt w b k 0 (rem_s - d) := by simp [cnt, hdb, dpAtMost]
      have hs1pc : s1.pc = base + 0x40#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmR0ChkSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [h14, h22, beq_eq_false_iff_ne]
                                 exact sg_bv_ofNat_ne (by omega) (by omega) hdb)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x3c#64 0x1004#64 0x40#64 (by decide)
      have hblkB := symRun_reloc uwmR0BodySym uwmIndepR0Body (CodeAt.sub hcode 16 2 (by decide)) s1 hs1pc
        (by dsimp only [Result.obligs, Oblig.all, uwmR0BodySym.res, Oblig.holds, Addr.eval, E.eval]
            rw [hs1pr .x5 (by simp), h5, BitVec.add_zero]
            exact dp_t0_valid hbaseLo hbaseHi hbase8 (by omega) (by omega))
      set s2 := uwmR0BodySym.res.st.toState s1 (uwmR0BodySym.res.pc.eval s1 + ((base + 0x40#64) - 0x1000#64))
      have hs2m : MemEqOutside [] s s2 := hs1m.trans (memEqOutside_of_sym_empty uwmMemR0Body s1 _)
      have hs2pr : RegsPreserved [.x28] s s2 := (hs1pr.sgWeaken (by simp)).sgComp (regsPreserved_of_sym uwmPresR0Body s1 _)
      have hs1_ld : s1.getMem (s1.getReg .x5) = BitVec.ofNat 64 cnt := by
        rw [hs1m _ (by simp), hs1pr .x5 (by simp), h5, hcnt_eq]
        exact (hdp k (by omega)).2.1 (rem_s - d) (by unfold dp0RowLen; omega)
      have hs2_28 : s2.getReg .x28 = BitVec.ofNat 64 cnt := by
        rw [SymState.toState_getReg]; dsimp only [uwmR0BodySym.res, RegFile.get, E.eval, Addr.eval]; exact hs1_ld
      have hult : BitVec.ult (s1.getReg .x26) (s1.getMem (s1.getReg .x5)) = true ↔ r < cnt := by
        rw [bv_ult_iff, hs1pr .x26 (by simp), h26, hs1_ld, bv_ofNat_toNat_of_lt hr64, bv_ofNat_toNat_of_lt hcnt64]
      by_cases hrc : r < cnt
      · have hs2pc : s2.pc = base + 0x11c#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmR0BodySym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, Addr.eval]; exact hult.mpr hrc)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x40#64 0x10dc#64 0x11c#64 (by decide)
        have hres : unrankAtMostFind w b k 0 rem_s r d = (d, r) := by
          rw [unrankAtMostFind, if_pos hd_lt, if_pos hds]; dsimp only
          rw [if_neg hdb, if_pos (by simpa only [cnt, if_neg hdb] using hrc)]
        refine ⟨_, _, s2, hblk0.trans hblkB, by dsimp only [uwmR0ChkSym.res, uwmR0BodySym.res]; omega, hs2pc,
          hs2pr.sgWeaken (by decide), hs2m, by rw [hres]; exact hd_lt, by rw [hres]; exact hds,
          by rw [hres, if_neg hdb]; dsimp only; simpa only [cnt, if_neg hdb] using hrc,
          by rw [hres]; exact (hs2pr .x14 (by simp)).trans h14,
          by rw [hres, if_neg hdb]; exact (hs2pr .x11 (by simp)).trans h11,
          by rw [hres]; exact (hs2pr .x26 (by simp)).trans h26⟩
      · have hs2pc : s2.pc = base + 0x48#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmR0BodySym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, Addr.eval]; exact Bool.eq_false_iff.mpr (mt hult.mp hrc))]
          dsimp only [E.eval]; exact bv_reloc_off base 0x40#64 0x1008#64 0x48#64 (by decide)
        have hblkSub := symRun_reloc uwmR0SubSym uwmIndepR0Sub (CodeAt.sub hcode 18 1 (by decide)) s2 hs2pc (by trivial)
        set s3 := uwmR0SubSym.res.st.toState s2 (uwmR0SubSym.res.pc.eval s2 + ((base + 0x48#64) - 0x1000#64))
        have hs3pc : s3.pc = base + 0x4c#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmR0SubSym.res, E.eval]
          exact bv_reloc_off base 0x48#64 0x1004#64 0x4c#64 (by decide)
        have hs3pr2 : RegsPreserved [.x26] s2 s3 := regsPreserved_of_sym uwmPresR0Sub s2 _
        have hs3pr : RegsPreserved uwmRDClob s s3 := (hs2pr.sgWeaken (by decide)).sgComp (hs3pr2.sgWeaken (by decide))
        have hs3m : MemEqOutside [] s s3 := hs2m.trans (memEqOutside_of_sym_empty uwmMemR0Sub s2 _)
        have hs3_26 : s3.getReg .x26 = BitVec.ofNat 64 (r - cnt) := by
          rw [SymState.toState_getReg]; dsimp only [uwmR0SubSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hs2pr .x26 (by simp), h26, hs2_28, bv_ofNat_sub (by omega) hr64]
        obtain ⟨stN, cycN, t, hstN, hcycN, htpc, htpr, htm, h1, h2, h3, ht14, ht11, ht26⟩ :=
          hdo_next s3 hrc hs3pc hs3pr hs3m hs3_26
            ((hs3pr2 .x11 (by simp)).trans ((hs2pr .x11 (by simp)).trans h11))
            ((hs3pr2 .x14 (by simp)).trans ((hs2pr .x14 (by simp)).trans h14))
            ((hs3pr2 .x5 (by simp)).trans (hs2pr .x5 (by simp)))
        exact ⟨_, _, t, ((hblk0.trans hblkB).trans hblkSub).trans hstN,
          by dsimp only [uwmR0ChkSym.res, uwmR0BodySym.res, uwmR0SubSym.res]; omega,
          htpc, hs3pr.sgComp htpr, hs3m.trans htm, h1, h2, h3, ht14, ht11, ht26⟩

/-- `uwm2_R1_d` (`+0x70` → `+0x11c`): inner digit loop for `max_c = 1`. -/
private theorem uwm_R1_d_loop {image : Image} {base dpBase : Word}
    (hcode : CodeAt image base CODE_SG_uwm_R_c2)
    (w V k rem_s : Nat) (hw2 : 2 ≤ w) (hw66 : w ≤ 66) (hV : V ≤ 560) (hk10 : k ≤ 10) (hsV : rem_s ≤ V)
    (hbaseLo : 0x10000 ≤ dpBase.toNat) (hbaseHi : dpBase.toNat ≤ 0x30000) (hbase8 : dpBase.toNat % 8 = 0) :
    ∀ (rem_d d r : Nat), d + rem_d = w → r < dpAtMostSeg w (w - 2) k 1 rem_s d w →
    ∀ (s : MachineState),
      s.pc = base + 0x70#64 →
      Dp0TableAt s dpBase 11 w V →
      s.getReg .x22 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x13 = BitVec.ofNat 64 k →
      s.getReg .x11 = 1#64 →
      s.getReg .x14 = BitVec.ofNat 64 d →
      s.getReg .x26 = BitVec.ofNat 64 r →
      s.getReg .x5 = dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (rem_s - d)) →
      (0 < k → s.getReg .x6 = dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * (rem_s - d)) - BitVec.ofNat 64 (8 * (w - 2))) →
      let res := unrankAtMostFind w (w - 2) k 1 rem_s r d
      let nc := if res.1 = w - 2 then 0 else 1
      ∃ st cyc t,
        Steps image s st cyc t ∧ cyc ≤ 15 * rem_d ∧ t.pc = base + 0x11c#64 ∧
        RegsPreserved uwmRDClob s t ∧ MemEqOutside [] s t ∧
        res.1 < w ∧ res.1 ≤ rem_s ∧ nc ≤ 1 ∧ res.2 < dpAtMost w (w - 2) k nc (rem_s - res.1) ∧
        t.getReg .x14 = BitVec.ofNat 64 res.1 ∧ t.getReg .x11 = BitVec.ofNat 64 nc ∧
        t.getReg .x26 = BitVec.ofNat 64 res.2 := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  intro rem_d; induction rem_d with
  | zero =>
    intro d r hdw hr
    have : d = w := by omega
    subst this; unfold dpAtMostSeg at hr; simp at hr
  | succ rem_d' ih =>
    intro d r hdw hr s hpc hdp h22 h13 h11 h14 h26 h5 h6
    have hd_lt : d < w := by omega
    rw [segAtMost_succ w (w - 2) k 1 rem_s d w hd_lt] at hr
    have hds : d ≤ rem_s := by
      by_contra hlt; push Not at hlt
      rw [if_neg (by omega), Nat.zero_add, segAtMost_zero_above w (w - 2) k 1 rem_s (d + 1) w (by omega)] at hr; omega
    rw [if_pos hds] at hr
    set b := w - 2
    set cnt := if d = b then dpAtMost w b k 0 (rem_s - d) else dpAtMost w b k 1 (rem_s - d)
    have hcnt64 : cnt < 2 ^ 64 := by
      dsimp only [cnt]; split_ifs
      · exact lt_trans (dpAtMost_lt_pow63 hw2 hw66 (by omega)) (by decide)
      · exact lt_trans (dpAtMost_lt_pow63 hw2 hw66 (by omega)) (by decide)
    have hr64 : r < 2 ^ 64 := by
      have hseg_le : dpAtMostSeg w b k 1 rem_s d w ≤ dpAtMost w b (k + 1) 1 rem_s := by
        rw [← segAtMost_full w b k 1 rem_s (by decide)]
        exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (Nat.zero_le d))
      have htot : dpAtMost w b (k + 1) 1 rem_s < 2 ^ 64 := lt_trans (dpAtMost_lt_pow63 hw2 hw66 (by omega)) (by decide)
      rw [segAtMost_succ w b k 1 rem_s d w hd_lt, if_pos hds] at hseg_le; omega
    have hdo_next : ∀ (sN : MachineState), ¬ r < cnt → sN.pc = base + 0x90#64 →
        RegsPreserved uwmRDClob s sN → MemEqOutside [] s sN →
        sN.getReg .x26 = BitVec.ofNat 64 (r - cnt) → sN.getReg .x11 = 1#64 →
        sN.getReg .x14 = BitVec.ofNat 64 d → sN.getReg .x5 = s.getReg .x5 → sN.getReg .x6 = s.getReg .x6 →
        let res := unrankAtMostFind w b k 1 rem_s r d
        let nc := if res.1 = b then 0 else 1
        ∃ st cyc t, Steps image sN st cyc t ∧ cyc ≤ 4 + 15 * rem_d' ∧ t.pc = base + 0x11c#64 ∧
          RegsPreserved uwmRDClob sN t ∧ MemEqOutside [] sN t ∧
          res.1 < w ∧ res.1 ≤ rem_s ∧ nc ≤ 1 ∧ res.2 < dpAtMost w b k nc (rem_s - res.1) ∧
          t.getReg .x14 = BitVec.ofNat 64 res.1 ∧ t.getReg .x11 = BitVec.ofNat 64 nc ∧
          t.getReg .x26 = BitVec.ofNat 64 res.2 := by
      intro sN hrc hNpc hNpr hNm hN26 hN11 hN14 hN5 hN6
      have hr' : r - cnt < dpAtMostSeg w b k 1 rem_s (d + 1) w := by
        simp only [cnt] at hrc ⊢; simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self] at hr; omega
      have hds1 : d + 1 ≤ rem_s := by
        by_contra hlt; push Not at hlt; rw [segAtMost_zero_above w b k 1 rem_s (d + 1) w (by omega)] at hr'; omega
      have hblkNx := symRun_reloc uwmR1NextSym uwmIndepR1Next (CodeAt.sub hcode 36 4 (by decide)) sN hNpc (by trivial)
      set sM := uwmR1NextSym.res.st.toState sN (uwmR1NextSym.res.pc.eval sN + ((base + 0x90#64) - 0x1000#64))
      have hsMpc : sM.pc = base + 0x70#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmR1NextSym.res, E.eval]
        exact bv_reloc_off base 0x90#64 0xfe0#64 0x70#64 (by decide)
      have hsMm : MemEqOutside [] sN sM := memEqOutside_of_sym_empty uwmMemR1Next sN _
      have hsMpr : RegsPreserved [.x5, .x6, .x14] sN sM := regsPreserved_of_sym uwmPresR1Next sN _
      have hsM_14 : sM.getReg .x14 = BitVec.ofNat 64 (d + 1) := by
        rw [SymState.toState_getReg]; dsimp only [uwmR1NextSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hN14, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      have hsM_5 : sM.getReg .x5 = dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (rem_s - (d + 1))) := by
        rw [SymState.toState_getReg]; dsimp only [uwmR1NextSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hN5, h5, BitVec.add_assoc, show (0xfffffffffffffff8#64 : Word) = -BitVec.ofNat 64 8 from rfl,
          ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) (by omega)]
        apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
      have hsM_6 : 0 < k → sM.getReg .x6 = dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * (rem_s - (d + 1))) - BitVec.ofNat 64 (8 * b) := by
        intro hk0; rw [SymState.toState_getReg]; dsimp only [uwmR1NextSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hN6, h6 hk0, sub_add_eq_add_sub, BitVec.add_assoc, show (0xfffffffffffffff8#64 : Word) = -BitVec.ofNat 64 8 from rfl,
          ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) (by omega)]
        apply congrArg (· - BitVec.ofNat 64 (8 * b)); apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
      obtain ⟨stR, cycR, t, hstR, hcycR, htpc, htpr, htm, h1, h2, h3, h4, ht14, ht11, ht26⟩ :=
        ih (d + 1) (r - cnt) (by omega) hr' sM hsMpc
          (hdp.of_memEqOutside (hNm.trans hsMm) le_rfl (by omega) (by omega) (by simp))
          ((hsMpr .x22 (by simp)).trans ((hNpr .x22 (by simp [uwmRDClob])).trans h22))
          ((hsMpr .x13 (by simp)).trans ((hNpr .x13 (by simp [uwmRDClob])).trans h13))
          ((hsMpr .x11 (by simp)).trans hN11) hsM_14 ((hsMpr .x26 (by simp)).trans hN26) hsM_5 hsM_6
      have hstep_eq : unrankAtMostFind w b k 1 rem_s r d = unrankAtMostFind w b k 1 rem_s (r - cnt) (d + 1) := by
        rw [unrankAtMostFind, if_pos hd_lt, if_pos hds]; dsimp only
        have hceq : (if d = b then if (1 : Nat) = 0 then 0 else dpAtMost w b k (1 - 1) (rem_s - d)
                     else dpAtMost w b k 1 (rem_s - d)) = cnt := by
          simp only [cnt, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self]
        rw [hceq, if_neg hrc]
      refine ⟨_, _, t, hblkNx.trans hstR, by dsimp only [uwmR1NextSym.res]; omega, htpc,
        (hsMpr.sgWeaken (by decide)).sgComp htpr, hsMm.trans htm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simpa only [hstep_eq]
    -- 1. Ld0 (`28..29`): t3 = dp0[k][rem_s - d]; beq a4, s6, +0xa0
    have hblk0 := symRun_reloc uwmR1Ld0Sym uwmIndepR1Ld0 (CodeAt.sub hcode 28 2 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, uwmR1Ld0Sym.res, Oblig.holds, Addr.eval, E.eval]
          rw [h5, BitVec.add_zero]; exact dp_t0_valid hbaseLo hbaseHi hbase8 (by omega) (by omega))
    set s1 := uwmR1Ld0Sym.res.st.toState s (uwmR1Ld0Sym.res.pc.eval s + ((base + 0x70#64) - 0x1000#64))
    have hs1m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty uwmMemR1Ld0 s _
    have hs1pr : RegsPreserved [.x28] s s1 := regsPreserved_of_sym uwmPresR1Ld0 s _
    have hs1_28 : s1.getReg .x28 = BitVec.ofNat 64 (dpCnt w b k 0 (rem_s - d)) := by
      rw [SymState.toState_getReg]; dsimp only [uwmR1Ld0Sym.res, RegFile.get, E.eval, Addr.eval]
      rw [h5]; exact (hdp k (by omega)).2.1 (rem_s - d) (by unfold dp0RowLen; omega)
    by_cases hdb : d = b
    · -- d = b -> +0xa0 (`uwm2_R1_isb`)
      have hcnt_eq : cnt = dpCnt w b k 0 (rem_s - d) := by simp [cnt, hdb, dpAtMost]
      have hs1pc : s1.pc = base + 0xa0#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmR1Ld0Sym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [h14, h22, hdb]; simp)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x70#64 0x1030#64 0xa0#64 (by decide)
      have hblkC := symRun_reloc uwmR1BcmpSym uwmIndepR1Bcmp (CodeAt.sub hcode 40 1 (by decide)) s1 hs1pc (by trivial)
      set s2 := uwmR1BcmpSym.res.st.toState s1 (uwmR1BcmpSym.res.pc.eval s1 + ((base + 0xa0#64) - 0x1000#64))
      have hs2m : MemEqOutside [] s s2 := hs1m.trans (memEqOutside_of_sym_empty uwmMemR1Bcmp s1 _)
      have hs2pr : RegsPreserved [.x28] s s2 := hs1pr.sgComp ((regsPreserved_of_sym uwmPresR1Bcmp s1 _).sgWeaken (by simp))
      have hult : BitVec.ult (s1.getReg .x26) (s1.getReg .x28) = true ↔ r < cnt := by
        rw [bv_ult_iff, hs1pr .x26 (by simp), h26, hs1_28, ← hcnt_eq, bv_ofNat_toNat_of_lt hr64, bv_ofNat_toNat_of_lt hcnt64]
      by_cases hrc : r < cnt
      · have hs2pc : s2.pc = base + 0x118#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmR1BcmpSym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; exact hult.mpr hrc)]
          dsimp only [E.eval]; exact bv_reloc_off base 0xa0#64 0x1078#64 0x118#64 (by decide)
        have hblkDec := symRun_reloc uwmRPickDecSym uwmIndepRPickDec (CodeAt.sub hcode 70 1 (by decide)) s2 hs2pc (by trivial)
        set t := uwmRPickDecSym.res.st.toState s2 (uwmRPickDecSym.res.pc.eval s2 + ((base + 0x118#64) - 0x1000#64))
        have htpc : t.pc = base + 0x11c#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmRPickDecSym.res, E.eval]
          exact bv_reloc_off base 0x118#64 0x1004#64 0x11c#64 (by decide)
        have htpr2 : RegsPreserved [.x11] s2 t := regsPreserved_of_sym uwmPresRPickDec s2 _
        have hres : unrankAtMostFind w b k 1 rem_s r d = (d, r) := by
          rw [unrankAtMostFind, if_pos hd_lt, if_pos hds]; dsimp only
          rw [if_pos hdb, if_neg Nat.one_ne_zero, if_pos (by simpa only [cnt, if_pos hdb, Nat.sub_self] using hrc)]
        refine ⟨_, _, t, (hblk0.trans hblkC).trans hblkDec,
          by dsimp only [uwmR1Ld0Sym.res, uwmR1BcmpSym.res, uwmRPickDecSym.res]; omega, htpc,
          (hs2pr.sgWeaken (by decide)).sgComp (htpr2.sgWeaken (by decide)),
          hs2m.trans (memEqOutside_of_sym_empty uwmMemRPickDec s2 _),
          by rw [hres]; exact hd_lt, by rw [hres]; exact hds, by rw [hres, if_pos hdb]; omega,
          by rw [hres, if_pos hdb]; dsimp only; simpa only [cnt, if_pos hdb] using hrc,
          by rw [hres]; exact (htpr2 .x14 (by simp)).trans ((hs2pr .x14 (by simp)).trans h14),
          by rw [hres, if_pos hdb]; rw [SymState.toState_getReg]; dsimp only [uwmRPickDecSym.res, RegFile.get, E.eval, BinOp.eval]
             rw [hs2pr .x11 (by simp), h11]; decide,
          by rw [hres]; exact (htpr2 .x26 (by simp)).trans ((hs2pr .x26 (by simp)).trans h26)⟩
      · have hs2pc : s2.pc = base + 0xa4#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmR1BcmpSym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; exact Bool.eq_false_iff.mpr (mt hult.mp hrc))]
          dsimp only [E.eval]; exact bv_reloc_off base 0xa0#64 0x1004#64 0xa4#64 (by decide)
        have hblkSub := symRun_reloc uwmR1BsubSym uwmIndepR1Bsub (CodeAt.sub hcode 41 2 (by decide)) s2 hs2pc (by trivial)
        set s3 := uwmR1BsubSym.res.st.toState s2 (uwmR1BsubSym.res.pc.eval s2 + ((base + 0xa4#64) - 0x1000#64))
        have hs3pc : s3.pc = base + 0x90#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmR1BsubSym.res, E.eval]
          exact bv_reloc_off base 0xa4#64 0xfec#64 0x90#64 (by decide)
        have hs3pr2 : RegsPreserved [.x26] s2 s3 := regsPreserved_of_sym uwmPresR1Bsub s2 _
        have hs3pr : RegsPreserved uwmRDClob s s3 := (hs2pr.sgWeaken (by decide)).sgComp (hs3pr2.sgWeaken (by decide))
        have hs3m : MemEqOutside [] s s3 := hs2m.trans (memEqOutside_of_sym_empty uwmMemR1Bsub s2 _)
        have hs3_26 : s3.getReg .x26 = BitVec.ofNat 64 (r - cnt) := by
          rw [SymState.toState_getReg]; dsimp only [uwmR1BsubSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hs2pr .x26 (by simp), h26, (regsPreserved_of_sym uwmPresR1Bcmp s1 _ .x28 (by simp)), hs1_28, ← hcnt_eq,
            bv_ofNat_sub (by omega) hr64]
        obtain ⟨stN, cycN, t, hstN, hcycN, htpc, htpr, htm, h1, h2, h3, h4, ht14, ht11, ht26⟩ :=
          hdo_next s3 hrc hs3pc hs3pr hs3m hs3_26
            ((hs3pr2 .x11 (by simp)).trans ((hs2pr .x11 (by simp)).trans h11))
            ((hs3pr2 .x14 (by simp)).trans ((hs2pr .x14 (by simp)).trans h14))
            ((hs3pr2 .x5 (by simp)).trans (hs2pr .x5 (by simp))) ((hs3pr2 .x6 (by simp)).trans (hs2pr .x6 (by simp)))
        exact ⟨_, _, t, ((hblk0.trans hblkC).trans hblkSub).trans hstN,
          by dsimp only [uwmR1Ld0Sym.res, uwmR1BcmpSym.res, uwmR1BsubSym.res]; omega,
          htpc, hs3pr.sgComp htpr, hs3m.trans htm, h1, h2, h3, h4, ht14, ht11, ht26⟩
    · -- d ≠ b -> +0x78 (`uwmR1K0` -> opt `uwmR1Ld1` -> +0x88 `uwmR1Cmp`)
      have hcnt_eq : cnt = dpAtMost w b k 1 (rem_s - d) := by simp [cnt, hdb]
      have hs1pc : s1.pc = base + 0x78#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmR1Ld0Sym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [h14, h22, beq_eq_false_iff_ne]
                                 exact sg_bv_ofNat_ne (by omega) (by omega) hdb)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x70#64 0x1008#64 0x78#64 (by decide)
      have hblkK := symRun_reloc uwmR1K0Sym uwmIndepR1K0 (CodeAt.sub hcode 30 1 (by decide)) s1 hs1pc (by trivial)
      set s2 := uwmR1K0Sym.res.st.toState s1 (uwmR1K0Sym.res.pc.eval s1 + ((base + 0x78#64) - 0x1000#64))
      have hs2m : MemEqOutside [] s s2 := hs1m.trans (memEqOutside_of_sym_empty uwmMemR1K0 s1 _)
      have hs2pr1 : RegsPreserved [] s1 s2 := regsPreserved_of_sym uwmPresR1K0 s1 _
      have hs2pr : RegsPreserved [.x28] s s2 := hs1pr.sgComp (hs2pr1.sgWeaken (by simp))
      have hto_cmp : ∃ stA cycA s3, Steps image s2 stA cycA s3 ∧ cycA ≤ 6 ∧ s3.pc = base + 0x88#64 ∧
          RegsPreserved [.x28, .x29] s2 s3 ∧ MemEqOutside [] s2 s3 ∧
          s3.getReg .x28 = BitVec.ofNat 64 cnt := by
        by_cases hk0 : k = 0
        · have hs2pc : s2.pc = base + 0x88#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmR1K0Sym.res]
            rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs1pr .x13 (by simp), h13, hk0]; decide)]
            dsimp only [E.eval]; exact bv_reloc_off base 0x78#64 0x1010#64 0x88#64 (by decide)
          refine ⟨0, 0, s2, Steps.refl _, by decide, hs2pc, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
          rw [hs2pr1 .x28 (by simp), hs1_28, hcnt_eq, hk0]; simp [dpAtMost, dpCnt]
        · have hkpos : 0 < k := by omega
          have hs2pc : s2.pc = base + 0x7c#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmR1K0Sym.res]
            rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs1pr .x13 (by simp), h13, beq_eq_false_iff_ne]
                                     exact sg_bv_ofNat_ne (by omega) (by decide) hk0)]
            dsimp only [E.eval]; exact bv_reloc_off base 0x78#64 0x1004#64 0x7c#64 (by decide)
          have hblkA := symRun_reloc uwmR1Ld1Sym uwmIndepR1Ld1 (CodeAt.sub hcode 31 3 (by decide)) s2 hs2pc
            (by dsimp only [Result.obligs, Oblig.all, uwmR1Ld1Sym.res, Oblig.holds, Addr.eval, E.eval]
                rw [hs2pr .x6 (by simp), h6 hkpos, BitVec.add_zero]
                exact dp_t1_valid hbaseLo hbaseHi hbase8 hkpos (by omega) (by omega) (by omega))
          set s3 := uwmR1Ld1Sym.res.st.toState s2 (uwmR1Ld1Sym.res.pc.eval s2 + ((base + 0x7c#64) - 0x1000#64))
          have hs3pc : s3.pc = base + 0x88#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmR1Ld1Sym.res, E.eval]
            exact bv_reloc_off base 0x7c#64 0x100c#64 0x88#64 (by decide)
          refine ⟨_, _, s3, hblkA, by dsimp only [uwmR1Ld1Sym.res]; decide, hs3pc,
            regsPreserved_of_sym uwmPresR1Ld1 s2 _, memEqOutside_of_sym_empty uwmMemR1Ld1 s2 _, ?_⟩
          rw [SymState.toState_getReg]; dsimp only [uwmR1Ld1Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
          rw [hs2pr1 .x28 (by simp), hs1_28, hs2m _ (by simp), hs2pr .x6 (by simp), hs2pr .x13 (by simp),
            h6 hkpos, h13, dp0_read1_mul hw2 hw66 hV hkpos (by omega) (by omega) hdp, bv_ofNat_add, hcnt_eq]; rfl
      obtain ⟨stA, cycA, s3, hstA, hcycA, hs3pc, hs3pr2, hs3m2, hs3_28⟩ := hto_cmp
      have hs3m : MemEqOutside [] s s3 := hs2m.trans hs3m2
      have hs3pr : RegsPreserved [.x28, .x29] s s3 := (hs2pr.sgWeaken (by decide)).sgComp hs3pr2
      have hblkC := symRun_reloc uwmR1CmpSym uwmIndepR1Cmp (CodeAt.sub hcode 34 1 (by decide)) s3 hs3pc (by trivial)
      set s4 := uwmR1CmpSym.res.st.toState s3 (uwmR1CmpSym.res.pc.eval s3 + ((base + 0x88#64) - 0x1000#64))
      have hs4m : MemEqOutside [] s s4 := hs3m.trans (memEqOutside_of_sym_empty uwmMemR1Cmp s3 _)
      have hs4pr3 : RegsPreserved [] s3 s4 := regsPreserved_of_sym uwmPresR1Cmp s3 _
      have hs4pr : RegsPreserved [.x28, .x29] s s4 := hs3pr.sgComp (hs4pr3.sgWeaken (by simp))
      have hult : BitVec.ult (s3.getReg .x26) (s3.getReg .x28) = true ↔ r < cnt := by
        rw [bv_ult_iff, hs3pr .x26 (by simp), h26, hs3_28, bv_ofNat_toNat_of_lt hr64, bv_ofNat_toNat_of_lt hcnt64]
      by_cases hrc : r < cnt
      · have hs4pc : s4.pc = base + 0x11c#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmR1CmpSym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; exact hult.mpr hrc)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x88#64 0x1094#64 0x11c#64 (by decide)
        have hres : unrankAtMostFind w b k 1 rem_s r d = (d, r) := by
          rw [unrankAtMostFind, if_pos hd_lt, if_pos hds]; dsimp only
          rw [if_neg hdb, if_pos (by rwa [← hcnt_eq])]
        refine ⟨_, _, s4, ((hblk0.trans hblkK).trans hstA).trans hblkC,
          by dsimp only [uwmR1Ld0Sym.res, uwmR1K0Sym.res, uwmR1CmpSym.res]; omega, hs4pc,
          hs4pr.sgWeaken (by decide), hs4m, by rw [hres]; exact hd_lt, by rw [hres]; exact hds,
          by rw [hres, if_neg hdb], by rw [hres, if_neg hdb]; dsimp only; rw [← hcnt_eq]; exact hrc,
          by rw [hres]; exact (hs4pr .x14 (by simp)).trans h14,
          by rw [hres, if_neg hdb]; exact (hs4pr .x11 (by simp)).trans h11,
          by rw [hres]; exact (hs4pr .x26 (by simp)).trans h26⟩
      · have hs4pc : s4.pc = base + 0x8c#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmR1CmpSym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; exact Bool.eq_false_iff.mpr (mt hult.mp hrc))]
          dsimp only [E.eval]; exact bv_reloc_off base 0x88#64 0x1004#64 0x8c#64 (by decide)
        have hblkSub := symRun_reloc uwmR1SubSym uwmIndepR1Sub (CodeAt.sub hcode 35 1 (by decide)) s4 hs4pc (by trivial)
        set s5 := uwmR1SubSym.res.st.toState s4 (uwmR1SubSym.res.pc.eval s4 + ((base + 0x8c#64) - 0x1000#64))
        have hs5pc : s5.pc = base + 0x90#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmR1SubSym.res, E.eval]
          exact bv_reloc_off base 0x8c#64 0x1004#64 0x90#64 (by decide)
        have hs5pr4 : RegsPreserved [.x26] s4 s5 := regsPreserved_of_sym uwmPresR1Sub s4 _
        have hs5pr : RegsPreserved uwmRDClob s s5 := (hs4pr.sgWeaken (by decide)).sgComp (hs5pr4.sgWeaken (by decide))
        have hs5m : MemEqOutside [] s s5 := hs4m.trans (memEqOutside_of_sym_empty uwmMemR1Sub s4 _)
        have hs5_26 : s5.getReg .x26 = BitVec.ofNat 64 (r - cnt) := by
          rw [SymState.toState_getReg]; dsimp only [uwmR1SubSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hs4pr .x26 (by simp), h26, hs4pr3 .x28 (by simp), hs3_28, bv_ofNat_sub (by omega) hr64]
        obtain ⟨stN, cycN, t, hstN, hcycN, htpc, htpr, htm, h1, h2, h3, h4, ht14, ht11, ht26⟩ :=
          hdo_next s5 hrc hs5pc hs5pr hs5m hs5_26
            ((hs5pr4 .x11 (by simp)).trans ((hs4pr .x11 (by simp)).trans h11))
            ((hs5pr4 .x14 (by simp)).trans ((hs4pr .x14 (by simp)).trans h14))
            ((hs5pr4 .x5 (by simp)).trans (hs4pr .x5 (by simp))) ((hs5pr4 .x6 (by simp)).trans (hs4pr .x6 (by simp)))
        exact ⟨_, _, t, (((hblk0.trans hblkK).trans hstA).trans hblkC).trans (hblkSub.trans hstN),
          by dsimp only [uwmR1Ld0Sym.res, uwmR1K0Sym.res, uwmR1CmpSym.res, uwmR1SubSym.res]; omega,
          htpc, hs5pr.sgComp htpr, hs5m.trans htm, h1, h2, h3, h4, ht14, ht11, ht26⟩

/-- `uwm2_R2_d` (`+0xc0` → `+0x11c`): inner digit loop for `max_c = 2`. -/
private theorem uwm_R2_d_loop {image : Image} {base dpBase : Word}
    (hcode : CodeAt image base CODE_SG_uwm_R_c2)
    (w V k rem_s : Nat) (hw2 : 2 ≤ w) (hw66 : w ≤ 66) (hV : V ≤ 560) (hk10 : k ≤ 10) (hsV : rem_s ≤ V)
    (hbaseLo : 0x10000 ≤ dpBase.toNat) (hbaseHi : dpBase.toNat ≤ 0x30000) (hbase8 : dpBase.toNat % 8 = 0) :
    ∀ (rem_d d r : Nat), d + rem_d = w → r < dpAtMostSeg w (w - 2) k 2 rem_s d w →
    ∀ (s : MachineState),
      s.pc = base + 0xc0#64 →
      Dp0TableAt s dpBase 11 w V →
      s.getReg .x19 = dpBase →
      s.getReg .x22 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x13 = BitVec.ofNat 64 k →
      s.getReg .x15 = BitVec.ofNat 64 (k * (k - 1) / 2) →
      s.getReg .x31 = 2#64 →
      s.getReg .x11 = 2#64 →
      s.getReg .x14 = BitVec.ofNat 64 d →
      s.getReg .x26 = BitVec.ofNat 64 r →
      s.getReg .x5 = dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (rem_s - d)) →
      (0 < k → s.getReg .x6 = dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * (rem_s - d)) - BitVec.ofNat 64 (8 * (w - 2))) →
      (2 ≤ k → s.getReg .x7 = dpBase + BitVec.ofNat 64 (8192 * (k - 2) + 512 + 8 * (rem_s - d)) - BitVec.ofNat 64 (16 * (w - 2))) →
      let res := unrankAtMostFind w (w - 2) k 2 rem_s r d
      let nc := if res.1 = w - 2 then 1 else 2
      ∃ st cyc t,
        Steps image s st cyc t ∧ cyc ≤ 24 * rem_d ∧ t.pc = base + 0x11c#64 ∧
        RegsPreserved uwmRDClob s t ∧ MemEqOutside [] s t ∧
        res.1 < w ∧ res.1 ≤ rem_s ∧ nc ≤ 2 ∧ res.2 < dpAtMost w (w - 2) k nc (rem_s - res.1) ∧
        t.getReg .x14 = BitVec.ofNat 64 res.1 ∧ t.getReg .x11 = BitVec.ofNat 64 nc ∧
        t.getReg .x26 = BitVec.ofNat 64 res.2 := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  intro rem_d; induction rem_d with
  | zero =>
    intro d r hdw hr
    have : d = w := by omega
    subst this; unfold dpAtMostSeg at hr; simp at hr
  | succ rem_d' ih =>
    intro d r hdw hr s hpc hdp h19 h22 h13 h15 h31 h11 h14 h26 h5 h6 h7
    have hd_lt : d < w := by omega
    rw [segAtMost_succ w (w - 2) k 2 rem_s d w hd_lt] at hr
    have hds : d ≤ rem_s := by
      by_contra hlt; push Not at hlt
      rw [if_neg (by omega), Nat.zero_add, segAtMost_zero_above w (w - 2) k 2 rem_s (d + 1) w (by omega)] at hr; omega
    rw [if_pos hds] at hr
    set b := w - 2
    set cnt := if d = b then dpAtMost w b k 1 (rem_s - d) else dpAtMost w b k 2 (rem_s - d)
    have hcnt64 : cnt < 2 ^ 64 := by
      dsimp only [cnt]; split_ifs
      · exact lt_trans (dpAtMost_lt_pow63 hw2 hw66 (by omega)) (by decide)
      · exact lt_trans (dpAtMost_lt_pow63 hw2 hw66 (by omega)) (by decide)
    have hr64 : r < 2 ^ 64 := by
      have hseg_le : dpAtMostSeg w b k 2 rem_s d w ≤ dpAtMost w b (k + 1) 2 rem_s := by
        rw [← segAtMost_full w b k 2 rem_s (by decide)]
        exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (Nat.zero_le d))
      have htot : dpAtMost w b (k + 1) 2 rem_s < 2 ^ 64 := lt_trans (dpAtMost_lt_pow63 hw2 hw66 (by omega)) (by decide)
      rw [segAtMost_succ w b k 2 rem_s d w hd_lt, if_pos hds] at hseg_le; omega
    have hdo_next : ∀ (sN : MachineState), ¬ r < cnt → sN.pc = base + 0xf4#64 →
        RegsPreserved uwmRDClob s sN → MemEqOutside [] s sN →
        sN.getReg .x26 = BitVec.ofNat 64 (r - cnt) → sN.getReg .x11 = 2#64 →
        sN.getReg .x14 = BitVec.ofNat 64 d → sN.getReg .x5 = s.getReg .x5 →
        sN.getReg .x6 = s.getReg .x6 → sN.getReg .x7 = s.getReg .x7 →
        let res := unrankAtMostFind w b k 2 rem_s r d
        let nc := if res.1 = b then 1 else 2
        ∃ st cyc t, Steps image sN st cyc t ∧ cyc ≤ 5 + 24 * rem_d' ∧ t.pc = base + 0x11c#64 ∧
          RegsPreserved uwmRDClob sN t ∧ MemEqOutside [] sN t ∧
          res.1 < w ∧ res.1 ≤ rem_s ∧ nc ≤ 2 ∧ res.2 < dpAtMost w b k nc (rem_s - res.1) ∧
          t.getReg .x14 = BitVec.ofNat 64 res.1 ∧ t.getReg .x11 = BitVec.ofNat 64 nc ∧
          t.getReg .x26 = BitVec.ofNat 64 res.2 := by
      intro sN hrc hNpc hNpr hNm hN26 hN11 hN14 hN5 hN6 hN7
      have hr' : r - cnt < dpAtMostSeg w b k 2 rem_s (d + 1) w := by
        simp only [cnt] at hrc ⊢; simp only [show (2 : Nat) ≠ 0 by decide, show 2 - 1 = 1 from rfl, ↓reduceIte] at hr; omega
      have hds1 : d + 1 ≤ rem_s := by
        by_contra hlt; push Not at hlt; rw [segAtMost_zero_above w b k 2 rem_s (d + 1) w (by omega)] at hr'; omega
      have hblkNx := symRun_reloc uwmR2NextSym uwmIndepR2Next (CodeAt.sub hcode 61 5 (by decide)) sN hNpc (by trivial)
      set sM := uwmR2NextSym.res.st.toState sN (uwmR2NextSym.res.pc.eval sN + ((base + 0xf4#64) - 0x1000#64))
      have hsMpc : sM.pc = base + 0xc0#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmR2NextSym.res, E.eval]
        exact bv_reloc_off base 0xf4#64 0xfcc#64 0xc0#64 (by decide)
      have hsMm : MemEqOutside [] sN sM := memEqOutside_of_sym_empty uwmMemR2Next sN _
      have hsMpr : RegsPreserved [.x5, .x6, .x7, .x14] sN sM := regsPreserved_of_sym uwmPresR2Next sN _
      have hsM_14 : sM.getReg .x14 = BitVec.ofNat 64 (d + 1) := by
        rw [SymState.toState_getReg]; dsimp only [uwmR2NextSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hN14, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      have hsM_5 : sM.getReg .x5 = dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (rem_s - (d + 1))) := by
        rw [SymState.toState_getReg]; dsimp only [uwmR2NextSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hN5, h5, BitVec.add_assoc, show (0xfffffffffffffff8#64 : Word) = -BitVec.ofNat 64 8 from rfl,
          ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) (by omega)]
        apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
      have hsM_6 : 0 < k → sM.getReg .x6 = dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * (rem_s - (d + 1))) - BitVec.ofNat 64 (8 * b) := by
        intro hk0; rw [SymState.toState_getReg]; dsimp only [uwmR2NextSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hN6, h6 hk0, sub_add_eq_add_sub, BitVec.add_assoc, show (0xfffffffffffffff8#64 : Word) = -BitVec.ofNat 64 8 from rfl,
          ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) (by omega)]
        apply congrArg (· - BitVec.ofNat 64 (8 * b)); apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
      have hsM_7 : 2 ≤ k → sM.getReg .x7 = dpBase + BitVec.ofNat 64 (8192 * (k - 2) + 512 + 8 * (rem_s - (d + 1))) - BitVec.ofNat 64 (16 * b) := by
        intro hk2; rw [SymState.toState_getReg]; dsimp only [uwmR2NextSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hN7, h7 hk2, sub_add_eq_add_sub, BitVec.add_assoc, show (0xfffffffffffffff8#64 : Word) = -BitVec.ofNat 64 8 from rfl,
          ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) (by omega)]
        apply congrArg (· - BitVec.ofNat 64 (16 * b)); apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
      obtain ⟨stR, cycR, t, hstR, hcycR, htpc, htpr, htm, h1, h2, h3, h4, ht14, ht11, ht26⟩ :=
        ih (d + 1) (r - cnt) (by omega) hr' sM hsMpc
          (hdp.of_memEqOutside (hNm.trans hsMm) le_rfl (by omega) (by omega) (by simp))
          ((hsMpr .x19 (by simp)).trans ((hNpr .x19 (by simp [uwmRDClob])).trans h19))
          ((hsMpr .x22 (by simp)).trans ((hNpr .x22 (by simp [uwmRDClob])).trans h22))
          ((hsMpr .x13 (by simp)).trans ((hNpr .x13 (by simp [uwmRDClob])).trans h13))
          ((hsMpr .x15 (by simp)).trans ((hNpr .x15 (by simp [uwmRDClob])).trans h15))
          ((hsMpr .x31 (by simp)).trans ((hNpr .x31 (by simp [uwmRDClob])).trans h31))
          ((hsMpr .x11 (by simp)).trans hN11) hsM_14 ((hsMpr .x26 (by simp)).trans hN26) hsM_5 hsM_6 hsM_7
      have hstep_eq : unrankAtMostFind w b k 2 rem_s r d = unrankAtMostFind w b k 2 rem_s (r - cnt) (d + 1) := by
        rw [unrankAtMostFind, if_pos hd_lt, if_pos hds]; dsimp only
        have hceq : (if d = b then if (2 : Nat) = 0 then 0 else dpAtMost w b k (2 - 1) (rem_s - d)
                     else dpAtMost w b k 2 (rem_s - d)) = cnt := by
          simp only [cnt, show (2 : Nat) ≠ 0 by decide, show 2 - 1 = 1 from rfl, ↓reduceIte]
        rw [hceq, if_neg hrc]
      refine ⟨_, _, t, hblkNx.trans hstR, by dsimp only [uwmR2NextSym.res]; omega, htpc,
        (hsMpr.sgWeaken (by decide)).sgComp htpr, hsMm.trans htm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simpa only [hstep_eq]
    -- Helper: from +0xec (uwm2_R2_cmp) when d ≠ b and t3 = cnt
    have hfrom_cmp : ∀ (sC : MachineState), d ≠ b → sC.pc = base + 0xec#64 →
        RegsPreserved [.x28, .x29] s sC → MemEqOutside [] s sC →
        sC.getReg .x28 = BitVec.ofNat 64 cnt →
        let res := unrankAtMostFind w b k 2 rem_s r d
        let nc := if res.1 = b then 1 else 2
        ∃ st cyc t, Steps image sC st cyc t ∧ cyc ≤ 7 + 24 * rem_d' ∧ t.pc = base + 0x11c#64 ∧
          RegsPreserved uwmRDClob sC t ∧ MemEqOutside [] sC t ∧
          res.1 < w ∧ res.1 ≤ rem_s ∧ nc ≤ 2 ∧ res.2 < dpAtMost w b k nc (rem_s - res.1) ∧
          t.getReg .x14 = BitVec.ofNat 64 res.1 ∧ t.getReg .x11 = BitVec.ofNat 64 nc ∧
          t.getReg .x26 = BitVec.ofNat 64 res.2 := by
      intro sC hdb hCpc hCpr hCm hC28
      have hcnt_eq : cnt = dpAtMost w b k 2 (rem_s - d) := by simp [cnt, hdb]
      have hblkC := symRun_reloc uwmR2CmpSym uwmIndepR2Cmp (CodeAt.sub hcode 59 1 (by decide)) sC hCpc (by trivial)
      set sD := uwmR2CmpSym.res.st.toState sC (uwmR2CmpSym.res.pc.eval sC + ((base + 0xec#64) - 0x1000#64))
      have hsDm : MemEqOutside [] sC sD := memEqOutside_of_sym_empty uwmMemR2Cmp sC _
      have hsDpr : RegsPreserved [] sC sD := regsPreserved_of_sym uwmPresR2Cmp sC _
      have hult : BitVec.ult (sC.getReg .x26) (sC.getReg .x28) = true ↔ r < cnt := by
        rw [bv_ult_iff, hCpr .x26 (by simp), h26, hC28, bv_ofNat_toNat_of_lt hr64, bv_ofNat_toNat_of_lt hcnt64]
      by_cases hrc : r < cnt
      · have hsDpc : sD.pc = base + 0x11c#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmR2CmpSym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; exact hult.mpr hrc)]
          dsimp only [E.eval]; exact bv_reloc_off base 0xec#64 0x1030#64 0x11c#64 (by decide)
        have hres : unrankAtMostFind w b k 2 rem_s r d = (d, r) := by
          rw [unrankAtMostFind, if_pos hd_lt, if_pos hds]; dsimp only
          rw [if_neg hdb, if_pos (by rwa [← hcnt_eq])]
        refine ⟨_, _, sD, hblkC, by dsimp only [uwmR2CmpSym.res]; omega, hsDpc,
          hsDpr.sgWeaken (by simp), hsDm, by rw [hres]; exact hd_lt, by rw [hres]; exact hds,
          by rw [hres, if_neg hdb], by rw [hres, if_neg hdb]; dsimp only; rw [← hcnt_eq]; exact hrc,
          by rw [hres]; exact (hsDpr .x14 (by simp)).trans ((hCpr .x14 (by simp)).trans h14),
          by rw [hres, if_neg hdb]; exact (hsDpr .x11 (by simp)).trans ((hCpr .x11 (by simp)).trans h11),
          by rw [hres]; exact (hsDpr .x26 (by simp)).trans ((hCpr .x26 (by simp)).trans h26)⟩
      · have hsDpc : sD.pc = base + 0xf0#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmR2CmpSym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; exact Bool.eq_false_iff.mpr (mt hult.mp hrc))]
          dsimp only [E.eval]; exact bv_reloc_off base 0xec#64 0x1004#64 0xf0#64 (by decide)
        have hblkSub := symRun_reloc uwmR2SubSym uwmIndepR2Sub (CodeAt.sub hcode 60 1 (by decide)) sD hsDpc (by trivial)
        set sE := uwmR2SubSym.res.st.toState sD (uwmR2SubSym.res.pc.eval sD + ((base + 0xf0#64) - 0x1000#64))
        have hsEpc : sE.pc = base + 0xf4#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmR2SubSym.res, E.eval]
          exact bv_reloc_off base 0xf0#64 0x1004#64 0xf4#64 (by decide)
        have hsEprD : RegsPreserved [.x26] sD sE := regsPreserved_of_sym uwmPresR2Sub sD _
        have hsEprC : RegsPreserved [.x26] sC sE := (hsDpr.sgWeaken (by simp)).sgComp hsEprD
        have hsEmC : MemEqOutside [] sC sE := hsDm.trans (memEqOutside_of_sym_empty uwmMemR2Sub sD _)
        have hsE_26 : sE.getReg .x26 = BitVec.ofNat 64 (r - cnt) := by
          rw [SymState.toState_getReg]; dsimp only [uwmR2SubSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hsDpr .x26 (by simp), hCpr .x26 (by simp), h26, hsDpr .x28 (by simp), hC28, bv_ofNat_sub (by omega) hr64]
        obtain ⟨stN, cycN, t, hstN, hcycN, htpc, htpr, htm, h1, h2, h3, h4, ht14, ht11, ht26⟩ :=
          hdo_next sE hrc hsEpc ((hCpr.sgWeaken (by decide)).sgComp (hsEprC.sgWeaken (by decide))) (hCm.trans hsEmC) hsE_26
            ((hsEprC .x11 (by simp)).trans ((hCpr .x11 (by simp)).trans h11))
            ((hsEprC .x14 (by simp)).trans ((hCpr .x14 (by simp)).trans h14))
            ((hsEprC .x5 (by simp)).trans (hCpr .x5 (by simp)))
            ((hsEprC .x6 (by simp)).trans (hCpr .x6 (by simp)))
            ((hsEprC .x7 (by simp)).trans (hCpr .x7 (by simp)))
        exact ⟨_, _, t, (hblkC.trans hblkSub).trans hstN,
          by dsimp only [uwmR2CmpSym.res, uwmR2SubSym.res]; omega, htpc,
          (hsEprC.sgWeaken (by decide)).sgComp htpr, hsEmC.trans htm, h1, h2, h3, h4, ht14, ht11, ht26⟩
    -- Helper: from +0x10c (uwm2_R2_isb) when d = b and t3 = cnt
    have hfrom_isb : ∀ (sC : MachineState), d = b → sC.pc = base + 0x10c#64 →
        RegsPreserved [.x28, .x29] s sC → MemEqOutside [] s sC →
        sC.getReg .x28 = BitVec.ofNat 64 cnt →
        let res := unrankAtMostFind w b k 2 rem_s r d
        let nc := if res.1 = b then 1 else 2
        ∃ st cyc t, Steps image sC st cyc t ∧ cyc ≤ 8 + 24 * rem_d' ∧ t.pc = base + 0x11c#64 ∧
          RegsPreserved uwmRDClob sC t ∧ MemEqOutside [] sC t ∧
          res.1 < w ∧ res.1 ≤ rem_s ∧ nc ≤ 2 ∧ res.2 < dpAtMost w b k nc (rem_s - res.1) ∧
          t.getReg .x14 = BitVec.ofNat 64 res.1 ∧ t.getReg .x11 = BitVec.ofNat 64 nc ∧
          t.getReg .x26 = BitVec.ofNat 64 res.2 := by
      intro sC hdb hCpc hCpr hCm hC28
      have hcnt_eq : cnt = dpAtMost w b k 1 (rem_s - d) := by simp [cnt, hdb]
      have hblkC := symRun_reloc uwmR2BcmpSym uwmIndepR2Bcmp (CodeAt.sub hcode 67 1 (by decide)) sC hCpc (by trivial)
      set sD := uwmR2BcmpSym.res.st.toState sC (uwmR2BcmpSym.res.pc.eval sC + ((base + 0x10c#64) - 0x1000#64))
      have hsDm : MemEqOutside [] sC sD := memEqOutside_of_sym_empty uwmMemR2Bcmp sC _
      have hsDpr : RegsPreserved [] sC sD := regsPreserved_of_sym uwmPresR2Bcmp sC _
      have hult : BitVec.ult (sC.getReg .x26) (sC.getReg .x28) = true ↔ r < cnt := by
        rw [bv_ult_iff, hCpr .x26 (by simp), h26, hC28, bv_ofNat_toNat_of_lt hr64, bv_ofNat_toNat_of_lt hcnt64]
      by_cases hrc : r < cnt
      · have hsDpc : sD.pc = base + 0x118#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmR2BcmpSym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; exact hult.mpr hrc)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x10c#64 0x100c#64 0x118#64 (by decide)
        have hblkDec := symRun_reloc uwmRPickDecSym uwmIndepRPickDec (CodeAt.sub hcode 70 1 (by decide)) sD hsDpc (by trivial)
        set t := uwmRPickDecSym.res.st.toState sD (uwmRPickDecSym.res.pc.eval sD + ((base + 0x118#64) - 0x1000#64))
        have htpc : t.pc = base + 0x11c#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmRPickDecSym.res, E.eval]
          exact bv_reloc_off base 0x118#64 0x1004#64 0x11c#64 (by decide)
        have htprD : RegsPreserved [.x11] sD t := regsPreserved_of_sym uwmPresRPickDec sD _
        have hres : unrankAtMostFind w b k 2 rem_s r d = (d, r) := by
          rw [unrankAtMostFind, if_pos hd_lt, if_pos hds]; dsimp only
          have h2ne : (2 : Nat) ≠ 0 := by decide
          rw [if_pos hdb, if_neg h2ne, if_pos (by rwa [show 2 - 1 = 1 from rfl, ← hcnt_eq])]
        refine ⟨_, _, t, hblkC.trans hblkDec, by dsimp only [uwmR2BcmpSym.res, uwmRPickDecSym.res]; omega, htpc,
          (hsDpr.sgWeaken (by simp)).sgComp (htprD.sgWeaken (by decide)),
          hsDm.trans (memEqOutside_of_sym_empty uwmMemRPickDec sD _),
          by rw [hres]; exact hd_lt, by rw [hres]; exact hds, by rw [hres, if_pos hdb]; omega,
          by rw [hres, if_pos hdb]; dsimp only; rw [← hcnt_eq]; exact hrc,
          by rw [hres]; exact (htprD .x14 (by simp)).trans ((hsDpr .x14 (by simp)).trans ((hCpr .x14 (by simp)).trans h14)),
          by rw [hres, if_pos hdb]; rw [SymState.toState_getReg]; dsimp only [uwmRPickDecSym.res, RegFile.get, E.eval, BinOp.eval]
             rw [hsDpr .x11 (by simp), hCpr .x11 (by simp), h11]; decide,
          by rw [hres]; exact (htprD .x26 (by simp)).trans ((hsDpr .x26 (by simp)).trans ((hCpr .x26 (by simp)).trans h26))⟩
      · have hsDpc : sD.pc = base + 0x110#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmR2BcmpSym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; exact Bool.eq_false_iff.mpr (mt hult.mp hrc))]
          dsimp only [E.eval]; exact bv_reloc_off base 0x10c#64 0x1004#64 0x110#64 (by decide)
        have hblkSub := symRun_reloc uwmR2BsubSym uwmIndepR2Bsub (CodeAt.sub hcode 68 2 (by decide)) sD hsDpc (by trivial)
        set sE := uwmR2BsubSym.res.st.toState sD (uwmR2BsubSym.res.pc.eval sD + ((base + 0x110#64) - 0x1000#64))
        have hsEpc : sE.pc = base + 0xf4#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmR2BsubSym.res, E.eval]
          exact bv_reloc_off base 0x110#64 0xfe4#64 0xf4#64 (by decide)
        have hsEprD : RegsPreserved [.x26] sD sE := regsPreserved_of_sym uwmPresR2Bsub sD _
        have hsEprC : RegsPreserved [.x26] sC sE := (hsDpr.sgWeaken (by simp)).sgComp hsEprD
        have hsEmC : MemEqOutside [] sC sE := hsDm.trans (memEqOutside_of_sym_empty uwmMemR2Bsub sD _)
        have hsE_26 : sE.getReg .x26 = BitVec.ofNat 64 (r - cnt) := by
          rw [SymState.toState_getReg]; dsimp only [uwmR2BsubSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hsDpr .x26 (by simp), hCpr .x26 (by simp), h26, hsDpr .x28 (by simp), hC28, bv_ofNat_sub (by omega) hr64]
        obtain ⟨stN, cycN, t, hstN, hcycN, htpc, htpr, htm, h1, h2, h3, h4, ht14, ht11, ht26⟩ :=
          hdo_next sE hrc hsEpc ((hCpr.sgWeaken (by decide)).sgComp (hsEprC.sgWeaken (by decide))) (hCm.trans hsEmC) hsE_26
            ((hsEprC .x11 (by simp)).trans ((hCpr .x11 (by simp)).trans h11))
            ((hsEprC .x14 (by simp)).trans ((hCpr .x14 (by simp)).trans h14))
            ((hsEprC .x5 (by simp)).trans (hCpr .x5 (by simp)))
            ((hsEprC .x6 (by simp)).trans (hCpr .x6 (by simp)))
            ((hsEprC .x7 (by simp)).trans (hCpr .x7 (by simp)))
        exact ⟨_, _, t, (hblkC.trans hblkSub).trans hstN,
          by dsimp only [uwmR2BcmpSym.res, uwmR2BsubSym.res]; omega, htpc,
          (hsEprC.sgWeaken (by decide)).sgComp htpr, hsEmC.trans htm, h1, h2, h3, h4, ht14, ht11, ht26⟩
    -- 1. Ld0 (`48..49`): t3 = dp0[k][rem_s - d]; beq a3, zero, +0x108
    have hblk0 := symRun_reloc uwmR2Ld0Sym uwmIndepR2Ld0 (CodeAt.sub hcode 48 2 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, uwmR2Ld0Sym.res, Oblig.holds, Addr.eval, E.eval]
          rw [h5, BitVec.add_zero]; exact dp_t0_valid hbaseLo hbaseHi hbase8 (by omega) (by omega))
    set s1 := uwmR2Ld0Sym.res.st.toState s (uwmR2Ld0Sym.res.pc.eval s + ((base + 0xc0#64) - 0x1000#64))
    have hs1m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty uwmMemR2Ld0 s _
    have hs1pr : RegsPreserved [.x28] s s1 := regsPreserved_of_sym uwmPresR2Ld0 s _
    have hs1_28 : s1.getReg .x28 = BitVec.ofNat 64 (dpCnt w b k 0 (rem_s - d)) := by
      rw [SymState.toState_getReg]; dsimp only [uwmR2Ld0Sym.res, RegFile.get, E.eval, Addr.eval]
      rw [h5]; exact (hdp k (by omega)).2.1 (rem_s - d) (by unfold dp0RowLen; omega)
    by_cases hk0 : k = 0
    · -- k = 0 -> +0x108 (`uwmR2Chk`: bne a4, s6, +0xec)
      have hs1pc : s1.pc = base + 0x108#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmR2Ld0Sym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [h13, hk0]; decide)]
        dsimp only [E.eval]; exact bv_reloc_off base 0xc0#64 0x1048#64 0x108#64 (by decide)
      have hblkChk := symRun_reloc uwmR2ChkSym uwmIndepR2Chk (CodeAt.sub hcode 66 1 (by decide)) s1 hs1pc (by trivial)
      set s2 := uwmR2ChkSym.res.st.toState s1 (uwmR2ChkSym.res.pc.eval s1 + ((base + 0x108#64) - 0x1000#64))
      have hs2m : MemEqOutside [] s s2 := hs1m.trans (memEqOutside_of_sym_empty uwmMemR2Chk s1 _)
      have hs2pr1 : RegsPreserved [] s1 s2 := regsPreserved_of_sym uwmPresR2Chk s1 _
      have hs2pr : RegsPreserved [.x28, .x29] s s2 := (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by simp))
      have hs2_28 : s2.getReg .x28 = BitVec.ofNat 64 cnt := by
        rw [hs2pr1 .x28 (by simp), hs1_28]; dsimp only [cnt]; rw [hk0]; split_ifs <;> simp [dpAtMost, dpCnt]
      by_cases hdb : d = b
      · have hs2pc : s2.pc = base + 0x10c#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmR2ChkSym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs1pr .x14 (by simp), hs1pr .x22 (by simp), h14, h22, hdb]; simp)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x108#64 0x1004#64 0x10c#64 (by decide)
        obtain ⟨stC, cycC, t, hstC, hcycC, htpc, htpr, htm, h1, h2, h3, h4, ht14, ht11, ht26⟩ :=
          hfrom_isb s2 hdb hs2pc hs2pr hs2m hs2_28
        exact ⟨_, _, t, (hblk0.trans hblkChk).trans hstC, by dsimp only [uwmR2Ld0Sym.res, uwmR2ChkSym.res]; omega,
          htpc, (hs2pr.sgWeaken (by decide)).sgComp htpr, hs2m.trans htm, h1, h2, h3, h4, ht14, ht11, ht26⟩
      · have hs2pc : s2.pc = base + 0xec#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmR2ChkSym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs1pr .x14 (by simp), hs1pr .x22 (by simp), h14, h22, bne_iff_ne, ne_eq]
                                  exact sg_bv_ofNat_ne (by omega) (by omega) hdb)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x108#64 0xfe4#64 0xec#64 (by decide)
        obtain ⟨stC, cycC, t, hstC, hcycC, htpc, htpr, htm, h1, h2, h3, h4, ht14, ht11, ht26⟩ :=
          hfrom_cmp s2 hdb hs2pc hs2pr hs2m hs2_28
        exact ⟨_, _, t, (hblk0.trans hblkChk).trans hstC, by dsimp only [uwmR2Ld0Sym.res, uwmR2ChkSym.res]; omega,
          htpc, (hs2pr.sgWeaken (by decide)).sgComp htpr, hs2m.trans htm, h1, h2, h3, h4, ht14, ht11, ht26⟩
    · -- k > 0 -> +0xc8 (`uwmR2Ld1`: add k*dp0[k-1][rem_s-d-b]; beq a4, s6, +0x10c)
      have hkpos : 0 < k := by omega
      have hs1pc : s1.pc = base + 0xc8#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmR2Ld0Sym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [h13, beq_eq_false_iff_ne]
                                 exact sg_bv_ofNat_ne (by omega) (by decide) hk0)]
        dsimp only [E.eval]; exact bv_reloc_off base 0xc0#64 0x1008#64 0xc8#64 (by decide)
      have hblk1 := symRun_reloc uwmR2Ld1Sym uwmIndepR2Ld1 (CodeAt.sub hcode 50 4 (by decide)) s1 hs1pc
        (by dsimp only [Result.obligs, Oblig.all, uwmR2Ld1Sym.res, Oblig.holds, Addr.eval, E.eval]
            rw [hs1pr .x6 (by simp), h6 hkpos, BitVec.add_zero]
            exact dp_t1_valid hbaseLo hbaseHi hbase8 hkpos (by omega) (by omega) (by omega))
      set s2 := uwmR2Ld1Sym.res.st.toState s1 (uwmR2Ld1Sym.res.pc.eval s1 + ((base + 0xc8#64) - 0x1000#64))
      have hs2m : MemEqOutside [] s s2 := hs1m.trans (memEqOutside_of_sym_empty uwmMemR2Ld1 s1 _)
      have hs2pr1 : RegsPreserved [.x28, .x29] s1 s2 := regsPreserved_of_sym uwmPresR2Ld1 s1 _
      have hs2pr : RegsPreserved [.x28, .x29] s s2 := (hs1pr.sgWeaken (by decide)).sgComp hs2pr1
      have hs2_28 : s2.getReg .x28 = BitVec.ofNat 64 (dpAtMost w b k 1 (rem_s - d)) := by
        rw [SymState.toState_getReg]; dsimp only [uwmR2Ld1Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
        rw [hs1_28, hs1m _ (by simp), hs1pr .x6 (by simp), hs1pr .x13 (by simp), h6 hkpos, h13,
          dp0_read1_mul hw2 hw66 hV hkpos (by omega) (by omega) hdp, bv_ofNat_add]; rfl
      by_cases hdb : d = b
      · have hs2pc : s2.pc = base + 0x10c#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmR2Ld1Sym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs1pr .x14 (by simp), hs1pr .x22 (by simp), h14, h22, hdb]; simp)]
          dsimp only [E.eval]; exact bv_reloc_off base 0xc8#64 0x1044#64 0x10c#64 (by decide)
        obtain ⟨stC, cycC, t, hstC, hcycC, htpc, htpr, htm, h1, h2, h3, h4, ht14, ht11, ht26⟩ :=
          hfrom_isb s2 hdb hs2pc hs2pr hs2m (by simpa [cnt, hdb] using hs2_28)
        exact ⟨_, _, t, (hblk0.trans hblk1).trans hstC, by dsimp only [uwmR2Ld0Sym.res, uwmR2Ld1Sym.res]; omega,
          htpc, (hs2pr.sgWeaken (by decide)).sgComp htpr, hs2m.trans htm, h1, h2, h3, h4, ht14, ht11, ht26⟩
      · -- d ≠ b -> +0xd8 (`uwmR2K2`: bltu a3, t6, +0xec)
        have hcnt_eq : cnt = dpAtMost w b k 2 (rem_s - d) := by simp [cnt, hdb]
        have hs2pc : s2.pc = base + 0xd8#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmR2Ld1Sym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs1pr .x14 (by simp), hs1pr .x22 (by simp), h14, h22, beq_eq_false_iff_ne]
                                   exact sg_bv_ofNat_ne (by omega) (by omega) hdb)]
          dsimp only [E.eval]; exact bv_reloc_off base 0xc8#64 0x1010#64 0xd8#64 (by decide)
        have hblkK2 := symRun_reloc uwmR2K2Sym uwmIndepR2K2 (CodeAt.sub hcode 54 1 (by decide)) s2 hs2pc (by trivial)
        set s3 := uwmR2K2Sym.res.st.toState s2 (uwmR2K2Sym.res.pc.eval s2 + ((base + 0xd8#64) - 0x1000#64))
        have hs3m : MemEqOutside [] s s3 := hs2m.trans (memEqOutside_of_sym_empty uwmMemR2K2 s2 _)
        have hs3pr2 : RegsPreserved [] s2 s3 := regsPreserved_of_sym uwmPresR2K2 s2 _
        have hs3pr : RegsPreserved [.x28, .x29] s s3 := hs2pr.sgComp (hs3pr2.sgWeaken (by simp))
        have hult2 : BitVec.ult (s2.getReg .x13) (s2.getReg .x31) = true ↔ k < 2 := by
          rw [bv_ult_iff, hs2pr .x13 (by simp), hs2pr .x31 (by simp), h13, h31, bv_ofNat_toNat_of_lt (by omega)]; rfl
        by_cases hk2 : k < 2
        · have hs3pc : s3.pc = base + 0xec#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmR2K2Sym.res]
            rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; exact hult2.mpr hk2)]
            dsimp only [E.eval]; exact bv_reloc_off base 0xd8#64 0x1014#64 0xec#64 (by decide)
          have hs3_28 : s3.getReg .x28 = BitVec.ofNat 64 cnt := by
            rw [hs3pr2 .x28 (by simp), hs2_28, hcnt_eq, show k = 1 by omega]
            simp [dpAtMost, dpCnt, dpCnt_two_eq w b (by omega)]
          obtain ⟨stC, cycC, t, hstC, hcycC, htpc, htpr, htm, h1, h2, h3, h4, ht14, ht11, ht26⟩ :=
            hfrom_cmp s3 hdb hs3pc hs3pr hs3m hs3_28
          exact ⟨_, _, t, ((hblk0.trans hblk1).trans hblkK2).trans hstC,
            by dsimp only [uwmR2Ld0Sym.res, uwmR2Ld1Sym.res, uwmR2K2Sym.res]; omega,
            htpc, (hs3pr.sgWeaken (by decide)).sgComp htpr, hs3m.trans htm, h1, h2, h3, h4, ht14, ht11, ht26⟩
        · -- k ≥ 2 -> +0xdc (`uwmR2Bnd`: bltu t2, s3, +0xec)
          have hkge2 : 2 ≤ k := by omega
          have hs3pc : s3.pc = base + 0xdc#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmR2K2Sym.res]
            rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; exact Bool.eq_false_iff.mpr (mt hult2.mp hk2))]
            dsimp only [E.eval]; exact bv_reloc_off base 0xd8#64 0x1004#64 0xdc#64 (by decide)
          have hblkBnd := symRun_reloc uwmR2BndSym uwmIndepR2Bnd (CodeAt.sub hcode 55 1 (by decide)) s3 hs3pc (by trivial)
          set s4 := uwmR2BndSym.res.st.toState s3 (uwmR2BndSym.res.pc.eval s3 + ((base + 0xdc#64) - 0x1000#64))
          have hs4m : MemEqOutside [] s s4 := hs3m.trans (memEqOutside_of_sym_empty uwmMemR2Bnd s3 _)
          have hs4pr3 : RegsPreserved [] s3 s4 := regsPreserved_of_sym uwmPresR2Bnd s3 _
          have hs4pr : RegsPreserved [.x28, .x29] s s4 := hs3pr.sgComp (hs4pr3.sgWeaken (by simp))
          have ht2_nat : (s3.getReg .x7).toNat = dpBase.toNat + (8192 * (k - 2) + 512 + 8 * (rem_s - d)) - 16 * b := by
            have hadd : (dpBase + BitVec.ofNat 64 (8192 * (k - 2) + 512 + 8 * (rem_s - d))).toNat =
                dpBase.toNat + (8192 * (k - 2) + 512 + 8 * (rem_s - d)) := by
              rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hs3pr .x7 (by simp), h7 hkge2, BitVec.toNat_sub, hadd, bv_ofNat_toNat_of_lt (by omega)]
            have : 2 ^ 64 - 16 * b + (dpBase.toNat + (8192 * (k - 2) + 512 + 8 * (rem_s - d))) =
                2 ^ 64 + (dpBase.toNat + (8192 * (k - 2) + 512 + 8 * (rem_s - d)) - 16 * b) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hult_bnd : BitVec.ult (s3.getReg .x7) (s3.getReg .x19) = true ↔
              8192 * (k - 2) + 512 + 8 * (rem_s - d) < 16 * b := by
            rw [bv_ult_iff, ht2_nat, hs3pr .x19 (by simp), h19]; omega
          by_cases hbnd : 8192 * (k - 2) + 512 + 8 * (rem_s - d) < 16 * b
          · -- t2 < dpBase -> k = 2 and rem_s - d < 2 * b, so dpCnt(..., 2, rem_s - d) = 0!
            have hs4pc : s4.pc = base + 0xec#64 := by
              rw [SymState.toState_pc]; dsimp only [uwmR2BndSym.res]
              rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; exact hult_bnd.mpr hbnd)]
              dsimp only [E.eval]; exact bv_reloc_off base 0xdc#64 0x1010#64 0xec#64 (by decide)
            have hcnt2_zero : dpCnt w b k 2 (rem_s - d) = 0 := by
              rw [dpCnt_two_eq w b (by omega)]; rw [if_neg (by omega)]
            have hs4_28 : s4.getReg .x28 = BitVec.ofNat 64 cnt := by
              rw [hs4pr3 .x28 (by simp), hs3pr2 .x28 (by simp), hs2_28, hcnt_eq]
              simp only [dpAtMost, hcnt2_zero, Nat.add_zero]
            obtain ⟨stC, cycC, t, hstC, hcycC, htpc, htpr, htm, h1, h2, h3, h4, ht14, ht11, ht26⟩ :=
              hfrom_cmp s4 hdb hs4pc hs4pr hs4m hs4_28
            exact ⟨_, _, t, (((hblk0.trans hblk1).trans hblkK2).trans hblkBnd).trans hstC,
              by dsimp only [uwmR2Ld0Sym.res, uwmR2Ld1Sym.res, uwmR2K2Sym.res, uwmR2BndSym.res]; omega,
              htpc, (hs4pr.sgWeaken (by decide)).sgComp htpr, hs4m.trans htm, h1, h2, h3, h4, ht14, ht11, ht26⟩
          · -- t2 ≥ dpBase -> 3 ≤ k ∨ 2 * b ≤ (rem_s - d) + 64 -> run uwmR2Ld2 (`56..58`)
            have hguard : 3 ≤ k ∨ 2 * b ≤ (rem_s - d) + 64 := by omega
            have hs4pc : s4.pc = base + 0xe0#64 := by
              rw [SymState.toState_pc]; dsimp only [uwmR2BndSym.res]
              rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; exact Bool.eq_false_iff.mpr (mt hult_bnd.mp hbnd))]
              dsimp only [E.eval]; exact bv_reloc_off base 0xdc#64 0x1004#64 0xe0#64 (by decide)
            have hblk2 := symRun_reloc uwmR2Ld2Sym uwmIndepR2Ld2 (CodeAt.sub hcode 56 3 (by decide)) s4 hs4pc
              (by dsimp only [Result.obligs, Oblig.all, uwmR2Ld2Sym.res, Oblig.holds, Addr.eval, E.eval]
                  rw [hs4pr .x7 (by simp), h7 hkge2, BitVec.add_zero]
                  exact dp_t2_valid hbaseLo hbaseHi hbase8 hkge2 (by omega) (by omega) (by omega) hguard)
            set s5 := uwmR2Ld2Sym.res.st.toState s4 (uwmR2Ld2Sym.res.pc.eval s4 + ((base + 0xe0#64) - 0x1000#64))
            have hs5pc : s5.pc = base + 0xec#64 := by
              rw [SymState.toState_pc]; dsimp only [uwmR2Ld2Sym.res, E.eval]
              exact bv_reloc_off base 0xe0#64 0x100c#64 0xec#64 (by decide)
            have hs5m : MemEqOutside [] s s5 := hs4m.trans (memEqOutside_of_sym_empty uwmMemR2Ld2 s4 _)
            have hs5pr : RegsPreserved [.x28, .x29] s s5 := hs4pr.sgComp (regsPreserved_of_sym uwmPresR2Ld2 s4 _)
            have hs5_28 : s5.getReg .x28 = BitVec.ofNat 64 cnt := by
              rw [SymState.toState_getReg]; dsimp only [uwmR2Ld2Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
              rw [hs4pr3 .x28 (by simp), hs3pr2 .x28 (by simp), hs2_28, hs4m _ (by simp),
                hs4pr .x7 (by simp), hs4pr .x15 (by simp), h7 hkge2, h15,
                dp0_read2_mul hw2 hw66 hV hkge2 (by omega) (by omega) hguard hdp, bv_ofNat_add, hcnt_eq]; rfl
            obtain ⟨stC, cycC, t, hstC, hcycC, htpc, htpr, htm, h1, h2, h3, h4, ht14, ht11, ht26⟩ :=
              hfrom_cmp s5 hdb hs5pc hs5pr hs5m hs5_28
            exact ⟨_, _, t, ((((hblk0.trans hblk1).trans hblkK2).trans hblkBnd).trans hblk2).trans hstC,
              by dsimp only [uwmR2Ld0Sym.res, uwmR2Ld1Sym.res, uwmR2K2Sym.res, uwmR2BndSym.res, uwmR2Ld2Sym.res]; omega,
              htpc, (hs5pr.sgWeaken (by decide)).sgComp htpr, hs5m.trans htm, h1, h2, h3, h4, ht14, ht11, ht26⟩

/-! ### Section 3: Outer Right-Half Loop (`CODE_SG_uwm_R_c2` `6..78`) & Entry Wrapper -/

private theorem uwm_R_c2_loop {image : Image} {dpBase : Word}
    (hcodeR : CodeAt image SG_PC_uwm_R_c2 CODE_SG_uwm_R_c2)
    (w V l0 l1 : Nat) (hw2 : 2 ≤ w) (hw66 : w ≤ 66) (hV : V ≤ 560) (hl0 : l0 ≤ 11) (hl1 : l1 ≤ 11)
    (hbaseLo : 0x10000 ≤ dpBase.toNat) (hbaseHi : dpBase.toNat ≤ 0x30000) (hbase8 : dpBase.toNat % 8 = 0) :
    ∀ (rem i rem_s max_c r : Nat), i + rem = l1 → 0 < rem → rem_s ≤ V → max_c ≤ 2 → (max_c = 2 → w ≤ 43) →
      r < dpAtMost w (w - 2) rem max_c rem_s →
    ∀ (s : MachineState),
      s.pc = SG_PC_uwm_R_c2 + 0x18#64 →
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
        cyc ≤ 1080 * rem ∧
        t.pc = SG_PC_unrank_wots_mitm + 0x354#64 ∧
        RegsPreserved uwmRClob s t ∧
        MemEqOutside [(0x1260 + 8 * (l0 + i), 0x1260 + 8 * (l0 + l1))] s t ∧
        ∀ j < rem, t.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (l0 + i + j))) =
          BitVec.ofNat 64 ((unrankAtMost w (w - 2) rem max_c rem_s r).getD j 0) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set base := SG_PC_uwm_R_c2
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ h; omega
  | succ k ih =>
    intro i rem_s max_c r hir _ hsV hc2 hwc2 hr s hpc hdp h19 h20 h21 h22 h27 h10 h11 h12 h26
    -- 1. Header (`6..14`)
    have hblkHd := symRun_reloc uwmRHdSym uwmIndepRHd (CodeAt.sub hcodeR 6 9 (by decide)) s hpc (by trivial)
    set s1 := uwmRHdSym.res.st.toState s (uwmRHdSym.res.pc.eval s + ((base + 0x18#64) - 0x1000#64))
    have hs1m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty uwmMemRHd s _
    have hs1pr : RegsPreserved [.x5, .x6, .x13, .x14] s s1 := regsPreserved_of_sym uwmPresRHd s _
    have hk_eq : BitVec.ofNat 64 l1 - BitVec.ofNat 64 i + 0xffffffffffffffff#64 = BitVec.ofNat 64 k := by
      rw [bv_ofNat_sub (by omega) (by omega), show (0xffffffffffffffff#64 : Word) = -BitVec.ofNat 64 1 from rfl,
        ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) (by omega)]; congr 1; omega
    have hs1_13 : s1.getReg .x13 = BitVec.ofNat 64 k := by
      rw [SymState.toState_getReg]; dsimp only [uwmRHdSym.res, RegFile.get, E.eval, BinOp.eval]; rw [h21, h12]; exact hk_eq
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
      rw [SymState.toState_getReg]; dsimp only [uwmRHdSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [sh_13, sh_3, h19, h21, h12, h10, hk_eq, hk_sh13, hs_sh3, Nat.sub_zero,
        show (512#64 : Word) = BitVec.ofNat 64 512 from rfl, BitVec.add_assoc, bv_ofNat_add, BitVec.add_assoc, bv_ofNat_add]
      apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
    have hs1_14 : s1.getReg .x14 = BitVec.ofNat 64 0 := by rw [SymState.toState_getReg]; rfl
    have hr_seg : r < dpAtMostSeg w (w - 2) k max_c rem_s 0 w := by rw [segAtMost_full w (w - 2) k max_c rem_s hc2]; exact hr
    -- 2. Dispatch max_c ∈ {0, 1, 2} -> land at base + 0x11c with res, nc
    set res := unrankAtMostFind w (w - 2) k max_c rem_s r 0
    set nc := if res.1 = w - 2 then max_c - 1 else max_c
    have hdisp : ∃ stD cycD s2,
        Steps image s1 stD cycD s2 ∧ cycD ≤ 1060 ∧ s2.pc = base + 0x11c#64 ∧
        RegsPreserved uwmRDispClob s1 s2 ∧ MemEqOutside [] s1 s2 ∧
        res.1 < w ∧ res.1 ≤ rem_s ∧ nc ≤ 2 ∧ res.2 < dpAtMost w (w - 2) k nc (rem_s - res.1) ∧
        s2.getReg .x14 = BitVec.ofNat 64 res.1 ∧ s2.getReg .x11 = BitVec.ofNat 64 nc ∧
        s2.getReg .x26 = BitVec.ofNat 64 res.2 := by
      have hcases : max_c = 0 ∨ max_c = 1 ∨ max_c = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · -- max_c = 0
        have hs1pc : s1.pc = base + 0x3c#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmRHdSym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [h11]; decide)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x18#64 0x1024#64 0x3c#64 (by decide)
        obtain ⟨stD, cycD, s2, hstD, hcycD, hs2pc, hs2pr, hs2m, h1, h2, h4, ht14, ht11, ht26⟩ :=
          uwm_R0_d_loop hcodeR w V k rem_s hw2 hw66 hV (by omega) hsV hbaseLo hbaseHi hbase8
            w 0 r (Nat.zero_add w) hr_seg s1 hs1pc (hdp.of_memEqOutside hs1m le_rfl (by omega) (by omega) (by simp))
            ((hs1pr .x22 (by simp)).trans h22) ((hs1pr .x11 (by simp)).trans h11) hs1_14
            ((hs1pr .x26 (by simp)).trans h26) hs1_5
        exact ⟨stD, cycD, s2, hstD, by omega, hs2pc, hs2pr.sgWeaken (by decide), hs2m,
          h1, h2, by dsimp only [nc]; split_ifs <;> omega, by simpa [nc, res] using h4, ht14, by simpa [nc, res] using ht11, ht26⟩
      · -- max_c = 1 -> uwmRCpos (`22..27`) -> uwm_R1_d_loop
        have hs1pc : s1.pc = base + 0x58#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmRHdSym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [h11]; decide)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x18#64 0x1040#64 0x58#64 (by decide)
        have hblkCp := symRun_reloc uwmRCposSym uwmIndepRCpos (CodeAt.sub hcodeR 22 6 (by decide)) s1 hs1pc (by trivial)
        set s1a := uwmRCposSym.res.st.toState s1 (uwmRCposSym.res.pc.eval s1 + ((base + 0x58#64) - 0x1000#64))
        have hs1am : MemEqOutside [] s1 s1a := memEqOutside_of_sym_empty uwmMemRCpos s1 _
        have hs1apr : RegsPreserved [.x6, .x30, .x31] s1 s1a := regsPreserved_of_sym uwmPresRCpos s1 _
        have hs1apc : s1a.pc = base + 0x70#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmRCposSym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs1pr .x11 (by simp), h11]; decide)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x58#64 0x1018#64 0x70#64 (by decide)
        have hs1a_6 : 0 < k → s1a.getReg .x6 = dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * (rem_s - 0)) - BitVec.ofNat 64 (8 * (w - 2)) := by
          intro hk0; rw [SymState.toState_getReg]; dsimp only [uwmRCposSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [sh_3, hs1_5, hs1pr .x22 (by simp), h22, hb_sh3,
            show (0x2000#64 : Word) = BitVec.ofNat 64 8192 from rfl,
            BitVec.add_comm (BitVec.ofNat 64 (8 * (w - 2))),
            sub_add_eq_sub_sub, add_sub_assoc, bv_ofNat_sub (by omega) (by omega)]
          apply congrArg (· - BitVec.ofNat 64 (8 * (w - 2))); apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
        obtain ⟨stD, cycD, s2, hstD, hcycD, hs2pc, hs2pr, hs2m, h1, h2, h3, h4, ht14, ht11, ht26⟩ :=
          uwm_R1_d_loop hcodeR w V k rem_s hw2 hw66 hV (by omega) hsV hbaseLo hbaseHi hbase8
            w 0 r (Nat.zero_add w) hr_seg s1a hs1apc
            (hdp.of_memEqOutside (hs1m.trans hs1am) le_rfl (by omega) (by omega) (by simp))
            ((hs1apr .x22 (by simp)).trans ((hs1pr .x22 (by simp)).trans h22))
            ((hs1apr .x13 (by simp)).trans hs1_13)
            ((hs1apr .x11 (by simp)).trans ((hs1pr .x11 (by simp)).trans h11))
            ((hs1apr .x14 (by simp)).trans hs1_14)
            ((hs1apr .x26 (by simp)).trans ((hs1pr .x26 (by simp)).trans h26))
            ((hs1apr .x5 (by simp)).trans hs1_5) hs1a_6
        exact ⟨_, _, s2, hblkCp.trans hstD, by dsimp only [uwmRCposSym.res]; omega, hs2pc,
          (hs1apr.sgWeaken (by decide)).sgComp (hs2pr.sgWeaken (by decide)), hs1am.trans hs2m,
          h1, h2, by dsimp only [nc]; split_ifs <;> omega, by simpa [nc, res] using h4, ht14, by simpa [nc, res] using ht11, ht26⟩
      · -- max_c = 2 -> uwmRCpos (`22..27`) -> uwmR2Init (`43..47`) -> uwm_R2_d_loop
        have hs1pc : s1.pc = base + 0x58#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmRHdSym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [h11]; decide)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x18#64 0x1040#64 0x58#64 (by decide)
        have hblkCp := symRun_reloc uwmRCposSym uwmIndepRCpos (CodeAt.sub hcodeR 22 6 (by decide)) s1 hs1pc (by trivial)
        set s1a := uwmRCposSym.res.st.toState s1 (uwmRCposSym.res.pc.eval s1 + ((base + 0x58#64) - 0x1000#64))
        have hs1am : MemEqOutside [] s1 s1a := memEqOutside_of_sym_empty uwmMemRCpos s1 _
        have hs1apr : RegsPreserved [.x6, .x30, .x31] s1 s1a := regsPreserved_of_sym uwmPresRCpos s1 _
        have hs1apc : s1a.pc = base + 0xac#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmRCposSym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs1pr .x11 (by simp), h11]; decide)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x58#64 0x1054#64 0xac#64 (by decide)
        have hs1a_30 : s1a.getReg .x30 = BitVec.ofNat 64 (8192 + 8 * (w - 2)) := by
          rw [SymState.toState_getReg]; dsimp only [uwmRCposSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [sh_3, hs1pr .x22 (by simp), h22, hb_sh3, BitVec.add_comm, show (0x2000#64 : Word) = BitVec.ofNat 64 8192 from rfl, bv_ofNat_add]
        have hs1a_6 : 0 < k → s1a.getReg .x6 = dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * (rem_s - 0)) - BitVec.ofNat 64 (8 * (w - 2)) := by
          intro hk0; rw [SymState.toState_getReg]; dsimp only [uwmRCposSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [sh_3, hs1_5, hs1pr .x22 (by simp), h22, hb_sh3,
            show (0x2000#64 : Word) = BitVec.ofNat 64 8192 from rfl,
            BitVec.add_comm (BitVec.ofNat 64 (8 * (w - 2))),
            sub_add_eq_sub_sub, add_sub_assoc, bv_ofNat_sub (by omega) (by omega)]
          apply congrArg (· - BitVec.ofNat 64 (8 * (w - 2))); apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
        have hblkI2 := symRun_reloc uwmR2InitSym uwmIndepR2Init (CodeAt.sub hcodeR 43 5 (by decide)) s1a hs1apc (by trivial)
        set s1b := uwmR2InitSym.res.st.toState s1a (uwmR2InitSym.res.pc.eval s1a + ((base + 0xac#64) - 0x1000#64))
        have hs1bm : MemEqOutside [] s1a s1b := memEqOutside_of_sym_empty uwmMemR2Init s1a _
        have hs1bpr : RegsPreserved [.x7, .x15, .x31] s1a s1b := regsPreserved_of_sym uwmPresR2Init s1a _
        have hs1bpc : s1b.pc = base + 0xc0#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmR2InitSym.res, E.eval]
          exact bv_reloc_off base 0xac#64 0x1014#64 0xc0#64 (by decide)
        have hs1b_15 : s1b.getReg .x15 = BitVec.ofNat 64 (k * (k - 1) / 2) := by
          rw [SymState.toState_getReg]; dsimp only [uwmR2InitSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [sh_1, hs1apr .x13 (by simp), hs1_13]; exact bv_choose2 (by omega)
        have hs1b_31 : s1b.getReg .x31 = 2#64 := by rw [SymState.toState_getReg]; rfl
        have hs1b_7 : 2 ≤ k → s1b.getReg .x7 = dpBase + BitVec.ofNat 64 (8192 * (k - 2) + 512 + 8 * (rem_s - 0)) - BitVec.ofNat 64 (16 * (w - 2)) := by
          intro hk2; rw [SymState.toState_getReg]; dsimp only [uwmR2InitSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hs1a_6 (by omega), hs1a_30, sub_sub, bv_ofNat_add, add_sub_assoc]
          have hsub : BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * (rem_s - 0)) - BitVec.ofNat 64 (8 * (w - 2) + (8192 + 8 * (w - 2))) =
              BitVec.ofNat 64 (8192 * (k - 2) + 512 + 8 * (rem_s - 0)) - BitVec.ofNat 64 (16 * (w - 2)) := by
            have h1 : BitVec.ofNat 64 (8192 * (k - 2) + 512 + 8 * (rem_s - 0)) + BitVec.ofNat 64 8192 =
                BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * (rem_s - 0)) := by rw [bv_ofNat_add]; congr 1; omega
            have h2 : BitVec.ofNat 64 (8 * (w - 2) + (8192 + 8 * (w - 2))) =
                BitVec.ofNat 64 8192 + BitVec.ofNat 64 (16 * (w - 2)) := by rw [bv_ofNat_add]; congr 1; omega
            rw [← h1, h2]; abel
          rw [hsub, ← add_sub_assoc]
        obtain ⟨stD, cycD, s2, hstD, hcycD, hs2pc, hs2pr, hs2m, h1, h2, h3, h4, ht14, ht11, ht26⟩ :=
          uwm_R2_d_loop hcodeR w V k rem_s hw2 hw66 hV (by omega) hsV hbaseLo hbaseHi hbase8
            w 0 r (Nat.zero_add w) hr_seg s1b hs1bpc
            (hdp.of_memEqOutside ((hs1m.trans hs1am).trans hs1bm) le_rfl (by omega) (by omega) (by simp))
            ((hs1bpr .x19 (by simp)).trans ((hs1apr .x19 (by simp)).trans ((hs1pr .x19 (by simp)).trans h19)))
            ((hs1bpr .x22 (by simp)).trans ((hs1apr .x22 (by simp)).trans ((hs1pr .x22 (by simp)).trans h22)))
            ((hs1bpr .x13 (by simp)).trans ((hs1apr .x13 (by simp)).trans hs1_13))
            hs1b_15 hs1b_31
            ((hs1bpr .x11 (by simp)).trans ((hs1apr .x11 (by simp)).trans ((hs1pr .x11 (by simp)).trans h11)))
            ((hs1bpr .x14 (by simp)).trans ((hs1apr .x14 (by simp)).trans hs1_14))
            ((hs1bpr .x26 (by simp)).trans ((hs1apr .x26 (by simp)).trans ((hs1pr .x26 (by simp)).trans h26)))
            ((hs1bpr .x5 (by simp)).trans ((hs1apr .x5 (by simp)).trans hs1_5))
            (fun hk0 => (hs1bpr .x6 (by simp)).trans (hs1a_6 hk0)) hs1b_7
        exact ⟨_, _, s2, (hblkCp.trans hblkI2).trans hstD,
          by have := hwc2 rfl; dsimp only [uwmRCposSym.res, uwmR2InitSym.res]; omega, hs2pc,
          ((hs1apr.sgWeaken (by decide)).sgComp (hs1bpr.sgWeaken (by decide))).sgComp (hs2pr.sgWeaken (by decide)),
          (hs1am.trans hs1bm).trans hs2m, h1, h2, h3, by simpa [nc, res] using h4, ht14, by simpa [nc, res] using ht11, ht26⟩
    obtain ⟨stD, cycD, s2, hstD, hcycD, hs2pc, hs2pr1, hs2m1, hd_w, hd_s, hnc2, hr2, hs2_14, hs2_11, hs2_26⟩ := hdisp
    have hpr_s_2 : RegsPreserved uwmRClob s s2 := (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))
    have hm_s_2 : MemEqOutside [] s s2 := hs1m.trans hs2m1
    have hs2_10 : s2.getReg .x10 = BitVec.ofNat 64 rem_s :=
      (hs2pr1 .x10 (by simp [uwmRDispClob])).trans ((hs1pr .x10 (by simp)).trans h10)
    have hs2_12 : s2.getReg .x12 = BitVec.ofNat 64 i :=
      (hs2pr1 .x12 (by simp [uwmRDispClob])).trans ((hs1pr .x12 (by simp)).trans h12)
    have hs2_20 : s2.getReg .x20 = BitVec.ofNat 64 l0 := (hpr_s_2 .x20 (by simp [uwmRClob])).trans h20
    have hs2_21 : s2.getReg .x21 = BitVec.ofNat 64 l1 := (hpr_s_2 .x21 (by simp [uwmRClob])).trans h21
    have hs2_27 : s2.getReg .x27 = ADDR_WOTS_DIGS := (hpr_s_2 .x27 (by simp [uwmRClob])).trans h27
    -- 3. Pick (`71..77`)
    have hidx_sh3 : (BitVec.ofNat 64 l0 + BitVec.ofNat 64 i) <<< 3 = BitVec.ofNat 64 (8 * (l0 + i)) := by
      rw [bv_ofNat_add]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
    have haddr_nat : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (l0 + i))).toNat = 0x1260 + 8 * (l0 + i) := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_WOTS_DIGS]; omega
    have hblkPk := symRun_reloc uwmRPickKeepSym uwmIndepRPickKeep (CodeAt.sub hcodeR 71 7 (by decide)) s2 hs2pc
      (by dsimp only [Result.obligs, Oblig.all, uwmRPickKeepSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [sh_3, hs2_20, hs2_12, hs2_27, hidx_sh3, BitVec.add_zero]
          exact accessValid_of_align8 (by rw [haddr_nat]; omega) (by rw [haddr_nat]; omega))
    set s3 := uwmRPickKeepSym.res.st.toState s2 (uwmRPickKeepSym.res.pc.eval s2 + ((base + 0x11c#64) - 0x1000#64))
    have hs3pr2 : RegsPreserved [.x10, .x12, .x29] s2 s3 := regsPreserved_of_sym uwmPresRPickKeep s2 _
    have hs3pr : RegsPreserved uwmRClob s s3 := hpr_s_2.sgComp (hs3pr2.sgWeaken (by decide))
    have hs3m2 : MemEqOutside [(0x1260 + 8 * (l0 + i), 0x1260 + 8 * (l0 + i) + 8)] s2 s3 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [uwmRPickKeepSym.res] at hkv
      simp only [List.mem_singleton] at hkv; subst hkv
      dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_3, hs2_20, hs2_12, hs2_27, hidx_sh3, BitVec.add_zero]
      intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> (rw [haddr_nat] at h; omega)
    have hs3_get : s3.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (l0 + i))) = BitVec.ofNat 64 res.1 := by
      rw [SymState.toState_getMem]; dsimp only [uwmRPickKeepSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_3, hs2_20, hs2_12, hs2_27, hidx_sh3, BitVec.add_zero])]
      dsimp only [E.eval]; exact hs2_14
    have h12_next : s2.getReg .x12 + 1#64 = BitVec.ofNat 64 (i + 1) := by
      rw [hs2_12, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    have hult_loop : BitVec.ult (s2.getReg .x12 + 1#64) (s2.getReg .x21) = true ↔ i + 1 < l1 := by
      rw [bv_ult_iff, h12_next, hs2_21, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    cases k with
    | zero =>
      have hs3pc : s3.pc = base + 0x138#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmRPickKeepSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; exact Bool.eq_false_iff.mpr (mt hult_loop.mp (by omega)))]
        dsimp only [E.eval]; exact bv_reloc_off base 0x11c#64 0x101c#64 0x138#64 (by decide)
      have hblkEx := symRun_reloc uwmRExitSym uwmIndepRExit (CodeAt.sub hcodeR 78 1 (by decide)) s3 hs3pc (by trivial)
      set t := uwmRExitSym.res.st.toState s3 (uwmRExitSym.res.pc.eval s3 + ((base + 0x138#64) - 0x1000#64))
      have htpc : t.pc = SG_PC_unrank_wots_mitm + 0x354#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmRExitSym.res, E.eval, base]; decide
      have htm3 : MemEqOutside [] s3 t := memEqOutside_of_sym_empty uwmMemRExit s3 _
      have hm_zero : MemEqOutside [(0x1260 + 8 * (l0 + i), 0x1260 + 8 * (l0 + l1))] s t :=
        ((sgMemEq_nil_weaken hm_s_2).trans (hs3m2.sgWeaken (by
          intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩))).trans (sgMemEq_nil_weaken htm3)
      refine ⟨_, _, t, ((hblkHd.trans hstD).trans hblkPk).trans hblkEx,
        by dsimp only [uwmRHdSym.res, uwmRPickKeepSym.res, uwmRExitSym.res]; omega, htpc,
        hs3pr.sgComp ((regsPreserved_of_sym uwmPresRExit s3 _).sgWeaken (by simp)), hm_zero, ?_⟩
      intro j hj; have hj0 : j = 0 := by omega
      subst hj0; rw [htm3 _ (by simp)]; simpa [unrankAtMost, res] using hs3_get
    | succ k' =>
      have hs3pc : s3.pc = base + 0x18#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmRPickKeepSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; exact hult_loop.mpr (by omega))]
        dsimp only [E.eval]; exact bv_reloc_off base 0x11c#64 0xefc#64 0x18#64 (by decide)
      have hs3_dp : Dp0TableAt s3 dpBase 11 w V :=
        (hdp.of_memEqOutside hm_s_2 le_rfl (by omega) (by omega) (by simp)).of_memEqOutside hs3m2 le_rfl (by omega) (by omega)
          (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; right; omega)
      have hs3_10 : s3.getReg .x10 = BitVec.ofNat 64 (rem_s - res.1) := by
        rw [SymState.toState_getReg]; dsimp only [uwmRPickKeepSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hs2_10, hs2_14, bv_ofNat_sub hd_s (by omega)]
      have hs3_12 : s3.getReg .x12 = BitVec.ofNat 64 (i + 1) := by
        rw [SymState.toState_getReg]; dsimp only [uwmRPickKeepSym.res, RegFile.get, E.eval, BinOp.eval]; exact h12_next
      obtain ⟨stR, cycR, t, hstR, hcycR, htpc, htpr, htm, htget⟩ :=
        ih (i + 1) (rem_s - res.1) nc res.2 (by omega) (by omega) (by omega) hnc2
          (fun h => hwc2 (by dsimp only [nc] at h; split_ifs at h <;> omega)) hr2 s3 hs3pc hs3_dp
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
          htm.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                           exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩)
        exact h1.trans h2
      refine ⟨_, _, t, ((hblkHd.trans hstD).trans hblkPk).trans hstR,
        by dsimp only [uwmRHdSym.res, uwmRPickKeepSym.res]; omega, htpc, hs3pr.sgComp htpr, hm_all, ?_⟩
      intro j hj
      cases j with
      | zero =>
        have hpres := htm _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [haddr_nat]; omega)
        simpa [unrankAtMost, res] using hpres.trans hs3_get
      | succ j' =>
        simpa [unrankAtMost, res, nc, show l0 + i + (j' + 1) = l0 + (i + 1) + j' by omega] using htget j' (by omega)

/-- Full right-half entry wrapper from `SG_PC_unrank_wots_mitm + 0x2ac` (idx 171 `jal zero, SG_PC_uwm_R_c2`)
    through `uwm_R_init_c2` (`0..5`, setting `a1 = (if L = 22 then 2 else 1) - c0`, `a2 = 0`) and
    `CODE_SG_uwm_R_c2` (`6..78`) to `SG_PC_unrank_wots_mitm + 0x354`. -/
theorem uwm_R_loop {image : Image} {dpBase : Word}
    (hcode : CodeAt image SG_PC_unrank_wots_mitm CODE_SG_unrank_wots_mitm)
    (hcodeR : CodeAt image SG_PC_uwm_R_c2 CODE_SG_uwm_R_c2)
    (L w V l0 l1 rem_s c0 r : Nat) (hL : L = 20 ∨ L = 22) (hw2 : 2 ≤ w) (hw66 : w ≤ 66) (hw22 : L = 22 → w ≤ 43) (hV : V ≤ 560)
    (hl0 : l0 ≤ 11) (hl1_pos : 0 < l1) (hl1 : l1 ≤ 11) (hsV : rem_s ≤ V)
    (hc0 : c0 ≤ if L = 22 then 2 else 1)
    (hr : r < dpAtMost w (w - 2) l1 ((if L = 22 then 2 else 1) - c0) rem_s)
    (hbaseLo : 0x10000 ≤ dpBase.toNat) (hbaseHi : dpBase.toNat ≤ 0x30000) (hbase8 : dpBase.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = SG_PC_unrank_wots_mitm + 0x2ac#64)
    (hdp : Dp0TableAt s dpBase 11 w V)
    (h8  : s.getReg .x8  = BitVec.ofNat 64 L)
    (h19 : s.getReg .x19 = dpBase)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 l0)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 l1)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (w - 2))
    (h24 : s.getReg .x24 = BitVec.ofNat 64 c0)
    (h27 : s.getReg .x27 = ADDR_WOTS_DIGS)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 rem_s)
    (h26 : s.getReg .x26 = BitVec.ofNat 64 r) :
    let maxC := if L = 22 then 2 else 1
    ∃ st cyc t,
      Steps image s st cyc t ∧
      cyc ≤ 1080 * l1 + 7 ∧
      t.pc = SG_PC_unrank_wots_mitm + 0x354#64 ∧
      RegsPreserved uwmRClob s t ∧
      MemEqOutside [(0x1260 + 8 * l0, 0x1260 + 8 * (l0 + l1))] s t ∧
      ∀ j < l1, t.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (l0 + j))) =
        BitVec.ofNat 64 ((unrankAtMost w (w - 2) l1 (maxC - c0) rem_s r).getD j 0) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set baseR := SG_PC_uwm_R_c2
  set maxC := if L = 22 then 2 else 1
  -- 0. Jump at SG_PC_unrank_wots_mitm + 0x2ac (idx 171) -> SG_PC_uwm_R_c2
  have hfJ : fetch image s = some (.base (.JAL .x0 0x0018e0#21)) := by
    rw [CodeAt.fetch_at hcode 171 0x0e10106f#32 rfl s hpc]; rfl
  have hsJ0 : ordinaryStep s (.base (.JAL .x0 0x0018e0#21)) = some (s.setPC (s.pc + signExtend21 0x0018e0#21)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]
  have hstJ : Steps image s 1 1 (s.setPC (s.pc + signExtend21 0x0018e0#21)) :=
    Steps.step hfJ hsJ0 (Steps.refl _)
  set s1 := s.setPC (s.pc + signExtend21 0x0018e0#21)
  have hs1pc : s1.pc = baseR + 0#64 := by
    change s.pc + signExtend21 0x0018e0#21 = baseR + 0#64; rw [hpc]; decide
  -- 1. Init0 (`0..2`) + opt Init2 (`3`) -> +0x10 with t0 = maxC
  have hblkI0 := symRun_reloc uwmRInit0Sym uwmIndepRInit0 (CodeAt.sub hcodeR 0 3 (by decide)) s1 hs1pc (by trivial)
  set s2 := uwmRInit0Sym.res.st.toState s1 (uwmRInit0Sym.res.pc.eval s1 + ((baseR + 0#64) - 0x1000#64))
  have hs2m : MemEqOutside [] s s2 := fun a _ => (memEqOutside_of_sym_empty uwmMemRInit0 s1 _ a (by simp)).trans MachineState.getMem_setPC
  have hs2pr : RegsPreserved [.x5, .x6] s s2 := fun r hr => (regsPreserved_of_sym uwmPresRInit0 s1 _ r hr).trans MachineState.getReg_setPC
  have hto_end : ∃ stI cycI s3, Steps image s2 stI cycI s3 ∧ cycI ≤ 1 ∧ s3.pc = baseR + 0x10#64 ∧
      RegsPreserved [.x5] s2 s3 ∧ MemEqOutside [] s2 s3 ∧ s3.getReg .x5 = BitVec.ofNat 64 maxC := by
    rcases hL with rfl | rfl
    · have hs2pc : s2.pc = baseR + 0x10#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmRInit0Sym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [MachineState.getReg_setPC, h8]; decide)]
        dsimp only [E.eval]; rw [BitVec.add_zero]; exact bv_reloc_pc0 baseR 0x10#64
      exact ⟨0, 0, s2, Steps.refl _, by decide, hs2pc, fun _ _ => rfl, fun _ _ => rfl,
        by rw [SymState.toState_getReg]; rfl⟩
    · have hs2pc : s2.pc = baseR + 0x0c#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmRInit0Sym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [MachineState.getReg_setPC, h8]; decide)]
        dsimp only [E.eval]; rw [BitVec.add_zero]; exact bv_reloc_pc0 baseR 0x0c#64
      have hblkI2 := symRun_reloc uwmRInit2Sym uwmIndepRInit2 (CodeAt.sub hcodeR 3 1 (by decide)) s2 hs2pc (by trivial)
      set s3 := uwmRInit2Sym.res.st.toState s2 (uwmRInit2Sym.res.pc.eval s2 + ((baseR + 0x0c#64) - 0x1000#64))
      have hs3pc : s3.pc = baseR + 0x10#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmRInit2Sym.res, E.eval]
        exact bv_reloc_off baseR 0x0c#64 0x1004#64 0x10#64 (by decide)
      exact ⟨_, _, s3, hblkI2, by dsimp only [uwmRInit2Sym.res]; decide, hs3pc,
        regsPreserved_of_sym uwmPresRInit2 s2 _, memEqOutside_of_sym_empty uwmMemRInit2 s2 _,
        by rw [SymState.toState_getReg]; rfl⟩
  obtain ⟨stI, cycI, s3, hstI, hcycI, hs3pc, hs3pr2, hs3m2, hs3_5⟩ := hto_end
  -- 2. InitEnd (`4..5`): a1 = maxC - c0, a2 = 0 -> +0x18
  have hblkIE := symRun_reloc uwmRInitEndSym uwmIndepRInitEnd (CodeAt.sub hcodeR 4 2 (by decide)) s3 hs3pc (by trivial)
  set s4 := uwmRInitEndSym.res.st.toState s3 (uwmRInitEndSym.res.pc.eval s3 + ((baseR + 0x10#64) - 0x1000#64))
  have hs4pc : s4.pc = baseR + 0x18#64 := by
    rw [SymState.toState_pc]; dsimp only [uwmRInitEndSym.res, E.eval]
    exact bv_reloc_off baseR 0x10#64 0x1008#64 0x18#64 (by decide)
  have hs4m : MemEqOutside [] s s4 := (hs2m.trans hs3m2).trans (memEqOutside_of_sym_empty uwmMemRInitEnd s3 _)
  have hs4pr : RegsPreserved [.x5, .x6, .x11, .x12] s s4 :=
    ((hs2pr.sgWeaken (by decide)).sgComp (hs3pr2.sgWeaken (by decide))).sgComp
      ((regsPreserved_of_sym uwmPresRInitEnd s3 _).sgWeaken (by decide))
  have hmaxC_le : maxC ≤ 2 := by dsimp only [maxC]; split_ifs <;> decide
  have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 (maxC - c0) := by
    rw [SymState.toState_getReg]; dsimp only [uwmRInitEndSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hs3_5, hs3pr2 .x24 (by simp), hs2pr .x24 (by simp), h24, bv_ofNat_sub hc0 (by omega)]
  have hs4_12 : s4.getReg .x12 = BitVec.ofNat 64 0 := by rw [SymState.toState_getReg]; rfl
  -- 3. Run uwm_R_c2_loop
  obtain ⟨stR, cycR, t, hstR, hcycR, htpc, htpr, htm, htget⟩ :=
    uwm_R_c2_loop hcodeR w V l0 l1 hw2 hw66 hV hl0 hl1 hbaseLo hbaseHi hbase8
      l1 0 rem_s (maxC - c0) r (Nat.zero_add l1) hl1_pos hsV (by omega)
        (fun h => hw22 (by dsimp only [maxC] at h; split_ifs at h with h22 <;> [exact h22; omega])) hr s4 hs4pc
      (hdp.of_memEqOutside hs4m le_rfl (by omega) (by omega) (by simp))
      ((hs4pr .x19 (by simp)).trans h19) ((hs4pr .x20 (by simp)).trans h20)
      ((hs4pr .x21 (by simp)).trans h21) ((hs4pr .x22 (by simp)).trans h22)
      ((hs4pr .x27 (by simp)).trans h27) ((hs4pr .x10 (by simp)).trans h10)
      hs4_11 hs4_12 ((hs4pr .x26 (by simp)).trans h26)
  refine ⟨_, _, t, (((hstJ.trans hblkI0).trans hstI).trans hblkIE).trans hstR,
    by dsimp only [uwmRInit0Sym.res, uwmRInitEndSym.res]; omega, htpc,
    (hs4pr.sgWeaken (by decide)).sgComp htpr,
    fun a ha => (htm a (by simpa only [Nat.add_zero] using ha)).trans (hs4m a (by simp)),
    fun j hj => by simpa only [Nat.add_zero] using htget j hj⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankR
