import ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankSplit
import ShrincsGolfCandidate.M167_2832.Machine.SgShared2

/-!
# `M167_2832` WOTS+C MitM Left-Half Unranking Loop (`SgWotsUnrankL.lean`)

Proves the left-half (`uwm_L_i`, insns `132..169`) lexicographic unranking loop of
`CODE_unrank_wots_mitm_SG`, matching `WotsCode.unrankExact` bit-for-bit.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankL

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

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Section 1: Segment-Sum & Unrank Helpers -/

theorem segExact_full (w b k c s : Nat) :
    dpExactSeg w b k c s 0 w = dpCnt w b (k + 1) c s := by
  unfold dpExactSeg; rw [Nat.Ico_zero_eq_range, dpCnt]

theorem segExact_succ (w b k c s lo hi : Nat) (h : lo < hi) :
    dpExactSeg w b k c s lo hi =
      (if lo ≤ s then
        if lo = b then if c = 0 then 0 else dpCnt w b k (c - 1) (s - lo)
        else dpCnt w b k c (s - lo)
       else 0) + dpExactSeg w b k c s (lo + 1) hi := by
  unfold dpExactSeg; rw [Finset.sum_eq_sum_Ico_succ_bot h]

theorem segExact_zero_above (w b k c s lo hi : Nat) (h : s < lo) :
    dpExactSeg w b k c s lo hi = 0 := by
  unfold dpExactSeg; apply Finset.sum_eq_zero; intro d hd
  have := (Finset.mem_Ico.mp hd).1; simp [show ¬ d ≤ s by omega]

theorem segAtMost_full (w b k maxC s : Nat) (hmax : maxC ≤ 1) :
    dpAtMostSeg w b k maxC s 0 w = dpAtMost w b (k + 1) maxC s := by
  unfold dpAtMostSeg; rw [Nat.Ico_zero_eq_range, dpAtMost_succ w b k maxC s hmax]

theorem segAtMost_succ (w b k maxC s lo hi : Nat) (h : lo < hi) :
    dpAtMostSeg w b k maxC s lo hi =
      (if lo ≤ s then
        if lo = b then if maxC = 0 then 0 else dpAtMost w b k (maxC - 1) (s - lo)
        else dpAtMost w b k maxC (s - lo)
       else 0) + dpAtMostSeg w b k maxC s (lo + 1) hi := by
  unfold dpAtMostSeg; rw [Finset.sum_eq_sum_Ico_succ_bot h]

theorem segAtMost_zero_above (w b k maxC s lo hi : Nat) (h : s < lo) :
    dpAtMostSeg w b k maxC s lo hi = 0 := by
  unfold dpAtMostSeg; apply Finset.sum_eq_zero; intro d hd
  have := (Finset.mem_Ico.mp hd).1; simp [show ¬ d ≤ s by omega]

theorem sh_13 : ((13#64 : Word).toNat % 64) = 13 := rfl

theorem dp0_read1_mul {s : MachineState} {dpBase : Word} {w V k rem_s : Nat}
    (hw2 : 2 ≤ w) (hw54 : w ≤ 65) (hV : V ≤ 560) (hk0 : 0 < k) (hk11 : k ≤ 11) (hrem : rem_s ≤ V)
    (hdp : Dp0TableAt s dpBase 11 w V) :
    s.getMem (dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * rem_s) - BitVec.ofNat 64 (8 * (w - 2))) *
        BitVec.ofNat 64 k =
      BitVec.ofNat 64 (dpCnt w (w - 2) k 1 rem_s) := by
  have hrow := (hdp (k - 1) (by omega)).read_sub (t := rem_s) (d := w - 2) (by unfold dp0RowLen; omega) (by omega)
  rw [hrow, dpCnt_one_eq w (w - 2) (by omega) k rem_s]
  split_ifs with hb
  · apply BitVec.eq_of_toNat_eq
    have hlt1 : dpCnt w (w - 2) (k - 1) 0 (rem_s - (w - 2)) < 2 ^ 63 :=
      dpCnt_zero_lt_pow63 hw2 hw54 (by omega)
    have hlt2 : k * dpCnt w (w - 2) (k - 1) 0 (rem_s - (w - 2)) < 2 ^ 63 := by
      have h := dpCnt_one_lt_pow63 (w := w) (k := k) (s := rem_s) hw2 hw54 hk11
      rwa [dpCnt_one_eq w (w - 2) (by omega) k rem_s, if_pos hb] at h
    rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega), Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  · simp

theorem dp_t0_valid {dpBase : Word} {k s : Nat}
    (hbaseLo : 0x10000 ≤ dpBase.toNat) (hbaseHi : dpBase.toNat ≤ 0x30000) (hbase8 : dpBase.toNat % 8 = 0)
    (hk : k ≤ 11) (hs : s ≤ 560) :
    accessValid (dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * s)) 8 = true := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hnat : (dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * s)).toNat =
      dpBase.toNat + (8192 * k + 512 + 8 * s) := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact accessValid_of_align8 (by rw [hnat]; omega) (by rw [hnat]; omega)

theorem dp_t1_valid {dpBase : Word} {k b s : Nat}
    (hbaseLo : 0x10000 ≤ dpBase.toNat) (hbaseHi : dpBase.toNat ≤ 0x30000) (hbase8 : dpBase.toNat % 8 = 0)
    (hk0 : 0 < k) (hk11 : k ≤ 11) (hb : b ≤ 64) (hs : s ≤ 560) :
    accessValid (dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * s) - BitVec.ofNat 64 (8 * b)) 8 = true := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have heq : dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * s) - BitVec.ofNat 64 (8 * b) =
      dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * s - 8 * b) := by
    rw [add_sub_assoc]; congr 1
    have h := bv_ofNat_add (a := 8192 * (k - 1) + 512 + 8 * s - 8 * b) (b := 8 * b)
    rw [show 8192 * (k - 1) + 512 + 8 * s - 8 * b + 8 * b = 8192 * (k - 1) + 512 + 8 * s by omega] at h
    rw [← h]; abel
  have hnat : (dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * s) - BitVec.ofNat 64 (8 * b)).toNat =
      dpBase.toNat + (8192 * (k - 1) + 512 + 8 * s - 8 * b) := by
    rw [heq, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact accessValid_of_align8 (by rw [hnat]; omega) (by rw [hnat]; omega)


theorem sg_bv_ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun h => hne (by
  have := congrArg BitVec.toNat h; rwa [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this)

/-! ### Section 2: Basic Blocks for Left-Half Loop (`132..169`) -/

private def uwmLHd     : List (BitVec 32) := (CODE_unrank_wots_mitm_SG.drop 120).take 1
private def uwmLD0     : List (BitVec 32) := (CODE_unrank_wots_mitm_SG.drop 122).take 1
private def uwmLDb0    : List (BitVec 32) := (CODE_unrank_wots_mitm_SG.drop 123).take 1
private def uwmLDb1    : List (BitVec 32) := (CODE_unrank_wots_mitm_SG.drop 124).take 2
private def uwmLDbSub  : List (BitVec 32) := (CODE_unrank_wots_mitm_SG.drop 126).take 2
private def uwmLDbPick : List (BitVec 32) := (CODE_unrank_wots_mitm_SG.drop 128).take 2
private def uwmLDnb0   : List (BitVec 32) := (CODE_unrank_wots_mitm_SG.drop 130).take 1
private def uwmLDc0    : List (BitVec 32) := (CODE_unrank_wots_mitm_SG.drop 131).take 2
private def uwmLDc1a   : List (BitVec 32) := (CODE_unrank_wots_mitm_SG.drop 133).take 1
private def uwmLDc1b   : List (BitVec 32) := (CODE_unrank_wots_mitm_SG.drop 134).take 2
private def uwmLDcmp   : List (BitVec 32) := (CODE_unrank_wots_mitm_SG.drop 136).take 1
private def uwmLDsub   : List (BitVec 32) := (CODE_unrank_wots_mitm_SG.drop 137).take 1
private def uwmLDnext  : List (BitVec 32) := (CODE_unrank_wots_mitm_SG.drop 138).take 4
private def uwmLPick   : List (BitVec 32) := (CODE_unrank_wots_mitm_SG.drop 142).take 6

shrincs_block uwmLHdSym     := symRun {} uwmLHd     0x1000#64 16
shrincs_block uwmLD0Sym     := symRun {} uwmLD0     0x1000#64 4
shrincs_block uwmLDb0Sym    := symRun {} uwmLDb0    0x1000#64 4
shrincs_block uwmLDb1Sym    := symRun {} uwmLDb1    0x1000#64 6
shrincs_block uwmLDbSubSym  := symRun {} uwmLDbSub  0x1000#64 6
shrincs_block uwmLDbPickSym := symRun {} uwmLDbPick 0x1000#64 6
shrincs_block uwmLDnb0Sym   := symRun {} uwmLDnb0   0x1000#64 4
shrincs_block uwmLDc0Sym    := symRun {} uwmLDc0    0x1000#64 6
shrincs_block uwmLDc1aSym   := symRun {} uwmLDc1a   0x1000#64 4
shrincs_block uwmLDc1bSym   := symRun {} uwmLDc1b   0x1000#64 6
shrincs_block uwmLDcmpSym   := symRun {} uwmLDcmp   0x1000#64 4
shrincs_block uwmLDsubSym   := symRun {} uwmLDsub   0x1000#64 4
shrincs_block uwmLDnextSym  := symRun {} uwmLDnext  0x1000#64 8
shrincs_block uwmLPickSym   := symRun {} uwmLPick   0x1000#64 10

private theorem uwmIndepLHd     : allPcIndep uwmLHd     = true := rfl
private theorem uwmIndepLD0     : allPcIndep uwmLD0     = true := rfl
private theorem uwmIndepLDb0    : allPcIndep uwmLDb0    = true := rfl
private theorem uwmIndepLDb1    : allPcIndep uwmLDb1    = true := rfl
private theorem uwmIndepLDbSub  : allPcIndep uwmLDbSub  = true := rfl
private theorem uwmIndepLDbPick : allPcIndep uwmLDbPick = true := rfl
private theorem uwmIndepLDnb0   : allPcIndep uwmLDnb0   = true := rfl
private theorem uwmIndepLDc0    : allPcIndep uwmLDc0    = true := rfl
private theorem uwmIndepLDc1a   : allPcIndep uwmLDc1a   = true := rfl
private theorem uwmIndepLDc1b   : allPcIndep uwmLDc1b   = true := rfl
private theorem uwmIndepLDcmp   : allPcIndep uwmLDcmp   = true := rfl
private theorem uwmIndepLDsub   : allPcIndep uwmLDsub   = true := rfl
private theorem uwmIndepLDnext  : allPcIndep uwmLDnext  = true := rfl
private theorem uwmIndepLPick   : allPcIndep uwmLPick   = true := rfl

def uwmLClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x25, .x28, .x29]
private def uwmLDClob : List Reg := [.x5, .x6, .x11, .x14, .x25, .x28]

private theorem uwmPresLHd     : regFilePreserved [.x5, .x6, .x7, .x13, .x14] uwmLHdSym.res.st.regs     = true := rfl
private theorem uwmPresLD0     : regFilePreserved []                          uwmLD0Sym.res.st.regs     = true := rfl
private theorem uwmPresLDb0    : regFilePreserved []                          uwmLDb0Sym.res.st.regs    = true := rfl
private theorem uwmPresLDb1    : regFilePreserved [.x28]                      uwmLDb1Sym.res.st.regs    = true := rfl
private theorem uwmPresLDbSub  : regFilePreserved [.x25]                      uwmLDbSubSym.res.st.regs  = true := rfl
private theorem uwmPresLDbPick : regFilePreserved [.x11]                      uwmLDbPickSym.res.st.regs = true := rfl
private theorem uwmPresLDnb0   : regFilePreserved []                          uwmLDnb0Sym.res.st.regs   = true := rfl
private theorem uwmPresLDc0    : regFilePreserved [.x28]                      uwmLDc0Sym.res.st.regs    = true := rfl
private theorem uwmPresLDc1a   : regFilePreserved []                          uwmLDc1aSym.res.st.regs   = true := rfl
private theorem uwmPresLDc1b   : regFilePreserved [.x28]                      uwmLDc1bSym.res.st.regs   = true := rfl
private theorem uwmPresLDcmp   : regFilePreserved []                          uwmLDcmpSym.res.st.regs   = true := rfl
private theorem uwmPresLDsub   : regFilePreserved [.x25]                      uwmLDsubSym.res.st.regs   = true := rfl
private theorem uwmPresLDnext  : regFilePreserved [.x5, .x6, .x14]            uwmLDnextSym.res.st.regs  = true := rfl
private theorem uwmPresLPick   : regFilePreserved [.x10, .x12, .x29]          uwmLPickSym.res.st.regs   = true := rfl

private theorem uwmMemLHd     : uwmLHdSym.res.st.mem     = [] := rfl
private theorem uwmMemLD0     : uwmLD0Sym.res.st.mem     = [] := rfl
private theorem uwmMemLDb0    : uwmLDb0Sym.res.st.mem    = [] := rfl
private theorem uwmMemLDb1    : uwmLDb1Sym.res.st.mem    = [] := rfl
private theorem uwmMemLDbSub  : uwmLDbSubSym.res.st.mem  = [] := rfl
private theorem uwmMemLDbPick : uwmLDbPickSym.res.st.mem = [] := rfl
private theorem uwmMemLDnb0   : uwmLDnb0Sym.res.st.mem   = [] := rfl
private theorem uwmMemLDc0    : uwmLDc0Sym.res.st.mem    = [] := rfl
private theorem uwmMemLDc1a   : uwmLDc1aSym.res.st.mem   = [] := rfl
private theorem uwmMemLDc1b   : uwmLDc1bSym.res.st.mem   = [] := rfl
private theorem uwmMemLDcmp   : uwmLDcmpSym.res.st.mem   = [] := rfl
private theorem uwmMemLDsub   : uwmLDsubSym.res.st.mem   = [] := rfl
private theorem uwmMemLDnext  : uwmLDnextSym.res.st.mem  = [] := rfl

/-! ### Section 3: Left-Half Inner Digit Loop (`uwm_L_d`, insns `144..163`) -/

private theorem uwm_L_d_loop {image : Image} {base dpBase : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm_SG)
    (w V k rem_c rem_s : Nat) (hw2 : 2 ≤ w) (hw54 : w ≤ 65) (hV : V ≤ 560)
    (hk10 : k ≤ 10) (hc1 : rem_c ≤ 1) (hsV : rem_s ≤ V)
    (hbaseLo : 0x10000 ≤ dpBase.toNat) (hbaseHi : dpBase.toNat ≤ 0x30000) (hbase8 : dpBase.toNat % 8 = 0) :
    ∀ (rem_d d r : Nat), d + rem_d = w → r < dpExactSeg w (w - 2) k rem_c rem_s d w →
    ∀ (s : MachineState),
      s.pc = base + 0x1e8#64 →
      Dp0TableAt s dpBase 11 w V →
      s.getReg .x22 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x13 = BitVec.ofNat 64 k →
      s.getReg .x11 = BitVec.ofNat 64 rem_c →
      s.getReg .x14 = BitVec.ofNat 64 d →
      s.getReg .x25 = BitVec.ofNat 64 r →
      s.getReg .x5 = dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (rem_s - d)) →
      (0 < k → s.getReg .x6 = dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * (rem_s - d)) - BitVec.ofNat 64 (8 * (w - 2))) →
      let res := unrankExactFind w (w - 2) k rem_c rem_s r d
      let nc := if res.1 = w - 2 then rem_c - 1 else rem_c
      ∃ st cyc t,
        Steps image s st cyc t ∧
        cyc ≤ 16 * rem_d ∧
        t.pc = base + 0x238#64 ∧
        RegsPreserved uwmLDClob s t ∧
        MemEqOutside [] s t ∧
        res.1 < w ∧ res.1 ≤ rem_s ∧ nc ≤ 1 ∧ res.2 < dpCnt w (w - 2) k nc (rem_s - res.1) ∧
        t.getReg .x14 = BitVec.ofNat 64 res.1 ∧
        t.getReg .x11 = BitVec.ofNat 64 nc ∧
        t.getReg .x25 = BitVec.ofNat 64 res.2 := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  intro rem_d; induction rem_d with
  | zero =>
    intro d r hdw hr; have : d = w := by omega
    subst this; unfold dpExactSeg at hr; simp at hr
  | succ rem_d' ih =>
    intro d r hdw hr s hpc hdp h22 h13 h11 h14 h25 h5 h6
    have hd_lt : d < w := by omega
    rw [segExact_succ w (w - 2) k rem_c rem_s d w hd_lt] at hr
    have hds : d ≤ rem_s := by
      by_contra hlt; push Not at hlt
      rw [if_neg (by omega), Nat.zero_add, segExact_zero_above w (w - 2) k rem_c rem_s (d + 1) w (by omega)] at hr; omega
    rw [if_pos hds] at hr
    set b := w - 2
    set cnt := if d = b then (if rem_c = 0 then 0 else dpCnt w b k (rem_c - 1) (rem_s - d))
               else dpCnt w b k rem_c (rem_s - d)
    have hcnt64 : cnt < 2 ^ 64 := by
      dsimp only [cnt]; split_ifs
      · decide
      · have hcm : rem_c - 1 = 0 := by omega
        rw [hcm]; exact lt_trans (dpCnt_zero_lt_pow63 hw2 hw54 (by omega)) (by decide)
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with rfl | rfl
        · exact lt_trans (dpCnt_zero_lt_pow63 hw2 hw54 (by omega)) (by decide)
        · exact lt_trans (dpCnt_one_lt_pow63 hw2 hw54 (by omega)) (by decide)
    have hr64 : r < 2 ^ 64 := by
      have hseg_le : dpExactSeg w b k rem_c rem_s d w ≤ dpCnt w b (k + 1) rem_c rem_s := by
        rw [← segExact_full w b k rem_c rem_s]; unfold dpExactSeg
        exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (Nat.zero_le d))
      have htot : dpCnt w b (k + 1) rem_c rem_s < 2 ^ 64 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with rfl | rfl
        · exact lt_trans (dpCnt_zero_lt_pow63 hw2 hw54 (by omega)) (by decide)
        · exact lt_trans (dpCnt_one_lt_pow63 hw2 hw54 (by omega)) (by decide)
      rw [segExact_succ w b k rem_c rem_s d w hd_lt, if_pos hds] at hseg_le; omega
    -- Helper for uwmLDnext (`+0x280` -> `+0x240`) + recursive call when `¬ r < cnt`
    have hdo_next : ∀ (sN : MachineState), ¬ r < cnt → sN.pc = base + 0x228#64 →
        RegsPreserved uwmLDClob s sN → MemEqOutside [] s sN →
        sN.getReg .x25 = BitVec.ofNat 64 (r - cnt) →
        sN.getReg .x11 = BitVec.ofNat 64 rem_c →
        sN.getReg .x14 = BitVec.ofNat 64 d →
        sN.getReg .x5 = s.getReg .x5 →
        sN.getReg .x6 = s.getReg .x6 →
        let res := unrankExactFind w b k rem_c rem_s r d
        let nc := if res.1 = b then rem_c - 1 else rem_c
        ∃ st cyc t,
          Steps image sN st cyc t ∧ cyc ≤ 4 + 16 * rem_d' ∧ t.pc = base + 0x238#64 ∧
          RegsPreserved uwmLDClob sN t ∧ MemEqOutside [] sN t ∧
          res.1 < w ∧ res.1 ≤ rem_s ∧ nc ≤ 1 ∧ res.2 < dpCnt w b k nc (rem_s - res.1) ∧
          t.getReg .x14 = BitVec.ofNat 64 res.1 ∧ t.getReg .x11 = BitVec.ofNat 64 nc ∧
          t.getReg .x25 = BitVec.ofNat 64 res.2 := by
      intro sN hrc hNpc hNpr hNm hN25 hN11 hN14 hN5 hN6
      have hr' : r - cnt < dpExactSeg w b k rem_c rem_s (d + 1) w := by omega
      have hds1 : d + 1 ≤ rem_s := by
        by_contra hlt; push Not at hlt
        rw [segExact_zero_above w b k rem_c rem_s (d + 1) w (by omega)] at hr'; omega
      have hblkNx := symRun_reloc uwmLDnextSym uwmIndepLDnext (CodeAt.sub hcode 138 4 (by decide)) sN hNpc (by trivial)
      set sM := uwmLDnextSym.res.st.toState sN (uwmLDnextSym.res.pc.eval sN + ((base + 0x228#64) - 0x1000#64))
      have hsMpc : sM.pc = base + 0x1e8#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmLDnextSym.res, E.eval]
        exact bv_reloc_off base 0x228#64 0xfc0#64 0x1e8#64 (by decide)
      have hsMm : MemEqOutside [] sN sM := memEqOutside_of_sym_empty uwmMemLDnext sN _
      have hsMpr : RegsPreserved [.x5, .x6, .x14] sN sM := regsPreserved_of_sym uwmPresLDnext sN _
      have hsM_dp : Dp0TableAt sM dpBase 11 w V := hdp.of_memEqOutside (hNm.trans hsMm) le_rfl (by omega) (by omega) (by simp)
      have hsM_14 : sM.getReg .x14 = BitVec.ofNat 64 (d + 1) := by
        rw [SymState.toState_getReg]; dsimp only [uwmLDnextSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hN14, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      have hsM_5 : sM.getReg .x5 = dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (rem_s - (d + 1))) := by
        rw [SymState.toState_getReg]; dsimp only [uwmLDnextSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hN5, h5, BitVec.add_assoc, show (0xfffffffffffffff8#64 : Word) = -BitVec.ofNat 64 8 from rfl,
          ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) (by omega)]
        apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
      have hsM_6 : 0 < k → sM.getReg .x6 = dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * (rem_s - (d + 1))) - BitVec.ofNat 64 (8 * b) := by
        intro hk0
        rw [SymState.toState_getReg]; dsimp only [uwmLDnextSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hN6, h6 hk0, sub_add_eq_add_sub, BitVec.add_assoc, show (0xfffffffffffffff8#64 : Word) = -BitVec.ofNat 64 8 from rfl,
          ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) (by omega)]
        apply congrArg (· - BitVec.ofNat 64 (8 * b)); apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
      obtain ⟨stR, cycR, t, hstR, hcycR, htpc, htpr, htm, hlt_w, hle_s, hnc1, hr2, ht14, ht11, ht25⟩ :=
        ih (d + 1) (r - cnt) (by omega) hr' sM hsMpc hsM_dp
          ((hsMpr .x22 (by simp)).trans ((hNpr .x22 (by simp [uwmLDClob])).trans h22))
          ((hsMpr .x13 (by simp)).trans ((hNpr .x13 (by simp [uwmLDClob])).trans h13))
          ((hsMpr .x11 (by simp)).trans hN11) hsM_14 ((hsMpr .x25 (by simp)).trans hN25) hsM_5 hsM_6
      have hstep_eq : unrankExactFind w b k rem_c rem_s r d = unrankExactFind w b k rem_c rem_s (r - cnt) (d + 1) := by
        rw [unrankExactFind, if_pos hd_lt, if_pos hds, if_neg hrc]
      refine ⟨_, _, t, hblkNx.trans hstR, by dsimp only [uwmLDnextSym.res]; omega, htpc,
        (hsMpr.sgWeaken (by decide)).sgComp htpr, hsMm.trans htm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simpa only [hstep_eq]
    -- Start: LD0 (144: bne a4, s6, uwm_L_not_b)
    have hblk0 := symRun_reloc uwmLD0Sym uwmIndepLD0 (CodeAt.sub hcode 122 1 (by decide)) s hpc (by trivial)
    set s1 := uwmLD0Sym.res.st.toState s (uwmLD0Sym.res.pc.eval s + ((base + 0x1e8#64) - 0x1000#64))
    have hs1m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty uwmMemLD0 s _
    have hs1pr : RegsPreserved [] s s1 := regsPreserved_of_sym uwmPresLD0 s _
    by_cases hdb : d = b
    · -- d = b: fall through to +0x244
      have hs1pc : s1.pc = base + 0x1ec#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmLD0Sym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [h14, h22, hdb]; simp)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x1e8#64 0x1004#64 0x1ec#64 (by decide)
      have hblkB0 := symRun_reloc uwmLDb0Sym uwmIndepLDb0 (CodeAt.sub hcode 123 1 (by decide)) s1 hs1pc (by trivial)
      set s2 := uwmLDb0Sym.res.st.toState s1 (uwmLDb0Sym.res.pc.eval s1 + ((base + 0x1ec#64) - 0x1000#64))
      have hs2m : MemEqOutside [] s s2 := hs1m.trans (memEqOutside_of_sym_empty uwmMemLDb0 s1 _)
      have hs2pr : RegsPreserved [] s s2 := hs1pr.sgComp (regsPreserved_of_sym uwmPresLDb0 s1 _)
      by_cases hc0 : rem_c = 0
      · -- rem_c = 0 => cnt = 0, jump directly to uwm_L_d_next (+0x280)
        have hcnt0 : cnt = 0 := by simp [cnt, hdb, hc0]
        have hs2pc : s2.pc = base + 0x228#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmLDb0Sym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs1pr .x11 (by simp), h11, hc0]; decide)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x1ec#64 0x103c#64 0x228#64 (by decide)
        obtain ⟨stN, cycN, t, hstN, hcycN, htpc, htpr, htm, h1, h2, h3, h4, h5t, h6t, h7t⟩ :=
          hdo_next s2 (by omega) hs2pc (hs2pr.sgWeaken (by simp)) hs2m
            (by rw [hs2pr .x25 (by simp), h25, hcnt0, Nat.sub_zero])
            ((hs2pr .x11 (by simp)).trans h11) ((hs2pr .x14 (by simp)).trans h14)
            (hs2pr .x5 (by simp)) (hs2pr .x6 (by simp))
        exact ⟨_, _, t, (hblk0.trans hblkB0).trans hstN, by dsimp only [uwmLD0Sym.res, uwmLDb0Sym.res]; omega,
          htpc, (hs2pr.sgWeaken (by simp)).sgComp htpr, hs2m.trans htm, h1, h2, h3, h4, h5t, h6t, h7t⟩
      · -- rem_c = 1 => cnt = dpCnt w b k 0 (rem_s - d)
        have hc1eq : rem_c = 1 := by omega
        have hcnt_eq : cnt = dpCnt w b k 0 (rem_s - d) := by simp [cnt, hdb, hc1eq]
        have hs2pc : s2.pc = base + 0x1f0#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmLDb0Sym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs1pr .x11 (by simp), h11, hc1eq]; decide)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x1ec#64 0x1004#64 0x1f0#64 (by decide)
        have hblkB1 := symRun_reloc uwmLDb1Sym uwmIndepLDb1 (CodeAt.sub hcode 124 2 (by decide)) s2 hs2pc
          (by dsimp only [Result.obligs, Oblig.all, uwmLDb1Sym.res, Oblig.holds, Addr.eval, E.eval]
              rw [hs2pr .x5 (by simp), h5, BitVec.add_zero]
              exact dp_t0_valid hbaseLo hbaseHi hbase8 (by omega : k ≤ 11) (by omega))
        set s3 := uwmLDb1Sym.res.st.toState s2 (uwmLDb1Sym.res.pc.eval s2 + ((base + 0x1f0#64) - 0x1000#64))
        have hs3m : MemEqOutside [] s s3 := hs2m.trans (memEqOutside_of_sym_empty uwmMemLDb1 s2 _)
        have hs3pr : RegsPreserved [.x28] s s3 := (hs2pr.sgWeaken (by simp)).sgComp (regsPreserved_of_sym uwmPresLDb1 s2 _)
        have hs2_ld : s2.getMem (s2.getReg .x5) = BitVec.ofNat 64 cnt := by
          rw [hs2m _ (by simp), hs2pr .x5 (by simp), h5, hcnt_eq]
          exact (hdp k (by omega : k ≤ 11)).2 (rem_s - d) (by unfold dp0RowLen; omega)
        have hs3_28 : s3.getReg .x28 = BitVec.ofNat 64 cnt := by
          rw [SymState.toState_getReg]; dsimp only [uwmLDb1Sym.res, RegFile.get, E.eval, Addr.eval]; exact hs2_ld
        have hult : BitVec.ult (s2.getReg .x25) (s2.getMem (s2.getReg .x5)) = true ↔ r < cnt := by
          rw [bv_ult_iff, hs2pr .x25 (by simp), h25, hs2_ld, bv_ofNat_toNat_of_lt hr64, bv_ofNat_toNat_of_lt hcnt64]
        by_cases hrc : r < cnt
        · -- Pick d = b, set a1 := 0, j uwm_L_picked
          have hs3pc : s3.pc = base + 0x200#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmLDb1Sym.res]
            rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, Addr.eval]; exact hult.mpr hrc)]
            dsimp only [E.eval]; exact bv_reloc_off base 0x1f0#64 0x1010#64 0x200#64 (by decide)
          have hblkPk := symRun_reloc uwmLDbPickSym uwmIndepLDbPick (CodeAt.sub hcode 128 2 (by decide)) s3 hs3pc (by trivial)
          set t := uwmLDbPickSym.res.st.toState s3 (uwmLDbPickSym.res.pc.eval s3 + ((base + 0x200#64) - 0x1000#64))
          have htpc : t.pc = base + 0x238#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmLDbPickSym.res, E.eval]
            exact bv_reloc_off base 0x200#64 0x1038#64 0x238#64 (by decide)
          have htpr : RegsPreserved uwmLDClob s t :=
            (hs3pr.sgWeaken (by decide)).sgComp ((regsPreserved_of_sym uwmPresLDbPick s3 _).sgWeaken (by decide))
          have hres : unrankExactFind w b k rem_c rem_s r d = (d, r) := by
            rw [unrankExactFind, if_pos hd_lt, if_pos hds, if_pos hrc]
          refine ⟨_, _, t, ((hblk0.trans hblkB0).trans hblkB1).trans hblkPk,
            by dsimp only [uwmLD0Sym.res, uwmLDb0Sym.res, uwmLDb1Sym.res, uwmLDbPickSym.res]; omega,
            htpc, htpr, hs3m.trans (memEqOutside_of_sym_empty uwmMemLDbPick s3 _),
            by rw [hres]; exact hd_lt, by rw [hres]; exact hds, by rw [hres, if_pos hdb]; omega,
            by rw [hres, if_pos hdb]; dsimp only; rw [hc1eq, Nat.sub_self, ← hcnt_eq]; exact hrc,
            by rw [hres]; exact ((regsPreserved_of_sym uwmPresLDbPick s3 _) .x14 (by simp)).trans ((hs3pr .x14 (by simp)).trans h14),
            by rw [hres, if_pos hdb, hc1eq, Nat.sub_self]
               rw [SymState.toState_getReg]; rfl,
            by rw [hres]; exact ((regsPreserved_of_sym uwmPresLDbPick s3 _) .x25 (by simp)).trans ((hs3pr .x25 (by simp)).trans h25)⟩
        · -- Sub s9 := s9 - t3, j uwm_L_d_next
          have hs3pc : s3.pc = base + 0x1f8#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmLDb1Sym.res]
            rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, Addr.eval]; exact Bool.eq_false_iff.mpr (mt hult.mp hrc))]
            dsimp only [E.eval]; exact bv_reloc_off base 0x1f0#64 0x1008#64 0x1f8#64 (by decide)
          have hblkSb := symRun_reloc uwmLDbSubSym uwmIndepLDbSub (CodeAt.sub hcode 126 2 (by decide)) s3 hs3pc (by trivial)
          set s4 := uwmLDbSubSym.res.st.toState s3 (uwmLDbSubSym.res.pc.eval s3 + ((base + 0x1f8#64) - 0x1000#64))
          have hs4pc : s4.pc = base + 0x228#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmLDbSubSym.res, E.eval]
            exact bv_reloc_off base 0x1f8#64 0x1030#64 0x228#64 (by decide)
          have hs4pr3 : RegsPreserved [.x25] s3 s4 := regsPreserved_of_sym uwmPresLDbSub s3 _
          have hs4pr : RegsPreserved uwmLDClob s s4 := (hs3pr.sgWeaken (by decide)).sgComp (hs4pr3.sgWeaken (by decide))
          have hs4m : MemEqOutside [] s s4 := hs3m.trans (memEqOutside_of_sym_empty uwmMemLDbSub s3 _)
          have hs4_25 : s4.getReg .x25 = BitVec.ofNat 64 (r - cnt) := by
            rw [SymState.toState_getReg]; dsimp only [uwmLDbSubSym.res, RegFile.get, E.eval, BinOp.eval]
            rw [hs3pr .x25 (by simp), h25, hs3_28, bv_ofNat_sub (by omega) hr64]
          obtain ⟨stN, cycN, t, hstN, hcycN, htpc, htpr, htm, h1, h2, h3, h4, h5t, h6t, h7t⟩ :=
            hdo_next s4 hrc hs4pc hs4pr hs4m hs4_25
              ((hs4pr3 .x11 (by simp)).trans ((hs3pr .x11 (by simp)).trans h11))
              ((hs4pr3 .x14 (by simp)).trans ((hs3pr .x14 (by simp)).trans h14))
              ((hs4pr3 .x5 (by simp)).trans (hs3pr .x5 (by simp)))
              ((hs4pr3 .x6 (by simp)).trans (hs3pr .x6 (by simp)))
          exact ⟨_, _, t, (((hblk0.trans hblkB0).trans hblkB1).trans hblkSb).trans hstN,
            by dsimp only [uwmLD0Sym.res, uwmLDb0Sym.res, uwmLDb1Sym.res, uwmLDbSubSym.res]; omega,
            htpc, hs4pr.sgComp htpr, hs4m.trans htm, h1, h2, h3, h4, h5t, h6t, h7t⟩
    · -- d ≠ b: branch to uwm_L_not_b (+0x260)
      have hs1pc : s1.pc = base + 0x208#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmLD0Sym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [h14, h22, bne_iff_ne, ne_eq]
                                exact sg_bv_ofNat_ne (by omega) (by omega) hdb)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x1e8#64 0x1020#64 0x208#64 (by decide)
      have hcnt_nb : cnt = dpCnt w b k rem_c (rem_s - d) := by simp [cnt, hdb]
      have hblkNb := symRun_reloc uwmLDnb0Sym uwmIndepLDnb0 (CodeAt.sub hcode 130 1 (by decide)) s1 hs1pc (by trivial)
      set s2 := uwmLDnb0Sym.res.st.toState s1 (uwmLDnb0Sym.res.pc.eval s1 + ((base + 0x208#64) - 0x1000#64))
      have hs2m : MemEqOutside [] s s2 := hs1m.trans (memEqOutside_of_sym_empty uwmMemLDnb0 s1 _)
      have hs2pr : RegsPreserved [] s s2 := hs1pr.sgComp (regsPreserved_of_sym uwmPresLDnb0 s1 _)
      -- Common uwm_L_cmp (+0x278) finisher when t3 = BitVec.ofNat 64 cnt
      have hdo_cmp : ∀ (sC : MachineState), sC.pc = base + 0x220#64 →
          RegsPreserved [.x28] s sC → MemEqOutside [] s sC → sC.getReg .x28 = BitVec.ofNat 64 cnt →
          let res := unrankExactFind w b k rem_c rem_s r d
          let nc := if res.1 = b then rem_c - 1 else rem_c
          ∃ st cyc t,
            Steps image sC st cyc t ∧ cyc ≤ 6 + 16 * rem_d' ∧ t.pc = base + 0x238#64 ∧
            RegsPreserved uwmLDClob sC t ∧ MemEqOutside [] sC t ∧
            res.1 < w ∧ res.1 ≤ rem_s ∧ nc ≤ 1 ∧ res.2 < dpCnt w b k nc (rem_s - res.1) ∧
            t.getReg .x14 = BitVec.ofNat 64 res.1 ∧ t.getReg .x11 = BitVec.ofNat 64 nc ∧
            t.getReg .x25 = BitVec.ofNat 64 res.2 := by
        intro sC hCpc hCpr hCm hC28
        have hblkCp := symRun_reloc uwmLDcmpSym uwmIndepLDcmp (CodeAt.sub hcode 136 1 (by decide)) sC hCpc (by trivial)
        set sD := uwmLDcmpSym.res.st.toState sC (uwmLDcmpSym.res.pc.eval sC + ((base + 0x220#64) - 0x1000#64))
        have hsDm : MemEqOutside [] sC sD := memEqOutside_of_sym_empty uwmMemLDcmp sC _
        have hsDpr : RegsPreserved [] sC sD := regsPreserved_of_sym uwmPresLDcmp sC _
        have hult : BitVec.ult (sC.getReg .x25) (sC.getReg .x28) = true ↔ r < cnt := by
          rw [bv_ult_iff, hCpr .x25 (by simp), h25, hC28, bv_ofNat_toNat_of_lt hr64, bv_ofNat_toNat_of_lt hcnt64]
        by_cases hrc : r < cnt
        · have hsDpc : sD.pc = base + 0x238#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmLDcmpSym.res]
            rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; exact hult.mpr hrc)]
            dsimp only [E.eval]; exact bv_reloc_off base 0x220#64 0x1018#64 0x238#64 (by decide)
          have hres : unrankExactFind w b k rem_c rem_s r d = (d, r) := by
            rw [unrankExactFind, if_pos hd_lt, if_pos hds, if_pos hrc]
          refine ⟨_, _, sD, hblkCp, by dsimp only [uwmLDcmpSym.res]; omega, hsDpc,
            hsDpr.sgWeaken (by simp), hsDm,
            by rw [hres]; exact hd_lt, by rw [hres]; exact hds, by rw [hres, if_neg hdb]; exact hc1,
            by rw [hres, if_neg hdb]; dsimp only; rw [← hcnt_nb]; exact hrc,
            by rw [hres]; exact (hsDpr .x14 (by simp)).trans ((hCpr .x14 (by simp)).trans h14),
            by rw [hres, if_neg hdb]; exact (hsDpr .x11 (by simp)).trans ((hCpr .x11 (by simp)).trans h11),
            by rw [hres]; exact (hsDpr .x25 (by simp)).trans ((hCpr .x25 (by simp)).trans h25)⟩
        · have hsDpc : sD.pc = base + 0x224#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmLDcmpSym.res]
            rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; exact Bool.eq_false_iff.mpr (mt hult.mp hrc))]
            dsimp only [E.eval]; exact bv_reloc_off base 0x220#64 0x1004#64 0x224#64 (by decide)
          have hblkSb := symRun_reloc uwmLDsubSym uwmIndepLDsub (CodeAt.sub hcode 137 1 (by decide)) sD hsDpc (by trivial)
          set sE := uwmLDsubSym.res.st.toState sD (uwmLDsubSym.res.pc.eval sD + ((base + 0x224#64) - 0x1000#64))
          have hsEpc : sE.pc = base + 0x228#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmLDsubSym.res, E.eval]
            exact bv_reloc_off base 0x224#64 0x1004#64 0x228#64 (by decide)
          have hsEprD : RegsPreserved [.x25] sD sE := regsPreserved_of_sym uwmPresLDsub sD _
          have hsEprC : RegsPreserved [.x25] sC sE := (hsDpr.sgWeaken (by simp)).sgComp hsEprD
          have hsEmC : MemEqOutside [] sC sE := hsDm.trans (memEqOutside_of_sym_empty uwmMemLDsub sD _)
          have hsE_25 : sE.getReg .x25 = BitVec.ofNat 64 (r - cnt) := by
            rw [SymState.toState_getReg]; dsimp only [uwmLDsubSym.res, RegFile.get, E.eval, BinOp.eval]
            rw [hsDpr .x25 (by simp), hsDpr .x28 (by simp), hCpr .x25 (by simp), h25, hC28, bv_ofNat_sub (by omega) hr64]
          obtain ⟨stN, cycN, t, hstN, hcycN, htpc, htpr, htm, h1, h2, h3, h4, h5t, h6t, h7t⟩ :=
            hdo_next sE hrc hsEpc ((hCpr.sgWeaken (by decide)).sgComp (hsEprC.sgWeaken (by decide))) (hCm.trans hsEmC) hsE_25
              ((hsEprC .x11 (by simp)).trans ((hCpr .x11 (by simp)).trans h11))
              ((hsEprC .x14 (by simp)).trans ((hCpr .x14 (by simp)).trans h14))
              ((hsEprC .x5 (by simp)).trans (hCpr .x5 (by simp)))
              ((hsEprC .x6 (by simp)).trans (hCpr .x6 (by simp)))
          exact ⟨_, _, t, (hblkCp.trans hblkSb).trans hstN,
            by dsimp only [uwmLDcmpSym.res, uwmLDsubSym.res]; omega,
            htpc, (hsEprC.sgWeaken (by decide)).sgComp htpr, hsEmC.trans htm, h1, h2, h3, h4, h5t, h6t, h7t⟩
      by_cases hc0 : rem_c = 0
      · -- rem_c = 0: uwmLDc0 (+0x264) -> uwm_L_cmp (+0x278)
        have hs2pc : s2.pc = base + 0x20c#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmLDnb0Sym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs1pr .x11 (by simp), h11, hc0]; decide)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x208#64 0x1004#64 0x20c#64 (by decide)
        have hblkC0 := symRun_reloc uwmLDc0Sym uwmIndepLDc0 (CodeAt.sub hcode 131 2 (by decide)) s2 hs2pc
          (by dsimp only [Result.obligs, Oblig.all, uwmLDc0Sym.res, Oblig.holds, Addr.eval, E.eval]
              rw [hs2pr .x5 (by simp), h5, BitVec.add_zero]
              exact dp_t0_valid hbaseLo hbaseHi hbase8 (by omega : k ≤ 11) (by omega))
        set s3 := uwmLDc0Sym.res.st.toState s2 (uwmLDc0Sym.res.pc.eval s2 + ((base + 0x20c#64) - 0x1000#64))
        have hs3pc : s3.pc = base + 0x220#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmLDc0Sym.res, E.eval]
          exact bv_reloc_off base 0x20c#64 0x1014#64 0x220#64 (by decide)
        have hs3pr : RegsPreserved [.x28] s s3 := (hs2pr.sgWeaken (by simp)).sgComp (regsPreserved_of_sym uwmPresLDc0 s2 _)
        have hs3m : MemEqOutside [] s s3 := hs2m.trans (memEqOutside_of_sym_empty uwmMemLDc0 s2 _)
        have hs3_28 : s3.getReg .x28 = BitVec.ofNat 64 cnt := by
          rw [SymState.toState_getReg]; dsimp only [uwmLDc0Sym.res, RegFile.get, E.eval, Addr.eval]
          rw [hs2m _ (by simp), hs2pr .x5 (by simp), h5, hcnt_nb, hc0]
          exact (hdp k (by omega : k ≤ 11)).2 (rem_s - d) (by unfold dp0RowLen; omega)
        obtain ⟨stC, cycC, t, hstC, hcycC, htpc, htpr, htm, h1, h2, h3, h4, h5t, h6t, h7t⟩ :=
          hdo_cmp s3 hs3pc hs3pr hs3m hs3_28
        exact ⟨_, _, t, ((hblk0.trans hblkNb).trans hblkC0).trans hstC,
          by dsimp only [uwmLD0Sym.res, uwmLDnb0Sym.res, uwmLDc0Sym.res]; omega,
          htpc, (hs3pr.sgWeaken (by decide)).sgComp htpr, hs3m.trans htm, h1, h2, h3, h4, h5t, h6t, h7t⟩
      · -- rem_c = 1: uwmLDc1a (+0x26c)
        have hc1eq : rem_c = 1 := by omega
        have hs2pc : s2.pc = base + 0x214#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmLDnb0Sym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs1pr .x11 (by simp), h11, hc1eq]; decide)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x208#64 0x100c#64 0x214#64 (by decide)
        have hblkC1a := symRun_reloc uwmLDc1aSym uwmIndepLDc1a (CodeAt.sub hcode 133 1 (by decide)) s2 hs2pc (by trivial)
        set s3 := uwmLDc1aSym.res.st.toState s2 (uwmLDc1aSym.res.pc.eval s2 + ((base + 0x214#64) - 0x1000#64))
        have hs3m : MemEqOutside [] s s3 := hs2m.trans (memEqOutside_of_sym_empty uwmMemLDc1a s2 _)
        have hs3pr : RegsPreserved [] s s3 := hs2pr.sgComp (regsPreserved_of_sym uwmPresLDc1a s2 _)
        by_cases hk0 : k = 0
        · -- k = 0 => dpCnt w b 0 1 _ = 0, jump to uwm_L_d_next (+0x280)
          have hcnt0 : cnt = 0 := by rw [hcnt_nb, hk0, hc1eq]; simp [dpCnt]
          have hs3pc : s3.pc = base + 0x228#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmLDc1aSym.res]
            rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs2pr .x13 (by simp), h13, hk0]; decide)]
            dsimp only [E.eval]; exact bv_reloc_off base 0x214#64 0x1014#64 0x228#64 (by decide)
          obtain ⟨stN, cycN, t, hstN, hcycN, htpc, htpr, htm, h1, h2, h3, h4, h5t, h6t, h7t⟩ :=
            hdo_next s3 (by omega) hs3pc (hs3pr.sgWeaken (by simp)) hs3m
              (by rw [hs3pr .x25 (by simp), h25, hcnt0, Nat.sub_zero])
              ((hs3pr .x11 (by simp)).trans h11) ((hs3pr .x14 (by simp)).trans h14)
              (hs3pr .x5 (by simp)) (hs3pr .x6 (by simp))
          exact ⟨_, _, t, ((hblk0.trans hblkNb).trans hblkC1a).trans hstN,
            by dsimp only [uwmLD0Sym.res, uwmLDnb0Sym.res, uwmLDc1aSym.res]; omega,
            htpc, (hs3pr.sgWeaken (by simp)).sgComp htpr, hs3m.trans htm, h1, h2, h3, h4, h5t, h6t, h7t⟩
        · -- k > 0 => uwmLDc1b (+0x270) -> uwm_L_cmp (+0x278)
          have hkpos : 0 < k := by omega
          have hs3pc : s3.pc = base + 0x218#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmLDc1aSym.res]
            rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs2pr .x13 (by simp), h13]
                                     simp only [beq_eq_false_iff_ne, ne_eq]
                                     exact sg_bv_ofNat_ne (by omega) (by decide) hk0)]
            dsimp only [E.eval]; exact bv_reloc_off base 0x214#64 0x1004#64 0x218#64 (by decide)
          have hblkC1b := symRun_reloc uwmLDc1bSym uwmIndepLDc1b (CodeAt.sub hcode 134 2 (by decide)) s3 hs3pc
            (by dsimp only [Result.obligs, Oblig.all, uwmLDc1bSym.res, Oblig.holds, Addr.eval, E.eval]
                rw [hs3pr .x6 (by simp), h6 hkpos, BitVec.add_zero]
                exact dp_t1_valid hbaseLo hbaseHi hbase8 hkpos (by omega : k ≤ 11) (by omega) (by omega))
          set s4 := uwmLDc1bSym.res.st.toState s3 (uwmLDc1bSym.res.pc.eval s3 + ((base + 0x218#64) - 0x1000#64))
          have hs4pc : s4.pc = base + 0x220#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmLDc1bSym.res, E.eval]
            exact bv_reloc_off base 0x218#64 0x1008#64 0x220#64 (by decide)
          have hs4pr : RegsPreserved [.x28] s s4 := (hs3pr.sgWeaken (by simp)).sgComp (regsPreserved_of_sym uwmPresLDc1b s3 _)
          have hs4m : MemEqOutside [] s s4 := hs3m.trans (memEqOutside_of_sym_empty uwmMemLDc1b s3 _)
          have hs4_28 : s4.getReg .x28 = BitVec.ofNat 64 cnt := by
            rw [SymState.toState_getReg]; dsimp only [uwmLDc1bSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
            rw [hs3m _ (by simp), hs3pr .x6 (by simp), hs3pr .x13 (by simp), h6 hkpos, h13, hcnt_nb, hc1eq]
            exact dp0_read1_mul hw2 hw54 hV hkpos (by omega : k ≤ 11) (by omega) hdp
          obtain ⟨stC, cycC, t, hstC, hcycC, htpc, htpr, htm, h1, h2, h3, h4, h5t, h6t, h7t⟩ :=
            hdo_cmp s4 hs4pc hs4pr hs4m hs4_28
          exact ⟨_, _, t, (((hblk0.trans hblkNb).trans hblkC1a).trans hblkC1b).trans hstC,
            by dsimp only [uwmLD0Sym.res, uwmLDnb0Sym.res, uwmLDc1aSym.res, uwmLDc1bSym.res]; omega,
            htpc, (hs4pr.sgWeaken (by decide)).sgComp htpr, hs4m.trans htm, h1, h2, h3, h4, h5t, h6t, h7t⟩

/-! ### Section 4: Left-Half Outer Loop (`uwm_L_i`, insns `132..169`) -/

/-- Specification of `uwm_L_i` (`base + 0x210` → `base + 0x2a8`): unranks `l0` left-half digits
    into `ADDR_WOTS_DIGS[0 .. l0 - 1]` matching `WotsCode.unrankExact`. -/
theorem uwm_L_loop {image : Image} {base dpBase : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm_SG)
    (hu11 : CodeAt image (base + 0x1248#64) SgShared.CODE_unr11)
    (w V l0 : Nat) (hw2 : 2 ≤ w) (hw54 : w ≤ 65) (hV : V ≤ 560) (hl0 : l0 ≤ 11)
    (hbaseLo : 0x10000 ≤ dpBase.toNat) (hbaseHi : dpBase.toNat ≤ 0x30000) (hbase8 : dpBase.toNat % 8 = 0) :
    ∀ (rem i rem_s rem_c r : Nat), i + rem = l0 → 0 < rem → rem_s ≤ V → rem_c ≤ 1 →
    r < dpCnt w (w - 2) rem rem_c rem_s →
    ∀ (s : MachineState),
      s.pc = base + 0x1e0#64 →
      Dp0TableAt s dpBase 11 w V →
      s.getReg .x19 = dpBase →
      s.getReg .x20 = BitVec.ofNat 64 l0 →
      s.getReg .x22 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x27 = ADDR_WOTS_DIGS →
      s.getReg .x10 = BitVec.ofNat 64 rem_s →
      s.getReg .x11 = BitVec.ofNat 64 rem_c →
      s.getReg .x12 = BitVec.ofNat 64 i →
      s.getReg .x25 = BitVec.ofNat 64 r →
      ∃ st cyc t,
        Steps image s st cyc t ∧
        cyc ≤ 1060 * rem ∧
        t.pc = base + 0x250#64 ∧
        RegsPreserved uwmLClob s t ∧
        MemEqOutside [(0x1260 + 8 * i, 0x1260 + 8 * l0)] s t ∧
        ∀ j < rem, t.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (i + j))) =
          BitVec.ofNat 64 ((unrankExact w (w - 2) rem rem_c rem_s r).getD j 0) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ h; omega
  | succ k ih =>
    intro i rem_s rem_c r hir _ hsV hc1 hr s hpc hdp h19 h20 h22 h27 h10 h11 h12 h25
    -- 1. uwmLHd (`132..143`)
    have hblkHd0 := symRun_reloc uwmLHdSym uwmIndepLHd (CodeAt.sub hcode 120 1 (by decide)) s hpc (by trivial)
    set s0 := uwmLHdSym.res.st.toState s (uwmLHdSym.res.pc.eval s + ((base + 0x1e0#64) - 0x1000#64))
    have hs0pc : s0.pc = base + 0x1e4#64 := by
      rw [SymState.toState_pc]; dsimp only [uwmLHdSym.res, E.eval]
      exact bv_reloc_off base 0x1e0#64 0x1004#64 0x1e4#64 (by decide)
    have hs0m : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemLHd s _
    have hs0pr : RegsPreserved [.x5, .x6, .x7, .x13, .x14] s s0 := regsPreserved_of_sym uwmPresLHd s _
    have hs0_13 : s0.getReg .x13 = s.getReg .x20 - s.getReg .x12 := by rw [SymState.toState_getReg]; rfl
    obtain ⟨s1, hblkU, hs1pcU, _, hs1prU, hs1mU, hU13, hU5, hU6, hU7, hU14⟩ :=
      SgShared2.unr11_call hu11 s0 (off := 0x1064#21)
        (by rw [CodeAt.fetch_at hcode 121 _ rfl s0 (by rw [hs0pc])]; rfl)
        (by rw [hs0pc, BitVec.add_assoc]; rfl)
        (by rw [hs0pc, BitVec.add_assoc]; exact bv_ret_align hcode 122)
    have hblkHd := hblkHd0.trans hblkU
    have hs1pc : s1.pc = base + 0x1e8#64 := by rw [hs1pcU, hs0pc, BitVec.add_assoc]; rfl
    have hs1m : MemEqOutside [] s s1 := fun a _ => (hs1mU a).trans (hs0m a)
    have hs1pr : RegsPreserved [.x5, .x6, .x7, .x13, .x14, .x29] s s1 := hs0pr.trans hs1prU (by decide) (by decide)
    have hs0_19 : s0.getReg .x19 = s.getReg .x19 := hs0pr .x19 (by simp)
    have hs0_10 : s0.getReg .x10 = s.getReg .x10 := hs0pr .x10 (by simp)
    have hs0_22 : s0.getReg .x22 = s.getReg .x22 := hs0pr .x22 (by simp)
    have hk_eq : BitVec.ofNat 64 l0 - BitVec.ofNat 64 i + (0xffffffffffffffff#64 : Word) = BitVec.ofNat 64 k := by
      rw [bv_ofNat_sub (by omega) (by omega), show (0xffffffffffffffff#64 : Word) = -BitVec.ofNat 64 1 from rfl,
        ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) (by omega)]
      congr 1; omega
    have hs1_13 : s1.getReg .x13 = BitVec.ofNat 64 k := by
      rw [hU13, hs0_13, h20, h12]; exact hk_eq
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
      rw [hU5, hs0_13, hs0_19, hs0_10, h19, h20, h12, h10, hk_eq, hk_sh13, hs_sh3, Nat.sub_zero,
        show (512#64 : Word) = BitVec.ofNat 64 512 from rfl, BitVec.add_assoc, bv_ofNat_add, BitVec.add_assoc, bv_ofNat_add]
      apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
    have hs1_6 : 0 < k → s1.getReg .x6 = dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * (rem_s - 0)) - BitVec.ofNat 64 (8 * (w - 2)) := by
      intro hk0
      rw [hU6, hs0_13, hs0_19, hs0_10, hs0_22, h19, h20, h12, h10, h22, hk_eq, hk_sh13, hs_sh3, hb_sh3, Nat.sub_zero,
        show (512#64 : Word) = BitVec.ofNat 64 512 from rfl,
        show (18446744073709543424#64 : Word) = -BitVec.ofNat 64 8192 from rfl, ← BitVec.sub_eq_add_neg,
        BitVec.add_assoc, bv_ofNat_add, BitVec.add_assoc, bv_ofNat_add, add_sub_assoc, bv_ofNat_sub (by omega) (by omega)]
      apply congrArg (· - BitVec.ofNat 64 (8 * (w - 2))); apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
    have hs1_14 : s1.getReg .x14 = BitVec.ofNat 64 0 := by
      rw [hU14]
    -- 2. uwm_L_d_loop (`144..163`)
    have hr_seg : r < dpExactSeg w (w - 2) k rem_c rem_s 0 w := by rw [segExact_full]; exact hr
    obtain ⟨stD, cycD, s2, hstD, hcycD, hs2pc, hs2pr, hs2m, hd_w, hd_s, hnc1, hr2, hs2_14, hs2_11, hs2_25⟩ :=
      uwm_L_d_loop hcode w V k rem_c rem_s hw2 hw54 hV (by omega) hc1 hsV hbaseLo hbaseHi hbase8
        w 0 r (Nat.zero_add w) hr_seg s1 hs1pc
        (hdp.of_memEqOutside hs1m le_rfl (by omega) (by omega) (by simp))
        ((hs1pr .x22 (by simp)).trans h22) hs1_13 ((hs1pr .x11 (by simp)).trans h11) hs1_14
        ((hs1pr .x25 (by simp)).trans h25) hs1_5 hs1_6
    set res := unrankExactFind w (w - 2) k rem_c rem_s r 0
    set nc := if res.1 = w - 2 then rem_c - 1 else rem_c
    have hpr_s_2 : RegsPreserved uwmLClob s s2 := (hs1pr.sgWeaken (by decide)).sgComp (hs2pr.sgWeaken (by decide))
    have hm_s_2 : MemEqOutside [] s s2 := hs1m.trans hs2m
    have hs2_10 : s2.getReg .x10 = BitVec.ofNat 64 rem_s := (hs2pr .x10 (by simp [uwmLDClob])).trans ((hs1pr .x10 (by simp)).trans h10)
    have hs2_12 : s2.getReg .x12 = BitVec.ofNat 64 i := (hs2pr .x12 (by simp [uwmLDClob])).trans ((hs1pr .x12 (by simp)).trans h12)
    have hs2_20 : s2.getReg .x20 = BitVec.ofNat 64 l0 := (hpr_s_2 .x20 (by simp [uwmLClob])).trans h20
    have hs2_27 : s2.getReg .x27 = ADDR_WOTS_DIGS := (hpr_s_2 .x27 (by simp [uwmLClob])).trans h27
    -- 3. uwmLPick (`164..169`)
    have hi_sh3 : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
    have haddr_nat : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1260 + 8 * i := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_WOTS_DIGS]; omega
    have hblkPk := symRun_reloc uwmLPickSym uwmIndepLPick (CodeAt.sub hcode 142 6 (by decide)) s2 hs2pc
      (by dsimp only [Result.obligs, Oblig.all, uwmLPickSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [sh_3, hs2_12, hs2_27, hi_sh3, BitVec.add_zero]
          exact accessValid_of_align8 (by rw [haddr_nat]; omega) (by rw [haddr_nat]; omega))
    set s3 := uwmLPickSym.res.st.toState s2 (uwmLPickSym.res.pc.eval s2 + ((base + 0x238#64) - 0x1000#64))
    have hs3pr2 : RegsPreserved [.x10, .x12, .x29] s2 s3 := regsPreserved_of_sym uwmPresLPick s2 _
    have hs3pr : RegsPreserved uwmLClob s s3 := hpr_s_2.sgComp (hs3pr2.sgWeaken (by decide))
    have hs3m2 : MemEqOutside [(0x1260 + 8 * i, 0x1260 + 8 * i + 8)] s2 s3 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [uwmLPickSym.res] at hkv
      simp only [List.mem_singleton] at hkv; subst hkv
      dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_3, hs2_12, hs2_27, hi_sh3, BitVec.add_zero]
      intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> (rw [haddr_nat] at h; omega)
    have hs3_get : s3.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 res.1 := by
      rw [SymState.toState_getMem]; dsimp only [uwmLPickSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_3, hs2_12, hs2_27, hi_sh3, BitVec.add_zero])]
      dsimp only [E.eval]; exact hs2_14
    have h12_next : s2.getReg .x12 + 1#64 = BitVec.ofNat 64 (i + 1) := by
      rw [hs2_12, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    have hult_loop : BitVec.ult (s2.getReg .x12 + 1#64) (s2.getReg .x20) = true ↔ i + 1 < l0 := by
      rw [bv_ult_iff, h12_next, hs2_20, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    cases k with
    | zero =>
      have hs3pc : s3.pc = base + 0x250#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmLPickSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; exact Bool.eq_false_iff.mpr (mt hult_loop.mp (by omega)))]
        dsimp only [E.eval]; exact bv_reloc_off base 0x238#64 0x1018#64 0x250#64 (by decide)
      have hm_zero : MemEqOutside [(0x1260 + 8 * i, 0x1260 + 8 * l0)] s s3 :=
        (sgMemEq_nil_weaken hm_s_2).trans (hs3m2.sgWeaken (by
          intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩))
      refine ⟨_, _, s3, (hblkHd.trans hstD).trans hblkPk,
        by dsimp only [uwmLHdSym.res, uwmLPickSym.res]; omega, hs3pc, hs3pr, hm_zero, ?_⟩
      intro j hj; have hj0 : j = 0 := by omega
      subst hj0; simpa [unrankExact, res] using hs3_get
    | succ k' =>
      have hs3pc : s3.pc = base + 0x1e0#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmLPickSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; exact hult_loop.mpr (by omega))]
        dsimp only [E.eval]; exact bv_reloc_off base 0x238#64 0xfa8#64 0x1e0#64 (by decide)
      have hs3_dp : Dp0TableAt s3 dpBase 11 w V :=
        (hdp.of_memEqOutside hm_s_2 le_rfl (by omega) (by omega) (by simp)).of_memEqOutside hs3m2 le_rfl (by omega) (by omega)
          (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; right; omega)
      have hs3_10 : s3.getReg .x10 = BitVec.ofNat 64 (rem_s - res.1) := by
        rw [SymState.toState_getReg]; dsimp only [uwmLPickSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hs2_10, hs2_14, bv_ofNat_sub hd_s (by omega)]
      have hs3_12 : s3.getReg .x12 = BitVec.ofNat 64 (i + 1) := by
        rw [SymState.toState_getReg]; dsimp only [uwmLPickSym.res, RegFile.get, E.eval, BinOp.eval]; exact h12_next
      obtain ⟨stR, cycR, t, hstR, hcycR, htpc, htpr, htm, htget⟩ :=
        ih (i + 1) (rem_s - res.1) nc res.2 (by omega) (by omega) (by omega) hnc1 hr2 s3 hs3pc hs3_dp
          ((hs3pr .x19 (by simp [uwmLClob])).trans h19) ((hs3pr .x20 (by simp [uwmLClob])).trans h20)
          ((hs3pr .x22 (by simp [uwmLClob])).trans h22) ((hs3pr .x27 (by simp [uwmLClob])).trans h27)
          hs3_10 ((hs3pr2 .x11 (by simp)).trans hs2_11) hs3_12 ((hs3pr2 .x25 (by simp)).trans hs2_25)
      have hm_all : MemEqOutside [(0x1260 + 8 * i, 0x1260 + 8 * l0)] s t := by
        have h1 : MemEqOutside [(0x1260 + 8 * i, 0x1260 + 8 * l0)] s s3 :=
          (sgMemEq_nil_weaken hm_s_2).trans (hs3m2.sgWeaken (by
            intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
            exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩))
        have h2 : MemEqOutside [(0x1260 + 8 * i, 0x1260 + 8 * l0)] s3 t :=
          htm.sgWeaken (by
            intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
            exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩)
        exact h1.trans h2
      refine ⟨_, _, t, ((hblkHd.trans hstD).trans hblkPk).trans hstR,
        by dsimp only [uwmLHdSym.res, uwmLPickSym.res]; omega, htpc, hs3pr.sgComp htpr, hm_all, ?_⟩
      intro j hj
      cases j with
      | zero =>
        have hpres := htm _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [haddr_nat]; omega)
        simpa [unrankExact, res] using hpres.trans hs3_get
      | succ j' =>
        simpa [unrankExact, res, nc, show i + (j' + 1) = (i + 1) + j' by omega] using htget j' (by omega)


end ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankL
