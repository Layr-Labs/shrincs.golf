import ShrincsGolfCandidate.M167_2832.Machine.SgWotsSplitBsearch

/-!
# `M167_2832` WOTS+C MitM Split Phase (`SgWotsUnrankSplit.lean`)

Proves polymorphic linear scan (`uwm_sb_loop`, insns `86..123`, used for `ly ∈ {2, 3}`)
and combined metadata dispatch & MitM split phase (`uwm_split_spec`, insns `14..123`)
calling `uwm_bsearch_phase` for `ly ∈ {0, 1}` and `uwm_sb_loop` for `ly ∈ {2, 3}`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankSplit

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsSplitBsearch

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Section 1: Basic Blocks for Meta Dispatch & Linear Scan (`14..26`, `73..123`) -/

private def uwmMeta   : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 14).take 13
private def uwmSbInit : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 73).take 13
private def uwmSbP0   : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 86).take 8
private def uwmSbC0a  : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 94).take 1
private def uwmSbC0b  : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 95).take 1
private def uwmSbSub0 : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 96).take 4
private def uwmSbP1   : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 100).take 5
private def uwmSbC1a  : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 105).take 1
private def uwmSbC1b  : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 106).take 1
private def uwmSbSub1 : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 107).take 10
private def uwmSbHit0 : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 117).take 2
private def uwmSbHit1 : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 119).take 5
private def uwmSbHitC : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 121).take 3

shrincs_block uwmMetaSym   := symRun {} uwmMeta   0x1000#64 18
shrincs_block uwmSbInitSym := symRun {} uwmSbInit 0x1000#64 18
shrincs_block uwmSbP0Sym   := symRun {} uwmSbP0   0x1000#64 14
shrincs_block uwmSbC0aSym  := symRun {} uwmSbC0a  0x1000#64 4
shrincs_block uwmSbC0bSym  := symRun {} uwmSbC0b  0x1000#64 4
shrincs_block uwmSbSub0Sym := symRun {} uwmSbSub0 0x1000#64 8
shrincs_block uwmSbP1Sym   := symRun {} uwmSbP1   0x1000#64 10
shrincs_block uwmSbC1aSym  := symRun {} uwmSbC1a  0x1000#64 4
shrincs_block uwmSbC1bSym  := symRun {} uwmSbC1b  0x1000#64 4
shrincs_block uwmSbSub1Sym := symRun {} uwmSbSub1 0x1000#64 14
shrincs_block uwmSbHit0Sym := symRun {} uwmSbHit0 0x1000#64 6
shrincs_block uwmSbHit1Sym := symRun {} uwmSbHit1 0x1000#64 10
shrincs_block uwmSbHitCSym := symRun {} uwmSbHitC 0x1000#64 6

private theorem uwmIndepMeta   : allPcIndep uwmMeta   = true := rfl
private theorem uwmIndepSbInit : allPcIndep uwmSbInit = true := rfl
private theorem uwmIndepSbP0   : allPcIndep uwmSbP0   = true := rfl
private theorem uwmIndepSbC0a  : allPcIndep uwmSbC0a  = true := rfl
private theorem uwmIndepSbC0b  : allPcIndep uwmSbC0b  = true := rfl
private theorem uwmIndepSbSub0 : allPcIndep uwmSbSub0 = true := rfl
private theorem uwmIndepSbP1   : allPcIndep uwmSbP1   = true := rfl
private theorem uwmIndepSbC1a  : allPcIndep uwmSbC1a  = true := rfl
private theorem uwmIndepSbC1b  : allPcIndep uwmSbC1b  = true := rfl
private theorem uwmIndepSbSub1 : allPcIndep uwmSbSub1 = true := rfl
private theorem uwmIndepSbHit0 : allPcIndep uwmSbHit0 = true := rfl
private theorem uwmIndepSbHit1 : allPcIndep uwmSbHit1 = true := rfl
private theorem uwmIndepSbHitC : allPcIndep uwmSbHitC = true := rfl

def uwmMetaClob : List Reg := [.x5, .x6, .x8, .x9, .x18, .x19, .x20, .x21, .x22]
private def uwmSbClob   : List Reg := [.x5, .x6, .x7, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23, .x28, .x29]

private theorem uwmPresMeta   : regFilePreserved uwmMetaClob uwmMetaSym.res.st.regs = true := rfl
private theorem uwmPresSbInit : regFilePreserved [.x5, .x6, .x7, .x13, .x23, .x28, .x29] uwmSbInitSym.res.st.regs = true := rfl
private theorem uwmPresSbP0   : regFilePreserved [.x13, .x14, .x15, .x16, .x17] uwmSbP0Sym.res.st.regs = true := rfl
private theorem uwmPresSbC0a  : regFilePreserved [] uwmSbC0aSym.res.st.regs = true := rfl
private theorem uwmPresSbC0b  : regFilePreserved [] uwmSbC0bSym.res.st.regs = true := rfl
private theorem uwmPresSbSub0 : regFilePreserved [.x11, .x12, .x29] uwmSbSub0Sym.res.st.regs = true := rfl
private theorem uwmPresSbP1   : regFilePreserved [.x13, .x16, .x17] uwmSbP1Sym.res.st.regs = true := rfl
private theorem uwmPresSbC1a  : regFilePreserved [] uwmSbC1aSym.res.st.regs = true := rfl
private theorem uwmPresSbC1b  : regFilePreserved [] uwmSbC1bSym.res.st.regs = true := rfl
private theorem uwmPresSbSub1 : regFilePreserved uwmSbClob uwmSbSub1Sym.res.st.regs = true := rfl
private theorem uwmPresSbHit0 : regFilePreserved [.x24] uwmSbHit0Sym.res.st.regs = true := rfl
private theorem uwmPresSbHit1 : regFilePreserved [.x10, .x11, .x12, .x15, .x24] uwmSbHit1Sym.res.st.regs = true := rfl
private theorem uwmPresSbHitC : regFilePreserved [.x10, .x11, .x12] uwmSbHitCSym.res.st.regs = true := rfl

private theorem uwmMemMeta   : uwmMetaSym.res.st.mem   = [] := rfl
private theorem uwmMemSbInit : uwmSbInitSym.res.st.mem = [] := rfl
private theorem uwmMemSbP0   : uwmSbP0Sym.res.st.mem   = [] := rfl
private theorem uwmMemSbC0a  : uwmSbC0aSym.res.st.mem  = [] := rfl
private theorem uwmMemSbC0b  : uwmSbC0bSym.res.st.mem  = [] := rfl
private theorem uwmMemSbSub0 : uwmSbSub0Sym.res.st.mem = [] := rfl
private theorem uwmMemSbP1   : uwmSbP1Sym.res.st.mem   = [] := rfl
private theorem uwmMemSbC1a  : uwmSbC1aSym.res.st.mem  = [] := rfl
private theorem uwmMemSbC1b  : uwmSbC1bSym.res.st.mem  = [] := rfl
private theorem uwmMemSbSub1 : uwmSbSub1Sym.res.st.mem = [] := rfl
private theorem uwmMemSbHit0 : uwmSbHit0Sym.res.st.mem = [] := rfl
private theorem uwmMemSbHit1 : uwmSbHit1Sym.res.st.mem = [] := rfl
private theorem uwmMemSbHitC : uwmSbHitCSym.res.st.mem = [] := rfl

/-! ### Section 4: Polymorphic Linear Scan Loop (`uwm_sb_loop`, insns `86..123`) -/

private theorem uwm_sb_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm)
    (ly w b l0 l1 V rank : Nat) (dpBase : Word)
    (hw : w = htW ly) (hb : b = w - 2) (hl0 : l0 = htHalfL0 ly) (hl1 : l1 = htHalfL1 ly) (hV : V = htV ly)
    (hw2 : 2 ≤ w) (hw54 : w ≤ 54) (hl0_ge : 1 ≤ l0) (hl0_le : l0 ≤ 11) (hl1_ge : 1 ≤ l1) (hl1_le : l1 ≤ 11)
    (hV_le : V ≤ 500) (hdpLo : 0x10000 ≤ dpBase.toNat) (hdpHi : dpBase.toNat ≤ 0x28000) (hdp8 : dpBase.toNat % 8 = 0)
    (hr128 : rank < 2 ^ 128) (htotV : rank < mitmPref w b l0 l1 V (V + 1)) :
    ∀ (rem s0 cur : Nat), s0 + rem = V + 1 → 0 < rem →
    mitmPref w b l0 l1 V s0 + cur = rank →
    ∀ (s : MachineState),
      s.pc = base + 0x158#64 →
      Dp0TableAt s dpBase 11 w V →
      s.getReg .x20 = BitVec.ofNat 64 l0 →
      s.getReg .x21 = BitVec.ofNat 64 l1 →
      s.getReg .x23 = BitVec.ofNat 64 s0 →
      s.getReg .x11 = BitVec.ofNat 64 cur →
      s.getReg .x12 = BitVec.ofNat 64 (cur / 2 ^ 64) →
      s.getReg .x5 = dpBase + BitVec.ofNat 64 (8192 * l0 + 512 + 8 * s0) →
      s.getReg .x6 = dpBase + BitVec.ofNat 64 (8192 * (l0 - 1) + 512 + 8 * s0) - BitVec.ofNat 64 (8 * b) →
      s.getReg .x7 = dpBase + BitVec.ofNat 64 (8192 * l1 + 512 + 8 * (V - s0)) →
      s.getReg .x28 = dpBase + BitVec.ofNat 64 (8192 * (l1 - 1) + 512 + 8 * (V - s0)) - BitVec.ofNat 64 (8 * b) →
      ∃ st cyc t,
        Steps image s st cyc t ∧
        cyc ≤ 54 * rem ∧
        t.pc = base + 0x1f0#64 ∧
        RegsPreserved uwmSplitKeepClob s t ∧
        MemEqOutside [] s t ∧
        let sp := mitmSplit ly rank
        t.getReg .x23 = BitVec.ofNat 64 sp.1 ∧
        t.getReg .x24 = BitVec.ofNat 64 sp.2.1 ∧
        t.getReg .x10 = BitVec.ofNat 64 sp.2.2.1 ∧
        t.getReg .x11 = BitVec.ofNat 64 (sp.2.2.1 / 2 ^ 64) ∧
        t.getReg .x12 = BitVec.ofNat 64 sp.2.2.2 := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hb64 : b ≤ 64 := by omega
  have hsp_mk : ∀ (s0 c0 rem0 : Nat), s0 ≤ V → c0 ≤ 1 →
      mitmPref w b l0 l1 V s0 + (if c0 = 0 then 0 else mitmCnt0 w b l0 l1 V s0) + rem0 = rank →
      rem0 < (if c0 = 0 then mitmCnt0 w b l0 l1 V s0 else mitmCnt1 w b l0 l1 V s0) →
      mitmSplit ly rank = (s0, c0, rem0, dpAtMost w b l1 (1 - c0) (V - s0)) := by
    intro s0 c0 rem0 hs0 hc0 hreq hrlt
    subst hw hb hl0 hl1 hV
    exact mitmSplit_from_sb hs0 hc0 hreq hrlt
  intro rem; induction rem with
  | zero => intro _ _ _ h; omega
  | succ r' ih =>
    intro s0 cur hs0r _ hsum s hpc hdp h20 h21 h23 h11 h12 h5 h6 h7 h28
    set s1_idx := V - s0
    have hcur128 : cur < 2 ^ 128 := by omega
    have hcur_hi : cur / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hcur128)
    have ha5_nat : (s.getReg .x5).toNat = dpBase.toNat + (8192 * l0 + 512 + 8 * s0) := by
      rw [h5, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have ha7_nat : (s.getReg .x7).toNat = dpBase.toNat + (8192 * l1 + 512 + 8 * s1_idx) := by
      rw [h7, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have ha6_eq : s.getReg .x6 = dpBase + BitVec.ofNat 64 (8192 * (l0 - 1) + 512 + 8 * s0 - 8 * b) := by
      rw [h6, add_sub_assoc]; congr 1
      have h := bv_ofNat_add (a := 8192 * (l0 - 1) + 512 + 8 * s0 - 8 * b) (b := 8 * b)
      rw [show 8192 * (l0 - 1) + 512 + 8 * s0 - 8 * b + 8 * b = 8192 * (l0 - 1) + 512 + 8 * s0 by omega] at h
      rw [← h]; abel
    have ha6_nat : (s.getReg .x6).toNat = dpBase.toNat + (8192 * (l0 - 1) + 512 + 8 * s0 - 8 * b) := by
      rw [ha6_eq, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have ha28_eq : s.getReg .x28 = dpBase + BitVec.ofNat 64 (8192 * (l1 - 1) + 512 + 8 * s1_idx - 8 * b) := by
      rw [h28, add_sub_assoc]; congr 1
      have h := bv_ofNat_add (a := 8192 * (l1 - 1) + 512 + 8 * s1_idx - 8 * b) (b := 8 * b)
      rw [show 8192 * (l1 - 1) + 512 + 8 * s1_idx - 8 * b + 8 * b = 8192 * (l1 - 1) + 512 + 8 * s1_idx by omega] at h
      rw [← h]; abel
    have ha28_nat : (s.getReg .x28).toNat = dpBase.toNat + (8192 * (l1 - 1) + 512 + 8 * s1_idx - 8 * b) := by
      rw [ha28_eq, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    -- Reads from dpBase
    have hl0_val : s.getMem (s.getReg .x5) = BitVec.ofNat 64 (dpCnt w b l0 0 s0) := by
      rw [h5, hb]; exact (hdp l0 hl0_le).2 s0 (by unfold dp0RowLen; omega)
    have hr0_val : s.getMem (s.getReg .x7) = BitVec.ofNat 64 (dpCnt w b l1 0 s1_idx) := by
      rw [h7, hb]; exact (hdp l1 hl1_le).2 s1_idx (by unfold dp0RowLen; omega)
    have hr1_raw : s.getMem (s.getReg .x28) =
        if b ≤ s1_idx then BitVec.ofNat 64 (dpCnt w b (l1 - 1) 0 (s1_idx - b)) else 0#64 := by
      rw [h28, hb]; exact (hdp (l1 - 1) (by omega)).read_sub (by unfold dp0RowLen; omega) (by omega)
    have hl1_raw : s.getMem (s.getReg .x6) =
        if b ≤ s0 then BitVec.ofNat 64 (dpCnt w b (l0 - 1) 0 (s0 - b)) else 0#64 := by
      rw [h6, hb]; exact (hdp (l0 - 1) (by omega)).read_sub (by unfold dp0RowLen; omega) (by omega)
    have hr1_mul : s.getMem (s.getReg .x28) * s.getReg .x21 = BitVec.ofNat 64 (dpCnt w b l1 1 s1_idx) := by
      rw [hr1_raw, h21, dpCnt_one_eq w b (by omega) l1 s1_idx]
      split_ifs with hb_le
      · apply BitVec.eq_of_toNat_eq
        have hlt1 : dpCnt w b (l1 - 1) 0 (s1_idx - b) < 2 ^ 63 := by
          rw [hb]; exact dpCnt_zero_lt_pow63 hw2 hw54 (by omega)
        have hlt2 : l1 * dpCnt w b (l1 - 1) 0 (s1_idx - b) < 2 ^ 63 := by
          have h := dpCnt_one_lt_pow63 (w := w) (k := l1) (s := s1_idx) hw2 hw54 hl1_le
          rwa [← hb, dpCnt_one_eq w b (by omega) l1 s1_idx, if_pos hb_le] at h
        rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
          bv_ofNat_toNat_of_lt (by omega), Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
      · simp
    have hr01_val : s.getMem (s.getReg .x7) + s.getMem (s.getReg .x28) * s.getReg .x21 =
        BitVec.ofNat 64 (dpAtMost w b l1 1 s1_idx) := by rw [hr0_val, hr1_mul, bv_ofNat_add]; rfl
    have hl1_mul : s.getMem (s.getReg .x6) * s.getReg .x20 = BitVec.ofNat 64 (dpCnt w b l0 1 s0) := by
      rw [hl1_raw, h20, dpCnt_one_eq w b (by omega) l0 s0]
      split_ifs with hb_le
      · apply BitVec.eq_of_toNat_eq
        have hlt1 : dpCnt w b (l0 - 1) 0 (s0 - b) < 2 ^ 63 := by
          rw [hb]; exact dpCnt_zero_lt_pow63 hw2 hw54 (by omega)
        have hlt2 : l0 * dpCnt w b (l0 - 1) 0 (s0 - b) < 2 ^ 63 := by
          have h := dpCnt_one_lt_pow63 (w := w) (k := l0) (s := s0) hw2 hw54 hl0_le
          rwa [← hb, dpCnt_one_eq w b (by omega) l0 s0, if_pos hb_le] at h
        rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
          bv_ofNat_toNat_of_lt (by omega), Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
      · simp
    set cnt0 := mitmCnt0 w b l0 l1 V s0
    set cnt1 := mitmCnt1 w b l0 l1 V s0
    have hl0_64 : dpCnt w b l0 0 s0 < 2 ^ 64 := lt_trans (by rw [hb]; exact dpCnt_zero_lt_pow63 hw2 hw54 hl0_le) (by decide)
    have hr01_64 : dpAtMost w b l1 1 s1_idx < 2 ^ 64 := lt_trans (by rw [hb]; exact dpAtMost_lt_pow63 hw2 hw54 hl1_le) (by decide)
    have hl1_64 : dpCnt w b l0 1 s0 < 2 ^ 64 := lt_trans (by rw [hb]; exact dpCnt_one_lt_pow63 hw2 hw54 hl0_le) (by decide)
    have hr0_64 : dpCnt w b l1 0 s1_idx < 2 ^ 64 := lt_trans (by rw [hb]; exact dpCnt_zero_lt_pow63 hw2 hw54 hl1_le) (by decide)
    have hcnt0_128 : cnt0 < 2 ^ 128 := by
      have : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
      rw [this]; exact Nat.mul_lt_mul_of_lt_of_lt hl0_64 hr01_64
    have hcnt1_128 : cnt1 < 2 ^ 128 := by
      have : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
      rw [this]; exact Nat.mul_lt_mul_of_lt_of_lt hl1_64 hr0_64
    have hcnt0_hi : cnt0 / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hcnt0_128)
    have hcnt1_hi : cnt1 / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hcnt1_128)
    -- P0: 86..93
    have hblkP0 := symRun_reloc uwmSbP0Sym uwmIndepSbP0 (CodeAt.sub hcode 86 8 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, uwmSbP0Sym.res, Oblig.holds, Addr.eval, E.eval]
          refine ⟨?_, ?_, ?_⟩
          · rw [BitVec.add_zero]; exact accessValid_of_align8 (by omega) (by omega)
          · rw [BitVec.add_zero]; exact accessValid_of_align8 (by omega) (by omega)
          · rw [BitVec.add_zero]; exact accessValid_of_align8 (by omega) (by omega))
    set s1 := uwmSbP0Sym.res.st.toState s (uwmSbP0Sym.res.pc.eval s + ((base + 0x158#64) - 0x1000#64))
    have hs1_mem : MemEqOutside [] s s1 := memEqOutside_of_sym_empty uwmMemSbP0 s _
    have hs1_pres : RegsPreserved [.x13, .x14, .x15, .x16, .x17] s s1 := regsPreserved_of_sym uwmPresSbP0 s _
    have hs1_14 : s1.getReg .x14 = BitVec.ofNat 64 (dpCnt w b l1 0 s1_idx) := by
      rw [SymState.toState_getReg]; dsimp only [uwmSbP0Sym.res, RegFile.get, E.eval, Addr.eval]
      exact hr0_val
    have hs1_15 : s1.getReg .x15 = BitVec.ofNat 64 (dpAtMost w b l1 1 s1_idx) := by
      rw [SymState.toState_getReg]; dsimp only [uwmSbP0Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
      exact hr01_val
    have hs1_16 : s1.getReg .x16 = BitVec.ofNat 64 cnt0 := by
      rw [SymState.toState_getReg]; dsimp only [uwmSbP0Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
      rw [hl0_val, hr01_val]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt hl0_64, bv_ofNat_toNat_of_lt hr01_64, BitVec.toNat_ofNat]; rfl
    have hs1_17 : s1.getReg .x17 = BitVec.ofNat 64 (cnt0 / 2 ^ 64) := by
      rw [SymState.toState_getReg]; dsimp only [uwmSbP0Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
      rw [hl0_val, hr01_val]
      apply BitVec.eq_of_toNat_eq
      rw [sg_mulhu_toNat, bv_ofNat_toNat_of_lt hl0_64, bv_ofNat_toNat_of_lt hr01_64, bv_ofNat_toNat_of_lt hcnt0_hi]; rfl
    have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 cur := (hs1_pres .x11 (by simp)).trans h11
    have hs1_12 : s1.getReg .x12 = BitVec.ofNat 64 (cur / 2 ^ 64) := (hs1_pres .x12 (by simp)).trans h12
    -- Dispatch hit0 vs sub0
    have hhit0_finish : ∀ (sH : MachineState), cur < cnt0 → sH.pc = base + 0x1d4#64 →
        RegsPreserved uwmSplitKeepClob s sH → MemEqOutside [] s sH →
        sH.getReg .x23 = BitVec.ofNat 64 s0 → sH.getReg .x11 = BitVec.ofNat 64 cur →
        sH.getReg .x12 = BitVec.ofNat 64 (cur / 2 ^ 64) → sH.getReg .x15 = BitVec.ofNat 64 (dpAtMost w b l1 1 s1_idx) →
        ∃ t, Steps image sH 5 5 t ∧ t.pc = base + 0x1f0#64 ∧
          RegsPreserved uwmSplitKeepClob s t ∧ MemEqOutside [] s t ∧
          t.getReg .x23 = BitVec.ofNat 64 (mitmSplit ly rank).1 ∧
          t.getReg .x24 = BitVec.ofNat 64 (mitmSplit ly rank).2.1 ∧
          t.getReg .x10 = BitVec.ofNat 64 (mitmSplit ly rank).2.2.1 ∧
          t.getReg .x11 = BitVec.ofNat 64 ((mitmSplit ly rank).2.2.1 / 2 ^ 64) ∧
          t.getReg .x12 = BitVec.ofNat 64 (mitmSplit ly rank).2.2.2 := by
      intro sH hlt0 hHpc hHpr hHm hH23 hH11 hH12 hH15
      have hsp := hsp_mk s0 0 cur (by omega) (by decide) (by simpa using hsum) hlt0
      have hblk0 := symRun_reloc uwmSbHit0Sym uwmIndepSbHit0 (CodeAt.sub hcode 117 2 (by decide)) sH hHpc (by trivial)
      set sM := uwmSbHit0Sym.res.st.toState sH (uwmSbHit0Sym.res.pc.eval sH + ((base + 0x1d4#64) - 0x1000#64))
      have hsMpc : sM.pc = base + 0x1e4#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmSbHit0Sym.res, E.eval]
        exact bv_reloc_off base 0x1d4#64 0x1010#64 0x1e4#64 (by decide)
      have hpr0 : RegsPreserved [.x24] sH sM := regsPreserved_of_sym uwmPresSbHit0 sH _
      have hm0 : MemEqOutside [] sH sM := memEqOutside_of_sym_empty uwmMemSbHit0 sH _
      have hblkC := symRun_reloc uwmSbHitCSym uwmIndepSbHitC (CodeAt.sub hcode 121 3 (by decide)) sM hsMpc (by trivial)
      set t := uwmSbHitCSym.res.st.toState sM (uwmSbHitCSym.res.pc.eval sM + ((base + 0x1e4#64) - 0x1000#64))
      have htpc : t.pc = base + 0x1f0#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmSbHitCSym.res, E.eval]
        exact bv_reloc_off base 0x1e4#64 0x100c#64 0x1f0#64 (by decide)
      have hprC : RegsPreserved [.x10, .x11, .x12] sM t := regsPreserved_of_sym uwmPresSbHitC sM _
      refine ⟨t, hblk0.trans hblkC, htpc,
        (hHpr.sgComp (hpr0.sgWeaken (by decide))).sgComp (hprC.sgWeaken (by decide)),
        (hHm.trans hm0).trans (memEqOutside_of_sym_empty uwmMemSbHitC sM _), ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsp]; exact (hprC .x23 (by simp)).trans ((hpr0 .x23 (by simp)).trans hH23)
      · rw [hsp]; exact (hprC .x24 (by simp)).trans (by rw [SymState.toState_getReg]; rfl)
      · rw [hsp]; rw [SymState.toState_getReg]; dsimp only [uwmSbHitCSym.res, RegFile.get, E.eval]
        exact (hpr0 .x11 (by simp)).trans hH11
      · rw [hsp]; rw [SymState.toState_getReg]; dsimp only [uwmSbHitCSym.res, RegFile.get, E.eval]
        exact (hpr0 .x12 (by simp)).trans hH12
      · rw [hsp]; rw [SymState.toState_getReg]; dsimp only [uwmSbHitCSym.res, RegFile.get, E.eval]
        exact (hpr0 .x15 (by simp)).trans hH15
    -- Evaluate 128-bit comparison cur < cnt0
    have hhi0_ult : BitVec.ult (s.getReg .x12) (s1.getReg .x17) = true ↔ cur / 2 ^ 64 < cnt0 / 2 ^ 64 := by
      rw [bv_ult_iff, h12, hs1_17, bv_ofNat_toNat_of_lt hcur_hi, bv_ofNat_toNat_of_lt hcnt0_hi]
    have hhi0_eq : (s.getReg .x12 == s1.getReg .x17) = true ↔ cur / 2 ^ 64 = cnt0 / 2 ^ 64 := by
      rw [beq_iff_eq, h12, hs1_17]
      constructor
      · intro heq; have := congrArg BitVec.toNat heq; rwa [bv_ofNat_toNat_of_lt hcur_hi, bv_ofNat_toNat_of_lt hcnt0_hi] at this
      · intro heq; rw [heq]
    have hlo0_ult : BitVec.ult (s.getReg .x11) (s1.getReg .x16) = true ↔ cur % 2 ^ 64 < cnt0 % 2 ^ 64 := by
      rw [bv_ult_iff, h11, hs1_16, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    by_cases hlt0 : cur < cnt0
    · rcases (u128_lt_hi_lo hcur128 hcnt0_128).mp hlt0 with hlt_hi | ⟨heq_hi, hlt_lo⟩
      · have hs1_pc : s1.pc = base + 0x1d4#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmSbP0Sym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval, Addr.eval]
                                  change BitVec.ult (s.getReg .x12) (s1.getReg .x17) = true; exact hhi0_ult.mpr hlt_hi)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x158#64 0x107c#64 0x1d4#64 (by decide)
        obtain ⟨t, hstH, htpc, htpr, htm, h23t, h24t, h10t, h11t, h12t⟩ :=
          hhit0_finish s1 hlt0 hs1_pc (hs1_pres.sgWeaken (by decide)) hs1_mem
            ((hs1_pres .x23 (by simp)).trans h23) hs1_11 hs1_12 hs1_15
        exact ⟨_, _, t, hblkP0.trans hstH, by dsimp only [uwmSbP0Sym.res]; omega, htpc, htpr, htm, h23t, h24t, h10t, h11t, h12t⟩
      · have hs1_pc : s1.pc = base + 0x178#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmSbP0Sym.res]
          rw [sgEval_ite_false (Bool.eq_false_iff.mpr (by dsimp only [CmpOp.eval, E.eval, BinOp.eval, Addr.eval]
                                                          change BitVec.ult (s.getReg .x12) (s1.getReg .x17) ≠ true
                                                          exact mt hhi0_ult.mp (by omega)))]
          dsimp only [E.eval]; exact bv_reloc_off base 0x158#64 0x1020#64 0x178#64 (by decide)
        have hblkC0a := symRun_reloc uwmSbC0aSym uwmIndepSbC0a (CodeAt.sub hcode 94 1 (by decide)) s1 hs1_pc (by trivial)
        set s2 := uwmSbC0aSym.res.st.toState s1 (uwmSbC0aSym.res.pc.eval s1 + ((base + 0x178#64) - 0x1000#64))
        have hs2_pc : s2.pc = base + 0x17c#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmSbC0aSym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs1_12, bne_eq_false_iff_eq]
                                   exact beq_iff_eq.mp (by rw [← h12]; exact hhi0_eq.mpr heq_hi))]
          dsimp only [E.eval]; exact bv_reloc_off base 0x178#64 0x1004#64 0x17c#64 (by decide)
        have hblkC0b := symRun_reloc uwmSbC0bSym uwmIndepSbC0b (CodeAt.sub hcode 95 1 (by decide)) s2 hs2_pc (by trivial)
        set s3 := uwmSbC0bSym.res.st.toState s2 (uwmSbC0bSym.res.pc.eval s2 + ((base + 0x17c#64) - 0x1000#64))
        have hs2_pr : RegsPreserved [] s1 s2 := regsPreserved_of_sym uwmPresSbC0a s1 _
        have hs3_pr : RegsPreserved [] s2 s3 := regsPreserved_of_sym uwmPresSbC0b s2 _
        have hs3_pc : s3.pc = base + 0x1d4#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmSbC0bSym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs2_pr .x11 (by simp), hs2_pr .x16 (by simp), hs1_11, ← h11]
                                  exact hlo0_ult.mpr hlt_lo)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x17c#64 0x1058#64 0x1d4#64 (by decide)
        have hs3_pr_all : RegsPreserved uwmSplitKeepClob s s3 :=
          ((hs1_pres.sgWeaken (by decide)).sgComp (hs2_pr.sgWeaken (by simp))).sgComp (hs3_pr.sgWeaken (by simp))
        have hs3_m : MemEqOutside [] s s3 :=
          (hs1_mem.trans (memEqOutside_of_sym_empty uwmMemSbC0a s1 _)).trans (memEqOutside_of_sym_empty uwmMemSbC0b s2 _)
        obtain ⟨t, hstH, htpc, htpr, htm, h23t, h24t, h10t, h11t, h12t⟩ :=
          hhit0_finish s3 hlt0 hs3_pc hs3_pr_all hs3_m
            ((hs3_pr .x23 (by simp)).trans ((hs2_pr .x23 (by simp)).trans ((hs1_pres .x23 (by simp)).trans h23)))
            ((hs3_pr .x11 (by simp)).trans ((hs2_pr .x11 (by simp)).trans hs1_11))
            ((hs3_pr .x12 (by simp)).trans ((hs2_pr .x12 (by simp)).trans hs1_12))
            ((hs3_pr .x15 (by simp)).trans ((hs2_pr .x15 (by simp)).trans hs1_15))
        exact ⟨_, _, t, ((hblkP0.trans hblkC0a).trans hblkC0b).trans hstH,
          by dsimp only [uwmSbP0Sym.res, uwmSbC0aSym.res, uwmSbC0bSym.res]; omega, htpc, htpr, htm, h23t, h24t, h10t, h11t, h12t⟩
    · -- cur ≥ cnt0: reach uwm_sb_sub0 (base + 0x180)
      have hto_sub0 : ∃ stC cycC sA, Steps image s1 stC cycC sA ∧ cycC ≤ 2 ∧ sA.pc = base + 0x180#64 ∧
          RegsPreserved [] s1 sA ∧ MemEqOutside [] s1 sA := by
        have hnot_hi : ¬ cur / 2 ^ 64 < cnt0 / 2 ^ 64 := fun h => hlt0 ((u128_lt_hi_lo hcur128 hcnt0_128).mpr (Or.inl h))
        have hs1_pc : s1.pc = base + 0x178#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmSbP0Sym.res]
          rw [sgEval_ite_false (Bool.eq_false_iff.mpr (by dsimp only [CmpOp.eval, E.eval, BinOp.eval, Addr.eval]
                                                          change BitVec.ult (s.getReg .x12) (s1.getReg .x17) ≠ true
                                                          exact mt hhi0_ult.mp hnot_hi))]
          dsimp only [E.eval]; exact bv_reloc_off base 0x158#64 0x1020#64 0x178#64 (by decide)
        have hblkC0a := symRun_reloc uwmSbC0aSym uwmIndepSbC0a (CodeAt.sub hcode 94 1 (by decide)) s1 hs1_pc (by trivial)
        set s2 := uwmSbC0aSym.res.st.toState s1 (uwmSbC0aSym.res.pc.eval s1 + ((base + 0x178#64) - 0x1000#64))
        have hs2_pr : RegsPreserved [] s1 s2 := regsPreserved_of_sym uwmPresSbC0a s1 _
        have hs2_m : MemEqOutside [] s1 s2 := memEqOutside_of_sym_empty uwmMemSbC0a s1 _
        by_cases heq_hi : cur / 2 ^ 64 = cnt0 / 2 ^ 64
        · have hnot_lo : ¬ cur % 2 ^ 64 < cnt0 % 2 ^ 64 := fun h => hlt0 ((u128_lt_hi_lo hcur128 hcnt0_128).mpr (Or.inr ⟨heq_hi, h⟩))
          have hs2_pc : s2.pc = base + 0x17c#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmSbC0aSym.res]
            rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs1_12, bne_eq_false_iff_eq]
                                     exact beq_iff_eq.mp (by rw [← h12]; exact hhi0_eq.mpr heq_hi))]
            dsimp only [E.eval]; exact bv_reloc_off base 0x178#64 0x1004#64 0x17c#64 (by decide)
          have hblkC0b := symRun_reloc uwmSbC0bSym uwmIndepSbC0b (CodeAt.sub hcode 95 1 (by decide)) s2 hs2_pc (by trivial)
          set s3 := uwmSbC0bSym.res.st.toState s2 (uwmSbC0bSym.res.pc.eval s2 + ((base + 0x17c#64) - 0x1000#64))
          have hs3_pc : s3.pc = base + 0x180#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmSbC0bSym.res]
            rw [sgEval_ite_false (Bool.eq_false_iff.mpr (by dsimp only [CmpOp.eval, E.eval]; rw [hs2_pr .x11 (by simp), hs2_pr .x16 (by simp), hs1_11, ← h11]; exact mt hlo0_ult.mp hnot_lo))]
            dsimp only [E.eval]; exact bv_reloc_off base 0x17c#64 0x1004#64 0x180#64 (by decide)
          exact ⟨_, _, s3, hblkC0a.trans hblkC0b, by dsimp only [uwmSbC0aSym.res, uwmSbC0bSym.res]; decide, hs3_pc,
            hs2_pr.sgComp (regsPreserved_of_sym uwmPresSbC0b s2 _), hs2_m.trans (memEqOutside_of_sym_empty uwmMemSbC0b s2 _)⟩
        · have hs2_pc : s2.pc = base + 0x180#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmSbC0aSym.res]
            rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs1_12, bne_iff_ne, ne_eq]
                                    exact fun heq => heq_hi (hhi0_eq.mp (beq_iff_eq.mpr (by rw [h12]; exact heq))))]
            dsimp only [E.eval]; exact bv_reloc_off base 0x178#64 0x1008#64 0x180#64 (by decide)
          exact ⟨_, _, s2, hblkC0a, by dsimp only [uwmSbC0aSym.res]; decide, hs2_pc, hs2_pr, hs2_m⟩
      obtain ⟨stC, cycC, sA, hstepsC, hcycC, hsApc, hsApr, hsAm⟩ := hto_sub0
      -- Sub0: 96..99 (cur1 = cur - cnt0)
      have hblkS0 := symRun_reloc uwmSbSub0Sym uwmIndepSbSub0 (CodeAt.sub hcode 96 4 (by decide)) sA hsApc (by trivial)
      set sB := uwmSbSub0Sym.res.st.toState sA (uwmSbSub0Sym.res.pc.eval sA + ((base + 0x180#64) - 0x1000#64))
      have hsBpc : sB.pc = base + 0x190#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmSbSub0Sym.res, E.eval]
        exact bv_reloc_off base 0x180#64 0x1010#64 0x190#64 (by decide)
      have hsBm : MemEqOutside [] sA sB := memEqOutside_of_sym_empty uwmMemSbSub0 sA _
      have hsBpr : RegsPreserved [.x11, .x12, .x29] sA sB := regsPreserved_of_sym uwmPresSbSub0 sA _
      set cur1 := cur - cnt0
      have hsub0 := u128_sub_words (r := cur) (c := cnt0) (by omega) hcur128
      have hsA_11 : sA.getReg .x11 = BitVec.ofNat 64 cur := (hsApr .x11 (by simp)).trans hs1_11
      have hsA_12 : sA.getReg .x12 = BitVec.ofNat 64 (cur / 2 ^ 64) := (hsApr .x12 (by simp)).trans hs1_12
      have hsA_16 : sA.getReg .x16 = BitVec.ofNat 64 cnt0 := (hsApr .x16 (by simp)).trans hs1_16
      have hsA_17 : sA.getReg .x17 = BitVec.ofNat 64 (cnt0 / 2 ^ 64) := (hsApr .x17 (by simp)).trans hs1_17
      have hsB_11 : sB.getReg .x11 = BitVec.ofNat 64 cur1 := by
        rw [SymState.toState_getReg]; dsimp only [uwmSbSub0Sym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hsA_11, hsA_16]; exact hsub0.1
      have hsB_12 : sB.getReg .x12 = BitVec.ofNat 64 (cur1 / 2 ^ 64) := by
        rw [SymState.toState_getReg]
        change sA.getReg .x12 - sA.getReg .x17 - (if BitVec.ult (sA.getReg .x11) (sA.getReg .x16) then 1#64 else 0#64) = _
        rw [hsA_11, hsA_12, hsA_16, hsA_17]; exact hsub0.2
      have hsB_m : MemEqOutside [] s sB := (hs1_mem.trans hsAm).trans hsBm
      have hsB_pr_s : RegsPreserved [.x11, .x12, .x13, .x14, .x15, .x16, .x17, .x29] s sB :=
        ((hs1_pres.sgWeaken (by decide)).sgComp (hsApr.sgWeaken (by simp))).sgComp (hsBpr.sgWeaken (by decide))
      have hsB_6 : sB.getReg .x6 = s.getReg .x6 := hsB_pr_s .x6 (by simp)
      have hsB_20 : sB.getReg .x20 = s.getReg .x20 := hsB_pr_s .x20 (by simp)
      have hsB_14 : sB.getReg .x14 = BitVec.ofNat 64 (dpCnt w b l1 0 s1_idx) :=
        (hsBpr .x14 (by simp)).trans ((hsApr .x14 (by simp)).trans hs1_14)
      -- P1: 100..104 (computes cnt1)
      have hblkP1 := symRun_reloc uwmSbP1Sym uwmIndepSbP1 (CodeAt.sub hcode 100 5 (by decide)) sB hsBpc
        (by dsimp only [Result.obligs, Oblig.all, uwmSbP1Sym.res, Oblig.holds, Addr.eval, E.eval]
            rw [hsB_6, BitVec.add_zero]; exact accessValid_of_align8 (by omega) (by omega))
      set sC := uwmSbP1Sym.res.st.toState sB (uwmSbP1Sym.res.pc.eval sB + ((base + 0x190#64) - 0x1000#64))
      have hsCm : MemEqOutside [] sB sC := memEqOutside_of_sym_empty uwmMemSbP1 sB _
      have hsCpr : RegsPreserved [.x13, .x16, .x17] sB sC := regsPreserved_of_sym uwmPresSbP1 sB _
      have hsC_16 : sC.getReg .x16 = BitVec.ofNat 64 cnt1 := by
        rw [SymState.toState_getReg]; dsimp only [uwmSbP1Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
        rw [hsB_6, hsB_20, hsB_m _ (by simp), hl1_mul, hsB_14]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt hl1_64, bv_ofNat_toNat_of_lt hr0_64, BitVec.toNat_ofNat]; rfl
      have hsC_17 : sC.getReg .x17 = BitVec.ofNat 64 (cnt1 / 2 ^ 64) := by
        rw [SymState.toState_getReg]; dsimp only [uwmSbP1Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
        rw [hsB_6, hsB_20, hsB_m _ (by simp), hl1_mul, hsB_14]
        apply BitVec.eq_of_toNat_eq
        rw [sg_mulhu_toNat, bv_ofNat_toNat_of_lt hl1_64, bv_ofNat_toNat_of_lt hr0_64, bv_ofNat_toNat_of_lt hcnt1_hi]; rfl
      have hsC_11 : sC.getReg .x11 = BitVec.ofNat 64 cur1 := (hsCpr .x11 (by simp)).trans hsB_11
      have hsC_12 : sC.getReg .x12 = BitVec.ofNat 64 (cur1 / 2 ^ 64) := (hsCpr .x12 (by simp)).trans hsB_12
      have hcur1_128 : cur1 < 2 ^ 128 := by omega
      have hcur1_hi : cur1 / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hcur1_128)
      have hhi1_ult : BitVec.ult (sB.getReg .x12) (sC.getReg .x17) = true ↔ cur1 / 2 ^ 64 < cnt1 / 2 ^ 64 := by
        rw [bv_ult_iff, hsB_12, hsC_17, bv_ofNat_toNat_of_lt hcur1_hi, bv_ofNat_toNat_of_lt hcnt1_hi]
      have hhi1_eq : (sB.getReg .x12 == sC.getReg .x17) = true ↔ cur1 / 2 ^ 64 = cnt1 / 2 ^ 64 := by
        rw [beq_iff_eq, hsB_12, hsC_17]
        constructor
        · intro heq; have := congrArg BitVec.toNat heq; rwa [bv_ofNat_toNat_of_lt hcur1_hi, bv_ofNat_toNat_of_lt hcnt1_hi] at this
        · intro heq; rw [heq]
      have hlo1_ult : BitVec.ult (sB.getReg .x11) (sC.getReg .x16) = true ↔ cur1 % 2 ^ 64 < cnt1 % 2 ^ 64 := by
        rw [bv_ult_iff, hsB_11, hsC_16, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have hsteps_to_C := ((hblkP0.trans hstepsC).trans hblkS0).trans hblkP1
      have hcyc_to_C : uwmSbP0Sym.res.cycles + cycC + uwmSbSub0Sym.res.cycles + uwmSbP1Sym.res.cycles ≤ 39 := by
        dsimp only [uwmSbP0Sym.res, uwmSbSub0Sym.res, uwmSbP1Sym.res]; omega
      -- Dispatch hit1 vs sub1
      by_cases hlt1 : cur1 < cnt1
      · have hhit1_finish : ∀ (sH : MachineState), sH.pc = base + 0x1dc#64 →
            RegsPreserved uwmSplitKeepClob s sH → MemEqOutside [] s sH →
            sH.getReg .x23 = BitVec.ofNat 64 s0 → sH.getReg .x11 = BitVec.ofNat 64 cur1 →
            sH.getReg .x12 = BitVec.ofNat 64 (cur1 / 2 ^ 64) → sH.getReg .x14 = BitVec.ofNat 64 (dpCnt w b l1 0 s1_idx) →
            ∃ t, Steps image sH 5 5 t ∧ t.pc = base + 0x1f0#64 ∧
              RegsPreserved uwmSplitKeepClob s t ∧ MemEqOutside [] s t ∧
              t.getReg .x23 = BitVec.ofNat 64 (mitmSplit ly rank).1 ∧
              t.getReg .x24 = BitVec.ofNat 64 (mitmSplit ly rank).2.1 ∧
              t.getReg .x10 = BitVec.ofNat 64 (mitmSplit ly rank).2.2.1 ∧
              t.getReg .x11 = BitVec.ofNat 64 ((mitmSplit ly rank).2.2.1 / 2 ^ 64) ∧
              t.getReg .x12 = BitVec.ofNat 64 (mitmSplit ly rank).2.2.2 := by
          intro sH hHpc hHpr hHm hH23 hH11 hH12 hH14
          have hsp := hsp_mk s0 1 cur1 (by omega) le_rfl (by simp; omega) (by simpa using hlt1)
          have hblk := symRun_reloc uwmSbHit1Sym uwmIndepSbHit1 (CodeAt.sub hcode 119 5 (by decide)) sH hHpc (by trivial)
          set t := uwmSbHit1Sym.res.st.toState sH (uwmSbHit1Sym.res.pc.eval sH + ((base + 0x1dc#64) - 0x1000#64))
          have htpc : t.pc = base + 0x1f0#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmSbHit1Sym.res, E.eval]
            exact bv_reloc_off base 0x1dc#64 0x1014#64 0x1f0#64 (by decide)
          have hpr : RegsPreserved [.x10, .x11, .x12, .x15, .x24] sH t := regsPreserved_of_sym uwmPresSbHit1 sH _
          refine ⟨t, hblk, htpc, hHpr.sgComp (hpr.sgWeaken (by decide)), hHm.trans (memEqOutside_of_sym_empty uwmMemSbHit1 sH _), ?_, ?_, ?_, ?_, ?_⟩
          · rw [hsp]; exact (hpr .x23 (by simp)).trans hH23
          · rw [hsp]; rw [SymState.toState_getReg]; rfl
          · rw [hsp]; rw [SymState.toState_getReg]; dsimp only [uwmSbHit1Sym.res, RegFile.get, E.eval]; exact hH11
          · rw [hsp]; rw [SymState.toState_getReg]; dsimp only [uwmSbHit1Sym.res, RegFile.get, E.eval]; exact hH12
          · rw [hsp]; rw [SymState.toState_getReg]; dsimp only [uwmSbHit1Sym.res, RegFile.get, E.eval]; exact hH14
        rcases (u128_lt_hi_lo hcur1_128 hcnt1_128).mp hlt1 with hlt_hi | ⟨heq_hi, hlt_lo⟩
        · have hsCpc : sC.pc = base + 0x1dc#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmSbP1Sym.res]
            rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval, Addr.eval]
                                    change BitVec.ult (sB.getReg .x12) (sC.getReg .x17) = true; exact hhi1_ult.mpr hlt_hi)]
            dsimp only [E.eval]; exact bv_reloc_off base 0x190#64 0x104c#64 0x1dc#64 (by decide)
          obtain ⟨t, hstH, htpc, htpr, htm, h23t, h24t, h10t, h11t, h12t⟩ :=
            hhit1_finish sC hsCpc ((hsB_pr_s.sgWeaken (by decide)).sgComp (hsCpr.sgWeaken (by decide))) (hsB_m.trans hsCm)
              ((hsCpr .x23 (by simp)).trans ((hsB_pr_s .x23 (by simp)).trans h23)) hsC_11 hsC_12 ((hsCpr .x14 (by simp)).trans hsB_14)
          exact ⟨_, _, t, hsteps_to_C.trans hstH, by omega, htpc, htpr, htm, h23t, h24t, h10t, h11t, h12t⟩
        · have hsCpc : sC.pc = base + 0x1a4#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmSbP1Sym.res]
            rw [sgEval_ite_false (Bool.eq_false_iff.mpr (by dsimp only [CmpOp.eval, E.eval, BinOp.eval, Addr.eval]
                                                            change BitVec.ult (sB.getReg .x12) (sC.getReg .x17) ≠ true
                                                            exact mt hhi1_ult.mp (by omega)))]
            dsimp only [E.eval]; exact bv_reloc_off base 0x190#64 0x1014#64 0x1a4#64 (by decide)
          have hblkC1a := symRun_reloc uwmSbC1aSym uwmIndepSbC1a (CodeAt.sub hcode 105 1 (by decide)) sC hsCpc (by trivial)
          set sD := uwmSbC1aSym.res.st.toState sC (uwmSbC1aSym.res.pc.eval sC + ((base + 0x1a4#64) - 0x1000#64))
          have hsDpr : RegsPreserved [] sC sD := regsPreserved_of_sym uwmPresSbC1a sC _
          have hsDpc : sD.pc = base + 0x1a8#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmSbC1aSym.res]
            rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hsC_12, bne_eq_false_iff_eq]
                                     exact beq_iff_eq.mp (by rw [← hsB_12]; exact hhi1_eq.mpr heq_hi))]
            dsimp only [E.eval]; exact bv_reloc_off base 0x1a4#64 0x1004#64 0x1a8#64 (by decide)
          have hblkC1b := symRun_reloc uwmSbC1bSym uwmIndepSbC1b (CodeAt.sub hcode 106 1 (by decide)) sD hsDpc (by trivial)
          set sE := uwmSbC1bSym.res.st.toState sD (uwmSbC1bSym.res.pc.eval sD + ((base + 0x1a8#64) - 0x1000#64))
          have hsEpr : RegsPreserved [] sD sE := regsPreserved_of_sym uwmPresSbC1b sD _
          have hsEpc : sE.pc = base + 0x1dc#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmSbC1bSym.res]
            rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hsDpr .x11 (by simp), hsDpr .x16 (by simp), hsC_11, ← hsB_11]
                                    exact hlo1_ult.mpr hlt_lo)]
            dsimp only [E.eval]; exact bv_reloc_off base 0x1a8#64 0x1034#64 0x1dc#64 (by decide)
          have hsE_pr_s : RegsPreserved uwmSplitKeepClob s sE :=
            (((hsB_pr_s.sgWeaken (by decide)).sgComp (hsCpr.sgWeaken (by decide))).sgComp (hsDpr.sgWeaken (by simp))).sgComp (hsEpr.sgWeaken (by simp))
          have hsE_m : MemEqOutside [] s sE :=
            ((hsB_m.trans hsCm).trans (memEqOutside_of_sym_empty uwmMemSbC1a sC _)).trans (memEqOutside_of_sym_empty uwmMemSbC1b sD _)
          obtain ⟨t, hstH, htpc, htpr, htm, h23t, h24t, h10t, h11t, h12t⟩ :=
            hhit1_finish sE hsEpc hsE_pr_s hsE_m
              ((hsEpr .x23 (by simp)).trans ((hsDpr .x23 (by simp)).trans ((hsCpr .x23 (by simp)).trans ((hsB_pr_s .x23 (by simp)).trans h23))))
              ((hsEpr .x11 (by simp)).trans ((hsDpr .x11 (by simp)).trans hsC_11))
              ((hsEpr .x12 (by simp)).trans ((hsDpr .x12 (by simp)).trans hsC_12))
              ((hsEpr .x14 (by simp)).trans ((hsDpr .x14 (by simp)).trans ((hsCpr .x14 (by simp)).trans hsB_14)))
          exact ⟨_, _, t, ((hsteps_to_C.trans hblkC1a).trans hblkC1b).trans hstH,
            by dsimp only [uwmSbC1aSym.res, uwmSbC1bSym.res]; omega, htpc, htpr, htm, h23t, h24t, h10t, h11t, h12t⟩
      · -- cur1 ≥ cnt1: advance to s0 + 1 (so r' must be > 0 since rank < mitmPref (V + 1)!)
        have hsum_next : mitmPref w b l0 l1 V (s0 + 1) + (cur1 - cnt1) = rank := by
          rw [mitmPref, mitmCnt]; omega
        have hr'_pos : 0 < r' := by
          by_contra h0; have : s0 + 1 = V + 1 := by omega
          rw [this] at hsum_next; omega
        have hto_sub1 : ∃ stC1 cycC1 sD, Steps image sC stC1 cycC1 sD ∧ cycC1 ≤ 2 ∧ sD.pc = base + 0x1ac#64 ∧
            RegsPreserved [] sC sD ∧ MemEqOutside [] sC sD := by
          have hnot_hi : ¬ cur1 / 2 ^ 64 < cnt1 / 2 ^ 64 := fun h => hlt1 ((u128_lt_hi_lo hcur1_128 hcnt1_128).mpr (Or.inl h))
          have hsCpc : sC.pc = base + 0x1a4#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmSbP1Sym.res]
            rw [sgEval_ite_false (Bool.eq_false_iff.mpr (by dsimp only [CmpOp.eval, E.eval, BinOp.eval, Addr.eval]
                                                            change BitVec.ult (sB.getReg .x12) (sC.getReg .x17) ≠ true
                                                            exact mt hhi1_ult.mp hnot_hi))]
            dsimp only [E.eval]; exact bv_reloc_off base 0x190#64 0x1014#64 0x1a4#64 (by decide)
          have hblkC1a := symRun_reloc uwmSbC1aSym uwmIndepSbC1a (CodeAt.sub hcode 105 1 (by decide)) sC hsCpc (by trivial)
          set sD := uwmSbC1aSym.res.st.toState sC (uwmSbC1aSym.res.pc.eval sC + ((base + 0x1a4#64) - 0x1000#64))
          have hsDpr : RegsPreserved [] sC sD := regsPreserved_of_sym uwmPresSbC1a sC _
          have hsDm : MemEqOutside [] sC sD := memEqOutside_of_sym_empty uwmMemSbC1a sC _
          by_cases heq_hi : cur1 / 2 ^ 64 = cnt1 / 2 ^ 64
          · have hnot_lo : ¬ cur1 % 2 ^ 64 < cnt1 % 2 ^ 64 := fun h => hlt1 ((u128_lt_hi_lo hcur1_128 hcnt1_128).mpr (Or.inr ⟨heq_hi, h⟩))
            have hsDpc : sD.pc = base + 0x1a8#64 := by
              rw [SymState.toState_pc]; dsimp only [uwmSbC1aSym.res]
              rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hsC_12, bne_eq_false_iff_eq]
                                       exact beq_iff_eq.mp (by rw [← hsB_12]; exact hhi1_eq.mpr heq_hi))]
              dsimp only [E.eval]; exact bv_reloc_off base 0x1a4#64 0x1004#64 0x1a8#64 (by decide)
            have hblkC1b := symRun_reloc uwmSbC1bSym uwmIndepSbC1b (CodeAt.sub hcode 106 1 (by decide)) sD hsDpc (by trivial)
            set sE := uwmSbC1bSym.res.st.toState sD (uwmSbC1bSym.res.pc.eval sD + ((base + 0x1a8#64) - 0x1000#64))
            have hsEpc : sE.pc = base + 0x1ac#64 := by
              rw [SymState.toState_pc]; dsimp only [uwmSbC1bSym.res]
              rw [sgEval_ite_false (Bool.eq_false_iff.mpr (by dsimp only [CmpOp.eval, E.eval]; rw [hsDpr .x11 (by simp), hsDpr .x16 (by simp), hsC_11, ← hsB_11]; exact mt hlo1_ult.mp hnot_lo))]
              dsimp only [E.eval]; exact bv_reloc_off base 0x1a8#64 0x1004#64 0x1ac#64 (by decide)
            exact ⟨_, _, sE, hblkC1a.trans hblkC1b, by dsimp only [uwmSbC1aSym.res, uwmSbC1bSym.res]; decide, hsEpc,
              hsDpr.sgComp (regsPreserved_of_sym uwmPresSbC1b sD _), hsDm.trans (memEqOutside_of_sym_empty uwmMemSbC1b sD _)⟩
          · have hsDpc : sD.pc = base + 0x1ac#64 := by
              rw [SymState.toState_pc]; dsimp only [uwmSbC1aSym.res]
              rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hsC_12, bne_iff_ne, ne_eq]
                                      exact fun heq => heq_hi (hhi1_eq.mp (beq_iff_eq.mpr (by rw [hsB_12]; exact heq))))]
              dsimp only [E.eval]; exact bv_reloc_off base 0x1a4#64 0x1008#64 0x1ac#64 (by decide)
            exact ⟨_, _, sD, hblkC1a, by dsimp only [uwmSbC1aSym.res]; decide, hsDpc, hsDpr, hsDm⟩
        obtain ⟨stC1, cycC1, sD, hstepsC1, hcycC1, hsDpc, hsDpr, hsDm⟩ := hto_sub1
        -- Sub1 + ptr update + j uwm_sb_loop: 107..116
        have hblkS1 := symRun_reloc uwmSbSub1Sym uwmIndepSbSub1 (CodeAt.sub hcode 107 10 (by decide)) sD hsDpc (by trivial)
        set sN := uwmSbSub1Sym.res.st.toState sD (uwmSbSub1Sym.res.pc.eval sD + ((base + 0x1ac#64) - 0x1000#64))
        have hsNpc : sN.pc = base + 0x158#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmSbSub1Sym.res, E.eval]
          exact bv_reloc_off base 0x1ac#64 0xfac#64 0x158#64 (by decide)
        have hsN_m : MemEqOutside [] s sN := ((hsB_m.trans hsCm).trans hsDm).trans (memEqOutside_of_sym_empty uwmMemSbSub1 sD _)
        have hsN_pr : RegsPreserved uwmSplitKeepClob s sN :=
          (((hsB_pr_s.sgWeaken (by decide)).sgComp (hsCpr.sgWeaken (by decide))).sgComp (hsDpr.sgWeaken (by simp))).sgComp
            ((regsPreserved_of_sym uwmPresSbSub1 sD _).sgWeaken (by decide))
        have hsub1 := u128_sub_words (r := cur1) (c := cnt1) (by omega) hcur1_128
        have hsD_11 : sD.getReg .x11 = BitVec.ofNat 64 cur1 := (hsDpr .x11 (by simp)).trans hsC_11
        have hsD_12 : sD.getReg .x12 = BitVec.ofNat 64 (cur1 / 2 ^ 64) := (hsDpr .x12 (by simp)).trans hsC_12
        have hsD_16 : sD.getReg .x16 = BitVec.ofNat 64 cnt1 := (hsDpr .x16 (by simp)).trans hsC_16
        have hsD_17 : sD.getReg .x17 = BitVec.ofNat 64 (cnt1 / 2 ^ 64) := (hsDpr .x17 (by simp)).trans hsC_17
        have hsD_23 : sD.getReg .x23 = BitVec.ofNat 64 s0 := (hsDpr .x23 (by simp)).trans ((hsCpr .x23 (by simp)).trans ((hsB_pr_s .x23 (by simp)).trans h23))
        have hsD_5  : sD.getReg .x5  = s.getReg .x5  := (hsDpr .x5  (by simp)).trans ((hsCpr .x5  (by simp)).trans (hsB_pr_s .x5  (by simp)))
        have hsD_6  : sD.getReg .x6  = s.getReg .x6  := (hsDpr .x6  (by simp)).trans ((hsCpr .x6  (by simp)).trans hsB_6)
        have hsD_7  : sD.getReg .x7  = s.getReg .x7  := (hsDpr .x7  (by simp)).trans ((hsCpr .x7  (by simp)).trans (hsB_pr_s .x7  (by simp)))
        have hsD_28 : sD.getReg .x28 = s.getReg .x28 := (hsDpr .x28 (by simp)).trans ((hsCpr .x28 (by simp)).trans (hsB_pr_s .x28 (by simp)))
        have hsN_23 : sN.getReg .x23 = BitVec.ofNat 64 (s0 + 1) := by
          rw [SymState.toState_getReg]; dsimp only [uwmSbSub1Sym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hsD_23, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
        have hsN_11 : sN.getReg .x11 = BitVec.ofNat 64 (cur1 - cnt1) := by
          rw [SymState.toState_getReg]; dsimp only [uwmSbSub1Sym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hsD_11, hsD_16]; exact hsub1.1
        have hsN_12 : sN.getReg .x12 = BitVec.ofNat 64 ((cur1 - cnt1) / 2 ^ 64) := by
          rw [SymState.toState_getReg]
          change sD.getReg .x12 - sD.getReg .x17 - (if BitVec.ult (sD.getReg .x11) (sD.getReg .x16) then 1#64 else 0#64) = _
          rw [hsD_11, hsD_12, hsD_16, hsD_17]; exact hsub1.2
        have hsN_5 : sN.getReg .x5 = dpBase + BitVec.ofNat 64 (8192 * l0 + 512 + 8 * (s0 + 1)) := by
          rw [SymState.toState_getReg]; dsimp only [uwmSbSub1Sym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hsD_5, h5, BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
          apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); clear *- ; omega
        have hsN_6 : sN.getReg .x6 = dpBase + BitVec.ofNat 64 (8192 * (l0 - 1) + 512 + 8 * (s0 + 1)) - BitVec.ofNat 64 (8 * b) := by
          rw [SymState.toState_getReg]; dsimp only [uwmSbSub1Sym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hsD_6, h6, sub_add_eq_add_sub, BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
          apply congrArg (· - BitVec.ofNat 64 (8 * b)); apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); clear *- ; omega
        have hsN_7 : sN.getReg .x7 = dpBase + BitVec.ofNat 64 (8192 * l1 + 512 + 8 * (V - (s0 + 1))) := by
          rw [SymState.toState_getReg]; dsimp only [uwmSbSub1Sym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hsD_7, h7, BitVec.add_assoc, show (0xfffffffffffffff8#64 : Word) = -BitVec.ofNat 64 8 from rfl,
            ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by clear *- ; omega) (by clear *- hl1_le hV_le; omega)]
          apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); clear *- hs0r hr'_pos; omega
        have hsN_28 : sN.getReg .x28 = dpBase + BitVec.ofNat 64 (8192 * (l1 - 1) + 512 + 8 * (V - (s0 + 1))) - BitVec.ofNat 64 (8 * b) := by
          rw [SymState.toState_getReg]; dsimp only [uwmSbSub1Sym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hsD_28, h28, sub_add_eq_add_sub, BitVec.add_assoc, show (0xfffffffffffffff8#64 : Word) = -BitVec.ofNat 64 8 from rfl,
            ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by clear *- ; omega) (by clear *- hl1_le hV_le; omega)]
          apply congrArg (· - BitVec.ofNat 64 (8 * b)); apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); clear *- hs0r hr'_pos; omega
        have hsN_dp : Dp0TableAt sN dpBase 11 w V :=
          hdp.of_memEqOutside hsN_m le_rfl hV_le (by clear *- hms hdpHi; omega) (by simp)
        obtain ⟨stR, cycR, t, hstepsR, hcycR, htpc, htpr, htm, ht23, ht24, ht10, ht11, ht12⟩ :=
          ih (s0 + 1) (cur1 - cnt1) (by clear *- hs0r; omega) hr'_pos hsum_next sN hsNpc hsN_dp
            ((hsN_pr .x20 (by simp [uwmSplitKeepClob])).trans h20)
            ((hsN_pr .x21 (by simp [uwmSplitKeepClob])).trans h21)
            hsN_23 hsN_11 hsN_12 hsN_5 hsN_6 hsN_7 hsN_28
        refine ⟨_, _, t, ((hsteps_to_C.trans hstepsC1).trans hblkS1).trans hstepsR, ?_, htpc,
          hsN_pr.sgComp htpr, hsN_m.trans htm, ht23, ht24, ht10, ht11, ht12⟩
        dsimp only [uwmSbSub1Sym.res]; clear *- hcyc_to_C hcycC1 hcycR; omega

/-! ### Section 5: Combined Meta Dispatch & Split Phase (`insns 14..123`) -/

/-- Full specification of `unrank_wots_mitm` metadata load + Shape A/B split (`base + 0x38` → `base + 0x1f0`). -/
theorem uwm_split_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm)
    (ly rank : Nat) (hly : ly < 4) (hrk : rank < N_HTX ly)
    (s : MachineState) (hpc : s.pc = base + 0x38#64)
    (hro : RodataAt s)
    (hdpA : Dp0TableAt s ADDR_DP0_A 11 43 419)
    (hdpB : Dp0TableAt s ADDR_DP0_B 11 53 471)
    (hcum : CumATableAt s)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 ly)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 rank)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64)) :
    ∃ st cyc t,
      Steps image s st cyc t ∧
      cyc ≤ 26000 ∧
      t.pc = base + 0x1f0#64 ∧
      RegsPreserved (uwmMetaClob ++ uwmSplitKeepClob) s t ∧
      MemEqOutside [] s t ∧
      t.getReg .x8  = BitVec.ofNat 64 (htL ly) ∧
      t.getReg .x9  = BitVec.ofNat 64 (htW ly) ∧
      t.getReg .x18 = BitVec.ofNat 64 (htV ly) ∧
      t.getReg .x19 = htDp0Base ly ∧
      t.getReg .x20 = BitVec.ofNat 64 (htHalfL0 ly) ∧
      t.getReg .x21 = BitVec.ofNat 64 (htHalfL1 ly) ∧
      t.getReg .x22 = BitVec.ofNat 64 (htW ly - 2) ∧
      let sp := mitmSplit ly rank
      t.getReg .x23 = BitVec.ofNat 64 sp.1 ∧
      t.getReg .x24 = BitVec.ofNat 64 sp.2.1 ∧
      t.getReg .x10 = BitVec.ofNat 64 sp.2.2.1 ∧
      t.getReg .x11 = BitVec.ofNat 64 (sp.2.2.1 / 2 ^ 64) ∧
      t.getReg .x12 = BitVec.ofNat 64 sp.2.2.2 := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hm := hro.htMeta ly hly
  have hbase_ht : (0xfffbf0#64 : Word) = DATA_BASE := by decide
  have hly128 : BitVec.ofNat 64 ly <<< 7 = BitVec.ofNat 64 (128 * ly) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
  have hdb : DATA_BASE.toNat = 0xfffbf0 := by decide
  have hmeta_eq : ∀ (c : Word) (off : Nat), c = DATA_BASE + BitVec.ofNat 64 off →
      BitVec.ofNat 64 ly <<< 7 + c = DATA_BASE + BitVec.ofNat 64 (128 * ly) + BitVec.ofNat 64 off := by
    intro c off hc; rw [hly128, hc]; abel
  have hmeta_valid : ∀ off < 128, off % 8 = 0 →
      accessValid (DATA_BASE + BitVec.ofNat 64 (128 * ly) + BitVec.ofNat 64 off) 8 = true := by
    intro off hoff h8
    have hnat : (DATA_BASE + BitVec.ofNat 64 (128 * ly) + BitVec.ofNat 64 off).toNat =
        0xfffbf0 + (128 * ly + off) := by
      rw [BitVec.add_assoc, bv_ofNat_add, BitVec.toNat_add, hdb, bv_ofNat_toNat_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    exact accessValid_of_align8 (by rw [hnat]; omega) (by rw [hnat]; omega)
  -- Meta: 14..26
  have hblkM := symRun_reloc uwmMetaSym uwmIndepMeta (CodeAt.sub hcode 14 13 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, uwmMetaSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [sh_7, ha0,
          hmeta_eq 16776280#64 104 (by decide), hmeta_eq 16776272#64 96 (by decide),
          hmeta_eq 16776216#64 40 (by decide), hmeta_eq 16776208#64 32 (by decide),
          hmeta_eq 16776200#64 24 (by decide)]
        exact ⟨hmeta_valid 104 (by decide) (by decide), hmeta_valid 96 (by decide) (by decide),
               hmeta_valid 40 (by decide) (by decide), hmeta_valid 32 (by decide) (by decide),
               hmeta_valid 24 (by decide) (by decide)⟩)
  set s1 := uwmMetaSym.res.st.toState s (uwmMetaSym.res.pc.eval s + ((base + 0x38#64) - 0x1000#64))
  have hs1_mem : MemEqOutside [] s s1 := memEqOutside_of_sym_empty uwmMemMeta s _
  have hs1_pres : RegsPreserved uwmMetaClob s s1 := regsPreserved_of_sym uwmPresMeta s _
  have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 (htL ly) := by
    rw [SymState.toState_getReg]; dsimp only [uwmMetaSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [sh_7, ha0, hmeta_eq 16776200#64 24 (by decide)]; exact hm.2.2.2.1
  have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 (htW ly) := by
    rw [SymState.toState_getReg]; dsimp only [uwmMetaSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [sh_7, ha0, hmeta_eq 16776208#64 32 (by decide)]; exact hm.2.2.2.2.1
  have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 (htV ly) := by
    rw [SymState.toState_getReg]; dsimp only [uwmMetaSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [sh_7, ha0, hmeta_eq 16776216#64 40 (by decide)]; exact hm.2.2.2.2.2.1
  have hs1_19 : s1.getReg .x19 = htDp0Base ly := by
    rw [SymState.toState_getReg]; dsimp only [uwmMetaSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [sh_7, ha0, hmeta_eq 16776272#64 96 (by decide)]; exact hm.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs1_20 : s1.getReg .x20 = BitVec.ofNat 64 (htHalfL0 ly) := by
    rw [SymState.toState_getReg]; dsimp only [uwmMetaSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [sh_7, ha0, hmeta_eq 16776280#64 104 (by decide)]; exact hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs1_21 : s1.getReg .x21 = BitVec.ofNat 64 (htHalfL1 ly) := by
    rw [SymState.toState_getReg]; dsimp only [uwmMetaSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [sh_7, ha0, hmeta_eq 16776200#64 24 (by decide), hmeta_eq 16776280#64 104 (by decide),
      hm.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    rw [bv_ofNat_sub (by rcases ly with _ | _ | _ | _ | k <;> simp_all [htL, htHalfL0])
      (by rcases ly with _ | _ | _ | _ | k <;> simp_all [htL])]
    congr 1; rcases ly with _ | _ | _ | _ | k <;> simp_all [htL, htHalfL0, htHalfL1]
  have hs1_22 : s1.getReg .x22 = BitVec.ofNat 64 (htW ly - 2) := by
    rw [SymState.toState_getReg]; dsimp only [uwmMetaSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [sh_7, ha0, hmeta_eq 16776208#64 32 (by decide), hm.2.2.2.2.1,
      show (0xfffffffffffffffe#64 : Word) = -BitVec.ofNat 64 2 from rfl, ← BitVec.sub_eq_add_neg,
      bv_ofNat_sub (htW_ge_2 ly) (lt_of_le_of_lt (htW_le_64 ly) (by decide))]
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 rank := (hs1_pres .x11 (by simp [uwmMetaClob])).trans ha1
  have hs1_12 : s1.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64) := (hs1_pres .x12 (by simp [uwmMetaClob])).trans ha2
  by_cases hly2 : 2 ≤ ly
  · -- Linear scan (`ly ∈ {2, 3}`)
    have hs1_pc : s1.pc = base + 0x124#64 := by
      rw [SymState.toState_pc]; dsimp only [uwmMetaSym.res]
      rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [ha0]
                              rcases ly with _ | _ | _ | _ | k <;> first | omega | decide)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x38#64 0x10ec#64 0x124#64 (by decide)
    -- SbInit: 73..85
    have hblkSI := symRun_reloc uwmSbInitSym uwmIndepSbInit (CodeAt.sub hcode 73 13 (by decide)) s1 hs1_pc (by trivial)
    set s2 := uwmSbInitSym.res.st.toState s1 (uwmSbInitSym.res.pc.eval s1 + ((base + 0x124#64) - 0x1000#64))
    have hs2_pc : s2.pc = base + 0x158#64 := by
      rw [SymState.toState_pc]; dsimp only [uwmSbInitSym.res, E.eval]
      exact bv_reloc_off base 0x124#64 0x1034#64 0x158#64 (by decide)
    have hs2_mem : MemEqOutside [] s1 s2 := memEqOutside_of_sym_empty uwmMemSbInit s1 _
    have hs2_pres : RegsPreserved [.x5, .x6, .x7, .x13, .x23, .x28, .x29] s1 s2 := regsPreserved_of_sym uwmPresSbInit s1 _
    have hs2_dp : Dp0TableAt s2 (htDp0Base ly) 11 (htW ly) (htV ly) := by
      rcases ly with _ | _ | _ | _ | k
      · omega
      · omega
      · exact hdpB.of_memEqOutside (hs1_mem.trans hs2_mem) le_rfl (by decide) (by decide) (by simp)
      · exact (hdpA.weaken_V (by decide)).of_memEqOutside (hs1_mem.trans hs2_mem) le_rfl (by decide) (by decide) (by simp)
      · omega
    have hV_le : htV ly + 1 ≤ 472 := by rcases ly with _ | _ | _ | _ | k <;> simp_all [htV]
    obtain ⟨stL, cycL, t, hstepsL, hcycL, htpc, htpr, htm, ht23, ht24, ht10, ht11, ht12⟩ :=
      uwm_sb_loop hcode ly (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) rank (htDp0Base ly)
        rfl rfl rfl rfl rfl
        (htW_ge_2 ly)
        (by rcases ly with _ | _ | _ | _ | k <;> simp_all [htW])
        (by rcases ly with _ | _ | _ | _ | k <;> simp_all [htHalfL0])
        (by rcases ly with _ | _ | _ | _ | k <;> simp_all [htHalfL0])
        (by rcases ly with _ | _ | _ | _ | k <;> simp_all [htHalfL1])
        (by rcases ly with _ | _ | _ | _ | k <;> simp_all [htHalfL1])
        (by omega)
        (by rcases ly with _ | _ | _ | _ | k <;> simp_all [htDp0Base, ADDR_DP0_A, ADDR_DP0_B])
        (by rcases ly with _ | _ | _ | _ | k <;> simp_all [htDp0Base, ADDR_DP0_A, ADDR_DP0_B])
        (by rcases ly with _ | _ | _ | _ | k <;> simp_all [htDp0Base, ADDR_DP0_A, ADDR_DP0_B])
        (lt_trans hrk (nhtx_lt_pow128 ly))
        (lt_of_lt_of_eq hrk (mitmPref_total ly).symm)
        (htV ly + 1) 0 rank (Nat.zero_add _) (Nat.succ_pos _) (by simp [mitmPref])
        s2 hs2_pc hs2_dp
        ((hs2_pres .x20 (by simp)).trans hs1_20)
        ((hs2_pres .x21 (by simp)).trans hs1_21)
        rfl
        ((hs2_pres .x11 (by simp)).trans hs1_11)
        ((hs2_pres .x12 (by simp)).trans hs1_12)
        (by rw [SymState.toState_getReg]; dsimp only [uwmSbInitSym.res, RegFile.get, E.eval, BinOp.eval]
            rw [hs1_19, hs1_20]; rcases ly with _ | _ | _ | _ | k <;> first | omega | decide)
        (by rw [SymState.toState_getReg]; dsimp only [uwmSbInitSym.res, RegFile.get, E.eval, BinOp.eval]
            rw [hs1_19, hs1_20, hs1_22]; rcases ly with _ | _ | _ | _ | k <;> first | omega | decide)
        (by rw [SymState.toState_getReg]; dsimp only [uwmSbInitSym.res, RegFile.get, E.eval, BinOp.eval]
            rw [hs1_18, hs1_19, hs1_21]; rcases ly with _ | _ | _ | _ | k <;> first | omega | decide)
        (by rw [SymState.toState_getReg]; dsimp only [uwmSbInitSym.res, RegFile.get, E.eval, BinOp.eval]
            rw [hs1_18, hs1_19, hs1_21, hs1_22]; rcases ly with _ | _ | _ | _ | k <;> first | omega | decide)
    have hpr_s1_t : RegsPreserved uwmSplitKeepClob s1 t := (hs2_pres.sgWeaken (by decide)).sgComp htpr
    refine ⟨_, _, t, (hblkM.trans hblkSI).trans hstepsL, by dsimp only [uwmMetaSym.res, uwmSbInitSym.res]; omega,
      htpc, (hs1_pres.sgWeaken (by decide)).sgComp (hpr_s1_t.sgWeaken (by decide)),
      (hs1_mem.trans hs2_mem).trans htm,
      (hpr_s1_t .x8  (by simp [uwmSplitKeepClob])).trans hs1_8,
      (hpr_s1_t .x9  (by simp [uwmSplitKeepClob])).trans hs1_9,
      (hpr_s1_t .x18 (by simp [uwmSplitKeepClob])).trans hs1_18,
      (hpr_s1_t .x19 (by simp [uwmSplitKeepClob])).trans hs1_19,
      (hpr_s1_t .x20 (by simp [uwmSplitKeepClob])).trans hs1_20,
      (hpr_s1_t .x21 (by simp [uwmSplitKeepClob])).trans hs1_21,
      (hpr_s1_t .x22 (by simp [uwmSplitKeepClob])).trans hs1_22,
      ht23, ht24, ht10, ht11, ht12⟩
  · -- Shape A binary search (`ly ∈ {0, 1}`)
    have hlyLt2 : ly < 2 := by omega
    have hs1_pc : s1.pc = base + 0x6c#64 := by
      rw [SymState.toState_pc]; dsimp only [uwmMetaSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [ha0]
                               rcases ly with _ | _ | k <;> first | omega | decide)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x38#64 0x1034#64 0x6c#64 (by decide)
    have hs1_dpA : Dp0TableAt s1 ADDR_DP0_A 11 43 419 :=
      hdpA.of_memEqOutside hs1_mem le_rfl (by decide) (by decide) (by simp)
    have hs1_cum : CumATableAt s1 := hcum.of_memEqOutside hs1_mem (by simp)
    obtain ⟨stA, cycA, t, hstepsA, hcycA, htpc, hpr_s1_t, htm, ht23, ht24, ht10, ht11, ht12⟩ :=
      uwm_bsearch_phase hcode ly rank hlyLt2 hrk s1 hs1_pc hs1_dpA hs1_cum hs1_11 hs1_12 hs1_18 hs1_22
    refine ⟨_, _, t, hblkM.trans hstepsA, by dsimp only [uwmMetaSym.res]; omega,
      htpc, (hs1_pres.sgWeaken (by decide)).sgComp (hpr_s1_t.sgWeaken (by decide)),
      hs1_mem.trans htm,
      (hpr_s1_t .x8  (by simp [uwmSplitKeepClob])).trans hs1_8,
      (hpr_s1_t .x9  (by simp [uwmSplitKeepClob])).trans hs1_9,
      (hpr_s1_t .x18 (by simp [uwmSplitKeepClob])).trans hs1_18,
      (hpr_s1_t .x19 (by simp [uwmSplitKeepClob])).trans hs1_19,
      (hpr_s1_t .x20 (by simp [uwmSplitKeepClob])).trans hs1_20,
      (hpr_s1_t .x21 (by simp [uwmSplitKeepClob])).trans hs1_21,
      (hpr_s1_t .x22 (by simp [uwmSplitKeepClob])).trans hs1_22,
      ht23, ht24, ht10, ht11, ht12⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankSplit
