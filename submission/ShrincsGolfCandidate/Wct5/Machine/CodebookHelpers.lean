import ShrincsGolfCandidate.Wct5.Machine.Helpers

/-!
# Verified RV64IM Specifications for `wct_unrank`, `decode_wots`, `check_hmsg`, and `check_hi_zero`

Wave 4B (`M2-3424`, `S = 3424 B`, `C_LIMIT = 684,800`, `A = 6,520 B`):
1. `wctUnrankGen_spec` / `wctUnrank_spec`: parameterized 2-shape WCT unranking (33 insns, `≤ 420` cycles),
   writes digits `d[0..Lc-1]` to `ADDR_DIGITS` and returns `a0 = oddPrefix (wctUnrankFun j r) (wctLc j)`.
2. `decodeWots_spec`: Mode-2 WOTS+C radix-72 decoder (54 insns, `≤ 190` steps, `≤ 310` cycles),
   takes `a2 = htV l`, returns `a0 = 1, a1 = wotsOddCount v` on `some v`, `a0 = 0` on `none`.
3. `checkHMsg_spec`: 2-shape `H_msg` range check (`39/2^19`, `M_A = 13724`, `M_B = 75426`, 33 insns, `≤ 31` cycles, 0 mem writes).
4. `checkHiZero_spec`: non-malleable unused hi-bit zero check (16 insns, `≤ 12*(hiCap - oddCnt) + 3` cycles, 0 mem writes).
-/

namespace ShrincsGolfCandidate.Wct5.Machine.CodebookHelpers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Wire
open ShrincsGolfCandidate.Wct5.Codebook
open ShrincsGolfCandidate.Wct5.Scheme
open ShrincsGolfCandidate.Wct5.Machine.Rv
open ShrincsGolfCandidate.Wct5.Machine.Images
open ShrincsGolfCandidate.Wct5.Machine.Helpers
open scoped BigOperators

set_option maxRecDepth 6000

/-! ### Shared Byte-Array & Bitwise Helper Lemmas -/

private theorem accessValid_digits_byte {n : Nat} (hn : n < 20) :
    accessValid (ADDR_DIGITS + BitVec.ofNat 64 n) 1 = true := by
  rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add]
  exact accessValid_of_nat _ 1
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega) (by omega)

private theorem digits_addr_ne {a b : Nat} (ha : a < 20) (hb : b < 20) (hne : a ≠ b) :
    ADDR_DIGITS + BitVec.ofNat 64 a ≠ ADDR_DIGITS + BitVec.ofNat 64 b := by
  rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add, bv_ofNat_add]
  intro h; have := congrArg BitVec.toNat h
  rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
  omega

private theorem bv_or_eq_zero_iff (a b : Word) : (a ||| b) = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h1 := congrArg (fun v : Word => v.getLsbD i) h
      simp [BitVec.getLsbD_or] at h1 ⊢; exact h1.1
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h1 := congrArg (fun v : Word => v.getLsbD i) h
      simp [BitVec.getLsbD_or] at h1 ⊢; exact h1.2
  · rintro ⟨rfl, rfl⟩; rfl

private theorem bv_and1_eq_mod2 (d : Nat) (hd : d < 2 ^ 64) :
    (BitVec.ofNat 64 d &&& 1#64) = BitVec.ofNat 64 (d % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd,
    show (1#64 : Word).toNat = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d % 2 < 2 ^ 64)]

private theorem bv_and1_xor1_eq (d : Nat) (hd : d < 2 ^ 64) :
    ((BitVec.ofNat 64 d &&& 1#64) ^^^ 1#64) = BitVec.ofNat 64 (if d % 2 = 0 then 1 else 0) := by
  rw [bv_and1_eq_mod2 d hd]
  have hlt : d % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h0 : d % 2 = 0
  · rw [h0]; decide
  · have h1 : d % 2 = 1 := by omega
    rw [h1]; decide

theorem wotsOddCount_eq_oddPrefix (v : WotsDigits) :
    wotsOddCount v = oddPrefix (fun ci => if h : ci < 20 then (v ⟨ci, h⟩).val else 0) 20 := by
  unfold wotsOddCount oddPrefix
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [i.isLt, hi]
  · intro a _ b _ h; exact Fin.ext h
  · intro ci hci
    simp only [Finset.mem_filter, Finset.mem_range] at hci
    refine ⟨⟨ci, hci.1⟩, ?_, rfl⟩
    simp [hci.1] at hci ⊢
    exact hci

/-! ============================================================================
    SECTION 1: Verified Spec for `wct_unrank` (Parameterized 2-Shape, 33 insns)
    ============================================================================ -/

/-- Registers clobbered by `wct_unrank` (preserves `a1, a2, a4..a7, s0..s11`). -/
def wctUnrankClob : List Reg := [.x5, .x6, .x7, .x10, .x13, .x28, .x29, .x30, .x31]

/-- Memory range touched by `wct_unrank`: `ADDR_DIGITS[0..8)` = `[0x1300, 0x1308)`. -/
def wctUnrankMem : List (Nat × Nat) := [(0x1300, 0x1308)]

private def wuBlkInit : List (BitVec 32) := (wctUnrankCode.drop 0).take 7
private def wuBlkIInit : List (BitVec 32) := (wctUnrankCode.drop 7).take 4
private def wuBlkDAddr : List (BitVec 32) := (wctUnrankCode.drop 11).take 3
private def wuBlkDBr : List (BitVec 32) := (wctUnrankCode.drop 15).take 1
private def wuBlkDStep : List (BitVec 32) := (wctUnrankCode.drop 16).take 3
private def wuBlkFoundAddr : List (BitVec 32) := (wctUnrankCode.drop 19).take 1
private def wuBlkNextI : List (BitVec 32) := (wctUnrankCode.drop 21).take 6
private def wuBlkLastAddr : List (BitVec 32) := (wctUnrankCode.drop 27).take 1
private def wuBlkFin : List (BitVec 32) := (wctUnrankCode.drop 29).take 3

shrincs_block wuSymInit := symRun {} wuBlkInit 0x1000#64 10
shrincs_block wuSymIInit := symRun {} wuBlkIInit 0x1000#64 8
shrincs_block wuSymDAddr := symRun {} wuBlkDAddr 0x1000#64 8
shrincs_block wuSymDBr := symRun {} wuBlkDBr 0x1000#64 4
shrincs_block wuSymDStep := symRun {} wuBlkDStep 0x1000#64 8
shrincs_block wuSymFoundAddr := symRun {} wuBlkFoundAddr 0x1000#64 4
shrincs_block wuSymNextI := symRun {} wuBlkNextI 0x1000#64 10
shrincs_block wuSymLastAddr := symRun {} wuBlkLastAddr 0x1000#64 4
shrincs_block wuSymFin := symRun {} wuBlkFin 0x1000#64 8

private theorem wuIndepInit : allPcIndep wuBlkInit = true := rfl
private theorem wuIndepIInit : allPcIndep wuBlkIInit = true := rfl
private theorem wuIndepDAddr : allPcIndep wuBlkDAddr = true := rfl
private theorem wuIndepDBr : allPcIndep wuBlkDBr = true := rfl
private theorem wuIndepDStep : allPcIndep wuBlkDStep = true := rfl
private theorem wuIndepFoundAddr : allPcIndep wuBlkFoundAddr = true := rfl
private theorem wuIndepNextI : allPcIndep wuBlkNextI = true := rfl
private theorem wuIndepLastAddr : allPcIndep wuBlkLastAddr = true := rfl
private theorem wuIndepFin : allPcIndep wuBlkFin = true := rfl

private theorem wuPresInit : regFilePreserved [.x5, .x6, .x7, .x13, .x28] wuSymInit.res.st.regs = true := rfl
private theorem wuPresIInit : regFilePreserved [.x29, .x30] wuSymIInit.res.st.regs = true := rfl
private theorem wuPresDAddr : regFilePreserved [.x31] wuSymDAddr.res.st.regs = true := rfl
private theorem wuPresDBr : regFilePreserved [] wuSymDBr.res.st.regs = true := rfl
private theorem wuPresDStep : regFilePreserved [.x10, .x30] wuSymDStep.res.st.regs = true := rfl
private theorem wuPresFoundAddr : regFilePreserved [.x31] wuSymFoundAddr.res.st.regs = true := rfl
private theorem wuPresNextI : regFilePreserved [.x7, .x13, .x28, .x31] wuSymNextI.res.st.regs = true := rfl
private theorem wuPresLastAddr : regFilePreserved [.x31] wuSymLastAddr.res.st.regs = true := rfl
private theorem wuPresFin : regFilePreserved [.x10, .x31] wuSymFin.res.st.regs = true := rfl

private theorem wuMemNilInit : wuSymInit.res.st.mem = [] := rfl
private theorem wuMemNilIInit : wuSymIInit.res.st.mem = [] := rfl
private theorem wuMemNilDAddr : wuSymDAddr.res.st.mem = [] := rfl
private theorem wuMemNilDBr : wuSymDBr.res.st.mem = [] := rfl
private theorem wuMemNilDStep : wuSymDStep.res.st.mem = [] := rfl
private theorem wuMemNilFoundAddr : wuSymFoundAddr.res.st.mem = [] := rfl
private theorem wuMemNilNextI : wuSymNextI.res.st.mem = [] := rfl
private theorem wuMemNilLastAddr : wuSymLastAddr.res.st.mem = [] := rfl
private theorem wuMemNilFin : wuSymFin.res.st.mem = [] := rfl

private theorem decode_lhu_x31_x31_0 : decodeInstruction 0x000fdf83#32 = some (.base (.LHU .x31 .x31 0#12)) := rfl
private theorem decode_sb_x31_x30_0 : decodeInstruction 0x01ef8023#32 = some (.base (.SB .x31 .x30 0#12)) := rfl
private theorem decode_sb_x31_x7_0 : decodeInstruction 0x007f8023#32 = some (.base (.SB .x31 .x7 0#12)) := rfl

private theorem setByte_digits_wctMem (s : MachineState) {n : Nat} (hn : n < 5) (b : BitVec 8) :
    MemEqOutside wctUnrankMem s (s.setByte (ADDR_DIGITS + BitVec.ofNat 64 n) b) := by
  intro a ha
  have h1 := ha (0x1300, 0x1308) (by simp [wctUnrankMem])
  rw [getMem_setByte_ne]
  intro heq; rw [heq] at h1
  rw [alignToDword_toNat, show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

private theorem wctCntTableValid_of_memEqOutside {wc lc vc : Nat} {s t : MachineState}
    (hlc5 : lc ≤ 5) (hvc : vc < 64)
    (hcnt : WctCntTableValid wc lc vc s) (hmem : MemEqOutside wctUnrankMem s t) :
    WctCntTableValid wc lc vc t := by
  intro m hm sum hs
  unfold MachineState.getHalfword
  rw [hmem]
  · exact hcnt m hm sum hs
  · intro r hr
    simp only [wctUnrankMem, List.mem_singleton] at hr; subst hr
    right
    rw [alignToDword_toNat, show ADDR_CNT = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
        bv_ofNat_toNat_of_lt (by omega)]
    omega

private theorem lt_wc_of_dpBounded_one_pos {wc s : Nat} (h : 0 < dpBounded wc 1 s) : s < wc := by
  by_contra hge
  have h0 : dpBounded wc 1 s = 0 := by
    simp only [dpBounded, convSpec]
    apply Finset.sum_eq_zero; intro d hd
    have hdw : d < wc := Finset.mem_range.mp hd
    simp [show d ≤ s by omega, show s - d ≠ 0 by omega]
  omega

private theorem wuD_loop {image : Image} {base : Word}
    (hcode : CodeAt image base wctUnrankCode)
    (hsubDAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) wuBlkDAddr)
    (hsubDBr : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) wuBlkDBr)
    (hsubDStep : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) wuBlkDStep)
    (hlhu_code : wctUnrankCode[14]? = some 0x000fdf83#32)
    (wc lc vc : Nat) (hlc5 : lc ≤ 5) (hvc : vc < 64) (_hwc64 : wc < 64)
    (hdp : ∀ m' < lc, ∀ s' ≤ vc, dpBounded wc m' s' < 2 ^ 16)
    (m_rem rem : Nat) (hm : 1 ≤ m_rem ∧ m_rem < lc) (hrem : rem ≤ vc) :
    ∀ (fuel d r : Nat) (s : MachineState),
      d + fuel = wc →
      r < 2 ^ 17 →
      r < (∑ k ∈ Finset.range fuel, if d + k ≤ rem then dpBounded wc m_rem (rem - (d + k)) else 0) →
      s.pc = base + BitVec.ofNat 64 (4 * 11) →
      s.getReg .x7 = BitVec.ofNat 64 rem →
      s.getReg .x10 = BitVec.ofNat 64 r →
      s.getReg .x29 = ADDR_CNT + BitVec.ofNat 64 (128 * m_rem) →
      s.getReg .x30 = BitVec.ofNat 64 d →
      WctCntTableValid wc lc vc s →
      let p := wctUnrankStepGen wc m_rem rem r d fuel
      d ≤ p.1 ∧ p.1 < wc ∧ p.1 ≤ rem ∧ p.2 < dpBounded wc m_rem (rem - p.1) ∧ p.2 < 2 ^ 17 ∧
      ∃ t : MachineState,
        Steps image s (8 * (p.1 - d) + 5) (8 * (p.1 - d) + 5) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 19) ∧
        t.getReg .x10 = BitVec.ofNat 64 p.2 ∧
        t.getReg .x30 = BitVec.ofNat 64 p.1 ∧
        RegsPreserved [.x10, .x30, .x31] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d r s _ _ hr; simp at hr
  | succ fuel ih =>
    intro d r s hdf hr_lt hr hpc hx7 hx10 hx29 hx30 hcnt
    have hd_le_rem : d ≤ rem := by
      by_contra hgt
      have h0 : (∑ k ∈ Finset.range (fuel + 1),
          if d + k ≤ rem then dpBounded wc m_rem (rem - (d + k)) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => if_neg (by omega)
      omega
    have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
    have hstAddr : Steps image s 3 3 _ := symRun_reloc wuSymDAddr wuIndepDAddr hsubDAddr s hpc trivial
    set s1 := wuSymDAddr.res.st.toState s
      (wuSymDAddr.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
    have hregs1 : RegsPreserved [.x31] s s1 := SymState.regsPreserved wuPresDAddr s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil wuMemNilDAddr s _
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 14) := by
      simp only [s1, SymState.toState_pc, wuSymDAddr.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 11)) 0xc#64
    have hs1_x31 : s1.getReg .x31 = ADDR_CNT + BitVec.ofNat 64 (128 * m_rem + 2 * (rem - d)) := by
      simp only [s1, SymState.toState_getReg, wuSymDAddr.res, RegFile.get, E.eval, BinOp.eval,
        hx7, hx29, hx30, hsh1]
      rw [bv_ofNat_sub hd_le_rem (by omega), bv_ofNat_shl, BitVec.add_assoc, bv_ofNat_add]
      congr 2; omega
    have hflhu : fetch image s1 = some (.base (.LHU .x31 .x31 0#12)) := by
      rw [CodeAt.fetch_at hcode 14 _ hlhu_code s1 hpc1, decode_lhu_x31_x31_0]
    have haddr_hw : s1.getReg .x31 + signExtend12 0#12 =
        ADDR_CNT + BitVec.ofNat 64 (128 * m_rem + 2 * (rem - d)) := by
      rw [hs1_x31]; simp [signExtend12]
    have hval_hw : accessValid (s1.getReg .x31 + signExtend12 0#12) 2 = true := by
      rw [haddr_hw, show ADDR_CNT = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add]
      exact accessValid_of_nat _ 2
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    have hstLhu := Steps.of_lhu hflhu hval_hw
    set s2 := (s1.setReg .x31 ((s1.getHalfword (s1.getReg .x31 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64)
    have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 15) := by
      change s1.pc + 4#64 = _; rw [hpc1, BitVec.add_assoc]; rfl
    have hregs2 : RegsPreserved [.x31] s1 s2 :=
      (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
      dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1 a]
    set c := dpBounded wc m_rem (rem - d)
    have hc_u16 : c < 2 ^ 16 := hdp m_rem hm.2 (rem - d) (by omega)
    have hs2_x31 : s2.getReg .x31 = BitVec.ofNat 64 c := by
      dsimp only [s2]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr_hw]
      have hget : s1.getHalfword (ADDR_CNT + BitVec.ofNat 64 (128 * m_rem + 2 * (rem - d))) =
          s.getHalfword (ADDR_CNT + BitVec.ofNat 64 (128 * m_rem + 2 * (rem - d))) := by
        unfold MachineState.getHalfword; rw [hmem1]
      rw [hget]
      apply BitVec.eq_of_toNat_eq
      rw [bv_zeroExtend16_toNat, hcnt m_rem hm.2 (rem - d) (by omega),
          bv_ofNat_toNat_of_lt (by omega)]
    have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 r := by
      rw [hregs2 .x10 (by decide), hregs1 .x10 (by decide), hx10]
    have hstBr : Steps image s2 1 1 _ := symRun_reloc wuSymDBr wuIndepDBr hsubDBr s2 hpc2 trivial
    set s3 := wuSymDBr.res.st.toState s2
      (wuSymDBr.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 15) - 0x1000#64))
    have hregs3 : RegsPreserved [] s2 s3 := SymState.regsPreserved wuPresDBr s2 _
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil wuMemNilDBr s2 _ a).trans (hmem2 a)
    have hregs_s3 : RegsPreserved [.x31] s s3 :=
      (hregs1.trans hregs2 (fun _ h => h) (fun _ h => h)).trans hregs3 (fun _ h => h) (by simp)
    have hslt : BitVec.slt (BitVec.ofNat 64 r) (BitVec.ofNat 64 c) = decide (r < c) :=
      bv_ofNat_slt (by omega) (by omega)
    have hstep5 : Steps image s 5 5 s3 :=
      Steps.of_eq ((hstAddr.trans hstLhu).trans hstBr) rfl rfl
    dsimp only
    rw [wctUnrankStepGen]
    simp only [hd_le_rem, ↓reduceIte]
    rw [show dpBounded wc m_rem (rem - d) = c from rfl]
    by_cases hrc : r < c
    · simp only [hrc, ↓reduceIte]
      have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 19) := by
        simp only [s3, SymState.toState_pc, wuSymDBr.res, E.eval, CmpOp.eval,
          hs2_x10, hs2_x31, hslt, hrc, decide_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) 0x10#64
      refine ⟨le_rfl, by omega, hd_le_rem, hrc, by omega, s3,
        Steps.of_eq hstep5 (by omega) (by omega), hpc3,
        by rw [hregs_s3 .x10 (by decide), hx10],
        by rw [hregs_s3 .x30 (by decide), hx30],
        hregs_s3.mono (by decide), hmem3⟩
    · simp only [hrc, ↓reduceIte]
      have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 16) := by
        simp only [s3, SymState.toState_pc, wuSymDBr.res, E.eval, CmpOp.eval,
          hs2_x10, hs2_x31, hslt, hrc, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) 4#64
      have hstStep : Steps image s3 3 3 _ := symRun_reloc wuSymDStep wuIndepDStep hsubDStep s3 hpc3 trivial
      set s4 := wuSymDStep.res.st.toState s3
        (wuSymDStep.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 16) - 0x1000#64))
      have hregs4 : RegsPreserved [.x10, .x30] s3 s4 := SymState.regsPreserved wuPresDStep s3 _
      have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil wuMemNilDStep s3 _ a).trans (hmem3 a)
      have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 11) := by
        simp only [s4, SymState.toState_pc, wuSymDStep.res, E.eval]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 16)) 0xffffffffffffffec#64
      have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 r := by rw [hregs3 .x10 (by simp), hs2_x10]
      have hs3_x31 : s3.getReg .x31 = BitVec.ofNat 64 c := by rw [hregs3 .x31 (by simp), hs2_x31]
      have hs3_x30 : s3.getReg .x30 = BitVec.ofNat 64 d := by rw [hregs_s3 .x30 (by decide), hx30]
      have hs4_x10 : s4.getReg .x10 = BitVec.ofNat 64 (r - c) := by
        simp only [s4, SymState.toState_getReg, wuSymDStep.res, RegFile.get, E.eval, BinOp.eval,
          hs3_x10, hs3_x31]
        exact bv_ofNat_sub (by omega) (by omega)
      have hs4_x30 : s4.getReg .x30 = BitVec.ofNat 64 (d + 1) := by
        simp only [s4, SymState.toState_getReg, wuSymDStep.res, RegFile.get, E.eval, BinOp.eval,
          hs3_x30, bv_ofNat_add]
      have hregs_s4 : RegsPreserved [.x10, .x30, .x31] s s4 :=
        hregs_s3.trans hregs4 (by decide) (by decide)
      have hr' : r - c < ∑ k ∈ Finset.range fuel,
          if d + 1 + k ≤ rem then dpBounded wc m_rem (rem - (d + 1 + k)) else 0 := by
        rw [Finset.sum_range_succ'] at hr
        simp only [Nat.add_zero, hd_le_rem, ↓reduceIte] at hr
        have hshift : (∑ k ∈ Finset.range fuel,
            if d + (k + 1) ≤ rem then dpBounded wc m_rem (rem - (d + (k + 1))) else 0) =
            ∑ k ∈ Finset.range fuel,
              if d + 1 + k ≤ rem then dpBounded wc m_rem (rem - (d + 1 + k)) else 0 := by
          apply Finset.sum_congr rfl; intro k _
          have heq : d + (k + 1) = d + 1 + k := by omega
          rw [heq]
        rw [hshift] at hr; omega
      have hcnt4 : WctCntTableValid wc lc vc s4 := fun m' hm' s' hs' => by
        unfold MachineState.getHalfword; rw [hmem4]; exact hcnt m' hm' s' hs'
      have hrec := ih (d + 1) (r - c) s4 (by omega) (by omega) hr' hpc4
        (by rw [hregs_s4 .x7 (by decide), hx7]) hs4_x10
        (by rw [hregs_s4 .x29 (by decide), hx29]) hs4_x30 hcnt4
      rcases hrec with ⟨hp1_ge, hp1_lt, hp1_rem, hp2_dp, hp2_u16, t, hstRec, hpct, ht10, ht30, hregsRec, hmemRec⟩
      refine ⟨by omega, hp1_lt, hp1_rem, hp2_dp, hp2_u16, t,
        Steps.of_eq ((hstep5.trans hstStep).trans hstRec) (by omega) (by omega),
        hpct, ht10, ht30,
        hregs_s4.trans hregsRec (fun _ h => h) (fun _ h => h),
        fun a => (hmemRec a).trans (hmem4 a)⟩

private theorem wuI_loop {image : Image} {base : Word}
    (hcode : CodeAt image base wctUnrankCode)
    (hsubIInit : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) wuBlkIInit)
    (hsubDAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) wuBlkDAddr)
    (hsubDBr : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) wuBlkDBr)
    (hsubDStep : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) wuBlkDStep)
    (hsubFoundAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) wuBlkFoundAddr)
    (hsubNextI : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) wuBlkNextI)
    (hlhu_code : wctUnrankCode[14]? = some 0x000fdf83#32)
    (hsb0_code : wctUnrankCode[20]? = some 0x01ef8023#32)
    (wc lc vc : Nat) (hlc : 2 ≤ lc) (hlc5 : lc ≤ 5) (hvc : vc < 64) (hwc64 : wc < 64)
    (hdp : ∀ m' < lc, ∀ s' ≤ vc, dpBounded wc m' s' < 2 ^ 16) :
    ∀ (rem_iters i rem r oddAcc : Nat) (s : MachineState),
      1 ≤ rem_iters → i + rem_iters = lc - 1 → rem ≤ vc → oddAcc ≤ i →
      r < dpBounded wc (rem_iters + 1) rem → r < 2 ^ 17 →
      s.pc = base + BitVec.ofNat 64 (4 * 7) →
      s.getReg .x5 = ADDR_CNT →
      s.getReg .x6 = ADDR_DIGITS →
      s.getReg .x7 = BitVec.ofNat 64 rem →
      s.getReg .x10 = BitVec.ofNat 64 r →
      s.getReg .x11 = BitVec.ofNat 64 (lc - 1) →
      s.getReg .x13 = BitVec.ofNat 64 oddAcc →
      s.getReg .x28 = BitVec.ofNat 64 i →
      WctCntTableValid wc lc vc s →
      ∃ (k : Nat) (t : MachineState) (rem_final : Nat),
        k ≤ 17 * rem_iters + 8 * rem ∧
        Steps image s k k t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 27) ∧
        t.getReg .x6 = ADDR_DIGITS ∧
        t.getReg .x7 = BitVec.ofNat 64 rem_final ∧
        t.getReg .x13 = BitVec.ofNat 64 (oddAcc +
          ((Finset.range rem_iters).filter fun j =>
            (if h : j < rem_iters + 1 then wctUnrankRecGen wc (rem_iters + 1) rem r ⟨j, h⟩ else 0) % 2 = 0).card) ∧
        rem_final < wc ∧
        (∀ j : Fin (rem_iters + 1),
          if j.val < rem_iters then
            (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (i + j.val))).toNat =
              wctUnrankRecGen wc (rem_iters + 1) rem r j
          else
            rem_final = wctUnrankRecGen wc (rem_iters + 1) rem r j) ∧
        (∀ a : Word, (∀ j < rem_iters, a ≠ ADDR_DIGITS + BitVec.ofNat 64 (i + j)) →
          t.getByte a = s.getByte a) ∧
        RegsPreserved [.x7, .x10, .x13, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside wctUnrankMem s t := by
  intro rem_iters
  induction rem_iters with
  | zero => intro _ _ _ _ _ h1; omega
  | succ rem_iters' ih =>
    intro i rem r oddAcc s _ hir hrem hodd hr_dp hr_u17 hpc hx5 hx6 hx7 hx10 hx11 hx13 hx28 hcnt
    have hsh7 : (7#64 : Word).toNat % 64 = 7 := rfl
    set m_rem := rem_iters' + 1
    -- 1. wuBlkIInit (4 steps)
    have hstII : Steps image s 4 4 _ := symRun_reloc wuSymIInit wuIndepIInit hsubIInit s hpc trivial
    set s1 := wuSymIInit.res.st.toState s
      (wuSymIInit.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 7) - 0x1000#64))
    have hregs1 : RegsPreserved [.x29, .x30] s s1 := SymState.regsPreserved wuPresIInit s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil wuMemNilIInit s _
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 11) := by
      simp only [s1, SymState.toState_pc, wuSymIInit.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 7)) 0x10#64
    have hs1_x29 : s1.getReg .x29 = ADDR_CNT + BitVec.ofNat 64 (128 * m_rem) := by
      simp only [s1, SymState.toState_getReg, wuSymIInit.res, RegFile.get, E.eval, BinOp.eval,
        hx5, hx11, hx28, hsh7]
      rw [bv_ofNat_sub (by omega) (by omega), bv_ofNat_shl]
      congr 2; omega
    have hs1_x30 : s1.getReg .x30 = BitVec.ofNat 64 0 := by
      simp [s1, wuSymIInit.res, RegFile.get, E.eval]
    -- 2. wuD_loop
    have hr_sum : r < ∑ k ∈ Finset.range wc,
        if 0 + k ≤ rem then dpBounded wc m_rem (rem - (0 + k)) else 0 := by
      simpa [dpBounded, convSpec] using hr_dp
    have hcnt1 : WctCntTableValid wc lc vc s1 := fun m' hm' s' hs' => by
      unfold MachineState.getHalfword; rw [hmem1]; exact hcnt m' hm' s' hs'
    have hD := wuD_loop hcode hsubDAddr hsubDBr hsubDStep hlhu_code wc lc vc hlc5 hvc hwc64 hdp
      m_rem rem ⟨by omega, by omega⟩ hrem wc 0 r s1 (by omega) hr_u17 hr_sum hpc1
      (by rw [hregs1 .x7 (by decide), hx7])
      (by rw [hregs1 .x10 (by decide), hx10])
      hs1_x29 hs1_x30 hcnt1
    set p := wctUnrankStepGen wc m_rem rem r 0 wc
    rcases hD with ⟨_, hp1_lt, hp1_rem, hp2_dp, hp2_u17, s2, hstD, hpc2, hs2_x10, hs2_x30, hregs2, hmem2⟩
    simp only [Nat.sub_zero] at hstD
    have hregs12 : RegsPreserved [.x10, .x29, .x30, .x31] s s2 :=
      hregs1.trans hregs2 (by decide) (by decide)
    have hmem12 : ∀ a, s2.getMem a = s.getMem a := fun a => (hmem2 a).trans (hmem1 a)
    -- 3. wuBlkFoundAddr (1 step)
    have hstFA : Steps image s2 1 1 _ := symRun_reloc wuSymFoundAddr wuIndepFoundAddr hsubFoundAddr s2 hpc2 trivial
    set s3 := wuSymFoundAddr.res.st.toState s2
      (wuSymFoundAddr.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 19) - 0x1000#64))
    have hregs3 : RegsPreserved [.x31] s2 s3 := SymState.regsPreserved wuPresFoundAddr s2 _
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil wuMemNilFoundAddr s2 _ a).trans (hmem12 a)
    have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 20) := by
      simp only [s3, SymState.toState_pc, wuSymFoundAddr.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 19)) 4#64
    have hs3_x31 : s3.getReg .x31 = ADDR_DIGITS + BitVec.ofNat 64 i := by
      simp only [s3, SymState.toState_getReg, wuSymFoundAddr.res, RegFile.get, E.eval, BinOp.eval,
        hregs12 .x6 (by decide), hregs12 .x28 (by decide), hx6, hx28]
    have hs3_x30 : s3.getReg .x30 = BitVec.ofNat 64 p.1 := by
      rw [hregs3 .x30 (by decide), hs2_x30]
    -- 4. sb x30, 0(x31) (1 step)
    have hfsb : fetch image s3 = some (.base (.SB .x31 .x30 0#12)) := by
      rw [CodeAt.fetch_at hcode 20 _ hsb0_code s3 hpc3, decode_sb_x31_x30_0]
    have haddr_sb : s3.getReg .x31 + signExtend12 0#12 = ADDR_DIGITS + BitVec.ofNat 64 i := by
      rw [hs3_x31]; simp [signExtend12]
    have hval_sb : accessValid (s3.getReg .x31 + signExtend12 0#12) 1 = true := by
      rw [haddr_sb]; exact accessValid_digits_byte (by omega)
    have hstSb := Steps.of_sb hfsb hval_sb
    set s4 := (s3.setByte (s3.getReg .x31 + signExtend12 0#12) ((s3.getReg .x30).truncate 8)).setPC (s3.pc + 4#64)
    have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 21) := by
      change s3.pc + 4#64 = _; rw [hpc3, BitVec.add_assoc]; rfl
    have hregs4 : RegsPreserved [] s3 s4 :=
      (setByte_regsPreserved [] s3 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    -- 5. wuBlkNextI (6 steps): odd_u += (d&1)^1, rem -= d, i++, blt i, a1, wu_i
    have hstNI : Steps image s4 6 6 _ := symRun_reloc wuSymNextI wuIndepNextI hsubNextI s4 hpc4 trivial
    set s5 := wuSymNextI.res.st.toState s4
      (wuSymNextI.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 21) - 0x1000#64))
    have hregs5 : RegsPreserved [.x7, .x13, .x28, .x31] s4 s5 := SymState.regsPreserved wuPresNextI s4 _
    have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil wuMemNilNextI s4 _
    have hregs_s4 : RegsPreserved [.x10, .x29, .x30, .x31] s s4 :=
      (hregs12.trans hregs3 (fun _ h => h) (by decide)).trans hregs4 (fun _ h => h) (by simp)
    have hregs_s5 : RegsPreserved [.x7, .x10, .x13, .x28, .x29, .x30, .x31] s s5 :=
      hregs_s4.trans hregs5 (by decide) (by decide)
    have hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 rem := by rw [hregs_s4 .x7 (by decide), hx7]
    have hs4_x11 : s4.getReg .x11 = BitVec.ofNat 64 (lc - 1) := by rw [hregs_s4 .x11 (by decide), hx11]
    have hs4_x13 : s4.getReg .x13 = BitVec.ofNat 64 oddAcc := by rw [hregs_s4 .x13 (by decide), hx13]
    have hs4_x28 : s4.getReg .x28 = BitVec.ofNat 64 i := by rw [hregs_s4 .x28 (by decide), hx28]
    have hs4_x30 : s4.getReg .x30 = BitVec.ofNat 64 p.1 := by rw [hregs4 .x30 (by simp), hs3_x30]
    have hs5_x7 : s5.getReg .x7 = BitVec.ofNat 64 (rem - p.1) := by
      simp only [s5, SymState.toState_getReg, wuSymNextI.res, RegFile.get, E.eval, BinOp.eval,
        hs4_x7, hs4_x30]
      exact bv_ofNat_sub hp1_rem (by omega)
    have hs5_x13 : s5.getReg .x13 = BitVec.ofNat 64 (oddAcc + if p.1 % 2 = 0 then 1 else 0) := by
      simp only [s5, SymState.toState_getReg, wuSymNextI.res, RegFile.get, E.eval, BinOp.eval,
        hs4_x13, hs4_x30]
      rw [bv_and1_xor1_eq p.1 (by omega), bv_ofNat_add]
    have hs5_x28 : s5.getReg .x28 = BitVec.ofNat 64 (i + 1) := by
      simp only [s5, SymState.toState_getReg, wuSymNextI.res, RegFile.get, E.eval, BinOp.eval,
        hs4_x28, bv_ofNat_add]
    have hmem_s5 : MemEqOutside wctUnrankMem s s5 := fun a ha => by
      rw [hmem5 a]; dsimp only [s4]; rw [MachineState.getMem_setPC, haddr_sb]
      rw [setByte_digits_wctMem s3 (by omega) _ a ha, hmem3 a]
    have hbyte_s5_eq : (s5.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = p.1 := by
      have h1 : s5.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = (s3.getReg .x30).truncate 8 := by
        unfold MachineState.getByte
        rw [hmem5]; dsimp only [s4]; rw [MachineState.getMem_setPC, haddr_sb]
        exact getByte_setByte_eq s3 (ADDR_DIGITS + BitVec.ofNat 64 i) _
      rw [h1, hs3_x30]
      exact bv_truncate8_ofNat_toNat (by omega)
    have hbyte_s5_ne : ∀ a : Word, a ≠ ADDR_DIGITS + BitVec.ofNat 64 i → s5.getByte a = s.getByte a := by
      intro a hne
      have h1 : s5.getByte a = (s3.setByte (ADDR_DIGITS + BitVec.ofNat 64 i) ((s3.getReg .x30).truncate 8)).getByte a := by
        unfold MachineState.getByte; rw [hmem5]; dsimp only [s4]; rw [MachineState.getMem_setPC, haddr_sb]
      rw [h1, getByte_setByte_ne s3 _ a _ hne]
      unfold MachineState.getByte; rw [hmem3]
    have hslt_i : BitVec.slt (BitVec.ofNat 64 i + 1#64) (BitVec.ofNat 64 (lc - 1)) = decide (i + 1 < lc - 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add,
          bv_ofNat_slt (by omega) (by omega)]
    have hstep1 : Steps image s (4 + (8 * p.1 + 5) + 1 + 1 + 6) (4 + (8 * p.1 + 5) + 1 + 1 + 6) s5 :=
      Steps.of_eq ((((hstII.trans hstD).trans hstFA).trans hstSb).trans hstNI) (by omega) (by omega)
    cases rem_iters' with
    | zero =>
      have hnotlt : ¬ (i + 1 < lc - 1) := by omega
      have hpc5 : s5.pc = base + BitVec.ofNat 64 (4 * 27) := by
        simp only [s5, SymState.toState_pc, wuSymNextI.res, E.eval, CmpOp.eval, BinOp.eval,
          hs4_x28, hs4_x11, hslt_i, hnotlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 21)) 0x18#64
      have hcard1 : ((Finset.range 1).filter fun j =>
          (if h : j < 2 then wctUnrankRecGen wc 2 rem r ⟨j, h⟩ else 0) % 2 = 0).card =
          if p.1 % 2 = 0 then 1 else 0 := by
        rw [Finset.range_one, Finset.filter_singleton]
        have h0 : wctUnrankRecGen wc 2 rem r ⟨0, by decide⟩ = p.1 := by
          simp [wctUnrankRecGen, p, m_rem]
        simp only [show (0 : Nat) < 2 by decide, ↓reduceDIte, h0]
        split_ifs <;> simp
      refine ⟨4 + (8 * p.1 + 5) + 1 + 1 + 6, s5, rem - p.1, by omega, hstep1, hpc5,
        by rw [hregs_s5 .x6 (by decide), hx6], hs5_x7,
        by rw [hs5_x13, hcard1],
        lt_wc_of_dpBounded_one_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hp2_dp), ?_, ?_, hregs_s5, hmem_s5⟩
      · intro j
        dsimp only [m_rem]
        by_cases hj0 : j.val = 0
        · simp only [hj0, Nat.zero_lt_succ, ↓reduceIte, Nat.add_zero]
          rw [hbyte_s5_eq]
          simp [wctUnrankRecGen, hj0, p, m_rem]
        · have hj1 : j.val = 1 := by omega
          simp only [hj1, lt_self_iff_false, ↓reduceIte]
          simp [wctUnrankRecGen, hj1, p, m_rem]
      · intro a ha
        exact hbyte_s5_ne a (by simpa using ha 0 (by omega))
    | succ rem_iters'' =>
      have hlt : i + 1 < lc - 1 := by omega
      have hpc5 : s5.pc = base + BitVec.ofNat 64 (4 * 7) := by
        simp only [s5, SymState.toState_pc, wuSymNextI.res, E.eval, CmpOp.eval, BinOp.eval,
          hs4_x28, hs4_x11, hslt_i, hlt, decide_true, ↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 21)) 0xffffffffffffffc8#64
      have hcnt5 : WctCntTableValid wc lc vc s5 := wctCntTableValid_of_memEqOutside hlc5 hvc hcnt hmem_s5
      set oddNext := oddAcc + if p.1 % 2 = 0 then 1 else 0
      obtain ⟨krest, t, rem_final, hkrest, hstRest, hpct, ht6, ht7, ht13, hrem_lt, hdigs, hbytesRest, hregsRest, hmemRest⟩ :=
        ih (i + 1) (rem - p.1) p.2 oddNext s5 (by omega) (by omega) (by omega) (by dsimp only [oddNext]; split_ifs <;> omega) hp2_dp hp2_u17 hpc5
          (by rw [hregs_s5 .x5 (by decide), hx5])
          (by rw [hregs_s5 .x6 (by decide), hx6])
          hs5_x7
          (by rw [hregs5 .x10 (by decide), hregs4 .x10 (by simp), hregs3 .x10 (by decide), hs2_x10])
          (by rw [hregs_s5 .x11 (by decide), hx11])
          hs5_x13 hs5_x28 hcnt5
      have hcard_split :
          ((Finset.range (rem_iters'' + 1 + 1)).filter fun j =>
            (if h : j < rem_iters'' + 1 + 1 + 1 then
              wctUnrankRecGen wc (rem_iters'' + 1 + 1 + 1) rem r ⟨j, h⟩ else 0) % 2 = 0).card =
          (if p.1 % 2 = 0 then 1 else 0) +
          ((Finset.range (rem_iters'' + 1)).filter fun j =>
            (if h : j < rem_iters'' + 1 + 1 then
              wctUnrankRecGen wc (rem_iters'' + 1 + 1) (rem - p.1) p.2 ⟨j, h⟩ else 0) % 2 = 0).card := by
        rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
        have h0 : wctUnrankRecGen wc (rem_iters'' + 1 + 1 + 1) rem r ⟨0, by omega⟩ = p.1 := by
          simp [wctUnrankRecGen, p, m_rem]
        have htail : ∀ j ∈ Finset.range (rem_iters'' + 1),
            (if (if h : j + 1 < rem_iters'' + 1 + 1 + 1 then
              wctUnrankRecGen wc (rem_iters'' + 1 + 1 + 1) rem r ⟨j + 1, h⟩ else 0) % 2 = 0 then 1 else 0) =
            (if (if h : j < rem_iters'' + 1 + 1 then
              wctUnrankRecGen wc (rem_iters'' + 1 + 1) (rem - p.1) p.2 ⟨j, h⟩ else 0) % 2 = 0 then 1 else 0) := by
          intro j hj
          have hjlt : j < rem_iters'' + 1 := Finset.mem_range.mp hj
          simp only [show j + 1 < rem_iters'' + 1 + 1 + 1 by omega, show j < rem_iters'' + 1 + 1 by omega, ↓reduceDIte]
          have hrec_eq : wctUnrankRecGen wc (rem_iters'' + 1 + 1 + 1) rem r ⟨j + 1, by omega⟩ =
              wctUnrankRecGen wc (rem_iters'' + 1 + 1) (rem - p.1) p.2 ⟨j, by omega⟩ := by
            simp [wctUnrankRecGen, p, m_rem]
          rw [hrec_eq]
        rw [Finset.sum_congr rfl htail]
        simp only [Nat.zero_lt_succ, ↓reduceDIte, h0]
        omega
      refine ⟨(4 + (8 * p.1 + 5) + 1 + 1 + 6) + krest, t, rem_final, by omega,
        Steps.of_eq (hstep1.trans hstRest) (by omega) (by omega), hpct, ht6, ht7, ?_, hrem_lt, ?_, ?_,
        hregs_s5.trans hregsRest (fun _ h => h) (fun _ h => h),
        hmem_s5.trans hmemRest⟩
      · dsimp only [m_rem] at ht13
        rw [ht13, hcard_split]; dsimp only [oddNext]; congr 1; omega
      · intro j
        dsimp only [m_rem]
        by_cases hj0 : j.val = 0
        · simp only [hj0, Nat.zero_lt_succ, ↓reduceIte, Nat.add_zero]
          rw [hbytesRest _ (fun k hk => digits_addr_ne (by omega) (by omega) (by omega)), hbyte_s5_eq]
          simp [wctUnrankRecGen, hj0, p, m_rem]
        · have hjpos : 1 ≤ j.val := by omega
          set j' : Fin (rem_iters'' + 1 + 1) := ⟨j.val - 1, by omega⟩
          have hsub := hdigs j'
          have hrec_eq : wctUnrankRecGen wc (rem_iters'' + 1 + 1 + 1) rem r j =
              wctUnrankRecGen wc (rem_iters'' + 1 + 1) (rem - p.1) p.2 j' := by
            simp [wctUnrankRecGen, hj0, p, m_rem, j']
          rw [hrec_eq]
          by_cases hjlt : j.val < rem_iters'' + 1 + 1
          · have hj'lt : j'.val < rem_iters'' + 1 := by simp [j']; omega
            rw [if_pos hjlt]; rw [if_pos hj'lt] at hsub
            rwa [show i + 1 + j'.val = i + j.val by simp [j']; omega] at hsub
          · have hj'nlt : ¬ (j'.val < rem_iters'' + 1) := by simp [j']; omega
            rw [if_neg hjlt]; rw [if_neg hj'nlt] at hsub
            exact hsub
      · intro a ha
        rw [hbytesRest a (fun k hk => by
          have := ha (k + 1) (by omega); rwa [show i + (k + 1) = i + 1 + k by omega] at this)]
        exact hbyte_s5_ne a (by simpa using ha 0 (by omega))

private theorem wctUnrankRecGen_congr_m {wc m1 m2 rem r : Nat} (hm : m1 = m2) (i : Nat) (h1 : i < m1) (h2 : i < m2) :
    wctUnrankRecGen wc m1 rem r ⟨i, h1⟩ = wctUnrankRecGen wc m2 rem r ⟨i, h2⟩ := by
  subst hm; rfl

/-- Parameterized verified RV64IM specification for `wct_unrank` (33 insns). -/
theorem wctUnrankGen_spec {image : Image} {base : Word}
    (hcode : CodeAt image base wctUnrankCode)
    (wc lc vc : Nat) (hlc : 2 ≤ lc) (hlc5 : lc ≤ 5) (hvc : vc < 64) (hwc64 : wc < 64)
    (hdp : ∀ m' < lc, ∀ s' ≤ vc, dpBounded wc m' s' < 2 ^ 16)
    (r : Nat) (hr_dp : r < dpBounded wc lc vc) (hr_u17 : r < 2 ^ 17)
    (s : MachineState) (hpc : s.pc = base)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 r)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (lc - 1))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 vc)
    (hcnt : WctCntTableValid wc lc vc s) :
    ∃ (k : Nat) (t : MachineState),
      k ≤ 13 + 17 * (lc - 1) + 8 * vc ∧
      Steps image s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64
        (oddPrefix (fun ci => if h : ci < lc then wctUnrankRecGen wc lc vc r ⟨ci, h⟩ else 0) lc) ∧
      (∀ i : Fin lc, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = wctUnrankRecGen wc lc vc r i) ∧
      RegsPreserved wctUnrankClob s t ∧
      MemEqOutside wctUnrankMem s t := by
  have hlhu_code : wctUnrankCode[14]? = some 0x000fdf83#32 := rfl
  have hsb0_code : wctUnrankCode[20]? = some 0x01ef8023#32 := rfl
  have hsbL_code : wctUnrankCode[28]? = some 0x007f8023#32 := rfl
  have hret_code : wctUnrankCode[32]? = some 0x00008067#32 := rfl
  have hsubInit : CodeAt image base wuBlkInit := by simpa [wuBlkInit] using CodeAt.sub hcode 0 7 (by decide)
  have hsubIInit : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) wuBlkIInit := CodeAt.sub hcode 7 4 (by decide)
  have hsubDAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) wuBlkDAddr := CodeAt.sub hcode 11 3 (by decide)
  have hsubDBr : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) wuBlkDBr := CodeAt.sub hcode 15 1 (by decide)
  have hsubDStep : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) wuBlkDStep := CodeAt.sub hcode 16 3 (by decide)
  have hsubFoundAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) wuBlkFoundAddr := CodeAt.sub hcode 19 1 (by decide)
  have hsubNextI : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) wuBlkNextI := CodeAt.sub hcode 21 6 (by decide)
  have hsubLastAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) wuBlkLastAddr := CodeAt.sub hcode 27 1 (by decide)
  have hsubFin : CodeAt image (base + BitVec.ofNat 64 (4 * 29)) wuBlkFin := CodeAt.sub hcode 29 3 (by decide)
  -- 1. Init (7 steps)
  have hstInit : Steps image s 7 7 _ := symRun_reloc wuSymInit wuIndepInit hsubInit s hpc trivial
  set s1 := wuSymInit.res.st.toState s (wuSymInit.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6, .x7, .x13, .x28] s s1 := SymState.regsPreserved wuPresInit s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil wuMemNilInit s _
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 7) := by
    simp only [s1, SymState.toState_pc, wuSymInit.res, E.eval]; exact bv_reloc_pc0 base 0x1c#64
  have hcnt1 : WctCntTableValid wc lc vc s1 := fun m hm sum hs => by
    unfold MachineState.getHalfword; rw [hmem1]; exact hcnt m hm sum hs
  -- 2. Outer loop i = 0..(lc - 2)
  have hlc_eq : lc - 1 + 1 = lc := by omega
  obtain ⟨kloop, s2, rem_final, hkloop, hstLoop, hpc2, hs2_x6, hs2_x7, hs2_x13, hrem_lt, hdigs, _, hregs2, hmem2⟩ :=
    wuI_loop hcode hsubIInit hsubDAddr hsubDBr hsubDStep hsubFoundAddr hsubNextI hlhu_code hsb0_code
      wc lc vc hlc hlc5 hvc hwc64 hdp (lc - 1) 0 vc r 0 s1 (by omega) (by omega) le_rfl (by omega)
      (by rwa [hlc_eq]) hr_u17 hpc1
      (by simp [s1, wuSymInit.res, RegFile.get, E.eval, ADDR_CNT])
      (by simp [s1, wuSymInit.res, RegFile.get, E.eval, ADDR_DIGITS])
      (by simp [s1, wuSymInit.res, RegFile.get, E.eval, ha2])
      (by rw [hregs1 .x10 (by decide), ha0])
      (by rw [hregs1 .x11 (by decide), ha1])
      (by simp [s1, wuSymInit.res, RegFile.get, E.eval])
      (by simp [s1, wuSymInit.res, RegFile.get, E.eval])
      hcnt1
  have hregs12 : RegsPreserved wctUnrankClob s s2 :=
    hregs1.trans hregs2 (by decide) (by decide)
  -- 3. wuBlkLastAddr (1 step): t6 = ADDR_DIGITS + (lc - 1)
  have hstLA : Steps image s2 1 1 _ := symRun_reloc wuSymLastAddr wuIndepLastAddr hsubLastAddr s2 hpc2 trivial
  set s3 := wuSymLastAddr.res.st.toState s2
    (wuSymLastAddr.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 27) - 0x1000#64))
  have hregs3 : RegsPreserved [.x31] s2 s3 := SymState.regsPreserved wuPresLastAddr s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil wuMemNilLastAddr s2 _
  have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 28) := by
    simp only [s3, SymState.toState_pc, wuSymLastAddr.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 27)) 4#64
  have hs3_x31 : s3.getReg .x31 = ADDR_DIGITS + BitVec.ofNat 64 (lc - 1) := by
    simp only [s3, SymState.toState_getReg, wuSymLastAddr.res, RegFile.get, E.eval, BinOp.eval,
      hs2_x6, hregs12 .x11 (by decide), ha1]
  have hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 rem_final := by rw [hregs3 .x7 (by decide), hs2_x7]
  -- 4. sb x7, 0(x31) (1 step)
  have hfsbL : fetch image s3 = some (.base (.SB .x31 .x7 0#12)) := by
    rw [CodeAt.fetch_at hcode 28 _ hsbL_code s3 hpc3, decode_sb_x31_x7_0]
  have haddrL : s3.getReg .x31 + signExtend12 0#12 = ADDR_DIGITS + BitVec.ofNat 64 (lc - 1) := by
    rw [hs3_x31]; simp [signExtend12]
  have hvalL : accessValid (s3.getReg .x31 + signExtend12 0#12) 1 = true := by
    rw [haddrL]; exact accessValid_digits_byte (by omega)
  have hstSbL := Steps.of_sb hfsbL hvalL
  set s4 := (s3.setByte (s3.getReg .x31 + signExtend12 0#12) ((s3.getReg .x7).truncate 8)).setPC (s3.pc + 4#64)
  have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 29) := by
    change s3.pc + 4#64 = _; rw [hpc3, BitVec.add_assoc]; rfl
  have hregs4 : RegsPreserved [] s3 s4 :=
    (setByte_regsPreserved [] s3 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  -- 5. wuBlkFin (3 steps): a0 = a3 + ((rem_final & 1) ^ 1)
  have hstFin : Steps image s4 3 3 _ := symRun_reloc wuSymFin wuIndepFin hsubFin s4 hpc4 trivial
  set s5 := wuSymFin.res.st.toState s4
    (wuSymFin.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 29) - 0x1000#64))
  have hregs5 : RegsPreserved [.x10, .x31] s4 s5 := SymState.regsPreserved wuPresFin s4 _
  have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil wuMemNilFin s4 _
  have hpc5 : s5.pc = base + BitVec.ofNat 64 (4 * 32) := by
    simp only [s5, SymState.toState_pc, wuSymFin.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 29)) 0xc#64
  -- 6. ret (1 step)
  have hstRet := Steps.of_ret hcode 32 hret_code s5 hpc5
  set t := s5.setPC (s5.getReg .x1 &&& ~~~1#64)
  have hregs_s5 : RegsPreserved wctUnrankClob s s5 :=
    ((hregs12.trans hregs3 (fun _ h => h) (by decide)).trans hregs4 (fun _ h => h) (by simp)).trans
      hregs5 (fun _ h => h) (by decide)
  have hregs_t : RegsPreserved wctUnrankClob s t :=
    hregs_s5.trans (setPC_regsPreserved [] s5 _) (fun _ h => h) (by simp)
  have hmem_s5 : MemEqOutside wctUnrankMem s s5 := by
    have hm1 : MemEqOutside wctUnrankMem s s1 := fun a _ => hmem1 a
    have hm3 : MemEqOutside wctUnrankMem s2 s3 := fun a _ => hmem3 a
    have hm4 : MemEqOutside wctUnrankMem s3 s4 := fun a ha => by
      dsimp only [s4]; rw [MachineState.getMem_setPC, haddrL]
      exact setByte_digits_wctMem s3 (by omega) _ a ha
    have hm5 : MemEqOutside wctUnrankMem s4 s5 := fun a _ => hmem5 a
    exact (((hm1.trans hmem2).trans hm3).trans hm4).trans hm5
  have hmem_t : MemEqOutside wctUnrankMem s t :=
    hmem_s5.trans (setPC_memEqOutside wctUnrankMem s5 _)
  have hdigs_cast : ∀ i : Fin lc,
      (if i.val < lc - 1 then
        (s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = wctUnrankRecGen wc lc vc r i
      else
        rem_final = wctUnrankRecGen wc lc vc r i) := by
    intro i
    have hi := hdigs ⟨i.val, by omega⟩
    have hrec : wctUnrankRecGen wc (lc - 1 + 1) vc r ⟨i.val, by omega⟩ = wctUnrankRecGen wc lc vc r i :=
      wctUnrankRecGen_congr_m hlc_eq i.val (by omega) i.isLt
    simpa [hrec] using hi
  have hrem_eq_last : rem_final = wctUnrankRecGen wc lc vc r ⟨lc - 1, by omega⟩ := by
    have := hdigs_cast ⟨lc - 1, by omega⟩
    simpa using this
  have hodd_total :
      ((Finset.range (lc - 1)).filter fun j =>
        (if h : j < lc - 1 + 1 then wctUnrankRecGen wc (lc - 1 + 1) vc r ⟨j, h⟩ else 0) % 2 = 0).card +
      (if rem_final % 2 = 0 then 1 else 0) =
      oddPrefix (fun ci => if h : ci < lc then wctUnrankRecGen wc lc vc r ⟨ci, h⟩ else 0) lc := by
    unfold oddPrefix
    rw [Finset.card_filter, Finset.card_filter]
    have hrange : Finset.range lc = Finset.range ((lc - 1) + 1) := by congr 1; omega
    rw [hrange, Finset.sum_range_succ]
    congr 1
    · apply Finset.sum_congr rfl; intro j hj
      have hjlt : j < lc - 1 := Finset.mem_range.mp hj
      have hrec : wctUnrankRecGen wc (lc - 1 + 1) vc r ⟨j, by omega⟩ =
          wctUnrankRecGen wc lc vc r ⟨j, by omega⟩ :=
        wctUnrankRecGen_congr_m hlc_eq j (by omega) (by omega)
      simp [show j < lc - 1 + 1 by omega, show j < lc by omega, hrec]
    · simp [show lc - 1 < lc by omega, hrem_eq_last]
  refine ⟨7 + kloop + 1 + 1 + 3 + 1, t, by omega,
    Steps.of_eq (((((hstInit.trans hstLoop).trans hstLA).trans hstSbL).trans hstFin).trans hstRet)
      (by omega) (by omega),
    ?_, ?_, ?_, hregs_t, hmem_t⟩
  · change s5.getReg .x1 &&& ~~~1#64 = _; rw [hregs_s5 .x1 (by decide)]
  · dsimp only [t]; rw [MachineState.getReg_setPC]
    have hs4_x13 : s4.getReg .x13 = s2.getReg .x13 := by
      rw [hregs4 .x13 (by simp), hregs3 .x13 (by decide)]
    have hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 rem_final := by
      rw [hregs4 .x7 (by simp), hs3_x7]
    simp only [s5, SymState.toState_getReg, wuSymFin.res, RegFile.get, E.eval, BinOp.eval,
      hs4_x13, hs4_x7, hs2_x13, Nat.zero_add]
    rw [bv_and1_xor1_eq rem_final (by omega), bv_ofNat_add, hodd_total]
  · intro i
    have hi := hdigs_cast i
    have ht_byte : t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val) =
        (s3.setByte (ADDR_DIGITS + BitVec.ofNat 64 (lc - 1)) ((s3.getReg .x7).truncate 8)).getByte
          (ADDR_DIGITS + BitVec.ofNat 64 i.val) := by
      unfold MachineState.getByte; dsimp only [t, s4]
      rw [MachineState.getMem_setPC, hmem5, MachineState.getMem_setPC, haddrL]
    rw [ht_byte]
    by_cases hlt : i.val < lc - 1
    · rw [getByte_setByte_ne _ _ _ _ (digits_addr_ne (by omega) (by omega) (by omega))]
      have hs3b : s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val) =
          s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val) := by
        unfold MachineState.getByte; rw [hmem3]
      rw [hs3b]; simpa [hlt] using hi
    · have hieq : i.val = lc - 1 := by omega
      rw [hieq, getByte_setByte_eq, hs3_x7, bv_truncate8_ofNat_toNat (by omega)]
      simpa [hlt] using hi

/-- Unified 2-shape WCT unranking spec matching `Codebook.wctUnrankFun j r` directly! -/
theorem wctUnrank_spec {image : Image} {base : Word}
    (hcode : CodeAt image base wctUnrankCode)
    (j : Nat) (r : Fin (wctM j))
    (s : MachineState) (hpc : s.pc = base)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 r.val)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (wctLc j - 1))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (wctVc j))
    (hcnt : WctCntTableValid (wctWc j) (wctLc j) (wctVc j) s) :
    ∃ (k : Nat) (t : MachineState),
      k ≤ 420 ∧
      Steps image s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (oddPrefix (wctUnrankFun j r) (wctLc j)) ∧
      (∀ ci < wctLc j, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = wctUnrankFun j r ci) ∧
      RegsPreserved wctUnrankClob s t ∧
      MemEqOutside wctUnrankMem s t := by
  by_cases hj : j < 2
  · have hwc : wctWc j = WCT_WC_A := by simp [wctWc, hj]
    have hlc : wctLc j = WCT_LC_A := by simp [wctLc, hj]
    have hvc : wctVc j = WCT_VC_A := by simp [wctVc, hj]
    have hm : wctM j = WCT_M_A := by simp [wctM, hj]
    have hr_lt : r.val < WCT_M_A := by rw [← hm]; exact r.isLt
    have hr_dp : r.val < dpBounded WCT_WC_A WCT_LC_A WCT_VC_A := by
      rw [show WCT_LC_A = 4 by rfl, wctCntA_4_43]; exact hr_lt
    have hr_u17 : r.val < 2 ^ 17 := lt_trans hr_lt (by decide)
    rw [hlc] at ha1; rw [hvc] at ha2; rw [hwc, hlc, hvc] at hcnt
    obtain ⟨k, t, hk, hst, hpct, ht10, hdigs, hregs, hmem⟩ :=
      wctUnrankGen_spec hcode WCT_WC_A WCT_LC_A WCT_VC_A (by decide) (by decide) (by decide) (by decide)
        (fun m' hm' s' hs' => dpBounded_wctA_lt hm' hs') r.val hr_dp hr_u17 s hpc ha0 ha1 ha2 hcnt
    have hfun : ∀ (ci : Nat) (hci : ci < WCT_LC_A),
        wctUnrankFun j r ci = wctUnrankRecGen WCT_WC_A WCT_LC_A WCT_VC_A r.val ⟨ci, hci⟩ := by
      intro ci hci
      simp only [wctUnrankFun, hj, hci, ↓reduceDIte, wctUnrankA]
      exact wctUnrankRecGen_congr_m (show 4 = WCT_LC_A from rfl) ci hci hci
    have hodd : oddPrefix (fun ci => if h : ci < WCT_LC_A then wctUnrankRecGen WCT_WC_A WCT_LC_A WCT_VC_A r.val ⟨ci, h⟩ else 0) WCT_LC_A =
        oddPrefix (wctUnrankFun j r) (wctLc j) := by
      rw [hlc]; unfold oddPrefix; apply congrArg Finset.card; ext ci
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hci, hpar⟩; exact ⟨hci, by rw [dif_pos hci] at hpar; rw [hfun ci hci]; exact hpar⟩
      · rintro ⟨hci, hpar⟩; exact ⟨hci, by rw [dif_pos hci, ← hfun ci hci]; exact hpar⟩
    refine ⟨k, t, by simp [WCT_LC_A, WCT_VC_A] at hk; omega, hst, hpct,
      ht10.trans (congrArg (BitVec.ofNat 64) hodd), ?_, hregs, hmem⟩
    intro ci hci; rw [hlc] at hci; rw [hfun ci hci]; exact hdigs ⟨ci, hci⟩
  · have hwc : wctWc j = WCT_WC_B := by simp [wctWc, hj]
    have hlc : wctLc j = WCT_LC_B := by simp [wctLc, hj]
    have hvc : wctVc j = WCT_VC_B := by simp [wctVc, hj]
    have hm : wctM j = WCT_M_B := by simp [wctM, hj]
    have hr_lt : r.val < WCT_M_B := by rw [← hm]; exact r.isLt
    have hr_dp : r.val < dpBounded WCT_WC_B WCT_LC_B WCT_VC_B := by
      rw [show WCT_LC_B = 5 by rfl, wctCntB_5_35]; exact hr_lt
    have hr_u17 : r.val < 2 ^ 17 := lt_trans hr_lt (by decide)
    rw [hlc] at ha1; rw [hvc] at ha2; rw [hwc, hlc, hvc] at hcnt
    obtain ⟨k, t, hk, hst, hpct, ht10, hdigs, hregs, hmem⟩ :=
      wctUnrankGen_spec hcode WCT_WC_B WCT_LC_B WCT_VC_B (by decide) (by decide) (by decide) (by decide)
        (fun m' hm' s' hs' => dpBounded_wctB_lt hm' hs') r.val hr_dp hr_u17 s hpc ha0 ha1 ha2 hcnt
    have hfun : ∀ (ci : Nat) (hci : ci < WCT_LC_B),
        wctUnrankFun j r ci = wctUnrankRecGen WCT_WC_B WCT_LC_B WCT_VC_B r.val ⟨ci, hci⟩ := by
      intro ci hci
      simp only [wctUnrankFun, hj, hci, ↓reduceDIte, wctUnrankB]
      exact wctUnrankRecGen_congr_m (show 5 = WCT_LC_B from rfl) ci hci hci
    have hodd : oddPrefix (fun ci => if h : ci < WCT_LC_B then wctUnrankRecGen WCT_WC_B WCT_LC_B WCT_VC_B r.val ⟨ci, h⟩ else 0) WCT_LC_B =
        oddPrefix (wctUnrankFun j r) (wctLc j) := by
      rw [hlc]; unfold oddPrefix; apply congrArg Finset.card; ext ci
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hci, hpar⟩; exact ⟨hci, by rw [dif_pos hci] at hpar; rw [hfun ci hci]; exact hpar⟩
      · rintro ⟨hci, hpar⟩; exact ⟨hci, by rw [dif_pos hci, ← hfun ci hci]; exact hpar⟩
    refine ⟨k, t, by simp [WCT_LC_B, WCT_VC_B] at hk; omega, hst, hpct,
      ht10.trans (congrArg (BitVec.ofNat 64) hodd), ?_, hregs, hmem⟩
    intro ci hci; rw [hlc] at hci; rw [hfun ci hci]; exact hdigs ⟨ci, hci⟩

/-! ============================================================================
    SECTION 2: Verified Spec for `decode_wots` (Mode-2 Radix-72, 54 insns)
    ============================================================================ -/

private theorem bv_ult_eq (a b : Word) : BitVec.ult a b = decide (a.toNat < b.toNat) := by
  simp [BitVec.ult]

private theorem rv64_divu_72 (n : Nat) (hn : n < 2 ^ 64) :
    rv64_divu (BitVec.ofNat 64 n) 72#64 = BitVec.ofNat 64 (n / 72) := by
  unfold rv64_divu
  have hne : ((72#64 : Word) == 0#64) = false := rfl
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
      Nat.mod_eq_of_lt (show 72 < 2 ^ 64 by decide),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self n 72) hn)]

private theorem rv64_remu_72 (n : Nat) (hn : n < 2 ^ 64) :
    rv64_remu (BitVec.ofNat 64 n) 72#64 = BitVec.ofNat 64 (n % 72) := by
  unfold rv64_remu
  have hne : ((72#64 : Word) == 0#64) = false := rfl
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
      Nat.mod_eq_of_lt (show 72 < 2 ^ 64 by decide),
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt n (show 0 < 72 by decide)) (show 72 < 2 ^ 64 by decide))]

private theorem mod_72_10_div_mod_72 (n i : Nat) (hi : i < 10) :
    ((n % 72 ^ 10) / 72 ^ i) % 72 = (n / 72 ^ i) % 72 := by
  have hexp : 72 ^ 10 = (72 * 72 ^ (9 - i)) * 72 ^ i := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have hre : n = n % 72 ^ 10 + (n / 72 ^ 10 * 72 * 72 ^ (9 - i)) * 72 ^ i := by
    have hdiv := Nat.div_add_mod n (72 ^ 10)
    calc n = n % 72 ^ 10 + n / 72 ^ 10 * 72 ^ 10 := by omega
      _ = n % 72 ^ 10 + n / 72 ^ 10 * ((72 * 72 ^ (9 - i)) * 72 ^ i) := by rw [hexp]
      _ = n % 72 ^ 10 + (n / 72 ^ 10 * 72 * 72 ^ (9 - i)) * 72 ^ i := by ring
  conv_rhs => rw [hre]
  rw [Nat.add_mul_div_right _ _ (by positivity : 0 < 72 ^ i)]
  have hre2 : n % 72 ^ 10 / 72 ^ i + n / 72 ^ 10 * 72 * 72 ^ (9 - i) =
      n % 72 ^ 10 / 72 ^ i + (n / 72 ^ 10 * 72 ^ (9 - i)) * 72 := by ring
  rw [hre2, Nat.add_mul_mod_self_right]

/-- Registers clobbered by `decode_wots` (preserves `a2, a4..a7, s0..s11`). -/
def decodeWotsClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x13, .x28, .x29, .x30, .x31]

/-- Memory range touched by `decode_wots`: `ADDR_DIGITS[0..24)` = `[0x1300, 0x1318)`. -/
def decodeWotsMem : List (Nat × Nat) := [(0x1300, 0x1318)]

private def dwBlkTop0 : List (BitVec 32) := (decodeWotsCode.drop 0).take 6
private def dwBlkTop1 : List (BitVec 32) := (decodeWotsCode.drop 6).take 2
private def dwBlkTop2 : List (BitVec 32) := (decodeWotsCode.drop 8).take 8
private def dwBlkTop3 : List (BitVec 32) := (decodeWotsCode.drop 16).take 3
private def dwBlkRed0 : List (BitVec 32) := (decodeWotsCode.drop 19).take 1
private def dwBlkRed1 : List (BitVec 32) := (decodeWotsCode.drop 20).take 2
private def dwBlkRed2 : List (BitVec 32) := (decodeWotsCode.drop 22).take 1
private def dwBlkInit : List (BitVec 32) := (decodeWotsCode.drop 23).take 7
private def dwBlkLoopA : List (BitVec 32) := (decodeWotsCode.drop 30).take 3
private def dwBlkLoopB : List (BitVec 32) := (decodeWotsCode.drop 34).take 5
private def dwBlkLoopC : List (BitVec 32) := (decodeWotsCode.drop 40).take 5
private def dwBlkCheckSum : List (BitVec 32) := (decodeWotsCode.drop 45).take 1
private def dwBlkCheckOdd : List (BitVec 32) := (decodeWotsCode.drop 46).take 2
private def dwBlkOk : List (BitVec 32) := (decodeWotsCode.drop 48).take 3
private def dwBlkFail : List (BitVec 32) := (decodeWotsCode.drop 52).take 1

shrincs_block dwSymTop0 := symRun {} dwBlkTop0 0x1000#64 10
shrincs_block dwSymTop1 := symRun {} dwBlkTop1 0x1000#64 4
shrincs_block dwSymTop2 := symRun {} dwBlkTop2 0x1000#64 12
shrincs_block dwSymTop3 := symRun {} dwBlkTop3 0x1000#64 6
shrincs_block dwSymRed0 := symRun {} dwBlkRed0 0x1000#64 4
shrincs_block dwSymRed1 := symRun {} dwBlkRed1 0x1000#64 4
shrincs_block dwSymRed2 := symRun {} dwBlkRed2 0x1000#64 4
shrincs_block dwSymInit := symRun {} dwBlkInit 0x1000#64 10
shrincs_block dwSymLoopA := symRun {} dwBlkLoopA 0x1000#64 6
shrincs_block dwSymLoopB := symRun {} dwBlkLoopB 0x1000#64 8
shrincs_block dwSymLoopC := symRun {} dwBlkLoopC 0x1000#64 8
shrincs_block dwSymCheckSum := symRun {} dwBlkCheckSum 0x1000#64 4
shrincs_block dwSymCheckOdd := symRun {} dwBlkCheckOdd 0x1000#64 4
shrincs_block dwSymOk := symRun {} dwBlkOk 0x1000#64 6
shrincs_block dwSymFail := symRun {} dwBlkFail 0x1000#64 4

private theorem dwIndepTop0 : allPcIndep dwBlkTop0 = true := rfl
private theorem dwIndepTop1 : allPcIndep dwBlkTop1 = true := rfl
private theorem dwIndepTop2 : allPcIndep dwBlkTop2 = true := rfl
private theorem dwIndepTop3 : allPcIndep dwBlkTop3 = true := rfl
private theorem dwIndepRed0 : allPcIndep dwBlkRed0 = true := rfl
private theorem dwIndepRed1 : allPcIndep dwBlkRed1 = true := rfl
private theorem dwIndepRed2 : allPcIndep dwBlkRed2 = true := rfl
private theorem dwIndepInit : allPcIndep dwBlkInit = true := rfl
private theorem dwIndepLoopA : allPcIndep dwBlkLoopA = true := rfl
private theorem dwIndepLoopB : allPcIndep dwBlkLoopB = true := rfl
private theorem dwIndepLoopC : allPcIndep dwBlkLoopC = true := rfl
private theorem dwIndepCheckSum : allPcIndep dwBlkCheckSum = true := rfl
private theorem dwIndepCheckOdd : allPcIndep dwBlkCheckOdd = true := rfl
private theorem dwIndepOk : allPcIndep dwBlkOk = true := rfl
private theorem dwIndepFail : allPcIndep dwBlkFail = true := rfl

private theorem dwPresTop0 : regFilePreserved [.x5, .x29, .x30, .x31] dwSymTop0.res.st.regs = true := rfl
private theorem dwPresTop1 : regFilePreserved [.x31] dwSymTop1.res.st.regs = true := rfl
private theorem dwPresTop2 : regFilePreserved [.x6, .x7, .x28] dwSymTop2.res.st.regs = true := rfl
private theorem dwPresTop3 : regFilePreserved [.x29] dwSymTop3.res.st.regs = true := rfl
private theorem dwPresRed0 : regFilePreserved [] dwSymRed0.res.st.regs = true := rfl
private theorem dwPresRed1 : regFilePreserved [.x6] dwSymRed1.res.st.regs = true := rfl
private theorem dwPresRed2 : regFilePreserved [.x6] dwSymRed2.res.st.regs = true := rfl
private theorem dwPresInit : regFilePreserved [.x5, .x10, .x13, .x28, .x29, .x30] dwSymInit.res.st.regs = true := rfl
private theorem dwPresLoopA : regFilePreserved [.x11, .x28, .x31] dwSymLoopA.res.st.regs = true := rfl
private theorem dwPresLoopB : regFilePreserved [.x6, .x13, .x28, .x31] dwSymLoopB.res.st.regs = true := rfl
private theorem dwPresLoopC : regFilePreserved [.x7, .x13, .x29, .x31] dwSymLoopC.res.st.regs = true := rfl
private theorem dwPresCheckSum : regFilePreserved [] dwSymCheckSum.res.st.regs = true := rfl
private theorem dwPresCheckOdd : regFilePreserved [.x30] dwSymCheckOdd.res.st.regs = true := rfl
private theorem dwPresOk : regFilePreserved [.x10, .x11] dwSymOk.res.st.regs = true := rfl
private theorem dwPresFail : regFilePreserved [.x10] dwSymFail.res.st.regs = true := rfl

private theorem dwMemNilTop0 : dwSymTop0.res.st.mem = [] := rfl
private theorem dwMemNilTop1 : dwSymTop1.res.st.mem = [] := rfl
private theorem dwMemNilTop2 : dwSymTop2.res.st.mem = [] := rfl
private theorem dwMemNilTop3 : dwSymTop3.res.st.mem = [] := rfl
private theorem dwMemNilRed0 : dwSymRed0.res.st.mem = [] := rfl
private theorem dwMemNilRed1 : dwSymRed1.res.st.mem = [] := rfl
private theorem dwMemNilRed2 : dwSymRed2.res.st.mem = [] := rfl
private theorem dwMemNilInit : dwSymInit.res.st.mem = [] := rfl
private theorem dwMemNilLoopA : dwSymLoopA.res.st.mem = [] := rfl
private theorem dwMemNilLoopB : dwSymLoopB.res.st.mem = [] := rfl
private theorem dwMemNilLoopC : dwSymLoopC.res.st.mem = [] := rfl
private theorem dwMemNilCheckSum : dwSymCheckSum.res.st.mem = [] := rfl
private theorem dwMemNilCheckOdd : dwSymCheckOdd.res.st.mem = [] := rfl
private theorem dwMemNilOk : dwSymOk.res.st.mem = [] := rfl
private theorem dwMemNilFail : dwSymFail.res.st.mem = [] := rfl

private theorem decode_sb_x11_x31_0 : decodeInstruction 0x01f58023#32 = some (.base (.SB .x11 .x31 0#12)) := rfl
private theorem decode_sb_x11_x31_10 : decodeInstruction 0x01f58523#32 = some (.base (.SB .x11 .x31 10#12)) := rfl

private theorem setByte_digits_wotsMem (s : MachineState) {n : Nat} (hn : n < 20) (b : BitVec 8) :
    MemEqOutside decodeWotsMem s (s.setByte (ADDR_DIGITS + BitVec.ofNat 64 n) b) := by
  intro a ha
  have h1 := ha (0x1300, 0x1318) (by simp [decodeWotsMem])
  rw [getMem_setByte_ne]
  intro heq; rw [heq] at h1
  rw [alignToDword_toNat, show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

private theorem wotsSum_extractWotsDigit (ans : BitVec 256) :
    wotsSum (extractWotsDigit ans) =
      ∑ i ∈ Finset.range 10,
        ((((ans.extractLsb' 0 64).toNat % 72 ^ 10) / 72 ^ i) % 72 +
         ((ans.extractLsb' 64 64).toNat / 72 ^ i) % 72) := by
  unfold wotsSum
  have h1 : (∑ i : Fin 20, (extractWotsDigit ans i).val) =
      ∑ i : Fin 20, (if h : i.val < 20 then (extractWotsDigit ans ⟨i.val, h⟩).val else 0) :=
    Finset.sum_congr rfl (fun i _ => by simp)
  rw [h1, Fin.sum_univ_eq_sum_range (fun i => if h : i < 20 then (extractWotsDigit ans ⟨i, h⟩).val else 0) 20]
  rw [show Finset.range 20 = Finset.range (10 + 10) by rfl, Finset.sum_range_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i hi
  have hi10 : i < 10 := Finset.mem_range.mp hi
  simp only [show i < 20 by omega, show 10 + i < 20 by omega, ↓reduceDIte,
    extractWotsDigit, hi10, show ¬ (10 + i < 10) by omega, show 10 + i - 10 = i by omega]
  rw [mod_72_10_div_mod_72 _ i hi10]

private theorem wotsOddD_extractWotsDigit (ans : BitVec 256) :
    20 - wotsOddCount (extractWotsDigit ans) =
      ∑ i ∈ Finset.range 10,
        (((((ans.extractLsb' 0 64).toNat % 72 ^ 10) / 72 ^ i) % 72) % 2 +
         (((ans.extractLsb' 64 64).toNat / 72 ^ i) % 72) % 2) := by
  have hcomp : wotsOddCount (extractWotsDigit ans) +
      (Finset.univ.filter fun i : Fin 20 => (extractWotsDigit ans i).val % 2 ≠ 0).card = 20 := by
    unfold wotsOddCount
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    have hunion : (Finset.univ.filter fun i : Fin 20 => (extractWotsDigit ans i).val % 2 = 0) ∪
        (Finset.univ.filter fun i : Fin 20 => (extractWotsDigit ans i).val % 2 ≠ 0) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Classical.em _
    rw [hunion, Finset.card_fin]
  have hcard : (Finset.univ.filter fun i : Fin 20 => (extractWotsDigit ans i).val % 2 ≠ 0).card =
      ∑ i : Fin 20, (extractWotsDigit ans i).val % 2 := by
    rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro i _
    have hlt : (extractWotsDigit ans i).val % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h0 : (extractWotsDigit ans i).val % 2 = 0 <;> simp [h0]; omega
  have hsum : (∑ i : Fin 20, (extractWotsDigit ans i).val % 2) =
      ∑ i ∈ Finset.range 10,
        (((((ans.extractLsb' 0 64).toNat % 72 ^ 10) / 72 ^ i) % 72) % 2 +
         (((ans.extractLsb' 64 64).toNat / 72 ^ i) % 72) % 2) := by
    have h1 : (∑ i : Fin 20, (extractWotsDigit ans i).val % 2) =
        ∑ i : Fin 20, (if h : i.val < 20 then (extractWotsDigit ans ⟨i.val, h⟩).val % 2 else 0) :=
      Finset.sum_congr rfl (fun i _ => by simp)
    rw [h1, Fin.sum_univ_eq_sum_range (fun i => if h : i < 20 then (extractWotsDigit ans ⟨i, h⟩).val % 2 else 0) 20]
    rw [show Finset.range 20 = Finset.range (10 + 10) by rfl, Finset.sum_range_add, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i hi
    have hi10 : i < 10 := Finset.mem_range.mp hi
    simp only [show i < 20 by omega, show 10 + i < 20 by omega, ↓reduceDIte,
      extractWotsDigit, hi10, show ¬ (10 + i < 10) by omega, show 10 + i - 10 = i by omega]
    rw [mod_72_10_div_mod_72 _ i hi10]
  omega

private theorem wotsSum_lt (v : WotsDigits) : wotsSum v < 2 ^ 64 := by
  have hle : wotsSum v ≤ ∑ _i : Fin 20, 72 :=
    Finset.sum_le_sum fun i _ => Nat.le_of_lt (v i).isLt
  simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hle; omega

private theorem wotsOddCount_le20 (v : WotsDigits) : wotsOddCount v ≤ 20 := by
  unfold wotsOddCount
  exact (Finset.card_filter_le _ _).trans (by simp)

private theorem dw_iter_spec {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode)
    (hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) dwBlkLoopA)
    (hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 34)) dwBlkLoopB)
    (hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 40)) dwBlkLoopC)
    (hsb0_code : decodeWotsCode[33]? = some 0x01f58023#32)
    (hsb10_code : decodeWotsCode[39]? = some 0x01f58523#32)
    (u0 u1 : Nat) (hu0 : u0 < 2 ^ 64) (hu1 : u1 < 2 ^ 64) (i acc oddAcc : Nat) (hi : i < 10)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 30))
    (hx5 : s.getReg .x5 = ADDR_DIGITS)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 (u0 / 72 ^ i))
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 (u1 / 72 ^ i))
    (hx10 : s.getReg .x10 = 72#64)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 oddAcc)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 acc)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 i)
    (hx30 : s.getReg .x30 = 10#64) :
    let d0 := (u0 / 72 ^ i) % 72
    let d1 := (u1 / 72 ^ i) % 72
    ∃ t : MachineState,
      Steps image s 15 27 t ∧
      t.pc = (if i + 1 < 10 then base + BitVec.ofNat 64 (4 * 30) else base + BitVec.ofNat 64 (4 * 45)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (u0 / 72 ^ (i + 1)) ∧
      t.getReg .x7 = BitVec.ofNat 64 (u1 / 72 ^ (i + 1)) ∧
      t.getReg .x13 = BitVec.ofNat 64 (oddAcc + (d0 % 2 + d1 % 2)) ∧
      t.getReg .x28 = BitVec.ofNat 64 (acc + (d0 + d1)) ∧
      t.getReg .x29 = BitVec.ofNat 64 (i + 1) ∧
      (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = d0 ∧
      (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (10 + i))).toNat = d1 ∧
      (∀ a : Word, a ≠ ADDR_DIGITS + BitVec.ofNat 64 i →
        a ≠ ADDR_DIGITS + BitVec.ofNat 64 (10 + i) → t.getByte a = s.getByte a) ∧
      RegsPreserved [.x6, .x7, .x11, .x13, .x28, .x29, .x31] s t ∧
      MemEqOutside decodeWotsMem s t := by
  have hu0_lt : u0 / 72 ^ i < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hu0
  have hu1_lt : u1 / 72 ^ i < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hu1
  set d0 := (u0 / 72 ^ i) % 72
  set d1 := (u1 / 72 ^ i) % 72
  have hd0_lt : d0 < 72 := Nat.mod_lt _ (by decide)
  have hd1_lt : d1 < 72 := Nat.mod_lt _ (by decide)
  have hd0_bv : rv64_remu (BitVec.ofNat 64 (u0 / 72 ^ i)) 72#64 = BitVec.ofNat 64 d0 :=
    rv64_remu_72 _ hu0_lt
  have hd1_bv : rv64_remu (BitVec.ofNat 64 (u1 / 72 ^ i)) 72#64 = BitVec.ofNat 64 d1 :=
    rv64_remu_72 _ hu1_lt
  have hq0_bv : rv64_divu (BitVec.ofNat 64 (u0 / 72 ^ i)) 72#64 =
      BitVec.ofNat 64 (u0 / 72 ^ (i + 1)) := by
    rw [rv64_divu_72 _ hu0_lt, Nat.div_div_eq_div_mul, ← pow_succ]
  have hq1_bv : rv64_divu (BitVec.ofNat 64 (u1 / 72 ^ i)) 72#64 =
      BitVec.ofNat 64 (u1 / 72 ^ (i + 1)) := by
    rw [rv64_divu_72 _ hu1_lt, Nat.div_div_eq_div_mul, ← pow_succ]
  -- 1. dwBlkLoopA (3 steps, 6 cyc)
  have hstA : Steps image s 3 6 _ := symRun_reloc dwSymLoopA dwIndepLoopA hsubA s hpc trivial
  set s1 := dwSymLoopA.res.st.toState s
    (dwSymLoopA.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 30) - 0x1000#64))
  have hregs1 : RegsPreserved [.x11, .x28, .x31] s s1 := SymState.regsPreserved dwPresLoopA s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwMemNilLoopA s _
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 33) := by
    simp only [s1, SymState.toState_pc, dwSymLoopA.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 30)) 0xc#64
  have hs1_x11 : s1.getReg .x11 = ADDR_DIGITS + BitVec.ofNat 64 i := by
    simp only [s1, SymState.toState_getReg, dwSymLoopA.res, RegFile.get, E.eval, BinOp.eval, hx5, hx29]
  have hs1_x28 : s1.getReg .x28 = BitVec.ofNat 64 (acc + d0) := by
    simp only [s1, SymState.toState_getReg, dwSymLoopA.res, RegFile.get, E.eval, BinOp.eval,
      hx6, hx10, hx28, hd0_bv, bv_ofNat_add]
  have hs1_x31 : s1.getReg .x31 = BitVec.ofNat 64 d0 := by
    simp only [s1, SymState.toState_getReg, dwSymLoopA.res, RegFile.get, E.eval, BinOp.eval,
      hx6, hx10, hd0_bv]
  -- 2. sb x31, 0(x11) (1 step, 1 cyc)
  have hfsb0 : fetch image s1 = some (.base (.SB .x11 .x31 0#12)) := by
    rw [CodeAt.fetch_at hcode 33 _ hsb0_code s1 hpc1, decode_sb_x11_x31_0]
  have haddr0 : s1.getReg .x11 + signExtend12 0#12 = ADDR_DIGITS + BitVec.ofNat 64 i := by
    rw [hs1_x11]; simp [signExtend12]
  have hval0 : accessValid (s1.getReg .x11 + signExtend12 0#12) 1 = true := by
    rw [haddr0]; exact accessValid_digits_byte (by omega)
  have hstSb0 := Steps.of_sb hfsb0 hval0
  set s2 := (s1.setByte (s1.getReg .x11 + signExtend12 0#12) ((s1.getReg .x31).truncate 8)).setPC (s1.pc + 4#64)
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 34) := by
    change s1.pc + 4#64 = _; rw [hpc1, BitVec.add_assoc]; rfl
  have hregs2 : RegsPreserved [] s1 s2 :=
    (setByte_regsPreserved [] s1 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  -- 3. dwBlkLoopB (5 steps, 11 cyc)
  have hstB : Steps image s2 5 11 _ := symRun_reloc dwSymLoopB dwIndepLoopB hsubB s2 hpc2 trivial
  set s3 := dwSymLoopB.res.st.toState s2
    (dwSymLoopB.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 34) - 0x1000#64))
  have hregs3 : RegsPreserved [.x6, .x13, .x28, .x31] s2 s3 := SymState.regsPreserved dwPresLoopB s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil dwMemNilLoopB s2 _
  have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 39) := by
    simp only [s3, SymState.toState_pc, dwSymLoopB.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 34)) 0x14#64
  have hs2_x6 : s2.getReg .x6 = BitVec.ofNat 64 (u0 / 72 ^ i) := by
    rw [hregs2 .x6 (by simp), hregs1 .x6 (by decide), hx6]
  have hs2_x7 : s2.getReg .x7 = BitVec.ofNat 64 (u1 / 72 ^ i) := by
    rw [hregs2 .x7 (by simp), hregs1 .x7 (by decide), hx7]
  have hs2_x10 : s2.getReg .x10 = 72#64 := by
    rw [hregs2 .x10 (by simp), hregs1 .x10 (by decide), hx10]
  have hs2_x13 : s2.getReg .x13 = BitVec.ofNat 64 oddAcc := by
    rw [hregs2 .x13 (by simp), hregs1 .x13 (by decide), hx13]
  have hs2_x28 : s2.getReg .x28 = BitVec.ofNat 64 (acc + d0) := by
    rw [hregs2 .x28 (by simp), hs1_x28]
  have hs2_x31 : s2.getReg .x31 = BitVec.ofNat 64 d0 := by
    rw [hregs2 .x31 (by simp), hs1_x31]
  have hs3_x6 : s3.getReg .x6 = BitVec.ofNat 64 (u0 / 72 ^ (i + 1)) := by
    simp only [s3, SymState.toState_getReg, dwSymLoopB.res, RegFile.get, E.eval, BinOp.eval,
      hs2_x6, hs2_x10, hq0_bv]
  have hs3_x13 : s3.getReg .x13 = BitVec.ofNat 64 (oddAcc + d0 % 2) := by
    simp only [s3, SymState.toState_getReg, dwSymLoopB.res, RegFile.get, E.eval, BinOp.eval,
      hs2_x13, hs2_x31, bv_and1_eq_mod2 d0 (by omega), bv_ofNat_add]
  have hs3_x28 : s3.getReg .x28 = BitVec.ofNat 64 (acc + (d0 + d1)) := by
    simp only [s3, SymState.toState_getReg, dwSymLoopB.res, RegFile.get, E.eval, BinOp.eval,
      hs2_x28, hs2_x7, hs2_x10, hd1_bv, bv_ofNat_add, Nat.add_assoc]
  have hs3_x31 : s3.getReg .x31 = BitVec.ofNat 64 d1 := by
    simp only [s3, SymState.toState_getReg, dwSymLoopB.res, RegFile.get, E.eval, BinOp.eval,
      hs2_x7, hs2_x10, hd1_bv]
  have hs3_x11 : s3.getReg .x11 = ADDR_DIGITS + BitVec.ofNat 64 i := by
    rw [hregs3 .x11 (by decide), hregs2 .x11 (by simp), hs1_x11]
  -- 4. sb x31, 10(x11) (1 step, 1 cyc)
  have hfsb10 : fetch image s3 = some (.base (.SB .x11 .x31 10#12)) := by
    rw [CodeAt.fetch_at hcode 39 _ hsb10_code s3 hpc3, decode_sb_x11_x31_10]
  have haddr10 : s3.getReg .x11 + signExtend12 10#12 = ADDR_DIGITS + BitVec.ofNat 64 (10 + i) := by
    rw [hs3_x11, show signExtend12 10#12 = BitVec.ofNat 64 10 by decide, BitVec.add_assoc, bv_ofNat_add]
    congr 2; omega
  have hval10 : accessValid (s3.getReg .x11 + signExtend12 10#12) 1 = true := by
    rw [haddr10]; exact accessValid_digits_byte (by omega)
  have hstSb10 := Steps.of_sb hfsb10 hval10
  set s4 := (s3.setByte (s3.getReg .x11 + signExtend12 10#12) ((s3.getReg .x31).truncate 8)).setPC (s3.pc + 4#64)
  have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 40) := by
    change s3.pc + 4#64 = _; rw [hpc3, BitVec.add_assoc]; rfl
  have hregs4 : RegsPreserved [] s3 s4 :=
    (setByte_regsPreserved [] s3 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  -- 5. dwBlkLoopC (5 steps, 8 cyc)
  have hstC : Steps image s4 5 8 _ := symRun_reloc dwSymLoopC dwIndepLoopC hsubC s4 hpc4 trivial
  set s5 := dwSymLoopC.res.st.toState s4
    (dwSymLoopC.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 40) - 0x1000#64))
  have hregs5 : RegsPreserved [.x7, .x13, .x29, .x31] s4 s5 := SymState.regsPreserved dwPresLoopC s4 _
  have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil dwMemNilLoopC s4 _
  have hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 (u1 / 72 ^ i) := by
    rw [hregs4 .x7 (by simp), hregs3 .x7 (by decide), hs2_x7]
  have hs4_x10 : s4.getReg .x10 = 72#64 := by
    rw [hregs4 .x10 (by simp), hregs3 .x10 (by decide), hs2_x10]
  have hs4_x13 : s4.getReg .x13 = BitVec.ofNat 64 (oddAcc + d0 % 2) := by
    rw [hregs4 .x13 (by simp), hs3_x13]
  have hs4_x31 : s4.getReg .x31 = BitVec.ofNat 64 d1 := by
    rw [hregs4 .x31 (by simp), hs3_x31]
  have hs4_x29 : s4.getReg .x29 = BitVec.ofNat 64 i := by
    rw [hregs4 .x29 (by simp), hregs3 .x29 (by decide), hregs2 .x29 (by simp), hregs1 .x29 (by decide), hx29]
  have hs4_x30 : s4.getReg .x30 = 10#64 := by
    rw [hregs4 .x30 (by simp), hregs3 .x30 (by decide), hregs2 .x30 (by simp), hregs1 .x30 (by decide), hx30]
  have hslt10 : BitVec.slt (BitVec.ofNat 64 i + 1#64) 10#64 = decide (i + 1 < 10) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add,
        show (10#64 : Word) = BitVec.ofNat 64 10 by rfl, bv_ofNat_slt (by omega) (by decide)]
  have hpc5 : s5.pc = (if i + 1 < 10 then base + BitVec.ofNat 64 (4 * 30) else base + BitVec.ofNat 64 (4 * 45)) := by
    simp only [s5, SymState.toState_pc, dwSymLoopC.res, E.eval, CmpOp.eval, BinOp.eval,
      hs4_x29, hs4_x30, hslt10]
    by_cases hlt : i + 1 < 10
    · simp only [hlt, decide_true, ↓reduceIte]
      simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 40)) 0xffffffffffffffd8#64
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 40)) 0x14#64
  have hregs_all : RegsPreserved [.x6, .x7, .x11, .x13, .x28, .x29, .x31] s s5 :=
    ((((hregs1.mono (by decide)).trans (hregs2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregs3.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregs4.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregs5.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hmem_s2 : MemEqOutside decodeWotsMem s s2 := fun a ha => by
    dsimp only [s2]; rw [MachineState.getMem_setPC, haddr0, setByte_digits_wotsMem s1 (by omega) _ a ha, hmem1 a]
  have hmem_s4 : MemEqOutside decodeWotsMem s2 s4 := fun a ha => by
    dsimp only [s4]; rw [MachineState.getMem_setPC, haddr10, setByte_digits_wotsMem s3 (by omega) _ a ha, hmem3 a]
  have hmem_all : MemEqOutside decodeWotsMem s s5 :=
    (hmem_s2.trans hmem_s4).trans (fun a _ => hmem5 a)
  have hs5_byte : ∀ a : Word, s5.getByte a =
      (s3.setByte (ADDR_DIGITS + BitVec.ofNat 64 (10 + i)) ((s3.getReg .x31).truncate 8)).getByte a := fun a => by
    unfold MachineState.getByte; rw [hmem5]; dsimp only [s4]; rw [MachineState.getMem_setPC, haddr10]
  have hs3_byte : ∀ a : Word, s3.getByte a =
      (s1.setByte (ADDR_DIGITS + BitVec.ofNat 64 i) ((s1.getReg .x31).truncate 8)).getByte a := fun a => by
    unfold MachineState.getByte; rw [hmem3]; dsimp only [s2]; rw [MachineState.getMem_setPC, haddr0]
  refine ⟨s5, Steps.of_eq ((((hstA.trans hstSb0).trans hstB).trans hstSb10).trans hstC) rfl rfl, hpc5,
    by rw [hregs5 .x6 (by decide), hregs4 .x6 (by simp), hs3_x6],
    by simp only [s5, SymState.toState_getReg, dwSymLoopC.res, RegFile.get, E.eval, BinOp.eval,
         hs4_x7, hs4_x10, hq1_bv],
    by simp only [s5, SymState.toState_getReg, dwSymLoopC.res, RegFile.get, E.eval, BinOp.eval,
         hs4_x13, hs4_x31, bv_and1_eq_mod2 d1 (by omega), bv_ofNat_add, Nat.add_assoc],
    by rw [hregs5 .x28 (by decide), hregs4 .x28 (by simp), hs3_x28],
    by simp only [s5, SymState.toState_getReg, dwSymLoopC.res, RegFile.get, E.eval, BinOp.eval,
         hs4_x29, bv_ofNat_add],
    ?_, ?_, ?_, hregs_all, hmem_all⟩
  · rw [hs5_byte, getByte_setByte_ne _ _ _ _ (digits_addr_ne (by omega) (by omega) (by omega)),
      hs3_byte, getByte_setByte_eq, hs1_x31, bv_truncate8_ofNat_toNat (by omega)]
  · rw [hs5_byte, getByte_setByte_eq, hs3_x31, bv_truncate8_ofNat_toNat (by omega)]
  · intro a hne0 hne10
    rw [hs5_byte, getByte_setByte_ne _ _ _ _ hne10, hs3_byte, getByte_setByte_ne _ _ _ _ hne0]
    unfold MachineState.getByte; rw [hmem1]

private theorem dw_loop {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode)
    (hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) dwBlkLoopA)
    (hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 34)) dwBlkLoopB)
    (hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 40)) dwBlkLoopC)
    (hsb0_code : decodeWotsCode[33]? = some 0x01f58023#32)
    (hsb10_code : decodeWotsCode[39]? = some 0x01f58523#32)
    (u0 u1 : Nat) (hu0 : u0 < 2 ^ 64) (hu1 : u1 < 2 ^ 64) :
    ∀ (rem i acc oddAcc : Nat) (s : MachineState),
      1 ≤ rem → i + rem = 10 →
      s.pc = base + BitVec.ofNat 64 (4 * 30) →
      s.getReg .x5 = ADDR_DIGITS →
      s.getReg .x6 = BitVec.ofNat 64 (u0 / 72 ^ i) →
      s.getReg .x7 = BitVec.ofNat 64 (u1 / 72 ^ i) →
      s.getReg .x10 = 72#64 →
      s.getReg .x13 = BitVec.ofNat 64 oddAcc →
      s.getReg .x28 = BitVec.ofNat 64 acc →
      s.getReg .x29 = BitVec.ofNat 64 i →
      s.getReg .x30 = 10#64 →
      ∃ t : MachineState,
        Steps image s (15 * rem) (27 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 45) ∧
        t.getReg .x13 = BitVec.ofNat 64 (oddAcc +
          ∑ j ∈ Finset.range rem,
            (((u0 / 72 ^ (i + j)) % 72) % 2 + ((u1 / 72 ^ (i + j)) % 72) % 2)) ∧
        t.getReg .x28 = BitVec.ofNat 64 (acc +
          ∑ j ∈ Finset.range rem,
            ((u0 / 72 ^ (i + j)) % 72 + (u1 / 72 ^ (i + j)) % 72)) ∧
        (∀ j < rem,
          (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (i + j))).toNat = (u0 / 72 ^ (i + j)) % 72 ∧
          (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (10 + (i + j)))).toNat = (u1 / 72 ^ (i + j)) % 72) ∧
        (∀ a : Word, (∀ j < rem, a ≠ ADDR_DIGITS + BitVec.ofNat 64 (i + j) ∧
          a ≠ ADDR_DIGITS + BitVec.ofNat 64 (10 + (i + j))) → t.getByte a = s.getByte a) ∧
        RegsPreserved [.x6, .x7, .x11, .x13, .x28, .x29, .x31] s t ∧
        MemEqOutside decodeWotsMem s t := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rem' ih =>
    intro i acc oddAcc s _ hir hpc hx5 hx6 hx7 hx10 hx13 hx28 hx29 hx30
    obtain ⟨s1, hst1, hpc1, hs1_6, hs1_7, hs1_13, hs1_28, hs1_29, hbyte0, hbyte10, hbyte_ne, hregs1, hmem1⟩ :=
      dw_iter_spec hcode hsubA hsubB hsubC hsb0_code hsb10_code u0 u1 hu0 hu1 i acc oddAcc (by omega) s
        hpc hx5 hx6 hx7 hx10 hx13 hx28 hx29 hx30
    cases rem' with
    | zero =>
      have hnotlt : ¬ (i + 1 < 10) := by omega
      simp only [hnotlt, ↓reduceIte] at hpc1
      refine ⟨s1, Steps.of_eq hst1 rfl rfl, hpc1, ?_, ?_, ?_, ?_, hregs1, hmem1⟩
      · simpa using hs1_13
      · simpa using hs1_28
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        simp only [Nat.add_zero]
        exact ⟨hbyte0, hbyte10⟩
      · intro a ha; exact hbyte_ne a (by simpa using (ha 0 (by omega)).1) (by simpa using (ha 0 (by omega)).2)
    | succ rem'' =>
      have hlt : i + 1 < 10 := by omega
      simp only [hlt, ↓reduceIte] at hpc1
      obtain ⟨t, hst2, hpc2, ht13, ht28, hdigs2, hbytes2, hregs2, hmem2⟩ :=
        ih (i + 1) (acc + ((u0 / 72 ^ i) % 72 + (u1 / 72 ^ i) % 72))
          (oddAcc + (((u0 / 72 ^ i) % 72) % 2 + ((u1 / 72 ^ i) % 72) % 2)) s1
          (by omega) (by omega) hpc1
          (by rw [hregs1 .x5 (by decide), hx5]) hs1_6 hs1_7
          (by rw [hregs1 .x10 (by decide), hx10]) hs1_13 hs1_28 hs1_29
          (by rw [hregs1 .x30 (by decide), hx30])
      refine ⟨t, Steps.of_eq (hst1.trans hst2) (by omega) (by omega), hpc2, ?_, ?_, ?_, ?_,
        hregs1.trans hregs2 (fun _ h => h) (fun _ h => h), hmem1.trans hmem2⟩
      · rw [ht13]
        conv_rhs => rw [Finset.sum_range_succ']
        have hshift : (∑ j ∈ Finset.range (rem'' + 1),
            (((u0 / 72 ^ (i + 1 + j)) % 72) % 2 + ((u1 / 72 ^ (i + 1 + j)) % 72) % 2)) =
            ∑ j ∈ Finset.range (rem'' + 1),
              (((u0 / 72 ^ (i + (j + 1))) % 72) % 2 + ((u1 / 72 ^ (i + (j + 1))) % 72) % 2) := by
          apply Finset.sum_congr rfl; intro j _; rw [show i + 1 + j = i + (j + 1) by omega]
        rw [hshift]; simp only [Nat.add_zero]; congr 1; omega
      · rw [ht28]
        conv_rhs => rw [Finset.sum_range_succ']
        have hshift : (∑ j ∈ Finset.range (rem'' + 1),
            ((u0 / 72 ^ (i + 1 + j)) % 72 + (u1 / 72 ^ (i + 1 + j)) % 72)) =
            ∑ j ∈ Finset.range (rem'' + 1),
              ((u0 / 72 ^ (i + (j + 1))) % 72 + (u1 / 72 ^ (i + (j + 1))) % 72) := by
          apply Finset.sum_congr rfl; intro j _; rw [show i + 1 + j = i + (j + 1) by omega]
        rw [hshift]; simp only [Nat.add_zero]; congr 1; omega
      · intro j hj
        cases j with
        | zero =>
          simp only [Nat.add_zero]
          refine ⟨?_, ?_⟩
          · rw [hbytes2 _ (fun k hk => ⟨digits_addr_ne (by omega) (by omega) (by omega),
              digits_addr_ne (by omega) (by omega) (by omega)⟩)]; exact hbyte0
          · rw [hbytes2 _ (fun k hk => ⟨digits_addr_ne (by omega) (by omega) (by omega),
              digits_addr_ne (by omega) (by omega) (by omega)⟩)]; exact hbyte10
        | succ j' =>
          have hsub := hdigs2 j' (by omega)
          rwa [show i + 1 + j' = i + (j' + 1) by omega] at hsub
      · intro a ha
        rw [hbytes2 a (fun k hk => by
          have := ha (k + 1) (by omega)
          rwa [show i + (k + 1) = i + 1 + k by omega] at this)]
        exact hbyte_ne a (by simpa using (ha 0 (by omega)).1) (by simpa using (ha 0 (by omega)).2)

private theorem dw_fail_finish {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode)
    (hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * 52)) dwBlkFail)
    (hretFail_code : decodeWotsCode[53]? = some 0x00008067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 52)) :
    ∃ t : MachineState,
      Steps image s 2 2 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = 0#64 ∧
      RegsPreserved [.x10] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hstFail : Steps image s 1 1 _ := symRun_reloc dwSymFail dwIndepFail hsubFail s hpc trivial
  set s2 := dwSymFail.res.st.toState s
    (dwSymFail.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 52) - 0x1000#64))
  have hregs2 : RegsPreserved [.x10] s s2 := SymState.regsPreserved dwPresFail s _
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := SymState.memEq_of_nil dwMemNilFail s _
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 53) := by
    simp only [s2, SymState.toState_pc, dwSymFail.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 52)) 4#64
  have hstRet := Steps.of_ret hcode 53 hretFail_code s2 hpc2
  set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
  refine ⟨t, Steps.of_eq (hstFail.trans hstRet) rfl rfl,
    by change s2.getReg .x1 &&& ~~~1#64 = _; rw [hregs2 .x1 (by decide)],
    by dsimp only [t]; rw [MachineState.getReg_setPC]; simp [s2, dwSymFail.res, RegFile.get, E.eval],
    hregs2.trans (setPC_regsPreserved [] s2 _) (fun _ h => h) (by simp),
    fun a => by dsimp only [t]; rw [MachineState.getMem_setPC, hmem2]⟩

private theorem dw_reduce_w0 {image : Image} {base : Word}
    (hsubR0 : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) dwBlkRed0)
    (hsubR1 : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) dwBlkRed1)
    (hsubR2 : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) dwBlkRed2)
    (w0 : Word) (hw0 : w0.toNat < 3 * 72 ^ 10)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 19))
    (hx6 : s.getReg .x6 = w0) (hx28 : s.getReg .x28 = 0x33f506e440000000#64) :
    ∃ (k : Nat) (t : MachineState),
      k ≤ 4 ∧ Steps image s k k t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 23) ∧
      t.getReg .x6 = BitVec.ofNat 64 (w0.toNat % 72 ^ 10) ∧
      RegsPreserved [.x6] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hcap_val : (0x33f506e440000000#64 : Word).toNat = 72 ^ 10 := by decide
  have hst0 : Steps image s 1 1 _ := symRun_reloc dwSymRed0 dwIndepRed0 hsubR0 s hpc trivial
  set s1 := dwSymRed0.res.st.toState s
    (dwSymRed0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 19) - 0x1000#64))
  have hregs1 : RegsPreserved [] s s1 := SymState.regsPreserved dwPresRed0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwMemNilRed0 s _
  have hult0 : BitVec.ult w0 0x33f506e440000000#64 = decide (w0.toNat < 72 ^ 10) := by
    rw [bv_ult_eq, hcap_val]
  by_cases h1 : w0.toNat < 72 ^ 10
  · refine ⟨1, s1, by omega, hst0, ?_, ?_, hregs1.mono (by decide), hmem1⟩
    · simp only [s1, SymState.toState_pc, dwSymRed0.res, E.eval, CmpOp.eval,
        hx6, hx28, hult0, h1, decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 19)) 0x10#64
    · rw [hregs1 .x6 (by simp), hx6, Nat.mod_eq_of_lt h1]
      apply BitVec.eq_of_toNat_eq; simp
  · have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 20) := by
      simp only [s1, SymState.toState_pc, dwSymRed0.res, E.eval, CmpOp.eval,
        hx6, hx28, hult0, h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 19)) 4#64
    have hs1_6 : s1.getReg .x6 = w0 := by rw [hregs1 .x6 (by simp), hx6]
    have hs1_28 : s1.getReg .x28 = 0x33f506e440000000#64 := by rw [hregs1 .x28 (by simp), hx28]
    have hcap_bv : (0x33f506e440000000#64 : Word) = BitVec.ofNat 64 (72 ^ 10) := by
      apply BitVec.eq_of_toNat_eq; rw [hcap_val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hsub1_eq : w0 - 0x33f506e440000000#64 = BitVec.ofNat 64 (w0.toNat - 72 ^ 10) := by
      conv_lhs => rw [show w0 = BitVec.ofNat 64 w0.toNat from by apply BitVec.eq_of_toNat_eq; simp, hcap_bv]
      exact bv_ofNat_sub (by omega) w0.isLt
    have hst1 : Steps image s1 2 2 _ := symRun_reloc dwSymRed1 dwIndepRed1 hsubR1 s1 hpc1 trivial
    set s2 := dwSymRed1.res.st.toState s1
      (dwSymRed1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 20) - 0x1000#64))
    have hregs2 : RegsPreserved [.x6] s1 s2 := SymState.regsPreserved dwPresRed1 s1 _
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil dwMemNilRed1 s1 _ a).trans (hmem1 a)
    have hs2_6 : s2.getReg .x6 = BitVec.ofNat 64 (w0.toNat - 72 ^ 10) := by
      simp only [s2, SymState.toState_getReg, dwSymRed1.res, RegFile.get, E.eval, BinOp.eval,
        hs1_6, hs1_28, hsub1_eq]
    have hult1 : BitVec.ult (w0 - 0x33f506e440000000#64) 0x33f506e440000000#64 =
        decide (w0.toNat - 72 ^ 10 < 72 ^ 10) := by
      rw [hsub1_eq, bv_ult_eq, hcap_val, bv_ofNat_toNat_of_lt (by omega)]
    by_cases h2 : w0.toNat < 2 * 72 ^ 10
    · have h2' : w0.toNat - 72 ^ 10 < 72 ^ 10 := by omega
      have hmod1 : w0.toNat % 72 ^ 10 = w0.toNat - 72 ^ 10 := by omega
      refine ⟨3, s2, by omega, Steps.of_eq (hst0.trans hst1) rfl rfl, ?_, by rw [hs2_6, hmod1],
        hregs1.trans hregs2 (by simp) (fun _ h => h), hmem2⟩
      simp only [s2, SymState.toState_pc, dwSymRed1.res, E.eval, CmpOp.eval, BinOp.eval,
        hs1_6, hs1_28, hult1, h2', decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 20)) 0xc#64
    · have h2' : ¬ (w0.toNat - 72 ^ 10 < 72 ^ 10) := by omega
      have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 22) := by
        simp only [s2, SymState.toState_pc, dwSymRed1.res, E.eval, CmpOp.eval, BinOp.eval,
          hs1_6, hs1_28, hult1, h2', decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 20)) 8#64
      have hs2_28 : s2.getReg .x28 = 0x33f506e440000000#64 := by rw [hregs2 .x28 (by decide), hs1_28]
      have hst2 : Steps image s2 1 1 _ := symRun_reloc dwSymRed2 dwIndepRed2 hsubR2 s2 hpc2 trivial
      set s3 := dwSymRed2.res.st.toState s2
        (dwSymRed2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 22) - 0x1000#64))
      have hregs3 : RegsPreserved [.x6] s2 s3 := SymState.regsPreserved dwPresRed2 s2 _
      have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil dwMemNilRed2 s2 _ a).trans (hmem2 a)
      have hmod2 : w0.toNat % 72 ^ 10 = w0.toNat - 72 ^ 10 - 72 ^ 10 := by omega
      refine ⟨4, s3, by omega, Steps.of_eq ((hst0.trans hst1).trans hst2) rfl rfl, ?_, ?_,
        (hregs1.trans hregs2 (by simp) (fun _ h => h)).trans hregs3 (fun _ h => h) (fun _ h => h), hmem3⟩
      · simp only [s3, SymState.toState_pc, dwSymRed2.res, E.eval]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 22)) 4#64
      · simp only [s3, SymState.toState_getReg, dwSymRed2.res, RegFile.get, E.eval, BinOp.eval,
          hs2_6, hs2_28, hcap_bv]
        rw [bv_ofNat_sub (by omega) (by omega), hmod2]

set_option maxHeartbeats 800000 in
/-- Verified relocatable RV64IM specification for Mode-2 `decode_wots` (54 insns, `≤ 190` steps, `≤ 310` cycles). -/
theorem decodeWots_spec {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode)
    (l : Nat) (ans : BitVec 256)
    (s : MachineState) (hpc : s.pc = base)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (htV l))
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (hm3 : s.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 190 ∧ c ≤ 310 ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (match decodeWots l ans with
       | some v =>
           t.getReg .x10 = 1#64 ∧
           t.getReg .x11 = BitVec.ofNat 64 (wotsOddCount v) ∧
           ∀ i : Fin 20, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = (v i).val
       | none => t.getReg .x10 = 0#64) ∧
      RegsPreserved decodeWotsClob s t ∧
      MemEqOutside decodeWotsMem s t := by
  have hsb0_code : decodeWotsCode[33]? = some 0x01f58023#32 := rfl
  have hsb10_code : decodeWotsCode[39]? = some 0x01f58523#32 := rfl
  have hretOk_code : decodeWotsCode[51]? = some 0x00008067#32 := rfl
  have hretFail_code : decodeWotsCode[53]? = some 0x00008067#32 := rfl
  have hsubTop0 : CodeAt image base dwBlkTop0 := by simpa [dwBlkTop0] using CodeAt.sub hcode 0 6 (by decide)
  have hsubTop1 : CodeAt image (base + BitVec.ofNat 64 (4 * 6)) dwBlkTop1 := CodeAt.sub hcode 6 2 (by decide)
  have hsubTop2 : CodeAt image (base + BitVec.ofNat 64 (4 * 8)) dwBlkTop2 := CodeAt.sub hcode 8 8 (by decide)
  have hsubTop3 : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) dwBlkTop3 := CodeAt.sub hcode 16 3 (by decide)
  have hsubR0 : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) dwBlkRed0 := CodeAt.sub hcode 19 1 (by decide)
  have hsubR1 : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) dwBlkRed1 := CodeAt.sub hcode 20 2 (by decide)
  have hsubR2 : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) dwBlkRed2 := CodeAt.sub hcode 22 1 (by decide)
  have hsubInit : CodeAt image (base + BitVec.ofNat 64 (4 * 23)) dwBlkInit := CodeAt.sub hcode 23 7 (by decide)
  have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) dwBlkLoopA := CodeAt.sub hcode 30 3 (by decide)
  have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 34)) dwBlkLoopB := CodeAt.sub hcode 34 5 (by decide)
  have hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 40)) dwBlkLoopC := CodeAt.sub hcode 40 5 (by decide)
  have hsubChkS : CodeAt image (base + BitVec.ofNat 64 (4 * 45)) dwBlkCheckSum := CodeAt.sub hcode 45 1 (by decide)
  have hsubChkO : CodeAt image (base + BitVec.ofNat 64 (4 * 46)) dwBlkCheckOdd := CodeAt.sub hcode 46 2 (by decide)
  have hsubOk : CodeAt image (base + BitVec.ofNat 64 (4 * 48)) dwBlkOk := CodeAt.sub hcode 48 3 (by decide)
  have hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * 52)) dwBlkFail := CodeAt.sub hcode 52 1 (by decide)
  set w0 := ans.extractLsb' 0 64
  set w1 := ans.extractLsb' 64 64
  set w2 := ans.extractLsb' 128 64
  set w3 := ans.extractLsb' 192 64
  have hhtV_lt : htV l < 2 ^ 64 := by
    rcases l with _ | _ | _ | _ | _ | n <;> simp [htV]
  have hcap_val : (0x33f506e440000000#64 : Word).toNat = 72 ^ 10 := by decide
  have hcap3_val : (0x9bdf14acc0000000#64 : Word).toNat = 3 * 72 ^ 10 := by decide
  have hw2_lsb : (w2 &&& 1#64 = 0#64) ↔ w2.getLsbD 0 = false := by
    constructor
    · intro h; have := congrArg (fun v : Word => v.getLsbD 0) h; simpa using this
    · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simpa using h
      · simp [BitVec.getLsbD_and, BitVec.getLsbD_one, hi0]
  -- 1. dwBlkTop0 (6 steps): load w2, w3, check (w2 & 1) == 0
  have hobl0 : dwSymTop0.res.obligs s := by simp [Result.obligs, dwSymTop0.res, Oblig.all]
  have hst0 : Steps image s 6 6 _ := symRun_reloc dwSymTop0 dwIndepTop0 hsubTop0 s hpc hobl0
  set s1 := dwSymTop0.res.st.toState s (dwSymTop0.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x29, .x30, .x31] s s1 := SymState.regsPreserved dwPresTop0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwMemNilTop0 s _
  by_cases hlsb : w2.getLsbD 0 = false
  · have hand0 : w2 &&& 1#64 = 0#64 := hw2_lsb.mpr hlsb
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 6) := by
      simp only [s1, SymState.toState_pc, dwSymTop0.res, E.eval, CmpOp.eval, BinOp.eval,
        show s.getMem 0x1210#64 = w2 from hm2, hand0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc0 base 0x18#64
    have hs1_5 : s1.getReg .x5 = ADDR_HOUT := by simp [s1, dwSymTop0.res, RegFile.get, E.eval, ADDR_HOUT]
    have hs1_29 : s1.getReg .x29 = w2 := by simp [s1, dwSymTop0.res, RegFile.get, E.eval, show s.getMem 0x1210#64 = w2 from hm2]
    have hs1_30 : s1.getReg .x30 = w3 := by simp [s1, dwSymTop0.res, RegFile.get, E.eval, show s.getMem 0x1218#64 = w3 from hm3]
    -- 2. dwBlkTop1 (2 steps): check (w2 ||| w3) != 0
    have hst1 : Steps image s1 2 2 _ := symRun_reloc dwSymTop1 dwIndepTop1 hsubTop1 s1 hpc1 trivial
    set s2 := dwSymTop1.res.st.toState s1 (dwSymTop1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 6) - 0x1000#64))
    have hregs2 : RegsPreserved [.x31] s1 s2 := SymState.regsPreserved dwPresTop1 s1 _
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil dwMemNilTop1 s1 _ a).trans (hmem1 a)
    have hregs12 : RegsPreserved decodeWotsClob s s2 :=
      hregs1.trans hregs2 (by decide) (by decide)
    by_cases hnz : (w2 ||| w3) ≠ 0#64
    · have hbeq_f : ((w2 ||| w3) == 0#64) = false := beq_false_of_ne hnz
      have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 8) := by
        simp only [s2, SymState.toState_pc, dwSymTop1.res, E.eval, CmpOp.eval, BinOp.eval,
          hs1_29, hs1_30, hbeq_f, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 6)) 8#64
      have hs2_5 : s2.getReg .x5 = ADDR_HOUT := by rw [hregs2 .x5 (by decide), hs1_5]
      -- 3. dwBlkTop2 (8 steps): load w0, w1, compute T = 72^10, bgeu w1, T, dw_fail
      have hobl2 : dwSymTop2.res.obligs s2 := by
        simp [Result.obligs, dwSymTop2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_5, ADDR_HOUT]; decide
      have hst2 : Steps image s2 8 8 _ := symRun_reloc dwSymTop2 dwIndepTop2 hsubTop2 s2 hpc2 hobl2
      set s3 := dwSymTop2.res.st.toState s2 (dwSymTop2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 8) - 0x1000#64))
      have hregs3 : RegsPreserved [.x6, .x7, .x28] s2 s3 := SymState.regsPreserved dwPresTop2 s2 _
      have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil dwMemNilTop2 s2 _ a).trans (hmem2 a)
      have hregs13 : RegsPreserved decodeWotsClob s s3 :=
        hregs12.trans hregs3 (fun _ h => h) (by decide)
      have hm2_0 : s2.getMem ADDR_HOUT = w0 := by rw [hmem2]; exact hm0
      have hm2_1 : s2.getMem (ADDR_HOUT + 8#64) = w1 := by rw [hmem2]; exact hm1
      have hult1 : BitVec.ult w1 0x33f506e440000000#64 = decide (w1.toNat < 72 ^ 10) := by
        rw [bv_ult_eq, hcap_val]
      by_cases hw1 : w1.toNat < 72 ^ 10
      · have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 16) := by
          simp only [s3, SymState.toState_pc, dwSymTop2.res, E.eval, CmpOp.eval, BinOp.eval,
            hs2_5, hm2_1, hult1, hw1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 8)) 0x20#64
        have hs3_6 : s3.getReg .x6 = w0 := by
          simp [s3, dwSymTop2.res, RegFile.get, E.eval, hs2_5, hm2_0]
        have hs3_7 : s3.getReg .x7 = w1 := by
          simp [s3, dwSymTop2.res, RegFile.get, E.eval, BinOp.eval, hs2_5, hm2_1]
        have hs3_28 : s3.getReg .x28 = 0x33f506e440000000#64 := by
          simp [s3, dwSymTop2.res, RegFile.get, E.eval]
        -- 4. dwBlkTop3 (3 steps): compute 3*T, bgeu w0, 3*T, dw_fail
        have hst3 : Steps image s3 3 3 _ := symRun_reloc dwSymTop3 dwIndepTop3 hsubTop3 s3 hpc3 trivial
        set s4 := dwSymTop3.res.st.toState s3 (dwSymTop3.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 16) - 0x1000#64))
        have hregs4 : RegsPreserved [.x29] s3 s4 := SymState.regsPreserved dwPresTop3 s3 _
        have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
          (SymState.memEq_of_nil dwMemNilTop3 s3 _ a).trans (hmem3 a)
        have hregs14 : RegsPreserved decodeWotsClob s s4 :=
          hregs13.trans hregs4 (fun _ h => h) (by decide)
        have h3t_eq : (0x33f506e440000000#64 : Word) <<< ((1#64 : Word).toNat % 64) + 0x33f506e440000000#64 =
            0x9bdf14acc0000000#64 := by decide
        have hult0 : BitVec.ult w0 0x9bdf14acc0000000#64 = decide (w0.toNat < 3 * 72 ^ 10) := by
          rw [bv_ult_eq, hcap3_val]
        by_cases hw0 : w0.toNat < 3 * 72 ^ 10
        · have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 19) := by
            simp only [s4, SymState.toState_pc, dwSymTop3.res, E.eval, CmpOp.eval, BinOp.eval,
              hs3_6, hs3_28, h3t_eq, hult0, hw0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 16)) 0xc#64
          -- 5. Reduce w0 mod 72^10 (≤ 4 steps)
          obtain ⟨kred, s5, hkred, hstRed, hpc5, hs5_6, hregsRed, hmemRed⟩ :=
            dw_reduce_w0 hsubR0 hsubR1 hsubR2 w0 hw0 s4 hpc4
              (by rw [hregs4 .x6 (by decide), hs3_6]) (by rw [hregs4 .x28 (by decide), hs3_28])
          have hregs15 : RegsPreserved decodeWotsClob s s5 :=
            hregs14.trans hregsRed (fun _ h => h) (by decide)
          have hmem5 : ∀ a, s5.getMem a = s.getMem a := fun a => (hmemRed a).trans (hmem4 a)
          -- 6. dwBlkInit (7 steps)
          have hstInit : Steps image s5 7 7 _ := symRun_reloc dwSymInit dwIndepInit hsubInit s5 hpc5 trivial
          set s6 := dwSymInit.res.st.toState s5
            (dwSymInit.res.pc.eval s5 + (base + BitVec.ofNat 64 (4 * 23) - 0x1000#64))
          have hregs6 : RegsPreserved [.x5, .x10, .x13, .x28, .x29, .x30] s5 s6 :=
            SymState.regsPreserved dwPresInit s5 _
          have hmem6 : ∀ a, s6.getMem a = s.getMem a := fun a =>
            (SymState.memEq_of_nil dwMemNilInit s5 _ a).trans (hmem5 a)
          have hpc6 : s6.pc = base + BitVec.ofNat 64 (4 * 30) := by
            simp only [s6, SymState.toState_pc, dwSymInit.res, E.eval]
            exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 23)) 0x1c#64
          have hregs16 : RegsPreserved decodeWotsClob s s6 :=
            hregs15.trans hregs6 (fun _ h => h) (by decide)
          -- 7. dw_loop (150 steps, 270 cycles)
          obtain ⟨s7, hstLoop, hpc7, hs7_13, hs7_28, hdigs, _, hregs7, hmem7⟩ :=
            dw_loop hcode hsubA hsubB hsubC hsb0_code hsb10_code
              (w0.toNat % 72 ^ 10) w1.toNat (by omega) w1.isLt 10 0 0 0 s6 (by omega) rfl hpc6
              (by simp [s6, dwSymInit.res, RegFile.get, E.eval, ADDR_DIGITS])
              (by rw [hregs6 .x6 (by decide), hs5_6]; simp)
              (by rw [hregs6 .x7 (by decide), hregsRed .x7 (by decide), hregs4 .x7 (by decide), hs3_7]
                  apply BitVec.eq_of_toNat_eq; simp)
              (by simp [s6, dwSymInit.res, RegFile.get, E.eval])
              (by simp [s6, dwSymInit.res, RegFile.get, E.eval])
              (by simp [s6, dwSymInit.res, RegFile.get, E.eval])
              (by simp [s6, dwSymInit.res, RegFile.get, E.eval])
              (by simp [s6, dwSymInit.res, RegFile.get, E.eval])
          have hregs17 : RegsPreserved decodeWotsClob s s7 :=
            hregs16.trans hregs7 (fun _ h => h) (by decide)
          have hmem16 : MemEqOutside decodeWotsMem s s6 := fun a _ => hmem6 a
          have hmem17 : MemEqOutside decodeWotsMem s s7 := hmem16.trans hmem7
          have hs7_28' : s7.getReg .x28 = BitVec.ofNat 64 (wotsSum (extractWotsDigit ans)) := by
            rw [hs7_28, Nat.zero_add, wotsSum_extractWotsDigit]; simp [w0, w1]
          have hs7_13' : s7.getReg .x13 = BitVec.ofNat 64 (20 - wotsOddCount (extractWotsDigit ans)) := by
            rw [hs7_13, Nat.zero_add, wotsOddD_extractWotsDigit]; simp [w0, w1]
          have hs7_12 : s7.getReg .x12 = BitVec.ofNat 64 (htV l) := by
            rw [hregs17 .x12 (by decide), ha2]
          -- 8. dwBlkCheckSum (1 step): bne t3, a2, dw_fail
          have hstChkS : Steps image s7 1 1 _ := symRun_reloc dwSymCheckSum dwIndepCheckSum hsubChkS s7 hpc7 trivial
          set s8 := dwSymCheckSum.res.st.toState s7
            (dwSymCheckSum.res.pc.eval s7 + (base + BitVec.ofNat 64 (4 * 45) - 0x1000#64))
          have hregs8 : RegsPreserved [] s7 s8 := SymState.regsPreserved dwPresCheckSum s7 _
          have hmem8 : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil dwMemNilCheckSum s7 _
          have hregs18 : RegsPreserved decodeWotsClob s s8 :=
            hregs17.trans hregs8 (fun _ h => h) (by simp)
          have hmem18 : MemEqOutside decodeWotsMem s s8 :=
            hmem17.trans (fun a _ => hmem8 a)
          have hsum_bv_iff : (BitVec.ofNat 64 (wotsSum (extractWotsDigit ans)) == BitVec.ofNat 64 (htV l)) =
              decide (wotsSum (extractWotsDigit ans) = htV l) := by
            by_cases he : wotsSum (extractWotsDigit ans) = htV l
            · simp [he]
            · simp only [he, decide_false]; apply beq_false_of_ne
              intro h; have := congrArg BitVec.toNat h
              rw [bv_ofNat_toNat_of_lt (wotsSum_lt _), bv_ofNat_toNat_of_lt hhtV_lt] at this
              exact he this
          have hst_to_s8 : Steps image s (6 + 2 + 8 + 3 + kred + 7 + 15 * 10 + 1)
              (6 + 2 + 8 + 3 + kred + 7 + 27 * 10 + 1) s8 :=
            Steps.of_eq (((((((hst0.trans hst1).trans hst2).trans hst3).trans hstRed).trans hstInit).trans hstLoop).trans hstChkS)
              (by omega) (by omega)
          by_cases hsum : wotsSum (extractWotsDigit ans) = htV l
          · have hpc8 : s8.pc = base + BitVec.ofNat 64 (4 * 46) := by
              simp only [s8, SymState.toState_pc, dwSymCheckSum.res, E.eval, CmpOp.eval,
                hs7_28', hs7_12, bne, hsum, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 45)) 4#64
            -- 9. dwBlkCheckOdd (2 steps): addi t5, 8; blt a3, t5, dw_fail
            have hstChkO : Steps image s8 2 2 _ := symRun_reloc dwSymCheckOdd dwIndepCheckOdd hsubChkO s8 hpc8 trivial
            set s9 := dwSymCheckOdd.res.st.toState s8
              (dwSymCheckOdd.res.pc.eval s8 + (base + BitVec.ofNat 64 (4 * 46) - 0x1000#64))
            have hregs9 : RegsPreserved [.x30] s8 s9 := SymState.regsPreserved dwPresCheckOdd s8 _
            have hmem9 : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil dwMemNilCheckOdd s8 _
            have hregs19 : RegsPreserved decodeWotsClob s s9 :=
              hregs18.trans hregs9 (fun _ h => h) (by decide)
            have hmem19 : MemEqOutside decodeWotsMem s s9 :=
              hmem18.trans (fun a _ => hmem9 a)
            have hs8_13 : s8.getReg .x13 = BitVec.ofNat 64 (20 - wotsOddCount (extractWotsDigit ans)) := by
              rw [hregs8 .x13 (by simp), hs7_13']
            have hlt_odd : BitVec.slt (BitVec.ofNat 64 (20 - wotsOddCount (extractWotsDigit ans))) 8#64 =
                decide (20 - wotsOddCount (extractWotsDigit ans) < 8) := by
              rw [show (8#64 : Word) = BitVec.ofNat 64 8 by rfl,
                  bv_ofNat_slt (by omega) (by decide)]
            have hoc_le20 := wotsOddCount_le20 (extractWotsDigit ans)
            by_cases hoc : wotsOddCount (extractWotsDigit ans) ≤ WOTS_MAX_OC
            · have hdec : decodeWots l ans = some (extractWotsDigit ans) := by
                unfold decodeWots; dsimp only [w0, w1, w2, w3] at *
                rw [if_pos ⟨hw0, hw1, hlsb, hnz⟩, if_pos ⟨hsum, hoc⟩]
              have hnotlt8 : ¬ (20 - wotsOddCount (extractWotsDigit ans) < 8) := by
                unfold WOTS_MAX_OC at hoc; omega
              have hpc9 : s9.pc = base + BitVec.ofNat 64 (4 * 48) := by
                simp only [s9, SymState.toState_pc, dwSymCheckOdd.res, E.eval, CmpOp.eval,
                  hs8_13, hlt_odd, hnotlt8, decide_false, Bool.false_eq_true, ↓reduceIte]
                exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 46)) 8#64
              -- 10. dwBlkOk (3 steps) + ret (1 step)
              have hstOk : Steps image s9 3 3 _ := symRun_reloc dwSymOk dwIndepOk hsubOk s9 hpc9 trivial
              set s10 := dwSymOk.res.st.toState s9
                (dwSymOk.res.pc.eval s9 + (base + BitVec.ofNat 64 (4 * 48) - 0x1000#64))
              have hregs10 : RegsPreserved [.x10, .x11] s9 s10 := SymState.regsPreserved dwPresOk s9 _
              have hmem10 : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil dwMemNilOk s9 _
              have hpc10 : s10.pc = base + BitVec.ofNat 64 (4 * 51) := by
                simp only [s10, SymState.toState_pc, dwSymOk.res, E.eval]
                exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 48)) 0xc#64
              have hstRet := Steps.of_ret hcode 51 hretOk_code s10 hpc10
              set t := s10.setPC (s10.getReg .x1 &&& ~~~1#64)
              have hregs110 : RegsPreserved decodeWotsClob s s10 :=
                hregs19.trans hregs10 (fun _ h => h) (by decide)
              have hs9_13 : s9.getReg .x13 = BitVec.ofNat 64 (20 - wotsOddCount (extractWotsDigit ans)) := by
                rw [hregs9 .x13 (by decide), hs8_13]
              refine ⟨6 + 2 + 8 + 3 + kred + 7 + 15 * 10 + 1 + 2 + 3 + 1,
                6 + 2 + 8 + 3 + kred + 7 + 27 * 10 + 1 + 2 + 3 + 1, t, by omega, by omega,
                Steps.of_eq (((hst_to_s8.trans hstChkO).trans hstOk).trans hstRet) (by omega) (by omega),
                ?_, ?_,
                hregs110.trans (setPC_regsPreserved [] s10 _) (fun _ h => h) (by simp),
                (hmem19.trans (fun a _ => hmem10 a)).trans (setPC_memEqOutside decodeWotsMem s10 _)⟩
              · change s10.getReg .x1 &&& ~~~1#64 = _; rw [hregs110 .x1 (by decide)]
              · rw [hdec]; refine ⟨?_, ?_, ?_⟩
                · dsimp only [t]; rw [MachineState.getReg_setPC]; simp [s10, dwSymOk.res, RegFile.get, E.eval]
                · dsimp only [t]; rw [MachineState.getReg_setPC]
                  simp only [s10, SymState.toState_getReg, dwSymOk.res, RegFile.get, E.eval, BinOp.eval, hs9_13]
                  rw [show (20#64 : Word) = BitVec.ofNat 64 20 by rfl,
                      bv_ofNat_sub (by omega) (by decide)]
                  exact congrArg (BitVec.ofNat 64) (by omega)
                · intro i
                  have htbyte : t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val) =
                      s7.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val) := by
                    unfold MachineState.getByte; dsimp only [t]
                    rw [MachineState.getMem_setPC, hmem10, hmem9, hmem8]
                  rw [htbyte]
                  by_cases hi10 : i.val < 10
                  · have hdi := (hdigs i.val hi10).1
                    simp only [Nat.zero_add] at hdi
                    rw [hdi, mod_72_10_div_mod_72 _ i.val hi10]
                    simp [extractWotsDigit, hi10, w0]
                  · have hdi := (hdigs (i.val - 10) (by omega)).2
                    have hidx : 10 + (0 + (i.val - 10)) = i.val := by omega
                    rw [hidx] at hdi
                    simpa [extractWotsDigit, hi10, w1] using hdi
            · -- odd_d < 8 -> jump to dw_fail
              have hdec : decodeWots l ans = none := by
                unfold decodeWots; dsimp only [w0, w1, w2, w3] at *
                rw [if_pos ⟨hw0, hw1, hlsb, hnz⟩, if_neg (fun h => hoc h.2)]
              have hlt8 : 20 - wotsOddCount (extractWotsDigit ans) < 8 := by
                unfold WOTS_MAX_OC at hoc; omega
              have hpc9 : s9.pc = base + BitVec.ofNat 64 (4 * 52) := by
                simp only [s9, SymState.toState_pc, dwSymCheckOdd.res, E.eval, CmpOp.eval,
                  hs8_13, hlt_odd, hlt8, decide_true, ↓reduceIte]
                exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 46)) 0x18#64
              obtain ⟨t, hstF, hpct, ht10, hregsF, hmemF⟩ :=
                dw_fail_finish hcode hsubFail hretFail_code s9 hpc9
              refine ⟨6 + 2 + 8 + 3 + kred + 7 + 15 * 10 + 1 + 2 + 2,
                6 + 2 + 8 + 3 + kred + 7 + 27 * 10 + 1 + 2 + 2, t, by omega, by omega,
                Steps.of_eq ((hst_to_s8.trans hstChkO).trans hstF) (by omega) (by omega),
                by rw [hpct, hregs19 .x1 (by decide)],
                by rw [hdec]; exact ht10,
                hregs19.trans hregsF (fun _ h => h) (by decide),
                hmem19.trans (fun a _ => hmemF a)⟩
          · -- sum != htV l -> jump to dw_fail
            have hdec : decodeWots l ans = none := by
              unfold decodeWots; dsimp only [w0, w1, w2, w3] at *
              rw [if_pos ⟨hw0, hw1, hlsb, hnz⟩, if_neg (fun h => hsum h.1)]
            have hpc8 : s8.pc = base + BitVec.ofNat 64 (4 * 52) := by
              simp only [s8, SymState.toState_pc, dwSymCheckSum.res, E.eval, CmpOp.eval,
                hs7_28', hs7_12, bne, hsum_bv_iff, hsum, decide_false, Bool.not_false, ↓reduceIte]
              exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 45)) 0x1c#64
            obtain ⟨t, hstF, hpct, ht10, hregsF, hmemF⟩ :=
              dw_fail_finish hcode hsubFail hretFail_code s8 hpc8
            refine ⟨6 + 2 + 8 + 3 + kred + 7 + 15 * 10 + 1 + 2,
              6 + 2 + 8 + 3 + kred + 7 + 27 * 10 + 1 + 2, t, by omega, by omega,
              Steps.of_eq (hst_to_s8.trans hstF) (by omega) (by omega),
              by rw [hpct, hregs18 .x1 (by decide)],
              by rw [hdec]; exact ht10,
              hregs18.trans hregsF (fun _ h => h) (by decide),
              hmem18.trans (fun a _ => hmemF a)⟩
        · -- w0 >= 3 * 72^10 -> jump to dw_fail
          have hdec : decodeWots l ans = none := by
            unfold decodeWots; dsimp only [w0, w1, w2, w3] at *
            rw [if_neg (fun h => hw0 h.1)]
          have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 52) := by
            simp only [s4, SymState.toState_pc, dwSymTop3.res, E.eval, CmpOp.eval, BinOp.eval,
              hs3_6, hs3_28, h3t_eq, hult0, hw0, decide_false, Bool.not_false, ↓reduceIte]
            exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 16)) 0x90#64
          obtain ⟨t, hstF, hpct, ht10, hregsF, hmemF⟩ :=
            dw_fail_finish hcode hsubFail hretFail_code s4 hpc4
          refine ⟨6 + 2 + 8 + 3 + 2, 6 + 2 + 8 + 3 + 2, t, by omega, by omega,
            Steps.of_eq ((((hst0.trans hst1).trans hst2).trans hst3).trans hstF) rfl rfl,
            by rw [hpct, hregs14 .x1 (by decide)],
            by rw [hdec]; exact ht10,
            hregs14.trans hregsF (fun _ h => h) (by decide),
            fun a _ => (hmemF a).trans (hmem4 a)⟩
      · -- w1 >= 72^10 -> jump to dw_fail
        have hdec : decodeWots l ans = none := by
          unfold decodeWots; dsimp only [w0, w1, w2, w3] at *
          rw [if_neg (fun h => hw1 h.2.1)]
        have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 52) := by
          simp only [s3, SymState.toState_pc, dwSymTop2.res, E.eval, CmpOp.eval, BinOp.eval,
            hs2_5, hm2_1, hult1, hw1, decide_false, Bool.not_false, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 8)) 0xb0#64
        obtain ⟨t, hstF, hpct, ht10, hregsF, hmemF⟩ :=
          dw_fail_finish hcode hsubFail hretFail_code s3 hpc3
        refine ⟨6 + 2 + 8 + 2, 6 + 2 + 8 + 2, t, by omega, by omega,
          Steps.of_eq (((hst0.trans hst1).trans hst2).trans hstF) rfl rfl,
          by rw [hpct, hregs13 .x1 (by decide)],
          by rw [hdec]; exact ht10,
          hregs13.trans hregsF (fun _ h => h) (by decide),
          fun a _ => (hmemF a).trans (hmem3 a)⟩
    · -- (w2 ||| w3) == 0 -> jump to dw_fail
      have hnz' : (w2 ||| w3) = 0#64 := Classical.not_not.mp hnz
      have hdec : decodeWots l ans = none := by
        unfold decodeWots; dsimp only [w0, w1, w2, w3] at *
        rw [if_neg (fun h => h.2.2.2 hnz')]
      have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 52) := by
        simp only [s2, SymState.toState_pc, dwSymTop1.res, E.eval, CmpOp.eval, BinOp.eval,
          hs1_29, hs1_30, hnz', beq_self_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 6)) 0xb8#64
      obtain ⟨t, hstF, hpct, ht10, hregsF, hmemF⟩ :=
        dw_fail_finish hcode hsubFail hretFail_code s2 hpc2
      refine ⟨6 + 2 + 2, 6 + 2 + 2, t, by omega, by omega,
        Steps.of_eq ((hst0.trans hst1).trans hstF) rfl rfl,
        by rw [hpct, hregs12 .x1 (by decide)],
        by rw [hdec]; exact ht10,
        hregs12.trans hregsF (fun _ h => h) (by decide),
        fun a _ => (hmemF a).trans (hmem2 a)⟩
  · -- (w2 & 1) != 0 -> jump to dw_fail
    have hdec : decodeWots l ans = none := by
      unfold decodeWots; dsimp only [w0, w1, w2, w3] at *
      rw [if_neg (fun h => hlsb h.2.2.1)]
    have hand_ne : w2 &&& 1#64 ≠ 0#64 := fun h => hlsb (hw2_lsb.mp h)
    have hbne : (w2 &&& 1#64 != 0#64) = true := bne_iff_ne.mpr hand_ne
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 52) := by
      simp only [s1, SymState.toState_pc, dwSymTop0.res, E.eval, CmpOp.eval, BinOp.eval,
        show s.getMem 0x1210#64 = w2 from hm2, hbne, ↓reduceIte]
      exact bv_reloc_pc0 base 0xd0#64
    obtain ⟨t, hstF, hpct, ht10, hregsF, hmemF⟩ :=
      dw_fail_finish hcode hsubFail hretFail_code s1 hpc1
    refine ⟨6 + 2, 6 + 2, t, by omega, by omega,
      Steps.of_eq (hst0.trans hstF) rfl rfl,
      by rw [hpct, hregs1 .x1 (by decide)],
      by rw [hdec]; exact ht10,
      hregs1.trans hregsF (by decide) (by decide),
      fun a _ => (hmemF a).trans (hmem1 a)⟩

/-! ============================================================================
    SECTION 3: Verified Spec for `check_hmsg` (2-Shape, 33 insns, 0 mem writes)
    ============================================================================ -/

/-- Registers clobbered by `check_hmsg`. -/
def checkHMsgClob : List Reg := [.x5, .x6, .x7, .x10, .x28]

private def chBlk0 : List (BitVec 32) := (checkHMsgCode.drop 0).take 7
private def chBlk1 : List (BitVec 32) := (checkHMsgCode.drop 7).take 6
private def chBlk2 : List (BitVec 32) := (checkHMsgCode.drop 13).take 3
private def chBlk3 : List (BitVec 32) := (checkHMsgCode.drop 16).take 6
private def chBlk4 : List (BitVec 32) := (checkHMsgCode.drop 22).take 3
private def chBlk5 : List (BitVec 32) := (checkHMsgCode.drop 25).take 4
private def chBlkOk : List (BitVec 32) := (checkHMsgCode.drop 29).take 1
private def chBlkFail : List (BitVec 32) := (checkHMsgCode.drop 31).take 1

shrincs_block chSym0 := symRun {} chBlk0 0x1000#64 10
shrincs_block chSym1 := symRun {} chBlk1 0x1000#64 8
shrincs_block chSym2 := symRun {} chBlk2 0x1000#64 6
shrincs_block chSym3 := symRun {} chBlk3 0x1000#64 8
shrincs_block chSym4 := symRun {} chBlk4 0x1000#64 6
shrincs_block chSym5 := symRun {} chBlk5 0x1000#64 6
shrincs_block chSymOk := symRun {} chBlkOk 0x1000#64 4
shrincs_block chSymFail := symRun {} chBlkFail 0x1000#64 4

private theorem chIndep0 : allPcIndep chBlk0 = true := rfl
private theorem chIndep1 : allPcIndep chBlk1 = true := rfl
private theorem chIndep2 : allPcIndep chBlk2 = true := rfl
private theorem chIndep3 : allPcIndep chBlk3 = true := rfl
private theorem chIndep4 : allPcIndep chBlk4 = true := rfl
private theorem chIndep5 : allPcIndep chBlk5 = true := rfl
private theorem chIndepOk : allPcIndep chBlkOk = true := rfl
private theorem chIndepFail : allPcIndep chBlkFail = true := rfl

private theorem chPres0 : regFilePreserved [.x5, .x6, .x28] chSym0.res.st.regs = true := rfl
private theorem chPres1 : regFilePreserved [.x6, .x7, .x28] chSym1.res.st.regs = true := rfl
private theorem chPres2 : regFilePreserved [.x6] chSym2.res.st.regs = true := rfl
private theorem chPres3 : regFilePreserved [.x6, .x7, .x28] chSym3.res.st.regs = true := rfl
private theorem chPres4 : regFilePreserved [.x6] chSym4.res.st.regs = true := rfl
private theorem chPres5 : regFilePreserved [.x6, .x7] chSym5.res.st.regs = true := rfl
private theorem chPresOk : regFilePreserved [.x10] chSymOk.res.st.regs = true := rfl
private theorem chPresFail : regFilePreserved [.x10] chSymFail.res.st.regs = true := rfl

private theorem chMemNil0 : chSym0.res.st.mem = [] := rfl
private theorem chMemNil1 : chSym1.res.st.mem = [] := rfl
private theorem chMemNil2 : chSym2.res.st.mem = [] := rfl
private theorem chMemNil3 : chSym3.res.st.mem = [] := rfl
private theorem chMemNil4 : chSym4.res.st.mem = [] := rfl
private theorem chMemNil5 : chSym5.res.st.mem = [] := rfl
private theorem chMemNilOk : chSymOk.res.st.mem = [] := rfl
private theorem chMemNilFail : chSymFail.res.st.mem = [] := rfl

private theorem hmsg_gate19_toNat (ans : BitVec 256) :
    (((ans.extractLsb' 0 64) <<< 45) >>> 45).toNat = (ans.extractLsb' 0 19).toNat := by
  have heq : (((ans.extractLsb' 0 64) <<< 45) >>> 45) = (ans.extractLsb' 0 19).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
      Nat.zero_add, hi, decide_true, Bool.true_and]
    by_cases h19 : i < 19
    · simp [hi, show 45 + i < 64 by omega, show ¬ (45 + i < 45) by omega, h19]
    · simp [show ¬ (45 + i < 64) by omega, h19]
  rw [heq, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (lt_trans (ans.extractLsb' 0 19).isLt (by decide))]

private theorem hmsg_cw_slot_14_lo (ans : BitVec 256) :
    (((ans.extractLsb' 64 64) <<< 41) >>> 50).toNat = (ans.extractLsb' 73 14).toNat := by
  have heq : (((ans.extractLsb' 64 64) <<< 41) >>> 50) = (ans.extractLsb' 73 14).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
      hi, decide_true, Bool.true_and]
    by_cases h14 : i < 14
    · simp only [show 50 + i < 64 by omega, show ¬ (50 + i < 41) by omega,
        show 50 + i - 41 < 64 by omega, h14, decide_true, decide_false, Bool.not_false,
        Bool.true_and, show 64 + (50 + i - 41) = 73 + i by omega]
    · simp [show ¬ (50 + i < 64) by omega, h14]
  rw [heq, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (lt_trans (ans.extractLsb' 73 14).isLt (by decide))]

private theorem hmsg_cw_slot_14_hi (ans : BitVec 256) :
    (((ans.extractLsb' 64 64) <<< 9) >>> 50).toNat = (ans.extractLsb' 105 14).toNat := by
  have heq : (((ans.extractLsb' 64 64) <<< 9) >>> 50) = (ans.extractLsb' 105 14).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
      hi, decide_true, Bool.true_and]
    by_cases h14 : i < 14
    · simp only [show 50 + i < 64 by omega, show ¬ (50 + i < 9) by omega,
        show 50 + i - 9 < 64 by omega, h14, decide_true, decide_false, Bool.not_false,
        Bool.true_and, show 64 + (50 + i - 9) = 105 + i by omega]
    · simp [show ¬ (50 + i < 64) by omega, h14]
  rw [heq, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (lt_trans (ans.extractLsb' 105 14).isLt (by decide))]

private theorem hmsg_cw_slot_17_lo (ans : BitVec 256) (k : Nat) :
    (((ans.extractLsb' (64 * k) 64) <<< 38) >>> 47).toNat = (ans.extractLsb' (64 * k + 9) 17).toNat := by
  have heq : (((ans.extractLsb' (64 * k) 64) <<< 38) >>> 47) =
      (ans.extractLsb' (64 * k + 9) 17).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
      hi, decide_true, Bool.true_and]
    by_cases h17 : i < 17
    · simp only [show 47 + i < 64 by omega, show ¬ (47 + i < 38) by omega,
        show 47 + i - 38 < 64 by omega, h17, decide_true, decide_false, Bool.not_false,
        Bool.true_and, show 64 * k + (47 + i - 38) = 64 * k + 9 + i by omega]
    · simp [show ¬ (47 + i < 64) by omega, h17]
  rw [heq, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (lt_trans (ans.extractLsb' _ 17).isLt (by decide))]

private theorem hmsg_cw_slot_17_hi (ans : BitVec 256) (k : Nat) :
    (((ans.extractLsb' (64 * k) 64) <<< 6) >>> 47).toNat = (ans.extractLsb' (64 * k + 41) 17).toNat := by
  have heq : (((ans.extractLsb' (64 * k) 64) <<< 6) >>> 47) =
      (ans.extractLsb' (64 * k + 41) 17).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
      hi, decide_true, Bool.true_and]
    by_cases h17 : i < 17
    · simp only [show 47 + i < 64 by omega, show ¬ (47 + i < 6) by omega,
        show 47 + i - 6 < 64 by omega, h17, decide_true, decide_false, Bool.not_false,
        Bool.true_and, show 64 * k + (47 + i - 6) = 64 * k + 41 + i by omega]
    · simp [show ¬ (47 + i < 64) by omega, h17]
  rw [heq, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (lt_trans (ans.extractLsb' _ 17).isLt (by decide))]

private theorem ch_fail_finish {image : Image} {base : Word}
    (hcode : CodeAt image base checkHMsgCode)
    (hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * 31)) chBlkFail)
    (hretFail_code : checkHMsgCode[32]? = some 0x00008067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 31)) :
    ∃ t : MachineState,
      Steps image s 2 2 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = 0#64 ∧
      RegsPreserved [.x10] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hstFail : Steps image s 1 1 _ := symRun_reloc chSymFail chIndepFail hsubFail s hpc trivial
  set s2 := chSymFail.res.st.toState s
    (chSymFail.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 31) - 0x1000#64))
  have hregs2 : RegsPreserved [.x10] s s2 := SymState.regsPreserved chPresFail s _
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := SymState.memEq_of_nil chMemNilFail s _
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 32) := by
    simp only [s2, SymState.toState_pc, chSymFail.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 31)) 4#64
  have hstRet := Steps.of_ret hcode 32 hretFail_code s2 hpc2
  set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
  refine ⟨t, Steps.of_eq (hstFail.trans hstRet) rfl rfl,
    by change s2.getReg .x1 &&& ~~~1#64 = _; rw [hregs2 .x1 (by decide)],
    by dsimp only [t]; rw [MachineState.getReg_setPC]; simp [s2, chSymFail.res, RegFile.get, E.eval],
    hregs2.trans (setPC_regsPreserved [] s2 _) (fun _ h => h) (by simp),
    fun a => by dsimp only [t]; rw [MachineState.getMem_setPC, hmem2]⟩

private theorem decodeHMsg_isSome_iff (ans : BitVec 256) :
    (decodeHMsg ans).isSome = true ↔
      (ans.extractLsb' 0 19).toNat < G_NUM ∧
      (ans.extractLsb' 73 14).toNat < WCT_M_A ∧
      (ans.extractLsb' 105 14).toNat < WCT_M_A ∧
      (ans.extractLsb' 137 17).toNat < WCT_M_B ∧
      (ans.extractLsb' 169 17).toNat < WCT_M_B ∧
      (ans.extractLsb' 201 17).toNat < WCT_M_B := by
  unfold decodeHMsg
  split_ifs with h
  · simp only [Option.isSome_some, true_iff]
    refine ⟨h.1, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [extractRawCoord, wctRb, WCT_RB_A, wctM] using h.2 ⟨0, by decide⟩
    · simpa [extractRawCoord, wctRb, WCT_RB_A, wctM] using h.2 ⟨1, by decide⟩
    · simpa [extractRawCoord, wctRb, WCT_RB_B, wctM] using h.2 ⟨2, by decide⟩
    · simpa [extractRawCoord, wctRb, WCT_RB_B, wctM] using h.2 ⟨3, by decide⟩
    · simpa [extractRawCoord, wctRb, WCT_RB_B, wctM] using h.2 ⟨4, by decide⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨hg, h0, h1, h2, h3, h4⟩
    apply h; refine ⟨hg, fun j => ?_⟩
    fin_cases j
    · simpa [extractRawCoord, wctRb, WCT_RB_A, wctM] using h0
    · simpa [extractRawCoord, wctRb, WCT_RB_A, wctM] using h1
    · simpa [extractRawCoord, wctRb, WCT_RB_B, wctM] using h2
    · simpa [extractRawCoord, wctRb, WCT_RB_B, wctM] using h3
    · simpa [extractRawCoord, wctRb, WCT_RB_B, wctM] using h4

/-- Verified relocatable RV64IM specification for `check_hmsg` (33 insns, `≤ 31` cycles, 0 mem writes). -/
theorem checkHMsg_spec {image : Image} {base : Word}
    (hcode : CodeAt image base checkHMsgCode)
    (ans : BitVec 256)
    (s : MachineState) (hpc : s.pc = base)
    (hm0 : s.getMem ADDR_DIG = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_DIG + 8#64) = ans.extractLsb' 64 64)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = ans.extractLsb' 128 64)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = ans.extractLsb' 192 64) :
    ∃ (k : Nat) (t : MachineState),
      k ≤ 31 ∧
      Steps image s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if (decodeHMsg ans).isSome then 1#64 else 0#64) ∧
      RegsPreserved checkHMsgClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hretOk_code : checkHMsgCode[30]? = some 0x00008067#32 := rfl
  have hretFail_code : checkHMsgCode[32]? = some 0x00008067#32 := rfl
  have hsub0 : CodeAt image base chBlk0 := by simpa [chBlk0] using CodeAt.sub hcode 0 7 (by decide)
  have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) chBlk1 := CodeAt.sub hcode 7 6 (by decide)
  have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) chBlk2 := CodeAt.sub hcode 13 3 (by decide)
  have hsub3 : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) chBlk3 := CodeAt.sub hcode 16 6 (by decide)
  have hsub4 : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) chBlk4 := CodeAt.sub hcode 22 3 (by decide)
  have hsub5 : CodeAt image (base + BitVec.ofNat 64 (4 * 25)) chBlk5 := CodeAt.sub hcode 25 4 (by decide)
  have hsubOk : CodeAt image (base + BitVec.ofNat 64 (4 * 29)) chBlkOk := CodeAt.sub hcode 29 1 (by decide)
  have hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * 31)) chBlkFail := CodeAt.sub hcode 31 1 (by decide)
  have hma_val : (0x359c#64 : Word).toNat = WCT_M_A := by decide
  have hmb_val : (0x126a2#64 : Word).toNat = WCT_M_B := by decide
  have hg_val : (0x27#64 : Word).toNat = G_NUM := by decide
  have hsh45 : (45#64 : Word).toNat % 64 = 45 := rfl
  have hsh41 : (41#64 : Word).toNat % 64 = 41 := rfl
  have hsh50 : (50#64 : Word).toNat % 64 = 50 := rfl
  have hsh9 : (9#64 : Word).toNat % 64 = 9 := rfl
  have hsh38 : (38#64 : Word).toNat % 64 = 38 := rfl
  have hsh47 : (47#64 : Word).toNat % 64 = 47 := rfl
  have hsh6 : (6#64 : Word).toNat % 64 = 6 := rfl
  -- 1. chBlk0 (7 steps): gate < 39
  have hobl0 : chSym0.res.obligs s := by simp [Result.obligs, chSym0.res, Oblig.all]
  have hst0 : Steps image s 7 7 _ := symRun_reloc chSym0 chIndep0 hsub0 s hpc hobl0
  set s1 := chSym0.res.st.toState s (chSym0.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6, .x28] s s1 := SymState.regsPreserved chPres0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil chMemNil0 s _
  have hultG : BitVec.ult (((ans.extractLsb' 0 64) <<< 45) >>> 45) 0x27#64 =
      decide ((ans.extractLsb' 0 19).toNat < G_NUM) := by
    rw [bv_ult_eq, hmsg_gate19_toNat, hg_val]
  by_cases hg : (ans.extractLsb' 0 19).toNat < G_NUM
  · have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 7) := by
      simp only [s1, SymState.toState_pc, chSym0.res, E.eval, CmpOp.eval, BinOp.eval,
        show s.getMem 0x1240#64 = ans.extractLsb' 0 64 from hm0, hsh45, hultG,
        hg, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc0 base 0x1c#64
    have hs1_5 : s1.getReg .x5 = ADDR_DIG := by simp [s1, chSym0.res, RegFile.get, E.eval, ADDR_DIG]
    -- 2. chBlk1 (6 steps): load M_A, load w1, check slot 0 < M_A
    have hobl1 : chSym1.res.obligs s1 := by
      simp [Result.obligs, chSym1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1_5, ADDR_DIG]; decide
    have hst1 : Steps image s1 6 6 _ := symRun_reloc chSym1 chIndep1 hsub1 s1 hpc1 hobl1
    set s2 := chSym1.res.st.toState s1 (chSym1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 7) - 0x1000#64))
    have hregs2 : RegsPreserved [.x6, .x7, .x28] s1 s2 := SymState.regsPreserved chPres1 s1 _
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil chMemNil1 s1 _ a).trans (hmem1 a)
    have hregs12 : RegsPreserved checkHMsgClob s s2 := hregs1.trans hregs2 (by decide) (by decide)
    have hm1_1 : s1.getMem (ADDR_DIG + 8#64) = ans.extractLsb' 64 64 := by rw [hmem1]; exact hm1
    have hult0 : BitVec.ult (((ans.extractLsb' 64 64) <<< 41) >>> 50) 0x359c#64 =
        decide ((ans.extractLsb' 73 14).toNat < WCT_M_A) := by
      rw [bv_ult_eq, hmsg_cw_slot_14_lo, hma_val]
    by_cases h0 : (ans.extractLsb' 73 14).toNat < WCT_M_A
    · have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 13) := by
        simp only [s2, SymState.toState_pc, chSym1.res, E.eval, CmpOp.eval, BinOp.eval,
          hs1_5, hm1_1, hsh41, hsh50, hult0, h0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 7)) 0x18#64
      have hs2_5 : s2.getReg .x5 = ADDR_DIG := by rw [hregs2 .x5 (by decide), hs1_5]
      have hs2_7 : s2.getReg .x7 = ans.extractLsb' 64 64 := by
        simp [s2, chSym1.res, RegFile.get, E.eval, BinOp.eval, hs1_5, hm1_1]
      have hs2_28 : s2.getReg .x28 = 0x359c#64 := by simp [s2, chSym1.res, RegFile.get, E.eval]
      -- 3. chBlk2 (3 steps): check slot 1 < M_A
      have hst2 : Steps image s2 3 3 _ := symRun_reloc chSym2 chIndep2 hsub2 s2 hpc2 trivial
      set s3 := chSym2.res.st.toState s2 (chSym2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 13) - 0x1000#64))
      have hregs3 : RegsPreserved [.x6] s2 s3 := SymState.regsPreserved chPres2 s2 _
      have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil chMemNil2 s2 _ a).trans (hmem2 a)
      have hregs13 : RegsPreserved checkHMsgClob s s3 := hregs12.trans hregs3 (fun _ h => h) (by decide)
      have hult1 : BitVec.ult (((ans.extractLsb' 64 64) <<< 9) >>> 50) 0x359c#64 =
          decide ((ans.extractLsb' 105 14).toNat < WCT_M_A) := by
        rw [bv_ult_eq, hmsg_cw_slot_14_hi, hma_val]
      by_cases h1 : (ans.extractLsb' 105 14).toNat < WCT_M_A
      · have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 16) := by
          simp only [s3, SymState.toState_pc, chSym2.res, E.eval, CmpOp.eval, BinOp.eval,
            hs2_7, hs2_28, hsh9, hsh50, hult1, h1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 13)) 0xc#64
        have hs3_5 : s3.getReg .x5 = ADDR_DIG := by rw [hregs3 .x5 (by decide), hs2_5]
        -- 4. chBlk3 (6 steps): load M_B, load w2, check slot 2 < M_B
        have hobl3 : chSym3.res.obligs s3 := by
          simp [Result.obligs, chSym3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_5, ADDR_DIG]; decide
        have hst3 : Steps image s3 6 6 _ := symRun_reloc chSym3 chIndep3 hsub3 s3 hpc3 hobl3
        set s4 := chSym3.res.st.toState s3 (chSym3.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 16) - 0x1000#64))
        have hregs4 : RegsPreserved [.x6, .x7, .x28] s3 s4 := SymState.regsPreserved chPres3 s3 _
        have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil chMemNil3 s3 _ a).trans (hmem3 a)
        have hregs14 : RegsPreserved checkHMsgClob s s4 := hregs13.trans hregs4 (fun _ h => h) (by decide)
        have hm3_2 : s3.getMem (ADDR_DIG + 16#64) = ans.extractLsb' 128 64 := by rw [hmem3]; exact hm2
        have hult2 : BitVec.ult (((ans.extractLsb' 128 64) <<< 38) >>> 47) 0x126a2#64 =
            decide ((ans.extractLsb' 137 17).toNat < WCT_M_B) := by
          rw [bv_ult_eq, hmb_val, show (128 : Nat) = 64 * 2 by rfl, hmsg_cw_slot_17_lo ans 2]
        by_cases h2 : (ans.extractLsb' 137 17).toNat < WCT_M_B
        · have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 22) := by
            simp only [s4, SymState.toState_pc, chSym3.res, E.eval, CmpOp.eval, BinOp.eval,
              hs3_5, hm3_2, hsh38, hsh47, hult2, h2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 16)) 0x18#64
          have hs4_5 : s4.getReg .x5 = ADDR_DIG := by rw [hregs4 .x5 (by decide), hs3_5]
          have hs4_7 : s4.getReg .x7 = ans.extractLsb' 128 64 := by
            simp [s4, chSym3.res, RegFile.get, E.eval, BinOp.eval, hs3_5, hm3_2]
          have hs4_28 : s4.getReg .x28 = 0x126a2#64 := by simp [s4, chSym3.res, RegFile.get, E.eval]
          -- 5. chBlk4 (3 steps): check slot 3 < M_B
          have hst4 : Steps image s4 3 3 _ := symRun_reloc chSym4 chIndep4 hsub4 s4 hpc4 trivial
          set s5 := chSym4.res.st.toState s4 (chSym4.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 22) - 0x1000#64))
          have hregs5 : RegsPreserved [.x6] s4 s5 := SymState.regsPreserved chPres4 s4 _
          have hmem5 : ∀ a, s5.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil chMemNil4 s4 _ a).trans (hmem4 a)
          have hregs15 : RegsPreserved checkHMsgClob s s5 := hregs14.trans hregs5 (fun _ h => h) (by decide)
          have hult3 : BitVec.ult (((ans.extractLsb' 128 64) <<< 6) >>> 47) 0x126a2#64 =
              decide ((ans.extractLsb' 169 17).toNat < WCT_M_B) := by
            rw [bv_ult_eq, hmb_val, show (128 : Nat) = 64 * 2 by rfl, hmsg_cw_slot_17_hi ans 2]
          by_cases h3 : (ans.extractLsb' 169 17).toNat < WCT_M_B
          · have hpc5 : s5.pc = base + BitVec.ofNat 64 (4 * 25) := by
              simp only [s5, SymState.toState_pc, chSym4.res, E.eval, CmpOp.eval, BinOp.eval,
                hs4_7, hs4_28, hsh6, hsh47, hult3, h3, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 22)) 0xc#64
            have hs5_5 : s5.getReg .x5 = ADDR_DIG := by rw [hregs5 .x5 (by decide), hs4_5]
            have hs5_28 : s5.getReg .x28 = 0x126a2#64 := by rw [hregs5 .x28 (by decide), hs4_28]
            -- 6. chBlk5 (4 steps): load w3, check slot 4 < M_B
            have hobl5 : chSym5.res.obligs s5 := by
              simp [Result.obligs, chSym5.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs5_5, ADDR_DIG]; decide
            have hst5 : Steps image s5 4 4 _ := symRun_reloc chSym5 chIndep5 hsub5 s5 hpc5 hobl5
            set s6 := chSym5.res.st.toState s5 (chSym5.res.pc.eval s5 + (base + BitVec.ofNat 64 (4 * 25) - 0x1000#64))
            have hregs6 : RegsPreserved [.x6, .x7] s5 s6 := SymState.regsPreserved chPres5 s5 _
            have hmem6 : ∀ a, s6.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil chMemNil5 s5 _ a).trans (hmem5 a)
            have hregs16 : RegsPreserved checkHMsgClob s s6 := hregs15.trans hregs6 (fun _ h => h) (by decide)
            have hm5_3 : s5.getMem (ADDR_DIG + 24#64) = ans.extractLsb' 192 64 := by rw [hmem5]; exact hm3
            have hult4 : BitVec.ult (((ans.extractLsb' 192 64) <<< 38) >>> 47) 0x126a2#64 =
                decide ((ans.extractLsb' 201 17).toNat < WCT_M_B) := by
              rw [bv_ult_eq, hmb_val, show (192 : Nat) = 64 * 3 by rfl, hmsg_cw_slot_17_lo ans 3]
            by_cases h4 : (ans.extractLsb' 201 17).toNat < WCT_M_B
            · have hgood : (decodeHMsg ans).isSome = true := (decodeHMsg_isSome_iff ans).mpr ⟨hg, h0, h1, h2, h3, h4⟩
              have hpc6 : s6.pc = base + BitVec.ofNat 64 (4 * 29) := by
                simp only [s6, SymState.toState_pc, chSym5.res, E.eval, CmpOp.eval, BinOp.eval,
                  hs5_5, hs5_28, hm5_3, hsh38, hsh47, hult4, h4, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 25)) 0x10#64
              have hstOk : Steps image s6 1 1 _ := symRun_reloc chSymOk chIndepOk hsubOk s6 hpc6 trivial
              set s7 := chSymOk.res.st.toState s6 (chSymOk.res.pc.eval s6 + (base + BitVec.ofNat 64 (4 * 29) - 0x1000#64))
              have hregs7 : RegsPreserved [.x10] s6 s7 := SymState.regsPreserved chPresOk s6 _
              have hmem7 : ∀ a, s7.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil chMemNilOk s6 _ a).trans (hmem6 a)
              have hpc7 : s7.pc = base + BitVec.ofNat 64 (4 * 30) := by
                simp only [s7, SymState.toState_pc, chSymOk.res, E.eval]
                exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 29)) 4#64
              have hstRet := Steps.of_ret hcode 30 hretOk_code s7 hpc7
              set t := s7.setPC (s7.getReg .x1 &&& ~~~1#64)
              have hregs17 : RegsPreserved checkHMsgClob s s7 := hregs16.trans hregs7 (fun _ h => h) (by decide)
              refine ⟨7 + 6 + 3 + 6 + 3 + 4 + 1 + 1, t, by omega,
                Steps.of_eq (((((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hst5).trans hstOk).trans hstRet) rfl rfl,
                by change s7.getReg .x1 &&& ~~~1#64 = _; rw [hregs17 .x1 (by decide)],
                by rw [hgood]; dsimp only [t]; rw [MachineState.getReg_setPC]; simp [s7, chSymOk.res, RegFile.get, E.eval],
                hregs17.trans (setPC_regsPreserved [] s7 _) (fun _ h => h) (by simp),
                fun a => by dsimp only [t]; rw [MachineState.getMem_setPC, hmem7]⟩
            · have hbad : (decodeHMsg ans).isSome = false := by
                cases hd : (decodeHMsg ans).isSome; · rfl
                · exfalso; exact h4 ((decodeHMsg_isSome_iff ans).mp hd).2.2.2.2.2
              have hpc6 : s6.pc = base + BitVec.ofNat 64 (4 * 31) := by
                simp only [s6, SymState.toState_pc, chSym5.res, E.eval, CmpOp.eval, BinOp.eval,
                  hs5_5, hs5_28, hm5_3, hsh38, hsh47, hult4, h4, decide_false, Bool.not_false, ↓reduceIte]
                exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 25)) 0x18#64
              obtain ⟨t, hstF, hpct, ht10, hregsF, hmemF⟩ := ch_fail_finish hcode hsubFail hretFail_code s6 hpc6
              refine ⟨7 + 6 + 3 + 6 + 3 + 4 + 2, t, by omega,
                Steps.of_eq ((((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hst5).trans hstF) rfl rfl,
                by rw [hpct, hregs16 .x1 (by decide)], by rw [hbad]; exact ht10,
                hregs16.trans hregsF (fun _ h => h) (by decide), fun a => (hmemF a).trans (hmem6 a)⟩
          · have hbad : (decodeHMsg ans).isSome = false := by
              cases hd : (decodeHMsg ans).isSome; · rfl
              · exfalso; exact h3 ((decodeHMsg_isSome_iff ans).mp hd).2.2.2.2.1
            have hpc5 : s5.pc = base + BitVec.ofNat 64 (4 * 31) := by
              simp only [s5, SymState.toState_pc, chSym4.res, E.eval, CmpOp.eval, BinOp.eval,
                hs4_7, hs4_28, hsh6, hsh47, hult3, h3, decide_false, Bool.not_false, ↓reduceIte]
              exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 22)) 0x24#64
            obtain ⟨t, hstF, hpct, ht10, hregsF, hmemF⟩ := ch_fail_finish hcode hsubFail hretFail_code s5 hpc5
            refine ⟨7 + 6 + 3 + 6 + 3 + 2, t, by omega,
              Steps.of_eq (((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hstF) rfl rfl,
              by rw [hpct, hregs15 .x1 (by decide)], by rw [hbad]; exact ht10,
              hregs15.trans hregsF (fun _ h => h) (by decide), fun a => (hmemF a).trans (hmem5 a)⟩
        · have hbad : (decodeHMsg ans).isSome = false := by
            cases hd : (decodeHMsg ans).isSome; · rfl
            · exfalso; exact h2 ((decodeHMsg_isSome_iff ans).mp hd).2.2.2.1
          have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 31) := by
            simp only [s4, SymState.toState_pc, chSym3.res, E.eval, CmpOp.eval, BinOp.eval,
              hs3_5, hm3_2, hsh38, hsh47, hult2, h2, decide_false, Bool.not_false, ↓reduceIte]
            exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 16)) 0x3c#64
          obtain ⟨t, hstF, hpct, ht10, hregsF, hmemF⟩ := ch_fail_finish hcode hsubFail hretFail_code s4 hpc4
          refine ⟨7 + 6 + 3 + 6 + 2, t, by omega,
            Steps.of_eq ((((hst0.trans hst1).trans hst2).trans hst3).trans hstF) rfl rfl,
            by rw [hpct, hregs14 .x1 (by decide)], by rw [hbad]; exact ht10,
            hregs14.trans hregsF (fun _ h => h) (by decide), fun a => (hmemF a).trans (hmem4 a)⟩
      · have hbad : (decodeHMsg ans).isSome = false := by
          cases hd : (decodeHMsg ans).isSome; · rfl
          · exfalso; exact h1 ((decodeHMsg_isSome_iff ans).mp hd).2.2.1
        have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 31) := by
          simp only [s3, SymState.toState_pc, chSym2.res, E.eval, CmpOp.eval, BinOp.eval,
            hs2_7, hs2_28, hsh9, hsh50, hult1, h1, decide_false, Bool.not_false, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 13)) 0x48#64
        obtain ⟨t, hstF, hpct, ht10, hregsF, hmemF⟩ := ch_fail_finish hcode hsubFail hretFail_code s3 hpc3
        refine ⟨7 + 6 + 3 + 2, t, by omega,
          Steps.of_eq (((hst0.trans hst1).trans hst2).trans hstF) rfl rfl,
          by rw [hpct, hregs13 .x1 (by decide)], by rw [hbad]; exact ht10,
          hregs13.trans hregsF (fun _ h => h) (by decide), fun a => (hmemF a).trans (hmem3 a)⟩
    · have hbad : (decodeHMsg ans).isSome = false := by
        cases hd : (decodeHMsg ans).isSome; · rfl
        · exfalso; exact h0 ((decodeHMsg_isSome_iff ans).mp hd).2.1
      have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 31) := by
        simp only [s2, SymState.toState_pc, chSym1.res, E.eval, CmpOp.eval, BinOp.eval,
          hs1_5, hm1_1, hsh41, hsh50, hult0, h0, decide_false, Bool.not_false, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 7)) 0x60#64
      obtain ⟨t, hstF, hpct, ht10, hregsF, hmemF⟩ := ch_fail_finish hcode hsubFail hretFail_code s2 hpc2
      refine ⟨7 + 6 + 2, t, by omega,
        Steps.of_eq ((hst0.trans hst1).trans hstF) rfl rfl,
        by rw [hpct, hregs12 .x1 (by decide)], by rw [hbad]; exact ht10,
        hregs12.trans hregsF (fun _ h => h) (by decide), fun a => (hmemF a).trans (hmem2 a)⟩
  · have hbad : (decodeHMsg ans).isSome = false := by
      cases hd : (decodeHMsg ans).isSome; · rfl
      · exfalso; exact hg ((decodeHMsg_isSome_iff ans).mp hd).1
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 31) := by
      simp only [s1, SymState.toState_pc, chSym0.res, E.eval, CmpOp.eval, BinOp.eval,
        show s.getMem 0x1240#64 = ans.extractLsb' 0 64 from hm0, hsh45, hultG,
        hg, decide_false, Bool.not_false, ↓reduceIte]
      exact bv_reloc_pc0 base 0x7c#64
    obtain ⟨t, hstF, hpct, ht10, hregsF, hmemF⟩ := ch_fail_finish hcode hsubFail hretFail_code s1 hpc1
    refine ⟨7 + 2, t, by omega,
      Steps.of_eq (hst0.trans hstF) rfl rfl,
      by rw [hpct, hregs1 .x1 (by decide)], by rw [hbad]; exact ht10,
      hregs1.trans hregsF (by decide) (by decide), fun a => (hmemF a).trans (hmem1 a)⟩

/-! ============================================================================
    SECTION 4: Verified Spec for `check_hi_zero` (16 insns, 0 mem writes, verify)
    ============================================================================ -/

/-- Registers clobbered by `check_hi_zero` (preserves `a1..a7, s0..s11`). -/
def checkHiZeroClob : List Reg := [.x5, .x6, .x7, .x10]

private def chzBlkHead : List (BitVec 32) := (checkHiZeroCode.drop 0).take 1
private def chzBlkAddr : List (BitVec 32) := (checkHiZeroCode.drop 1).take 4
private def chzBlkBit : List (BitVec 32) := (checkHiZeroCode.drop 6).take 4
private def chzBlkNext : List (BitVec 32) := (checkHiZeroCode.drop 10).take 2
private def chzBlkOk : List (BitVec 32) := (checkHiZeroCode.drop 12).take 1
private def chzBlkFail : List (BitVec 32) := (checkHiZeroCode.drop 14).take 1

shrincs_block chzSymHead := symRun {} chzBlkHead 0x1000#64 4
shrincs_block chzSymAddr := symRun {} chzBlkAddr 0x1000#64 8
shrincs_block chzSymBit := symRun {} chzBlkBit 0x1000#64 8
shrincs_block chzSymNext := symRun {} chzBlkNext 0x1000#64 4
shrincs_block chzSymOk := symRun {} chzBlkOk 0x1000#64 4
shrincs_block chzSymFail := symRun {} chzBlkFail 0x1000#64 4

private theorem chzIndepHead : allPcIndep chzBlkHead = true := rfl
private theorem chzIndepAddr : allPcIndep chzBlkAddr = true := rfl
private theorem chzIndepBit : allPcIndep chzBlkBit = true := rfl
private theorem chzIndepNext : allPcIndep chzBlkNext = true := rfl
private theorem chzIndepOk : allPcIndep chzBlkOk = true := rfl
private theorem chzIndepFail : allPcIndep chzBlkFail = true := rfl

private theorem chzPresHead : regFilePreserved [] chzSymHead.res.st.regs = true := rfl
private theorem chzPresAddr : regFilePreserved [.x5, .x6] chzSymAddr.res.st.regs = true := rfl
private theorem chzPresBit : regFilePreserved [.x6, .x7] chzSymBit.res.st.regs = true := rfl
private theorem chzPresNext : regFilePreserved [.x10] chzSymNext.res.st.regs = true := rfl
private theorem chzPresOk : regFilePreserved [.x10] chzSymOk.res.st.regs = true := rfl
private theorem chzPresFail : regFilePreserved [.x10] chzSymFail.res.st.regs = true := rfl

private theorem chzMemNilHead : chzSymHead.res.st.mem = [] := rfl
private theorem chzMemNilAddr : chzSymAddr.res.st.mem = [] := rfl
private theorem chzMemNilBit : chzSymBit.res.st.mem = [] := rfl
private theorem chzMemNilNext : chzSymNext.res.st.mem = [] := rfl
private theorem chzMemNilOk : chzSymOk.res.st.mem = [] := rfl
private theorem chzMemNilFail : chzSymFail.res.st.mem = [] := rfl

private theorem decode_lbu_x7_x5_0' :
    decodeInstruction 0x0002c383#32 = some (.base (.LBU .x7 .x5 0#12)) := rfl

private theorem byte_bit_shr_and1_zero_iff (b : BitVec 8) (bit : Nat) (hbit : bit < 8) :
    ((b.zeroExtend 64 >>> bit) &&& 1#64 = 0#64) ↔ b.getLsbD bit = false := by
  have heq : ((b.zeroExtend 64 >>> bit) &&& 1#64) = BitVec.ofNat 64 (if b.getLsbD bit then 1 else 0) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.truncate_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_one]
    by_cases hi0 : i = 0
    · subst hi0; cases hb : b.getLsbD bit <;> simp [show bit < 64 by omega]
    · cases b.getLsbD bit <;> simp [hi0, hi]
  rw [heq]; cases b.getLsbD bit <;> decide

private theorem checkHiZero_loop {image : Image} {base : Word}
    (hcode : CodeAt image base checkHiZeroCode)
    (hsubHead : CodeAt image base chzBlkHead)
    (hsubAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 1)) chzBlkAddr)
    (hsubBit : CodeAt image (base + BitVec.ofNat 64 (4 * 6)) chzBlkBit)
    (hsubNext : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) chzBlkNext)
    (hsubOk : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) chzBlkOk)
    (hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) chzBlkFail)
    (hlbu_code : checkHiZeroCode[5]? = some 0x0002c383#32)
    (hretOk_code : checkHiZeroCode[13]? = some 0x00008067#32)
    (hretFail_code : checkHiZeroCode[15]? = some 0x00008067#32)
    (hiBits : BitVec HI_BITS) (endBit : Nat) (hend : endBit ≤ HI_BITS) :
    ∀ (rem cur : Nat) (s : MachineState),
      cur + rem = endBit →
      s.pc = base →
      s.getReg .x10 = BitVec.ofNat 64 cur →
      s.getReg .x11 = BitVec.ofNat 64 endBit →
      (∀ k < HI_BITS, SigHiBitAt s k (hiBits.getLsbD k)) →
      ∃ (k : Nat) (t : MachineState),
        k ≤ 12 * rem + 3 ∧
        Steps image s k k t ∧
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = (if (∀ j < rem, hiBits.getLsbD (cur + j) = false) then 1#64 else 0#64) ∧
        RegsPreserved checkHiZeroClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro rem
  induction rem with
  | zero =>
    intro cur s hcr hpc ha0 ha1 _
    have hcur_eq : cur = endBit := by omega
    have hstH : Steps image s 1 1 _ := symRun_reloc chzSymHead chzIndepHead hsubHead s hpc trivial
    set s1 := chzSymHead.res.st.toState s (chzSymHead.res.pc.eval s + (base - 0x1000#64))
    have hregs1 : RegsPreserved [] s s1 := SymState.regsPreserved chzPresHead s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil chzMemNilHead s _
    have hslt : BitVec.slt (BitVec.ofNat 64 cur) (BitVec.ofNat 64 endBit) = false := by
      rw [bv_ofNat_slt (by simp [HI_BITS] at *; omega) (by simp [HI_BITS] at *; omega)]; simp [hcur_eq]
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 12) := by
      simp only [s1, SymState.toState_pc, chzSymHead.res, E.eval, CmpOp.eval, ha0, ha1,
        hslt, Bool.not_false, ↓reduceIte]
      exact bv_reloc_pc0 base 0x30#64
    have hstOk : Steps image s1 1 1 _ := symRun_reloc chzSymOk chzIndepOk hsubOk s1 hpc1 trivial
    set s2 := chzSymOk.res.st.toState s1 (chzSymOk.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 12) - 0x1000#64))
    have hregs2 : RegsPreserved [.x10] s1 s2 := SymState.regsPreserved chzPresOk s1 _
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil chzMemNilOk s1 _ a).trans (hmem1 a)
    have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 13) := by
      simp only [s2, SymState.toState_pc, chzSymOk.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 12)) 4#64
    have hstRet := Steps.of_ret hcode 13 hretOk_code s2 hpc2
    set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
    have hregs12 : RegsPreserved checkHiZeroClob s s2 := hregs1.trans hregs2 (by simp) (by decide)
    refine ⟨3, t, by omega, Steps.of_eq ((hstH.trans hstOk).trans hstRet) rfl rfl,
      by change s2.getReg .x1 &&& ~~~1#64 = _; rw [hregs12 .x1 (by decide)],
      by simp only [Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, ↓reduceIte]
         dsimp only [t]; rw [MachineState.getReg_setPC]; simp [s2, chzSymOk.res, RegFile.get, E.eval],
      hregs12.trans (setPC_regsPreserved [] s2 _) (fun _ h => h) (by simp),
      fun a => by dsimp only [t]; rw [MachineState.getMem_setPC, hmem2]⟩
  | succ rem' ih =>
    intro cur s hcr hpc ha0 ha1 hhiAt
    have hcur_lt : cur < HI_BITS := by omega
    have hsh3 : (3#64 : Word).toNat % 64 = 3 := rfl
    -- 1. Head (1 step): cur < endBit, fall through to +4
    have hstH : Steps image s 1 1 _ := symRun_reloc chzSymHead chzIndepHead hsubHead s hpc trivial
    set s1 := chzSymHead.res.st.toState s (chzSymHead.res.pc.eval s + (base - 0x1000#64))
    have hregs1 : RegsPreserved [] s s1 := SymState.regsPreserved chzPresHead s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil chzMemNilHead s _
    have hslt : BitVec.slt (BitVec.ofNat 64 cur) (BitVec.ofNat 64 endBit) = true := by
      rw [bv_ofNat_slt (by simp [HI_BITS] at *; omega) (by simp [HI_BITS] at *; omega)]
      simp [show cur < endBit by omega]
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 1) := by
      simp only [s1, SymState.toState_pc, chzSymHead.res, E.eval, CmpOp.eval, ha0, ha1,
        hslt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc0 base 4#64
    have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 cur := by rw [hregs1 .x10 (by simp), ha0]
    -- 2. Addr (4 steps): t0 = LAYOUT_SIG + OFF_HI + cur / 8
    have hstA : Steps image s1 4 4 _ := symRun_reloc chzSymAddr chzIndepAddr hsubAddr s1 hpc1 trivial
    set s2 := chzSymAddr.res.st.toState s1 (chzSymAddr.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 1) - 0x1000#64))
    have hregs2 : RegsPreserved [.x5, .x6] s1 s2 := SymState.regsPreserved chzPresAddr s1 _
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil chzMemNilAddr s1 _ a).trans (hmem1 a)
    have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 5) := by
      simp only [s2, SymState.toState_pc, chzSymAddr.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 1)) 0x10#64
    have hs2_5 : s2.getReg .x5 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + cur / 8) := by
      simp only [s2, SymState.toState_getReg, chzSymAddr.res, RegFile.get, E.eval, BinOp.eval, hs1_10, hsh3]
      rw [bv_ofNat_shr (by simp [HI_BITS] at *; omega),
          show (0xd90#64 : Word) = BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI) by decide,
          bv_ofNat_add, Nat.add_comm]
      rfl
    -- 3. lbu t2, 0(t0) (1 step)
    have hflbu : fetch image s2 = some (.base (.LBU .x7 .x5 0#12)) := by
      rw [CodeAt.fetch_at hcode 5 _ hlbu_code s2 hpc2, decode_lbu_x7_x5_0']
    have haddr_hi : s2.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + cur / 8) := by
      rw [hs2_5]; simp [signExtend12]
    have hv_hi : accessValid (s2.getReg .x5 + signExtend12 0#12) 1 = true := by
      rw [haddr_hi]
      exact accessValid_of_nat _ 1 (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp [LAYOUT_SIG, OFF_HI, HI_BITS] at *; omega)]
        simp [LAYOUT_SIG, OFF_HI, HI_BITS, MEMORY_BYTES] at *; omega) (by omega)
    have hstLbu := Steps.of_lbu hflbu hv_hi
    set s3 := (s2.setReg .x7 ((s2.getByte (s2.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s2.pc + 4#64)
    have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 6) := by
      change s2.pc + 4#64 = _; rw [hpc2, BitVec.add_assoc]; rfl
    have hregs3 : RegsPreserved [.x7] s2 s3 :=
      (setReg_regsPreserved (by decide) s2 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a => by
      dsimp only [s3]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem2]
    have hs3_10 : s3.getReg .x10 = BitVec.ofNat 64 cur := by
      rw [hregs3 .x10 (by decide), hregs2 .x10 (by decide), hs1_10]
    have hs3_7 : s3.getReg .x7 = (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + cur / 8))).zeroExtend 64 := by
      dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr_hi]
      unfold MachineState.getByte; rw [hmem2]
    -- 4. chzBlkBit (4 steps): extract bit (cur % 8), bne zero, chz_fail
    have hstB : Steps image s3 4 4 _ := symRun_reloc chzSymBit chzIndepBit hsubBit s3 hpc3 trivial
    set s4 := chzSymBit.res.st.toState s3 (chzSymBit.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 6) - 0x1000#64))
    have hregs4 : RegsPreserved [.x6, .x7] s3 s4 := SymState.regsPreserved chzPresBit s3 _
    have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil chzMemNilBit s3 _ a).trans (hmem3 a)
    have hregs14 : RegsPreserved checkHiZeroClob s s4 :=
      (((hregs1.mono (by decide)).trans (hregs2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregs3.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregs4.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hmod8 : ((BitVec.ofNat 64 cur &&& 7#64).toNat % 64) = cur % 8 := by
      have hand : (BitVec.ofNat 64 cur &&& 7#64).toNat = cur % 8 := by
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (7#64 : Word).toNat = 2 ^ 3 - 1 by decide,
            Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_mod_of_dvd cur (Nat.pow_dvd_pow 2 (by decide))
      rw [hand, Nat.mod_eq_of_lt (by omega : cur % 8 < 64)]
    have hbit_eq : (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + cur / 8))).getLsbD (cur % 8) =
        hiBits.getLsbD cur := hhiAt cur hcur_lt
    have hzero_iff := byte_bit_shr_and1_zero_iff (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + cur / 8)))
      (cur % 8) (Nat.mod_lt _ (by decide))
    rw [hbit_eq] at hzero_iff
    cases hbit : hiBits.getLsbD cur with
    | false =>
      have hval0 : ((s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + cur / 8))).zeroExtend 64 >>> (cur % 8) &&& 1#64) = 0#64 :=
        hzero_iff.mpr hbit
      have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 10) := by
        simp only [s4, SymState.toState_pc, chzSymBit.res, E.eval, CmpOp.eval, BinOp.eval,
          hs3_10, hs3_7, hmod8, hval0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 6)) 0x10#64
      -- 5. chzBlkNext (2 steps): cur++, j check_hi_zero
      have hstN : Steps image s4 2 2 _ := symRun_reloc chzSymNext chzIndepNext hsubNext s4 hpc4 trivial
      set s5 := chzSymNext.res.st.toState s4 (chzSymNext.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 10) - 0x1000#64))
      have hregs5 : RegsPreserved [.x10] s4 s5 := SymState.regsPreserved chzPresNext s4 _
      have hmem5 : ∀ a, s5.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil chzMemNilNext s4 _ a).trans (hmem4 a)
      have hregs15 : RegsPreserved checkHiZeroClob s s5 := hregs14.trans hregs5 (fun _ h => h) (by decide)
      have hpc5 : s5.pc = base := by
        simp only [s5, SymState.toState_pc, chzSymNext.res, E.eval]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 10)) 0xffffffffffffffd8#64
      have hs5_10 : s5.getReg .x10 = BitVec.ofNat 64 (cur + 1) := by
        simp only [s5, SymState.toState_getReg, chzSymNext.res, RegFile.get, E.eval, BinOp.eval,
          hregs4 .x10 (by decide), hs3_10, bv_ofNat_add]
      have hs5_11 : s5.getReg .x11 = BitVec.ofNat 64 endBit := by rw [hregs15 .x11 (by decide), ha1]
      have hhi5 : ∀ k < HI_BITS, SigHiBitAt s5 k (hiBits.getLsbD k) := fun k hk => by
        unfold SigHiBitAt MachineState.getByte; rw [hmem5]; exact hhiAt k hk
      obtain ⟨krest, t, hkrest, hstRest, hpct, ht10, hregsRest, hmemRest⟩ :=
        ih (cur + 1) s5 (by omega) hpc5 hs5_10 hs5_11 hhi5
      have hall_iff : (∀ j < rem' + 1, hiBits.getLsbD (cur + j) = false) ↔
          (∀ j < rem', hiBits.getLsbD (cur + 1 + j) = false) := by
        constructor
        · intro h j hj; have := h (j + 1) (by omega); rwa [show cur + (j + 1) = cur + 1 + j by omega] at this
        · intro h j hj; cases j with
          | zero => simpa using hbit
          | succ j' => have := h j' (by omega); rwa [show cur + 1 + j' = cur + (j' + 1) by omega] at this
      refine ⟨1 + 4 + 1 + 4 + 2 + krest, t, by omega,
        Steps.of_eq (((((hstH.trans hstA).trans hstLbu).trans hstB).trans hstN).trans hstRest) (by omega) (by omega),
        by rw [hpct, hregs15 .x1 (by decide)],
        by rw [ht10]; simp only [hall_iff],
        hregs15.trans hregsRest (fun _ h => h) (fun _ h => h),
        fun a => (hmemRest a).trans (hmem5 a)⟩
    | true =>
      have hne0 : ((s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + cur / 8))).zeroExtend 64 >>> (cur % 8) &&& 1#64) ≠ 0#64 := by
        intro h; have := hzero_iff.mp h; rw [hbit] at this; cases this
      have hbne : (((s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + cur / 8))).zeroExtend 64 >>> (cur % 8) &&& 1#64) != 0#64) = true :=
        bne_iff_ne.mpr hne0
      have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 14) := by
        simp only [s4, SymState.toState_pc, chzSymBit.res, E.eval, CmpOp.eval, BinOp.eval,
          hs3_10, hs3_7, hmod8, hbne, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 6)) 0x20#64
      have hstFail : Steps image s4 1 1 _ := symRun_reloc chzSymFail chzIndepFail hsubFail s4 hpc4 trivial
      set s5 := chzSymFail.res.st.toState s4 (chzSymFail.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 14) - 0x1000#64))
      have hregs5 : RegsPreserved [.x10] s4 s5 := SymState.regsPreserved chzPresFail s4 _
      have hmem5 : ∀ a, s5.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil chzMemNilFail s4 _ a).trans (hmem4 a)
      have hpc5 : s5.pc = base + BitVec.ofNat 64 (4 * 15) := by
        simp only [s5, SymState.toState_pc, chzSymFail.res, E.eval]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 14)) 4#64
      have hstRet := Steps.of_ret hcode 15 hretFail_code s5 hpc5
      set t := s5.setPC (s5.getReg .x1 &&& ~~~1#64)
      have hregs15 : RegsPreserved checkHiZeroClob s s5 := hregs14.trans hregs5 (fun _ h => h) (by decide)
      have hnotall : ¬ (∀ j < rem' + 1, hiBits.getLsbD (cur + j) = false) := by
        intro h; have := h 0 (by omega); simp [hbit] at this
      refine ⟨1 + 4 + 1 + 4 + 1 + 1, t, by omega,
        Steps.of_eq (((((hstH.trans hstA).trans hstLbu).trans hstB).trans hstFail).trans hstRet) rfl rfl,
        by change s5.getReg .x1 &&& ~~~1#64 = _; rw [hregs15 .x1 (by decide)],
        by simp only [hnotall, ↓reduceIte]; dsimp only [t]; rw [MachineState.getReg_setPC]
           simp [s5, chzSymFail.res, RegFile.get, E.eval],
        hregs15.trans (setPC_regsPreserved [] s5 _) (fun _ h => h) (by simp),
        fun a => by dsimp only [t]; rw [MachineState.getMem_setPC, hmem5]⟩

/-- Verified relocatable RV64IM specification for `check_hi_zero` (16 insns, 0 mem writes),
    directly matching `Scheme.checkHiZero hiBits hiBase oddCnt hiCap`! -/
theorem checkHiZero_spec {image : Image} {base : Word}
    (hcode : CodeAt image base checkHiZeroCode)
    (hiBits : BitVec HI_BITS) (hiBase oddCnt hiCap : Nat)
    (hodd : oddCnt ≤ hiCap) (hbound : hiBase + hiCap ≤ HI_BITS)
    (s : MachineState) (hpc : s.pc = base)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 (hiBase + oddCnt))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (hiBase + hiCap))
    (hhiAt : ∀ k < HI_BITS, SigHiBitAt s k (hiBits.getLsbD k)) :
    ∃ (k : Nat) (t : MachineState),
      k ≤ 12 * (hiCap - oddCnt) + 3 ∧
      Steps image s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if checkHiZero hiBits hiBase oddCnt hiCap then 1#64 else 0#64) ∧
      RegsPreserved checkHiZeroClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hlbu_code : checkHiZeroCode[5]? = some 0x0002c383#32 := rfl
  have hretOk_code : checkHiZeroCode[13]? = some 0x00008067#32 := rfl
  have hretFail_code : checkHiZeroCode[15]? = some 0x00008067#32 := rfl
  have hsubHead : CodeAt image base chzBlkHead := by simpa [chzBlkHead] using CodeAt.sub hcode 0 1 (by decide)
  have hsubAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 1)) chzBlkAddr := CodeAt.sub hcode 1 4 (by decide)
  have hsubBit : CodeAt image (base + BitVec.ofNat 64 (4 * 6)) chzBlkBit := CodeAt.sub hcode 6 4 (by decide)
  have hsubNext : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) chzBlkNext := CodeAt.sub hcode 10 2 (by decide)
  have hsubOk : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) chzBlkOk := CodeAt.sub hcode 12 1 (by decide)
  have hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) chzBlkFail := CodeAt.sub hcode 14 1 (by decide)
  obtain ⟨k, t, hk, hst, hpct, ht10, hregs, hmem⟩ :=
    checkHiZero_loop hcode hsubHead hsubAddr hsubBit hsubNext hsubOk hsubFail hlbu_code hretOk_code hretFail_code
      hiBits (hiBase + hiCap) hbound (hiCap - oddCnt) (hiBase + oddCnt) s (by omega) hpc ha0 ha1 hhiAt
  have hiff : (∀ j < hiCap - oddCnt, hiBits.getLsbD (hiBase + oddCnt + j) = false) ↔
      checkHiZero hiBits hiBase oddCnt hiCap = true := by
    rw [checkHiZero_iff]
    constructor
    · intro h k hk1 hk2
      have := h (k - oddCnt) (by omega)
      rwa [show hiBase + oddCnt + (k - oddCnt) = hiBase + k by omega] at this
    · intro h j hj
      have := h (oddCnt + j) (by omega) (by omega)
      rwa [Nat.add_assoc]
  refine ⟨k, t, hk, hst, hpct, ?_, hregs, hmem⟩
  rw [ht10]; simp only [hiff]

end ShrincsGolfCandidate.Wct5.Machine.CodebookHelpers
