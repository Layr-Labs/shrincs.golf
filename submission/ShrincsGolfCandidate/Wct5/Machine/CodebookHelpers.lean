import ShrincsGolfCandidate.Wct5.Machine.Helpers

/-!
# WCT5-H41 Verified RV64IM Specs for Shared Codebook Subroutines (`wct_unrank`, `decode_wots`)

Relocatable RV64IM specifications shared between `signImage` and `verifyImage`:
1. `wctUnrank_spec`: `wct_unrank` (`wctUnrankCode`, 26 instructions, `≤ 290` cycles), reading the
   precomputed DP table `CNT` (`WctCntTableValid`) and writing the 5 verifier step counts
   `(wctUnrank rank i).val` to `ADDR_DIGITS + 0..4`.
2. `decodeWots_spec`: `decode_wots` (`decodeWotsCode`, 30 instructions, `≤ 130` cycles), decoding
   `HOUT[0..16)` against `Codebook.decodeWots`, returning `x10 = 1#64` with the 20 digits written
   to `ADDR_DIGITS + 0..19` on `some v`, or `x10 = 0#64` on `none`.
-/

namespace ShrincsGolfCandidate.Wct5.Machine.CodebookHelpers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Codebook
open ShrincsGolfCandidate.Wct5.Machine.Rv
open ShrincsGolfCandidate.Wct5.Machine.Images
open ShrincsGolfCandidate.Wct5.Machine.Helpers

/-! ### Shared Byte-Array & Bitwise Helper Lemmas -/

private theorem accessValid_digits_byte {n : Nat} (hn : n < 20) :
    accessValid (ADDR_DIGITS + BitVec.ofNat 64 n) 1 = true := by
  rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add]
  exact accessValid_of_nat _ 1
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
    (by omega)

private theorem digits_addr_ne {a b : Nat} (ha : a < 20) (hb : b < 20) (hne : a ≠ b) :
    ADDR_DIGITS + BitVec.ofNat 64 a ≠ ADDR_DIGITS + BitVec.ofNat 64 b := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

private theorem bv_or_eq_zero_iff (a b : Word) : (a ||| b) = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := congrArg (fun x : Word => x.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb ⊢
      exact hb.1
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := congrArg (fun x : Word => x.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb ⊢
      exact hb.2
  · rintro ⟨rfl, rfl⟩; rfl

private theorem bv_ushiftRight_eq_zero_iff (w : Word) (k : Nat) :
    w >>> k = 0#64 ↔ w.toNat / 2 ^ k = 0 := by
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using h1
  · intro h
    apply BitVec.eq_of_toNat_eq
    simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using h

private theorem bv_ushiftRight_add (w : Word) (a b : Nat) :
    (w >>> a) >>> b = w >>> (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_add]

private theorem bv_and_63_eq (w : Word) :
    (w &&& 63#64) = BitVec.ofNat 64 (w.toNat % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (63#64 : Word).toNat = 2 ^ 6 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

/-! ============================================================================
    SECTION 1: Verified Spec for `wct_unrank`
    ============================================================================ -/

/-- Exact set of registers clobbered by `wct_unrank`. -/
def wctUnrankClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30, .x31]

/-- Memory range touched by `wct_unrank`: `DIGITS[0..5)` inside `[0x1300, 0x1308)`. -/
def wctUnrankMem : List (Nat × Nat) := [(0x1300, 0x1308)]

private def wuBlkInit : List (BitVec 32) := (wctUnrankCode.drop 0).take 7
private def wuBlkIInit : List (BitVec 32) := (wctUnrankCode.drop 7).take 4
private def wuBlkDAddr : List (BitVec 32) := (wctUnrankCode.drop 11).take 3
private def wuBlkDBr : List (BitVec 32) := (wctUnrankCode.drop 15).take 1
private def wuBlkDStep : List (BitVec 32) := (wctUnrankCode.drop 16).take 3
private def wuBlkFoundAddr : List (BitVec 32) := (wctUnrankCode.drop 19).take 1
private def wuBlkNextI : List (BitVec 32) := (wctUnrankCode.drop 21).take 3

shrincs_block wuSymInit := symRun {} wuBlkInit 0x1000#64 10
shrincs_block wuSymIInit := symRun {} wuBlkIInit 0x1000#64 8
shrincs_block wuSymDAddr := symRun {} wuBlkDAddr 0x1000#64 8
shrincs_block wuSymDBr := symRun {} wuBlkDBr 0x1000#64 4
shrincs_block wuSymDStep := symRun {} wuBlkDStep 0x1000#64 8
shrincs_block wuSymFoundAddr := symRun {} wuBlkFoundAddr 0x1000#64 4
shrincs_block wuSymNextI := symRun {} wuBlkNextI 0x1000#64 8

private theorem wuIndepInit : allPcIndep wuBlkInit = true := rfl
private theorem wuIndepIInit : allPcIndep wuBlkIInit = true := rfl
private theorem wuIndepDAddr : allPcIndep wuBlkDAddr = true := rfl
private theorem wuIndepDBr : allPcIndep wuBlkDBr = true := rfl
private theorem wuIndepDStep : allPcIndep wuBlkDStep = true := rfl
private theorem wuIndepFoundAddr : allPcIndep wuBlkFoundAddr = true := rfl
private theorem wuIndepNextI : allPcIndep wuBlkNextI = true := rfl

private theorem wuPresInit : regFilePreserved [.x5, .x6, .x7, .x11, .x28] wuSymInit.res.st.regs = true := rfl
private theorem wuPresIInit : regFilePreserved [.x29, .x30] wuSymIInit.res.st.regs = true := rfl
private theorem wuPresDAddr : regFilePreserved [.x31] wuSymDAddr.res.st.regs = true := rfl
private theorem wuPresDBr : regFilePreserved [] wuSymDBr.res.st.regs = true := rfl
private theorem wuPresDStep : regFilePreserved [.x10, .x30] wuSymDStep.res.st.regs = true := rfl
private theorem wuPresFoundAddr : regFilePreserved [.x31] wuSymFoundAddr.res.st.regs = true := rfl
private theorem wuPresNextI : regFilePreserved [.x7, .x28] wuSymNextI.res.st.regs = true := rfl

private theorem wuMemNilInit : wuSymInit.res.st.mem = [] := rfl
private theorem wuMemNilIInit : wuSymIInit.res.st.mem = [] := rfl
private theorem wuMemNilDAddr : wuSymDAddr.res.st.mem = [] := rfl
private theorem wuMemNilDBr : wuSymDBr.res.st.mem = [] := rfl
private theorem wuMemNilDStep : wuSymDStep.res.st.mem = [] := rfl
private theorem wuMemNilFoundAddr : wuSymFoundAddr.res.st.mem = [] := rfl
private theorem wuMemNilNextI : wuSymNextI.res.st.mem = [] := rfl

private theorem decode_lhu_x31_x31_0 : decodeInstruction 0x000fdf83#32 = some (.base (.LHU .x31 .x31 0#12)) := rfl
private theorem decode_sb_x31_x30_0 : decodeInstruction 0x01ef8023#32 = some (.base (.SB .x31 .x30 0#12)) := rfl
private theorem decode_sb_x6_x7_4 : decodeInstruction 0x00730223#32 = some (.base (.SB .x6 .x7 4#12)) := rfl

private theorem setByte_digits_wctMem (s : MachineState) {n : Nat} (hn : n < 5) (b : BitVec 8) :
    MemEqOutside wctUnrankMem s (s.setByte (ADDR_DIGITS + BitVec.ofNat 64 n) b) := by
  apply setByte_memEqOutside
  intro addr haddr heq
  have h1 := haddr (0x1300, 0x1308) (by simp [wctUnrankMem])
  rw [heq, alignToDword_toNat, show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

private theorem wctCntTableValid_of_memEqOutside {s t : MachineState}
    (hcnt : WctCntTableValid s) (hmem : MemEqOutside wctUnrankMem s t) :
    WctCntTableValid t := by
  intro m hm sum hs
  rw [hmem.getHalfword (by decide) _ ?_]
  · exact hcnt m hm sum hs
  · intro rng hrng
    simp only [wctUnrankMem, List.mem_singleton] at hrng
    subst hrng
    right
    rw [show ADDR_CNT = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
        bv_ofNat_toNat_of_lt (by simp [WCT_LC, WCT_VC] at *; omega)]
    omega

private theorem lt_wct_wc_of_dpBounded_one_pos {s : Nat} (h : 0 < dpBounded WCT_WC 1 s) : s < WCT_WC := by
  by_contra hge
  have h0 : dpBounded WCT_WC 1 s = 0 := by
    simp only [dpBounded, convSpec]
    apply Finset.sum_eq_zero; intro d hd
    have hdw : d < WCT_WC := Finset.mem_range.mp hd
    simp [show d ≤ s by omega, show s - d ≠ 0 by omega]
  omega

private theorem wuD_loop {image : Image} {base : Word}
    (hcode : CodeAt image base wctUnrankCode)
    (hsubDAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) wuBlkDAddr)
    (hsubDBr : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) wuBlkDBr)
    (hsubDStep : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) wuBlkDStep)
    (hlhu_code : wctUnrankCode[14]? = some 0x000fdf83#32)
    (m_rem rem : Nat) (hm : 1 ≤ m_rem ∧ m_rem < WCT_LC) (hrem : rem ≤ WCT_VC) :
    ∀ (fuel d r : Nat) (s : MachineState),
      d + fuel = WCT_WC →
      r < 2 ^ 16 →
      r < (∑ k ∈ Finset.range fuel, if d + k ≤ rem then dpBounded WCT_WC m_rem (rem - (d + k)) else 0) →
      s.pc = base + BitVec.ofNat 64 (4 * 11) →
      s.getReg .x7 = BitVec.ofNat 64 rem →
      s.getReg .x10 = BitVec.ofNat 64 r →
      s.getReg .x29 = ADDR_CNT + BitVec.ofNat 64 (64 * m_rem) →
      s.getReg .x30 = BitVec.ofNat 64 d →
      WctCntTableValid s →
      let p := wctUnrankStep m_rem rem r d fuel
      d ≤ p.1 ∧ p.1 < WCT_WC ∧ p.1 ≤ rem ∧ p.2 < dpBounded WCT_WC m_rem (rem - p.1) ∧ p.2 < 2 ^ 16 ∧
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
    intro d r s _ _ hr
    simp at hr
  | succ fuel ih =>
    intro d r s hdf hr_lt hr hpc hx7 hx10 hx29 hx30 hcnt
    have hd_le_rem : d ≤ rem := by
      by_contra hgt
      have h0 : (∑ k ∈ Finset.range (fuel + 1),
          if d + k ≤ rem then dpBounded WCT_WC m_rem (rem - (d + k)) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => if_neg (by omega)
      omega
    have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
    -- 1. wuBlkDAddr (3 steps): x31 = ADDR_CNT + 64*m_rem + 2*(rem - d)
    have hstAddr : Steps image s 3 3 _ := symRun_reloc wuSymDAddr wuIndepDAddr hsubDAddr s hpc trivial
    set s1 := wuSymDAddr.res.st.toState s
      (wuSymDAddr.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
    have hregs1 : RegsPreserved [.x31] s s1 := SymState.regsPreserved wuPresDAddr s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil wuMemNilDAddr s _
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 14) := by
      simp only [s1, SymState.toState_pc, wuSymDAddr.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 11)) 0xc#64
    have hs1_x31 : s1.getReg .x31 = ADDR_CNT + BitVec.ofNat 64 (64 * m_rem + 2 * (rem - d)) := by
      simp only [s1, SymState.toState_getReg, wuSymDAddr.res, RegFile.get, E.eval, BinOp.eval,
        hx7, hx29, hx30, hsh1]
      rw [bv_ofNat_sub hd_le_rem (by simp [WCT_VC] at *; omega), bv_ofNat_shl,
          BitVec.add_assoc, bv_ofNat_add]
      congr 2; omega
    -- 2. lhu x31, 0(x31) (1 step)
    have hflhu : fetch image s1 = some (.base (.LHU .x31 .x31 0#12)) := by
      rw [CodeAt.fetch_at hcode 14 _ hlhu_code s1 hpc1, decode_lhu_x31_x31_0]
    have haddr_hw : s1.getReg .x31 + signExtend12 0#12 =
        ADDR_CNT + BitVec.ofNat 64 (64 * m_rem + 2 * (rem - d)) := by
      rw [hs1_x31]; simp [signExtend12]
    have hval_hw : accessValid (s1.getReg .x31 + signExtend12 0#12) 2 = true := by
      rw [haddr_hw, show ADDR_CNT = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add]
      exact accessValid_of_nat _ 2
        (by rw [bv_ofNat_toNat_of_lt (by simp [WCT_LC, WCT_VC] at *; omega)]
            simp [WCT_LC, WCT_VC, MEMORY_BYTES] at *; omega)
        (by rw [bv_ofNat_toNat_of_lt (by simp [WCT_LC, WCT_VC] at *; omega)]; omega)
    have hstLhu := Steps.of_lhu hflhu hval_hw
    set s2 := (s1.setReg .x31 ((s1.getHalfword (s1.getReg .x31 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64)
    have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 15) := by
      change s1.pc + 4#64 = _; rw [hpc1, BitVec.add_assoc]; rfl
    have hregs2 : RegsPreserved [.x31] s1 s2 :=
      (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
      dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1 a]
    set c := dpBounded WCT_WC m_rem (rem - d)
    have hc_lt : c < 2 ^ 16 := dpBounded_wct_lt hm.2 (by omega)
    have hs2_x31 : s2.getReg .x31 = BitVec.ofNat 64 c := by
      dsimp only [s2]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr_hw]
      have hget : s1.getHalfword (ADDR_CNT + BitVec.ofNat 64 (64 * m_rem + 2 * (rem - d))) =
          s.getHalfword (ADDR_CNT + BitVec.ofNat 64 (64 * m_rem + 2 * (rem - d))) := by
        unfold MachineState.getHalfword; rw [hmem1]
      rw [hget]
      apply BitVec.eq_of_toNat_eq
      rw [bv_zeroExtend16_toNat, hcnt m_rem hm.2 (rem - d) (by omega),
          bv_ofNat_toNat_of_lt (by omega)]
    have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 r := by
      rw [hregs2 .x10 (by decide), hregs1 .x10 (by decide), hx10]
    have hs2_x30 : s2.getReg .x30 = BitVec.ofNat 64 d := by
      rw [hregs2 .x30 (by decide), hregs1 .x30 (by decide), hx30]
    -- 3. wuBlkDBr (1 step): blt x10, x31, wu_found
    have hstBr : Steps image s2 1 1 _ := symRun_reloc wuSymDBr wuIndepDBr hsubDBr s2 hpc2 trivial
    set s3 := wuSymDBr.res.st.toState s2
      (wuSymDBr.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 15) - 0x1000#64))
    have hregs3 : RegsPreserved [] s2 s3 := SymState.regsPreserved wuPresDBr s2 _
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil wuMemNilDBr s2 _ a).trans (hmem2 a)
    have hregs_s3 : RegsPreserved [.x31] s s3 :=
      (hregs1.trans hregs2 (by decide) (by decide)).trans hregs3 (fun _ h => h) (by simp)
    have hslt : BitVec.slt (BitVec.ofNat 64 r) (BitVec.ofNat 64 c) = decide (r < c) :=
      bv_ofNat_slt (by omega) (by omega)
    -- Unfold wctUnrankStep and split on r < c
    simp only [wctUnrankStep, hd_le_rem, ↓reduceIte]
    by_cases hlt : r < c
    · have hlt' : r < dpBounded WCT_WC m_rem (rem - d) := hlt
      simp only [hlt', ↓reduceIte]
      have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 19) := by
        simp only [s3, SymState.toState_pc, wuSymDBr.res, E.eval, CmpOp.eval,
          hs2_x10, hs2_x31, hslt, hlt, decide_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) 0x10#64
      refine ⟨le_rfl, by omega, hd_le_rem, trivial, hr_lt, s3,
        Steps.of_eq ((hstAddr.trans hstLhu).trans hstBr) (by omega) (by omega),
        hpc3, by rw [hregs3 .x10 (by simp), hs2_x10], by rw [hregs3 .x30 (by simp), hs2_x30],
        hregs_s3.mono (by decide), hmem3⟩
    · have hlt' : ¬ (r < dpBounded WCT_WC m_rem (rem - d)) := hlt
      simp only [hlt', ↓reduceIte]
      have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 16) := by
        simp only [s3, SymState.toState_pc, wuSymDBr.res, E.eval, CmpOp.eval,
          hs2_x10, hs2_x31, hslt, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) 4#64
      -- 4. wuBlkDStep (3 steps): r -= c, d += 1, j wu_d
      have hstStep : Steps image s3 3 3 _ := symRun_reloc wuSymDStep wuIndepDStep hsubDStep s3 hpc3 trivial
      set s4 := wuSymDStep.res.st.toState s3
        (wuSymDStep.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 16) - 0x1000#64))
      have hregs4 : RegsPreserved [.x10, .x30] s3 s4 := SymState.regsPreserved wuPresDStep s3 _
      have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil wuMemNilDStep s3 _ a).trans (hmem3 a)
      have hregs_s4 : RegsPreserved [.x10, .x30, .x31] s s4 :=
        hregs_s3.trans hregs4 (by decide) (by decide)
      have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 11) := by
        simp only [s4, SymState.toState_pc, wuSymDStep.res, E.eval]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 16)) 0xffffffffffffffec#64
      have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 r := by rw [hregs3 .x10 (by simp), hs2_x10]
      have hs3_x30 : s3.getReg .x30 = BitVec.ofNat 64 d := by rw [hregs3 .x30 (by simp), hs2_x30]
      have hs3_x31 : s3.getReg .x31 = BitVec.ofNat 64 c := by rw [hregs3 .x31 (by simp), hs2_x31]
      have hs4_x10 : s4.getReg .x10 = BitVec.ofNat 64 (r - c) := by
        simp only [s4, SymState.toState_getReg, wuSymDStep.res, RegFile.get, E.eval, BinOp.eval,
          hs3_x10, hs3_x31]
        exact bv_ofNat_sub (by omega) (by omega)
      have hs4_x30 : s4.getReg .x30 = BitVec.ofNat 64 (d + 1) := by
        simp only [s4, SymState.toState_getReg, wuSymDStep.res, RegFile.get, E.eval, BinOp.eval,
          hs3_x30, bv_ofNat_add]
      -- Re-index hr for fuel
      rw [Finset.sum_range_succ'] at hr
      simp only [Nat.add_zero, hd_le_rem, ↓reduceIte] at hr
      have hr' : r - c < ∑ k ∈ Finset.range fuel,
          if d + 1 + k ≤ rem then dpBounded WCT_WC m_rem (rem - (d + 1 + k)) else 0 := by
        have hsum : (∑ k ∈ Finset.range fuel,
              if d + (k + 1) ≤ rem then dpBounded WCT_WC m_rem (rem - (d + (k + 1))) else 0) =
            ∑ k ∈ Finset.range fuel,
              if d + 1 + k ≤ rem then dpBounded WCT_WC m_rem (rem - (d + 1 + k)) else 0 := by
          apply Finset.sum_congr rfl; intro k _; rw [show d + (k + 1) = d + 1 + k by omega]
        omega
      have hcnt4 : WctCntTableValid s4 := fun m' hm' s' hs' => by
        unfold MachineState.getHalfword; rw [hmem4]; exact hcnt m' hm' s' hs'
      have hih := ih (d + 1) (r - c) s4 (by omega) (by omega) hr' hpc4
        (by rw [hregs_s4 .x7 (by decide), hx7]) hs4_x10
        (by rw [hregs_s4 .x29 (by decide), hx29]) hs4_x30 hcnt4
      dsimp only [c] at hih
      rcases hih with ⟨hp1_ge, hp1_lt, hp1_rem, hp2_lt, hp2_u16, t, hstRest, hpct, ht10, ht30, hregsRest, hmemRest⟩
      refine ⟨by omega, hp1_lt, hp1_rem, hp2_lt, hp2_u16, t,
        Steps.of_eq ((((hstAddr.trans hstLhu).trans hstBr).trans hstStep).trans hstRest)
          (by omega) (by omega),
        hpct, ht10, ht30,
        hregs_s4.trans hregsRest (fun _ h => h) (fun _ h => h),
        fun a => (hmemRest a).trans (hmem4 a)⟩

private theorem wuI_loop {image : Image} {base : Word}
    (hcode : CodeAt image base wctUnrankCode)
    (hsubIInit : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) wuBlkIInit)
    (hsubDAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) wuBlkDAddr)
    (hsubDBr : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) wuBlkDBr)
    (hsubDStep : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) wuBlkDStep)
    (hsubFoundAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) wuBlkFoundAddr)
    (hsubNextI : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) wuBlkNextI)
    (hlhu_code : wctUnrankCode[14]? = some 0x000fdf83#32)
    (hsb0_code : wctUnrankCode[20]? = some 0x01ef8023#32) :
    ∀ (rem_iters i rem r : Nat) (s : MachineState),
      1 ≤ rem_iters → i + rem_iters = 4 → rem ≤ WCT_VC →
      r < dpBounded WCT_WC (rem_iters + 1) rem → r < 2 ^ 16 →
      s.pc = base + BitVec.ofNat 64 (4 * 7) →
      s.getReg .x5 = ADDR_CNT →
      s.getReg .x6 = ADDR_DIGITS →
      s.getReg .x7 = BitVec.ofNat 64 rem →
      s.getReg .x10 = BitVec.ofNat 64 r →
      s.getReg .x11 = 4#64 →
      s.getReg .x28 = BitVec.ofNat 64 i →
      WctCntTableValid s →
      ∃ (k : Nat) (t : MachineState) (rem_final : Nat),
        k ≤ 14 * rem_iters + 8 * rem ∧
        Steps image s k k t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 24) ∧
        t.getReg .x6 = ADDR_DIGITS ∧
        t.getReg .x7 = BitVec.ofNat 64 rem_final ∧
        rem_final < WCT_WC ∧
        (∀ j : Fin (rem_iters + 1),
          if j.val < rem_iters then
            (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (i + j.val))).toNat =
              wctUnrankRec (rem_iters + 1) rem r j
          else
            rem_final = wctUnrankRec (rem_iters + 1) rem r j) ∧
        (∀ a : Word, (∀ j < rem_iters, a ≠ ADDR_DIGITS + BitVec.ofNat 64 (i + j)) →
          t.getByte a = s.getByte a) ∧
        RegsPreserved [.x7, .x10, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside wctUnrankMem s t := by
  intro rem_iters
  induction rem_iters with
  | zero => intro _ _ _ _ h1; omega
  | succ rem_iters' ih =>
    intro i rem r s _ hir hrem hr_dp hr_u16 hpc hx5 hx6 hx7 hx10 hx11 hx28 hcnt
    have hsh6 : (6#64 : Word).toNat % 64 = 6 := rfl
    set m_rem := rem_iters' + 1
    -- 1. wuBlkIInit (4 steps): x29 = ADDR_CNT + 64 * m_rem, x30 = 0
    have hstII : Steps image s 4 4 _ := symRun_reloc wuSymIInit wuIndepIInit hsubIInit s hpc trivial
    set s1 := wuSymIInit.res.st.toState s
      (wuSymIInit.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 7) - 0x1000#64))
    have hregs1 : RegsPreserved [.x29, .x30] s s1 := SymState.regsPreserved wuPresIInit s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil wuMemNilIInit s _
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 11) := by
      simp only [s1, SymState.toState_pc, wuSymIInit.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 7)) 0x10#64
    have hs1_x29 : s1.getReg .x29 = ADDR_CNT + BitVec.ofNat 64 (64 * m_rem) := by
      simp only [s1, SymState.toState_getReg, wuSymIInit.res, RegFile.get, E.eval, BinOp.eval,
        hx5, hx11, hx28, hsh6]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, bv_ofNat_sub (by omega) (by decide),
          bv_ofNat_shl]
      congr 2; omega
    have hs1_x30 : s1.getReg .x30 = BitVec.ofNat 64 0 := by
      simp [s1, wuSymIInit.res, RegFile.get, E.eval]
    -- 2. wuD_loop (8 * p.1 + 5 steps)
    have hr_sum : r < ∑ k ∈ Finset.range WCT_WC,
        if 0 + k ≤ rem then dpBounded WCT_WC m_rem (rem - (0 + k)) else 0 := by
      simpa [dpBounded, convSpec] using hr_dp
    have hcnt1 : WctCntTableValid s1 := fun m' hm' s' hs' => by
      unfold MachineState.getHalfword; rw [hmem1]; exact hcnt m' hm' s' hs'
    have hD := wuD_loop hcode hsubDAddr hsubDBr hsubDStep hlhu_code m_rem rem
      ⟨by omega, by unfold WCT_LC; omega⟩ hrem WCT_WC 0 r s1 (by omega) hr_u16 hr_sum hpc1
      (by rw [hregs1 .x7 (by decide), hx7])
      (by rw [hregs1 .x10 (by decide), hx10])
      hs1_x29 hs1_x30 hcnt1
    set p := wctUnrankStep m_rem rem r 0 WCT_WC
    rcases hD with ⟨_, hp1_lt, hp1_rem, hp2_dp, hp2_u16, s2, hstD, hpc2, hs2_x10, hs2_x30, hregs2, hmem2⟩
    simp only [Nat.sub_zero] at hstD
    have hregs12 : RegsPreserved [.x10, .x29, .x30, .x31] s s2 :=
      hregs1.trans hregs2 (by decide) (by decide)
    have hmem12 : ∀ a, s2.getMem a = s.getMem a := fun a => (hmem2 a).trans (hmem1 a)
    -- 3. wuBlkFoundAddr (1 step): x31 = ADDR_DIGITS + i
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
      (setByte_regsPreserved [] s3 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (fun _ h => h)
    -- 5. wuBlkNextI (3 steps): x7 = rem - d, x28 = i + 1, blt x28, x11, wu_i
    have hstNI : Steps image s4 3 3 _ := symRun_reloc wuSymNextI wuIndepNextI hsubNextI s4 hpc4 trivial
    set s5 := wuSymNextI.res.st.toState s4
      (wuSymNextI.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 21) - 0x1000#64))
    have hregs5 : RegsPreserved [.x7, .x28] s4 s5 := SymState.regsPreserved wuPresNextI s4 _
    have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil wuMemNilNextI s4 _
    have hregs_s4 : RegsPreserved [.x10, .x29, .x30, .x31] s s4 :=
      (hregs12.trans hregs3 (fun _ h => h) (by decide)).trans hregs4 (fun _ h => h) (by simp)
    have hregs_s5 : RegsPreserved [.x7, .x10, .x28, .x29, .x30, .x31] s s5 :=
      hregs_s4.trans hregs5 (by decide) (by decide)
    have hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 rem := by rw [hregs_s4 .x7 (by decide), hx7]
    have hs4_x11 : s4.getReg .x11 = 4#64 := by rw [hregs_s4 .x11 (by decide), hx11]
    have hs4_x28 : s4.getReg .x28 = BitVec.ofNat 64 i := by rw [hregs_s4 .x28 (by decide), hx28]
    have hs4_x30 : s4.getReg .x30 = BitVec.ofNat 64 p.1 := by rw [hregs4 .x30 (by simp), hs3_x30]
    have hs5_x7 : s5.getReg .x7 = BitVec.ofNat 64 (rem - p.1) := by
      simp only [s5, SymState.toState_getReg, wuSymNextI.res, RegFile.get, E.eval, BinOp.eval,
        hs4_x7, hs4_x30]
      exact bv_ofNat_sub hp1_rem (by simp [WCT_VC] at *; omega)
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
      exact bv_truncate8_ofNat_toNat (by unfold WCT_WC at hp1_lt; omega)
    have hbyte_s5_ne : ∀ a : Word, a ≠ ADDR_DIGITS + BitVec.ofNat 64 i → s5.getByte a = s.getByte a := by
      intro a hne
      have h1 : s5.getByte a = (s3.setByte (ADDR_DIGITS + BitVec.ofNat 64 i) ((s3.getReg .x30).truncate 8)).getByte a := by
        unfold MachineState.getByte; rw [hmem5]; dsimp only [s4]; rw [MachineState.getMem_setPC, haddr_sb]
      rw [h1, getByte_setByte_ne s3 _ a _ hne]
      unfold MachineState.getByte; rw [hmem3]
    have hslt_i : BitVec.slt (BitVec.ofNat 64 i + 1#64) 4#64 = decide (i + 1 < 4) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add,
          show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, bv_ofNat_slt (by omega) (by decide)]
    have hstep1 : Steps image s (4 + (8 * p.1 + 5) + 1 + 1 + 3) (4 + (8 * p.1 + 5) + 1 + 1 + 3) s5 :=
      Steps.of_eq ((((hstII.trans hstD).trans hstFA).trans hstSb).trans hstNI) (by omega) (by omega)
    cases rem_iters' with
    | zero =>
      have hnotlt : ¬ (i + 1 < 4) := by omega
      have hpc5 : s5.pc = base + BitVec.ofNat 64 (4 * 24) := by
        simp only [s5, SymState.toState_pc, wuSymNextI.res, E.eval, CmpOp.eval, BinOp.eval,
          hs4_x28, hs4_x11, hslt_i, hnotlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 21)) 0xc#64
      have hrem_lt : rem - p.1 < WCT_WC :=
        lt_wct_wc_of_dpBounded_one_pos (Nat.lt_of_le_of_lt (Nat.zero_le p.2) hp2_dp)
      refine ⟨4 + (8 * p.1 + 5) + 1 + 1 + 3, s5, rem - p.1, by omega, hstep1, hpc5,
        by rw [hregs_s5 .x6 (by decide), hx6], hs5_x7, hrem_lt, ?_, ?_, hregs_s5, hmem_s5⟩
      · intro j
        change if j.val < 1 then _ else _
        by_cases hj0 : j.val = 0
        · simp only [hj0, Nat.add_zero, show 0 < 1 by decide, ↓reduceIte]
          rw [hbyte_s5_eq]
          simp [wctUnrankRec, p, m_rem, hj0]
        · have hj1 : j.val = 1 := by omega
          simp only [hj1, show ¬ (1 < 1) by decide, ↓reduceIte]
          simp [wctUnrankRec, p, m_rem, hj0]
      · intro a ha
        exact hbyte_s5_ne a (by simpa using ha 0 (by omega))
    | succ rem_iters'' =>
      have hlt : i + 1 < 4 := by omega
      have hpc5 : s5.pc = base + BitVec.ofNat 64 (4 * 7) := by
        simp only [s5, SymState.toState_pc, wuSymNextI.res, E.eval, CmpOp.eval, BinOp.eval,
          hs4_x28, hs4_x11, hslt_i, hlt, decide_true, ↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 21)) 0xffffffffffffffc8#64
      have hcnt5 : WctCntTableValid s5 := wctCntTableValid_of_memEqOutside hcnt hmem_s5
      obtain ⟨krest, t, rem_final, hkrest, hstRest, hpct, ht6, ht7, hrem_lt, hdigs, hbytesRest, hregsRest, hmemRest⟩ :=
        ih (i + 1) (rem - p.1) p.2 s5 (by omega) (by omega) (by omega) hp2_dp hp2_u16 hpc5
          (by rw [hregs_s5 .x5 (by decide), hx5])
          (by rw [hregs_s5 .x6 (by decide), hx6])
          hs5_x7
          (by rw [hregs5 .x10 (by decide), hregs4 .x10 (by simp), hregs3 .x10 (by decide), hs2_x10])
          (by rw [hregs_s5 .x11 (by decide), hx11])
          hs5_x28 hcnt5
      refine ⟨(4 + (8 * p.1 + 5) + 1 + 1 + 3) + krest, t, rem_final, by omega,
        Steps.of_eq (hstep1.trans hstRest) (by omega) (by omega),
        hpct, ht6, ht7, hrem_lt, ?_, ?_,
        hregs_s5.trans hregsRest (fun _ h => h) (fun _ h => h),
        hmem_s5.trans hmemRest⟩
      · intro j
        change if j.val < rem_iters'' + 2 then _ else _
        by_cases hj0 : j.val = 0
        · simp only [hj0, Nat.add_zero, show 0 < rem_iters'' + 2 by omega, ↓reduceIte]
          rw [hbytesRest _ (fun k hk => digits_addr_ne (by omega) (by omega) (by omega)), hbyte_s5_eq]
          simp [wctUnrankRec, p, m_rem, hj0]
        · have hrec : wctUnrankRec (rem_iters'' + 1 + 1 + 1) rem r j =
              wctUnrankRec (rem_iters'' + 1 + 1) (rem - p.1) p.2 ⟨j.val - 1, by omega⟩ := by
            simp [wctUnrankRec, p, m_rem, hj0]
          have hsub := hdigs ⟨j.val - 1, by omega⟩
          rw [hrec]
          by_cases hjlt : j.val < rem_iters'' + 2
          · simp only [hjlt, ↓reduceIte]
            have hsublt : j.val - 1 < rem_iters'' + 1 := by omega
            simp only [hsublt, ↓reduceIte] at hsub
            rwa [show i + 1 + (j.val - 1) = i + j.val by omega] at hsub
          · simp only [hjlt, ↓reduceIte]
            have hsubge : ¬ (j.val - 1 < rem_iters'' + 1) := by omega
            simp only [hsubge, ↓reduceIte] at hsub
            exact hsub
      · intro a ha
        rw [hbytesRest a (fun j hj => by simpa [show i + (j + 1) = i + 1 + j by omega] using ha (j + 1) (by omega))]
        exact hbyte_s5_ne a (by simpa using ha 0 (by omega))

set_option maxHeartbeats 500000 in
/-- Verified relocatable RV64IM specification for `wct_unrank` (26 instructions, `≤ 290` cycles). -/
theorem wctUnrank_spec {image : Image} {base : Word}
    (hcode : CodeAt image base wctUnrankCode)
    (rank : Fin 32768)
    (s : MachineState) (hpc : s.pc = base)
    (hcnt : WctCntTableValid s)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 rank.val) :
    ∃ (k : Nat) (t : MachineState),
      k ≤ 290 ∧
      Steps image s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ i : Fin 5, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = (wctUnrank rank i).val) ∧
      RegsPreserved wctUnrankClob s t ∧
      MemEqOutside wctUnrankMem s t := by
  have hlhu_code : wctUnrankCode[14]? = some 0x000fdf83#32 := rfl
  have hsb0_code : wctUnrankCode[20]? = some 0x01ef8023#32 := rfl
  have hsb4_code : wctUnrankCode[24]? = some 0x00730223#32 := rfl
  have hret_code : wctUnrankCode[25]? = some 0x00008067#32 := rfl
  have hsubInit : CodeAt image base wuBlkInit := by simpa [wuBlkInit] using CodeAt.sub hcode 0 7 (by decide)
  have hsubIInit : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) wuBlkIInit := CodeAt.sub hcode 7 4 (by decide)
  have hsubDAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) wuBlkDAddr := CodeAt.sub hcode 11 3 (by decide)
  have hsubDBr : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) wuBlkDBr := CodeAt.sub hcode 15 1 (by decide)
  have hsubDStep : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) wuBlkDStep := CodeAt.sub hcode 16 3 (by decide)
  have hsubFoundAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) wuBlkFoundAddr := CodeAt.sub hcode 19 1 (by decide)
  have hsubNextI : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) wuBlkNextI := CodeAt.sub hcode 21 3 (by decide)
  -- 1. Init (7 steps)
  have hstInit : Steps image s 7 7 _ := symRun_reloc wuSymInit wuIndepInit hsubInit s hpc trivial
  set s1 := wuSymInit.res.st.toState s (wuSymInit.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6, .x7, .x11, .x28] s s1 := SymState.regsPreserved wuPresInit s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil wuMemNilInit s _
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 7) := by
    simp only [s1, SymState.toState_pc, wuSymInit.res, E.eval]; exact bv_reloc_pc0 base 0x1c#64
  have hcnt1 : WctCntTableValid s1 := fun m hm sum hs => by
    unfold MachineState.getHalfword; rw [hmem1]; exact hcnt m hm sum hs
  -- 2. Outer loop i = 0..3
  have hrank_dp : rank.val < dpBounded WCT_WC 5 WCT_VC := by
    rw [wctCnt_5_28]; exact lt_trans rank.isLt (by decide)
  obtain ⟨kloop, s2, rem_final, hkloop, hstLoop, hpc2, hs2_x6, hs2_x7, hrem_lt, hdigs, _, hregs2, hmem2⟩ :=
    wuI_loop hcode hsubIInit hsubDAddr hsubDBr hsubDStep hsubFoundAddr hsubNextI hlhu_code hsb0_code
      4 0 WCT_VC rank.val s1 (by omega) rfl le_rfl hrank_dp (lt_trans rank.isLt (by decide)) hpc1
      (by simp [s1, wuSymInit.res, RegFile.get, E.eval, ADDR_CNT])
      (by simp [s1, wuSymInit.res, RegFile.get, E.eval, ADDR_DIGITS])
      (by simp [s1, wuSymInit.res, RegFile.get, E.eval, WCT_VC])
      (by rw [hregs1 .x10 (by decide), hx10])
      (by simp [s1, wuSymInit.res, RegFile.get, E.eval])
      (by simp [s1, wuSymInit.res, RegFile.get, E.eval])
      hcnt1
  -- 3. sb x7, 4(x6) (1 step)
  have hfsb4 : fetch image s2 = some (.base (.SB .x6 .x7 4#12)) := by
    rw [CodeAt.fetch_at hcode 24 _ hsb4_code s2 hpc2, decode_sb_x6_x7_4]
  have haddr4 : s2.getReg .x6 + signExtend12 4#12 = ADDR_DIGITS + BitVec.ofNat 64 4 := by
    rw [hs2_x6]; rfl
  have hval4 : accessValid (s2.getReg .x6 + signExtend12 4#12) 1 = true := by
    rw [haddr4]; exact accessValid_digits_byte (by omega)
  have hstSb4 := Steps.of_sb hfsb4 hval4
  set s3 := (s2.setByte (s2.getReg .x6 + signExtend12 4#12) ((s2.getReg .x7).truncate 8)).setPC (s2.pc + 4#64)
  have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 25) := by
    change s2.pc + 4#64 = _; rw [hpc2, BitVec.add_assoc]; rfl
  -- 4. ret (1 step)
  have hstRet := Steps.of_ret hcode 25 hret_code s3 hpc3
  set t := s3.setPC (s3.getReg .x1 &&& ~~~1#64)
  have hregs12 : RegsPreserved wctUnrankClob s s2 :=
    hregs1.trans hregs2 (by decide) (by decide)
  have hregs_s3 : RegsPreserved wctUnrankClob s s3 :=
    hregs12.trans ((setByte_regsPreserved [] s2 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp))
      (fun _ h => h) (by simp)
  have hregs_t : RegsPreserved wctUnrankClob s t :=
    hregs_s3.trans (setPC_regsPreserved [] s3 _) (fun _ h => h) (by simp)
  have hmem_s3 : MemEqOutside wctUnrankMem s s3 := by
    have hm1 : MemEqOutside wctUnrankMem s s1 := fun a _ => hmem1 a
    have hm3 : MemEqOutside wctUnrankMem s2 s3 := fun a ha => by
      dsimp only [s3]; rw [MachineState.getMem_setPC, haddr4]
      exact setByte_digits_wctMem s2 (by omega) _ a ha
    exact (hm1.trans hmem2).trans hm3
  have hmem_t : MemEqOutside wctUnrankMem s t :=
    hmem_s3.trans (setPC_memEqOutside wctUnrankMem s3 _)
  refine ⟨7 + kloop + 1 + 1, t, by simp [WCT_VC] at hkloop; omega,
    Steps.of_eq (((hstInit.trans hstLoop).trans hstSb4).trans hstRet) (by omega) (by omega),
    ?_, ?_, hregs_t, hmem_t⟩
  · change s3.getReg .x1 &&& ~~~1#64 = _; rw [hregs_s3 .x1 (by decide)]
  · intro i
    have hi := hdigs i
    change (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = wctUnrankRec 5 WCT_VC rank.val i
    have ht_byte : t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val) =
        (s2.setByte (ADDR_DIGITS + BitVec.ofNat 64 4) ((s2.getReg .x7).truncate 8)).getByte
          (ADDR_DIGITS + BitVec.ofNat 64 i.val) := by
      unfold MachineState.getByte; dsimp only [t, s3]
      rw [MachineState.getMem_setPC, MachineState.getMem_setPC, haddr4]
    rw [ht_byte]
    by_cases hlt4 : i.val < 4
    · rw [getByte_setByte_ne _ _ _ _ (digits_addr_ne (by omega) (by omega) (by omega))]
      simpa [hlt4] using hi
    · have hi4 : i.val = 4 := by omega
      rw [hi4, getByte_setByte_eq, hs2_x7, bv_truncate8_ofNat_toNat (by unfold WCT_WC at hrem_lt; omega)]
      simpa [hlt4] using hi

/-! ============================================================================
    SECTION 2: Verified Spec for `decode_wots`
    ============================================================================ -/

/-- Exact set of registers clobbered by `decode_wots`. -/
def decodeWotsClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30, .x31]

/-- Memory range touched by `decode_wots`: `DIGITS[0..20)` inside `[0x1300, 0x1318)`. -/
def decodeWotsMem : List (Nat × Nat) := [(0x1300, 0x1318)]

private def dwBlkTop : List (BitVec 32) := (decodeWotsCode.drop 0).take 8
private def dwBlkInit : List (BitVec 32) := (decodeWotsCode.drop 8).take 5
private def dwBlkLoopA : List (BitVec 32) := (decodeWotsCode.drop 13).take 3
private def dwBlkLoopB : List (BitVec 32) := (decodeWotsCode.drop 17).take 3
private def dwBlkLoopC : List (BitVec 32) := (decodeWotsCode.drop 21).take 3
private def dwBlkCheck : List (BitVec 32) := (decodeWotsCode.drop 24).take 2
private def dwBlkOk : List (BitVec 32) := (decodeWotsCode.drop 26).take 1
private def dwBlkFail : List (BitVec 32) := (decodeWotsCode.drop 28).take 1

shrincs_block dwSymTop := symRun {} dwBlkTop 0x1000#64 10
shrincs_block dwSymInit := symRun {} dwBlkInit 0x1000#64 8
shrincs_block dwSymLoopA := symRun {} dwBlkLoopA 0x1000#64 8
shrincs_block dwSymLoopB := symRun {} dwBlkLoopB 0x1000#64 8
shrincs_block dwSymLoopC := symRun {} dwBlkLoopC 0x1000#64 8
shrincs_block dwSymCheck := symRun {} dwBlkCheck 0x1000#64 4
shrincs_block dwSymOk := symRun {} dwBlkOk 0x1000#64 4
shrincs_block dwSymFail := symRun {} dwBlkFail 0x1000#64 4

private theorem dwIndepTop : allPcIndep dwBlkTop = true := rfl
private theorem dwIndepInit : allPcIndep dwBlkInit = true := rfl
private theorem dwIndepLoopA : allPcIndep dwBlkLoopA = true := rfl
private theorem dwIndepLoopB : allPcIndep dwBlkLoopB = true := rfl
private theorem dwIndepLoopC : allPcIndep dwBlkLoopC = true := rfl
private theorem dwIndepCheck : allPcIndep dwBlkCheck = true := rfl
private theorem dwIndepOk : allPcIndep dwBlkOk = true := rfl
private theorem dwIndepFail : allPcIndep dwBlkFail = true := rfl

private theorem dwPresTop : regFilePreserved [.x5, .x6, .x7, .x28, .x29] dwSymTop.res.st.regs = true := rfl
private theorem dwPresInit : regFilePreserved [.x5, .x28, .x29, .x30] dwSymInit.res.st.regs = true := rfl
private theorem dwPresLoopA : regFilePreserved [.x11, .x28, .x31] dwSymLoopA.res.st.regs = true := rfl
private theorem dwPresLoopB : regFilePreserved [.x6, .x28, .x31] dwSymLoopB.res.st.regs = true := rfl
private theorem dwPresLoopC : regFilePreserved [.x7, .x29] dwSymLoopC.res.st.regs = true := rfl
private theorem dwPresCheck : regFilePreserved [.x30] dwSymCheck.res.st.regs = true := rfl
private theorem dwPresOk : regFilePreserved [.x10] dwSymOk.res.st.regs = true := rfl
private theorem dwPresFail : regFilePreserved [.x10] dwSymFail.res.st.regs = true := rfl

private theorem dwMemNilTop : dwSymTop.res.st.mem = [] := rfl
private theorem dwMemNilInit : dwSymInit.res.st.mem = [] := rfl
private theorem dwMemNilLoopA : dwSymLoopA.res.st.mem = [] := rfl
private theorem dwMemNilLoopB : dwSymLoopB.res.st.mem = [] := rfl
private theorem dwMemNilLoopC : dwSymLoopC.res.st.mem = [] := rfl
private theorem dwMemNilCheck : dwSymCheck.res.st.mem = [] := rfl
private theorem dwMemNilOk : dwSymOk.res.st.mem = [] := rfl
private theorem dwMemNilFail : dwSymFail.res.st.mem = [] := rfl

private theorem decode_sb_x11_x31_0 : decodeInstruction 0x01f58023#32 = some (.base (.SB .x11 .x31 0#12)) := rfl
private theorem decode_sb_x11_x31_10 : decodeInstruction 0x01f58523#32 = some (.base (.SB .x11 .x31 10#12)) := rfl

private theorem setByte_digits_wotsMem (s : MachineState) {n : Nat} (hn : n < 20) (b : BitVec 8) :
    MemEqOutside decodeWotsMem s (s.setByte (ADDR_DIGITS + BitVec.ofNat 64 n) b) := by
  apply setByte_memEqOutside
  intro addr haddr heq
  have h1 := haddr (0x1300, 0x1318) (by simp [decodeWotsMem])
  rw [heq, alignToDword_toNat, show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

private theorem wotsSum_extractWotsDigit (ans : BitVec 256) :
    wotsSum (extractWotsDigit ans) =
      ∑ j ∈ Finset.range 10,
        (((ans.extractLsb' 0 64).toNat / 2 ^ (6 * j)) % 64 +
         ((ans.extractLsb' 64 64).toNat / 2 ^ (6 * j)) % 64) := by
  unfold wotsSum
  have h1 : (∑ i : Fin 20, (extractWotsDigit ans i).val) =
      ∑ i : Fin 20, if h : i.val < 20 then (extractWotsDigit ans ⟨i.val, h⟩).val else 0 :=
    Finset.sum_congr rfl fun i _ => by simp
  have hrange : Finset.range 20 = Finset.range (10 + 10) := rfl
  rw [h1, Fin.sum_univ_eq_sum_range (fun i => if h : i < 20 then (extractWotsDigit ans ⟨i, h⟩).val else 0) 20,
      hrange, Finset.sum_range_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j hj
  have hj10 : j < 10 := Finset.mem_range.mp hj
  simp [extractWotsDigit, hj10, show j < 20 by omega, show 10 + j < 20 by omega,
    show ¬ (10 + j < 10) by omega]

private theorem wotsSum_lt (v : WotsDigits) : wotsSum v < 2 ^ 64 := by
  have hle : wotsSum v ≤ ∑ _i : Fin 20, 63 :=
    Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (v i).isLt
  have h20 : (∑ _i : Fin 20, 63) = 20 * 63 := by simp
  omega

private theorem dw_iter_spec {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode)
    (hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) dwBlkLoopA)
    (hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) dwBlkLoopB)
    (hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) dwBlkLoopC)
    (hsb0_code : decodeWotsCode[16]? = some 0x01f58023#32)
    (hsb10_code : decodeWotsCode[20]? = some 0x01f58523#32)
    (w0 w1 : Word) (i acc : Nat) (hi : i < 10)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 13))
    (hx5 : s.getReg .x5 = ADDR_DIGITS)
    (hx6 : s.getReg .x6 = w0 >>> (6 * i))
    (hx7 : s.getReg .x7 = w1 >>> (6 * i))
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 acc)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 i)
    (hx30 : s.getReg .x30 = 10#64) :
    let d0 := (w0.toNat / 2 ^ (6 * i)) % 64
    let d1 := (w1.toNat / 2 ^ (6 * i)) % 64
    ∃ t : MachineState,
      Steps image s 11 11 t ∧
      t.pc = (if i + 1 < 10 then base + BitVec.ofNat 64 (4 * 13) else base + BitVec.ofNat 64 (4 * 24)) ∧
      t.getReg .x6 = w0 >>> (6 * (i + 1)) ∧
      t.getReg .x7 = w1 >>> (6 * (i + 1)) ∧
      t.getReg .x28 = BitVec.ofNat 64 (acc + (d0 + d1)) ∧
      t.getReg .x29 = BitVec.ofNat 64 (i + 1) ∧
      (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = d0 ∧
      (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (10 + i))).toNat = d1 ∧
      (∀ a : Word, a ≠ ADDR_DIGITS + BitVec.ofNat 64 i →
        a ≠ ADDR_DIGITS + BitVec.ofNat 64 (10 + i) → t.getByte a = s.getByte a) ∧
      RegsPreserved [.x6, .x7, .x11, .x28, .x29, .x31] s t ∧
      MemEqOutside decodeWotsMem s t := by
  have hsh6 : (6#64 : Word).toNat % 64 = 6 := rfl
  set d0 := (w0.toNat / 2 ^ (6 * i)) % 64
  set d1 := (w1.toNat / 2 ^ (6 * i)) % 64
  have hd0_bv : (w0 >>> (6 * i) &&& 63#64) = BitVec.ofNat 64 d0 := by
    rw [bv_and_63_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hd1_bv : (w1 >>> (6 * i) &&& 63#64) = BitVec.ofNat 64 d1 := by
    rw [bv_and_63_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  -- 1. dwBlkLoopA (3 steps)
  have hstA : Steps image s 3 3 _ := symRun_reloc dwSymLoopA dwIndepLoopA hsubA s hpc trivial
  set s1 := dwSymLoopA.res.st.toState s
    (dwSymLoopA.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 13) - 0x1000#64))
  have hregs1 : RegsPreserved [.x11, .x28, .x31] s s1 := SymState.regsPreserved dwPresLoopA s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwMemNilLoopA s _
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 16) := by
    simp only [s1, SymState.toState_pc, dwSymLoopA.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 13)) 0xc#64
  have hs1_x11 : s1.getReg .x11 = ADDR_DIGITS + BitVec.ofNat 64 i := by
    simp only [s1, SymState.toState_getReg, dwSymLoopA.res, RegFile.get, E.eval, BinOp.eval, hx5, hx29]
  have hs1_x28 : s1.getReg .x28 = BitVec.ofNat 64 (acc + d0) := by
    simp only [s1, SymState.toState_getReg, dwSymLoopA.res, RegFile.get, E.eval, BinOp.eval,
      hx6, hx28, hd0_bv, bv_ofNat_add]
  have hs1_x31 : s1.getReg .x31 = BitVec.ofNat 64 d0 := by
    simp only [s1, SymState.toState_getReg, dwSymLoopA.res, RegFile.get, E.eval, BinOp.eval, hx6, hd0_bv]
  -- 2. sb x31, 0(x11) (1 step)
  have hfsb0 : fetch image s1 = some (.base (.SB .x11 .x31 0#12)) := by
    rw [CodeAt.fetch_at hcode 16 _ hsb0_code s1 hpc1, decode_sb_x11_x31_0]
  have haddr0 : s1.getReg .x11 + signExtend12 0#12 = ADDR_DIGITS + BitVec.ofNat 64 i := by
    rw [hs1_x11]; simp [signExtend12]
  have hval0 : accessValid (s1.getReg .x11 + signExtend12 0#12) 1 = true := by
    rw [haddr0]; exact accessValid_digits_byte (by omega)
  have hstSb0 := Steps.of_sb hfsb0 hval0
  set s2 := (s1.setByte (s1.getReg .x11 + signExtend12 0#12) ((s1.getReg .x31).truncate 8)).setPC (s1.pc + 4#64)
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 17) := by
    change s1.pc + 4#64 = _; rw [hpc1, BitVec.add_assoc]; rfl
  have hregs2 : RegsPreserved [] s1 s2 :=
    (setByte_regsPreserved [] s1 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (fun _ h => h)
  -- 3. dwBlkLoopB (3 steps)
  have hstB : Steps image s2 3 3 _ := symRun_reloc dwSymLoopB dwIndepLoopB hsubB s2 hpc2 trivial
  set s3 := dwSymLoopB.res.st.toState s2
    (dwSymLoopB.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
  have hregs3 : RegsPreserved [.x6, .x28, .x31] s2 s3 := SymState.regsPreserved dwPresLoopB s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil dwMemNilLoopB s2 _
  have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 20) := by
    simp only [s3, SymState.toState_pc, dwSymLoopB.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 17)) 0xc#64
  have hs2_x6 : s2.getReg .x6 = w0 >>> (6 * i) := by rw [hregs2 .x6 (by simp), hregs1 .x6 (by decide), hx6]
  have hs2_x7 : s2.getReg .x7 = w1 >>> (6 * i) := by rw [hregs2 .x7 (by simp), hregs1 .x7 (by decide), hx7]
  have hs2_x11 : s2.getReg .x11 = ADDR_DIGITS + BitVec.ofNat 64 i := by rw [hregs2 .x11 (by simp), hs1_x11]
  have hs2_x28 : s2.getReg .x28 = BitVec.ofNat 64 (acc + d0) := by rw [hregs2 .x28 (by simp), hs1_x28]
  have hs3_x6 : s3.getReg .x6 = w0 >>> (6 * (i + 1)) := by
    simp only [s3, SymState.toState_getReg, dwSymLoopB.res, RegFile.get, E.eval, BinOp.eval,
      hs2_x6, hsh6, bv_ushiftRight_add]
    exact congrArg (w0 >>> ·) (by omega)
  have hs3_x28 : s3.getReg .x28 = BitVec.ofNat 64 (acc + (d0 + d1)) := by
    simp only [s3, SymState.toState_getReg, dwSymLoopB.res, RegFile.get, E.eval, BinOp.eval,
      hs2_x7, hs2_x28, hd1_bv, bv_ofNat_add]
    congr 1; omega
  have hs3_x31 : s3.getReg .x31 = BitVec.ofNat 64 d1 := by
    simp only [s3, SymState.toState_getReg, dwSymLoopB.res, RegFile.get, E.eval, BinOp.eval, hs2_x7, hd1_bv]
  have hs3_x11 : s3.getReg .x11 = ADDR_DIGITS + BitVec.ofNat 64 i := by rw [hregs3 .x11 (by decide), hs2_x11]
  -- 4. sb x31, 10(x11) (1 step)
  have hfsb10 : fetch image s3 = some (.base (.SB .x11 .x31 10#12)) := by
    rw [CodeAt.fetch_at hcode 20 _ hsb10_code s3 hpc3, decode_sb_x11_x31_10]
  have haddr10 : s3.getReg .x11 + signExtend12 10#12 = ADDR_DIGITS + BitVec.ofNat 64 (10 + i) := by
    rw [hs3_x11, show signExtend12 10#12 = BitVec.ofNat 64 10 by rfl, BitVec.add_assoc, bv_ofNat_add]
    congr 2; omega
  have hval10 : accessValid (s3.getReg .x11 + signExtend12 10#12) 1 = true := by
    rw [haddr10]; exact accessValid_digits_byte (by omega)
  have hstSb10 := Steps.of_sb hfsb10 hval10
  set s4 := (s3.setByte (s3.getReg .x11 + signExtend12 10#12) ((s3.getReg .x31).truncate 8)).setPC (s3.pc + 4#64)
  have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 21) := by
    change s3.pc + 4#64 = _; rw [hpc3, BitVec.add_assoc]; rfl
  have hregs4 : RegsPreserved [] s3 s4 :=
    (setByte_regsPreserved [] s3 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (fun _ h => h)
  -- 5. dwBlkLoopC (3 steps)
  have hstC : Steps image s4 3 3 _ := symRun_reloc dwSymLoopC dwIndepLoopC hsubC s4 hpc4 trivial
  set s5 := dwSymLoopC.res.st.toState s4
    (dwSymLoopC.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 21) - 0x1000#64))
  have hregs5 : RegsPreserved [.x7, .x29] s4 s5 := SymState.regsPreserved dwPresLoopC s4 _
  have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil dwMemNilLoopC s4 _
  have hregs_s4 : RegsPreserved [.x6, .x11, .x28, .x31] s s4 :=
    ((hregs1.trans hregs2 (by decide) (by simp)).trans hregs3 (fun _ h => h) (by decide)).trans
      hregs4 (fun _ h => h) (by simp)
  have hregs_s5 : RegsPreserved [.x6, .x7, .x11, .x28, .x29, .x31] s s5 :=
    hregs_s4.trans hregs5 (by decide) (by decide)
  have hs4_x7 : s4.getReg .x7 = w1 >>> (6 * i) := by rw [hregs_s4 .x7 (by decide), hx7]
  have hs4_x29 : s4.getReg .x29 = BitVec.ofNat 64 i := by rw [hregs_s4 .x29 (by decide), hx29]
  have hs4_x30 : s4.getReg .x30 = 10#64 := by rw [hregs_s4 .x30 (by decide), hx30]
  have hslt10 : BitVec.slt (BitVec.ofNat 64 i + 1#64) 10#64 = decide (i + 1 < 10) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add,
        show (10#64 : Word) = BitVec.ofNat 64 10 by rfl, bv_ofNat_slt (by omega) (by decide)]
  have hpc5 : s5.pc = (if i + 1 < 10 then base + BitVec.ofNat 64 (4 * 13) else base + BitVec.ofNat 64 (4 * 24)) := by
    simp only [s5, SymState.toState_pc, dwSymLoopC.res, E.eval, CmpOp.eval, BinOp.eval,
      hs4_x29, hs4_x30, hslt10]
    by_cases hlt : i + 1 < 10
    · simp only [hlt, decide_true, ↓reduceIte]
      simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 21)) 0xffffffffffffffe0#64
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 21)) 0xc#64
  have hgetByte5 : ∀ a, s5.getByte a =
      ((s1.setByte (ADDR_DIGITS + BitVec.ofNat 64 i) ((BitVec.ofNat 64 d0).truncate 8)).setByte
        (ADDR_DIGITS + BitVec.ofNat 64 (10 + i)) ((BitVec.ofNat 64 d1).truncate 8)).getByte a := by
    intro a
    unfold MachineState.getByte
    rw [hmem5]; dsimp only [s4]
    rw [MachineState.getMem_setPC, haddr10, hs3_x31]
    simp only [MachineState.setByte]
    by_cases hal : alignToDword a = alignToDword (ADDR_DIGITS + BitVec.ofNat 64 (10 + i))
    · rw [hal, MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq, hmem3]
      dsimp only [s2]; rw [MachineState.getMem_setPC, haddr0, hs1_x31]; rfl
    · rw [MachineState.getMem_setMem_ne hal, MachineState.getMem_setMem_ne hal, hmem3]
      dsimp only [s2]; rw [MachineState.getMem_setPC, haddr0, hs1_x31]; rfl
  have hmem_s5 : MemEqOutside decodeWotsMem s s5 := fun a ha => by
    rw [hmem5 a]; dsimp only [s4]; rw [MachineState.getMem_setPC, haddr10]
    rw [setByte_digits_wotsMem s3 (by omega) _ a ha, hmem3 a]
    dsimp only [s2]; rw [MachineState.getMem_setPC, haddr0]
    rw [setByte_digits_wotsMem s1 (by omega) _ a ha, hmem1 a]
  refine ⟨s5, Steps.of_eq ((((hstA.trans hstSb0).trans hstB).trans hstSb10).trans hstC) rfl rfl,
    hpc5,
    by rw [hregs5 .x6 (by decide), hregs4 .x6 (by simp), hs3_x6],
    by simp only [s5, SymState.toState_getReg, dwSymLoopC.res, RegFile.get, E.eval, BinOp.eval,
         hs4_x7, hsh6, bv_ushiftRight_add]; exact congrArg (w1 >>> ·) (by omega),
    by rw [hregs5 .x28 (by decide), hregs4 .x28 (by simp), hs3_x28],
    by simp only [s5, SymState.toState_getReg, dwSymLoopC.res, RegFile.get, E.eval, BinOp.eval,
         hs4_x29, bv_ofNat_add],
    ?_, ?_, ?_, hregs_s5, hmem_s5⟩
  · rw [hgetByte5, getByte_setByte_ne _ _ _ _ (digits_addr_ne (by omega) (by omega) (by omega)),
        getByte_setByte_eq]
    exact bv_truncate8_ofNat_toNat (lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  · rw [hgetByte5, getByte_setByte_eq]
    exact bv_truncate8_ofNat_toNat (lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  · intro a hne0 hne10
    rw [hgetByte5, getByte_setByte_ne _ _ _ _ hne10, getByte_setByte_ne _ _ _ _ hne0]
    unfold MachineState.getByte; rw [hmem1]

private theorem dw_loop {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode)
    (hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) dwBlkLoopA)
    (hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) dwBlkLoopB)
    (hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) dwBlkLoopC)
    (hsb0_code : decodeWotsCode[16]? = some 0x01f58023#32)
    (hsb10_code : decodeWotsCode[20]? = some 0x01f58523#32)
    (w0 w1 : Word) :
    ∀ (rem i acc : Nat) (s : MachineState),
      1 ≤ rem → i + rem = 10 →
      s.pc = base + BitVec.ofNat 64 (4 * 13) →
      s.getReg .x5 = ADDR_DIGITS →
      s.getReg .x6 = w0 >>> (6 * i) →
      s.getReg .x7 = w1 >>> (6 * i) →
      s.getReg .x28 = BitVec.ofNat 64 acc →
      s.getReg .x29 = BitVec.ofNat 64 i →
      s.getReg .x30 = 10#64 →
      ∃ t : MachineState,
        Steps image s (11 * rem) (11 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 24) ∧
        t.getReg .x28 = BitVec.ofNat 64 (acc + ∑ k ∈ Finset.range rem,
          ((w0.toNat / 2 ^ (6 * (i + k))) % 64 + (w1.toNat / 2 ^ (6 * (i + k))) % 64)) ∧
        (∀ k < rem,
          (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (i + k))).toNat = (w0.toNat / 2 ^ (6 * (i + k))) % 64 ∧
          (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (10 + (i + k)))).toNat = (w1.toNat / 2 ^ (6 * (i + k))) % 64) ∧
        (∀ a : Word, (∀ k < rem, a ≠ ADDR_DIGITS + BitVec.ofNat 64 (i + k) ∧
          a ≠ ADDR_DIGITS + BitVec.ofNat 64 (10 + (i + k))) → t.getByte a = s.getByte a) ∧
        RegsPreserved [.x6, .x7, .x11, .x28, .x29, .x31] s t ∧
        MemEqOutside decodeWotsMem s t := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro i acc s _ hir hpc hx5 hx6 hx7 hx28 hx29 hx30
    obtain ⟨s1, hst1, hpc1, hs1_6, hs1_7, hs1_28, hs1_29, hb0, hb10, hbne, hregs1, hmem1⟩ :=
      dw_iter_spec hcode hsubA hsubB hsubC hsb0_code hsb10_code w0 w1 i acc (by omega)
        s hpc hx5 hx6 hx7 hx28 hx29 hx30
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero]
    cases rem' with
    | zero =>
      have hnotlt : ¬ (i + 1 < 10) := by omega
      simp only [hnotlt, ↓reduceIte] at hpc1
      refine ⟨s1, Steps.of_eq hst1 (by omega) (by omega), hpc1,
        by simpa using hs1_28,
        fun k hk => by have hk0 : k = 0 := (by omega); subst hk0; simpa using ⟨hb0, hb10⟩,
        fun a ha => hbne a (by simpa using (ha 0 (by omega)).1) (by simpa using (ha 0 (by omega)).2),
        hregs1, hmem1⟩
    | succ rem'' =>
      have hlt : i + 1 < 10 := by omega
      simp only [hlt, ↓reduceIte] at hpc1
      set d0 := (w0.toNat / 2 ^ (6 * i)) % 64
      set d1 := (w1.toNat / 2 ^ (6 * i)) % 64
      obtain ⟨t, hstRest, hpct, ht28, hdigsRest, hbytesRest, hregsRest, hmemRest⟩ :=
        ih (i + 1) (acc + (d0 + d1)) s1 (by omega) (by omega) hpc1
          (by rw [hregs1 .x5 (by decide), hx5]) hs1_6 hs1_7 hs1_28 hs1_29
          (by rw [hregs1 .x30 (by decide), hx30])
      refine ⟨t, Steps.of_eq (hst1.trans hstRest) (by omega) (by omega), hpct, ?_, ?_, ?_,
        hregs1.trans hregsRest (fun _ h => h) (fun _ h => h), hmem1.trans hmemRest⟩
      · rw [ht28]; congr 1
        have hshift : (∑ k ∈ Finset.range (rem'' + 1),
              ((w0.toNat / 2 ^ (6 * (i + (k + 1)))) % 64 + (w1.toNat / 2 ^ (6 * (i + (k + 1)))) % 64)) =
            ∑ k ∈ Finset.range (rem'' + 1),
              ((w0.toNat / 2 ^ (6 * (i + 1 + k))) % 64 + (w1.toNat / 2 ^ (6 * (i + 1 + k))) % 64) := by
          apply Finset.sum_congr rfl; intro k _; rw [show i + (k + 1) = i + 1 + k by omega]
        rw [hshift]; omega
      · intro k hk
        cases k with
        | zero =>
          simp only [Nat.add_zero]
          have hkeep0 : t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = s1.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) :=
            hbytesRest _ fun k' hk' =>
              ⟨digits_addr_ne (by omega) (by omega) (by omega),
               digits_addr_ne (by omega) (by omega) (by omega)⟩
          have hkeep10 : t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (10 + i)) = s1.getByte (ADDR_DIGITS + BitVec.ofNat 64 (10 + i)) :=
            hbytesRest _ fun k' hk' =>
              ⟨digits_addr_ne (by omega) (by omega) (by omega),
               digits_addr_ne (by omega) (by omega) (by omega)⟩
          rw [hkeep0, hkeep10]; exact ⟨hb0, hb10⟩
        | succ k' =>
          have hsub := hdigsRest k' (by omega)
          rwa [show i + 1 + k' = i + (k' + 1) by omega] at hsub
      · intro a ha
        rw [hbytesRest a fun k hk => by
          simpa [show i + (k + 1) = i + 1 + k by omega] using ha (k + 1) (by omega)]
        exact hbne a (by simpa using (ha 0 (by omega)).1) (by simpa using (ha 0 (by omega)).2)

/-- Verified relocatable RV64IM specification for `decode_wots` (30 instructions, `≤ 130` cycles). -/
theorem decodeWots_spec {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode)
    (ans : BitVec 256)
    (s : MachineState) (hpc : s.pc = base)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64) :
    ∃ (k : Nat) (t : MachineState),
      k ≤ 130 ∧
      Steps image s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (match decodeWots ans with
       | some v => t.getReg .x10 = 1#64 ∧
           ∀ i : Fin 20, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = (v i).val
       | none => t.getReg .x10 = 0#64) ∧
      RegsPreserved decodeWotsClob s t ∧
      MemEqOutside decodeWotsMem s t := by
  have hsb0_code : decodeWotsCode[16]? = some 0x01f58023#32 := rfl
  have hsb10_code : decodeWotsCode[20]? = some 0x01f58523#32 := rfl
  have hretOk_code : decodeWotsCode[27]? = some 0x00008067#32 := rfl
  have hretFail_code : decodeWotsCode[29]? = some 0x00008067#32 := rfl
  have hsubTop : CodeAt image base dwBlkTop := by simpa [dwBlkTop] using CodeAt.sub hcode 0 8 (by decide)
  have hsubInit : CodeAt image (base + BitVec.ofNat 64 (4 * 8)) dwBlkInit := CodeAt.sub hcode 8 5 (by decide)
  have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) dwBlkLoopA := CodeAt.sub hcode 13 3 (by decide)
  have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) dwBlkLoopB := CodeAt.sub hcode 17 3 (by decide)
  have hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) dwBlkLoopC := CodeAt.sub hcode 21 3 (by decide)
  have hsubCheck : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) dwBlkCheck := CodeAt.sub hcode 24 2 (by decide)
  have hsubOk : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) dwBlkOk := CodeAt.sub hcode 26 1 (by decide)
  have hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) dwBlkFail := CodeAt.sub hcode 28 1 (by decide)
  set w0 := ans.extractLsb' 0 64
  set w1 := ans.extractLsb' 64 64
  have hsh60 : (60#64 : Word).toNat % 64 = 60 := rfl
  -- 1. dwBlkTop (8 steps): load w0, w1 and check top 4 bits
  have hoblTop : dwSymTop.res.obligs s := by
    simp [Result.obligs, dwSymTop.res, Oblig.all]
  have hstTop : Steps image s 8 8 _ := symRun_reloc dwSymTop dwIndepTop hsubTop s hpc hoblTop
  set s1 := dwSymTop.res.st.toState s (dwSymTop.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6, .x7, .x28, .x29] s s1 := SymState.regsPreserved dwPresTop s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwMemNilTop s _
  have htop_iff : ((w0 >>> 60) ||| (w1 >>> 60)) = 0#64 ↔ w0.toNat / 2 ^ 60 = 0 ∧ w1.toNat / 2 ^ 60 = 0 := by
    rw [bv_or_eq_zero_iff, bv_ushiftRight_eq_zero_iff, bv_ushiftRight_eq_zero_iff]
  have hm0' : s.getMem 0x1200#64 = w0 := hm0
  have hm1' : s.getMem 0x1208#64 = w1 := hm1
  by_cases htop : w0.toNat / 2 ^ 60 = 0 ∧ w1.toNat / 2 ^ 60 = 0
  · -- Top 4 bits are zero -> proceed to digit extraction loop
    have hor0 : ((w0 >>> 60) ||| (w1 >>> 60)) = 0#64 := htop_iff.mpr htop
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 8) := by
      simp only [s1, SymState.toState_pc, dwSymTop.res, E.eval, CmpOp.eval, BinOp.eval,
        hm0', hm1', hsh60, hor0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc0 base 0x20#64
    have hs1_x6 : s1.getReg .x6 = w0 := by
      simp [s1, dwSymTop.res, RegFile.get, E.eval, hm0']
    have hs1_x7 : s1.getReg .x7 = w1 := by
      simp [s1, dwSymTop.res, RegFile.get, E.eval, hm1']
    -- 2. dwBlkInit (5 steps)
    have hstInit : Steps image s1 5 5 _ := symRun_reloc dwSymInit dwIndepInit hsubInit s1 hpc1 trivial
    set s2 := dwSymInit.res.st.toState s1
      (dwSymInit.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 8) - 0x1000#64))
    have hregs2 : RegsPreserved [.x5, .x28, .x29, .x30] s1 s2 := SymState.regsPreserved dwPresInit s1 _
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil dwMemNilInit s1 _ a).trans (hmem1 a)
    have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 13) := by
      simp only [s2, SymState.toState_pc, dwSymInit.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 8)) 0x14#64
    -- 3. dw_loop (110 steps)
    obtain ⟨s3, hstLoop, hpc3, hs3_x28, hdigs, _, hregs3, hmem3⟩ :=
      dw_loop hcode hsubA hsubB hsubC hsb0_code hsb10_code w0 w1 10 0 0 s2 (by omega) rfl hpc2
        (by simp [s2, dwSymInit.res, RegFile.get, E.eval, ADDR_DIGITS])
        (by rw [hregs2 .x6 (by decide), hs1_x6]; simp)
        (by rw [hregs2 .x7 (by decide), hs1_x7]; simp)
        (by simp [s2, dwSymInit.res, RegFile.get, E.eval])
        (by simp [s2, dwSymInit.res, RegFile.get, E.eval])
        (by simp [s2, dwSymInit.res, RegFile.get, E.eval])
    have hsum_eq : s3.getReg .x28 = BitVec.ofNat 64 (wotsSum (extractWotsDigit ans)) := by
      rw [hs3_x28, wotsSum_extractWotsDigit]
      simp [w0, w1]
    -- 4. dwBlkCheck (2 steps)
    have hstChk : Steps image s3 2 2 _ := symRun_reloc dwSymCheck dwIndepCheck hsubCheck s3 hpc3 trivial
    set s4 := dwSymCheck.res.st.toState s3
      (dwSymCheck.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 24) - 0x1000#64))
    have hregs4 : RegsPreserved [.x30] s3 s4 := SymState.regsPreserved dwPresCheck s3 _
    have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil dwMemNilCheck s3 _
    have hregs_s4 : RegsPreserved decodeWotsClob s s4 :=
      ((hregs1.trans hregs2 (by decide) (by decide)).trans hregs3 (fun _ h => h) (by decide)).trans
        hregs4 (fun _ h => h) (by decide)
    have hmem_s4 : MemEqOutside decodeWotsMem s s4 :=
      MemEqOutside.trans (fun a _ => hmem2 a) (hmem3.trans (fun a _ => hmem4 a))
    by_cases hsum : wotsSum (extractWotsDigit ans) = HT_V
    · -- Valid WOTS+C digest!
      have hdec : decodeWots ans = some (extractWotsDigit ans) := by
        unfold decodeWots; dsimp only; rw [if_pos htop, if_pos hsum]
      have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 26) := by
        simp only [s4, SymState.toState_pc, dwSymCheck.res, E.eval, CmpOp.eval,
          hsum_eq, hsum, show BitVec.ofNat 64 HT_V = 0x209#64 by rfl,
          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 24)) 8#64
      have hstOk : Steps image s4 1 1 _ := symRun_reloc dwSymOk dwIndepOk hsubOk s4 hpc4 trivial
      set s5 := dwSymOk.res.st.toState s4
        (dwSymOk.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 26) - 0x1000#64))
      have hregs5 : RegsPreserved [.x10] s4 s5 := SymState.regsPreserved dwPresOk s4 _
      have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil dwMemNilOk s4 _
      have hpc5 : s5.pc = base + BitVec.ofNat 64 (4 * 27) := by
        simp only [s5, SymState.toState_pc, dwSymOk.res, E.eval]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) 4#64
      have hstRet := Steps.of_ret hcode 27 hretOk_code s5 hpc5
      set t := s5.setPC (s5.getReg .x1 &&& ~~~1#64)
      have hregs_s5 : RegsPreserved decodeWotsClob s s5 := hregs_s4.trans hregs5 (fun _ h => h) (by decide)
      refine ⟨8 + 5 + 11 * 10 + 2 + 1 + 1, t, by omega,
        Steps.of_eq (((((hstTop.trans hstInit).trans hstLoop).trans hstChk).trans hstOk).trans hstRet)
          (by omega) (by omega),
        ?_, ?_,
        hregs_s5.trans (setPC_regsPreserved [] s5 _) (fun _ h => h) (by simp),
        (hmem_s4.trans (fun a _ => hmem5 a)).trans (setPC_memEqOutside decodeWotsMem s5 _)⟩
      · change s5.getReg .x1 &&& ~~~1#64 = _; rw [hregs_s5 .x1 (by decide)]
      · rw [hdec]; dsimp only
        refine ⟨by dsimp only [t]; rw [MachineState.getReg_setPC]; simp [s5, dwSymOk.res, RegFile.get, E.eval], ?_⟩
        intro i
        have ht_byte : t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val) =
            s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val) := by
          unfold MachineState.getByte; dsimp only [t]
          rw [MachineState.getMem_setPC, hmem5, hmem4]
        rw [ht_byte]
        unfold extractWotsDigit
        by_cases hi10 : i.val < 10
        · simp only [hi10, ↓reduceDIte]
          simpa [w0] using (hdigs i.val hi10).1
        · simp only [hi10, ↓reduceDIte]
          have hsub := (hdigs (i.val - 10) (by omega)).2
          rw [Nat.zero_add, show 10 + (i.val - 10) = i.val by omega] at hsub
          simpa [w1] using hsub
    · -- Sum mismatch -> fail
      have hdec : decodeWots ans = none := by
        unfold decodeWots; dsimp only; rw [if_pos htop, if_neg hsum]
      have hne_bv : BitVec.ofNat 64 (wotsSum (extractWotsDigit ans)) ≠ 0x209#64 := by
        intro h; apply hsum
        have h1 := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (wotsSum_lt _)] at h1
        exact h1
      have hbne : (BitVec.ofNat 64 (wotsSum (extractWotsDigit ans)) != 0x209#64) = true :=
        bne_iff_ne.mpr hne_bv
      have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 28) := by
        simp only [s4, SymState.toState_pc, dwSymCheck.res, E.eval, CmpOp.eval,
          hsum_eq, hbne, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 24)) 0x10#64
      have hstFail : Steps image s4 1 1 _ := symRun_reloc dwSymFail dwIndepFail hsubFail s4 hpc4 trivial
      set s5 := dwSymFail.res.st.toState s4
        (dwSymFail.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 28) - 0x1000#64))
      have hregs5 : RegsPreserved [.x10] s4 s5 := SymState.regsPreserved dwPresFail s4 _
      have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil dwMemNilFail s4 _
      have hpc5 : s5.pc = base + BitVec.ofNat 64 (4 * 29) := by
        simp only [s5, SymState.toState_pc, dwSymFail.res, E.eval]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 28)) 4#64
      have hstRet := Steps.of_ret hcode 29 hretFail_code s5 hpc5
      set t := s5.setPC (s5.getReg .x1 &&& ~~~1#64)
      have hregs_s5 : RegsPreserved decodeWotsClob s s5 := hregs_s4.trans hregs5 (fun _ h => h) (by decide)
      refine ⟨8 + 5 + 11 * 10 + 2 + 1 + 1, t, by omega,
        Steps.of_eq (((((hstTop.trans hstInit).trans hstLoop).trans hstChk).trans hstFail).trans hstRet)
          (by omega) (by omega),
        ?_, ?_,
        hregs_s5.trans (setPC_regsPreserved [] s5 _) (fun _ h => h) (by simp),
        (hmem_s4.trans (fun a _ => hmem5 a)).trans (setPC_memEqOutside decodeWotsMem s5 _)⟩
      · change s5.getReg .x1 &&& ~~~1#64 = _; rw [hregs_s5 .x1 (by decide)]
      · rw [hdec]; dsimp only [t]
        rw [MachineState.getReg_setPC]; simp [s5, dwSymFail.res, RegFile.get, E.eval]
  · -- Top 4 bits non-zero -> immediate jump to dw_fail (10 steps total!)
    have hdec : decodeWots ans = none := by
      unfold decodeWots; dsimp only; rw [if_neg htop]
    have horne : ((w0 >>> 60) ||| (w1 >>> 60)) ≠ 0#64 := fun h => htop (htop_iff.mp h)
    have hbne : (((w0 >>> 60) ||| (w1 >>> 60)) != 0#64) = true := bne_iff_ne.mpr horne
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 28) := by
      simp only [s1, SymState.toState_pc, dwSymTop.res, E.eval, CmpOp.eval, BinOp.eval,
        hm0', hm1', hsh60, hbne, ↓reduceIte]
      exact bv_reloc_pc0 base 0x70#64
    have hstFail : Steps image s1 1 1 _ := symRun_reloc dwSymFail dwIndepFail hsubFail s1 hpc1 trivial
    set s2 := dwSymFail.res.st.toState s1
      (dwSymFail.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 28) - 0x1000#64))
    have hregs2 : RegsPreserved [.x10] s1 s2 := SymState.regsPreserved dwPresFail s1 _
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil dwMemNilFail s1 _ a).trans (hmem1 a)
    have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 29) := by
      simp only [s2, SymState.toState_pc, dwSymFail.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 28)) 4#64
    have hstRet := Steps.of_ret hcode 29 hretFail_code s2 hpc2
    set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
    have hregs_s2 : RegsPreserved decodeWotsClob s s2 :=
      hregs1.trans hregs2 (by decide) (by decide)
    refine ⟨8 + 1 + 1, t, by omega,
      Steps.of_eq ((hstTop.trans hstFail).trans hstRet) (by omega) (by omega),
      ?_, ?_,
      hregs_s2.trans (setPC_regsPreserved [] s2 _) (fun _ h => h) (by simp),
      MemEqOutside.trans (fun a _ => hmem2 a) (setPC_memEqOutside decodeWotsMem s2 _)⟩
    · change s2.getReg .x1 &&& ~~~1#64 = _; rw [hregs_s2 .x1 (by decide)]
    · rw [hdec]; dsimp only [t]
      rw [MachineState.getReg_setPC]; simp [s2, dwSymFail.res, RegFile.get, E.eval]

end ShrincsGolfCandidate.Wct5.Machine.CodebookHelpers
