import ShrincsGolfCandidate.Wct5.Machine.Helpers

/-!
# het_3437 Verified RV64IM Specs for Shared Codebook Subroutines (`wct_unrank`, `decode_wots`, `decode_wots_l`, `check_hmsg`)

Relocatable RV64IM specifications shared between `signImage` and `verifyImage`:
1. `wctUnrank_spec`: `wct_unrank` (`wctUnrankCode`, 26 instructions, `≤ 460` cycles), reading the
   precomputed DP table `CNT` (`WctCntTableValid`) and writing the `WCT_LC = 4` verifier step counts
   `(wctUnrank rank i).val` to `ADDR_DIGITS + 0..3`.
2. `decodeWots_spec`: `decode_wots` (`decodeWotsCode`, 34 instructions, `≤ 131` steps, `≤ 251` cycles),
   decoding `HOUT[0..16)` against `Codebook.decodeWots l` for `2 ≤ l` (radix-72, `L = 20, V = 508`).
3. `decodeWots56_spec` + `decodeWotsL_sign_spec` / `decodeWotsL_verify_spec`:
   relocatable radix-56 (`L = 21, V = 446`, 37 instructions, `≤ 134` steps, `≤ 254` cycles) decoder
   and its 2-instruction per-layer dispatchers at `SG_PC_decode_wots_l` (layer in `x3`) and
   `VR_PC_vdecode_wots_l` (layer in `x22`), matching `Codebook.decodeWots l` for all `l < D_LAYERS`
   within `≤ 140` steps and `≤ 260` cycles.
4. `checkHMsg_spec`: `check_hmsg` (`checkHMsgCode`, 29 instructions, `≤ 27` cycles), validating
   the 15-bit `H_msg` gate and 5× WCT codeword bounds (`< WCT_M = 24144`) against `Codebook.decodeHMsg`.
-/

namespace ShrincsGolfCandidate.Wct5.Machine.CodebookHelpers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Codebook
open ShrincsGolfCandidate.Wct5.Machine.Rv
open ShrincsGolfCandidate.Wct5.Machine.Images
open ShrincsGolfCandidate.Wct5.Machine.Helpers

set_option maxRecDepth 2000

/-! ### Shared Byte-Array & Bitwise Helper Lemmas -/

private theorem accessValid_digits_byte {n : Nat} (hn : n < 24) :
    accessValid (ADDR_DIGITS + BitVec.ofNat 64 n) 1 = true := by
  rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add]
  exact accessValid_of_nat _ 1
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
    (by omega)

private theorem digits_addr_ne {a b : Nat} (ha : a < 24) (hb : b < 24) (hne : a ≠ b) :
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
    SECTION 1: Verified Spec for `wct_unrank` (`L_c = 4, w_c = 43, V_c = 51, M = 24144`)
    ============================================================================ -/

/-- Exact set of registers clobbered by `wct_unrank`. -/
def wctUnrankClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30, .x31]

/-- Memory range touched by `wct_unrank`: `DIGITS[0..4)` inside `[0x1300, 0x1308)`. -/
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
private theorem decode_sb_x6_x7_3 : decodeInstruction 0x007301a3#32 = some (.base (.SB .x6 .x7 3#12)) := rfl

private theorem setByte_digits_wctMem (s : MachineState) {n : Nat} (hn : n < 4) (b : BitVec 8) :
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
      r < 2 ^ 17 →
      r < (∑ k ∈ Finset.range fuel, if d + k ≤ rem then dpBounded WCT_WC m_rem (rem - (d + k)) else 0) →
      s.pc = base + BitVec.ofNat 64 (4 * 11) →
      s.getReg .x7 = BitVec.ofNat 64 rem →
      s.getReg .x10 = BitVec.ofNat 64 r →
      s.getReg .x29 = ADDR_CNT + BitVec.ofNat 64 (128 * m_rem) →
      s.getReg .x30 = BitVec.ofNat 64 d →
      WctCntTableValid s →
      let p := wctUnrankStep m_rem rem r d fuel
      d ≤ p.1 ∧ p.1 < WCT_WC ∧ p.1 ≤ rem ∧ p.2 < dpBounded WCT_WC m_rem (rem - p.1) ∧ p.2 < 2 ^ 17 ∧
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
    -- 1. wuBlkDAddr (3 steps): x31 = ADDR_CNT + 128*m_rem + 2*(rem - d)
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
      rw [bv_ofNat_sub hd_le_rem (by simp [WCT_VC] at *; omega), bv_ofNat_shl,
          BitVec.add_assoc, bv_ofNat_add]
      congr 2; omega
    -- 2. lhu x31, 0(x31) (1 step)
    have hflhu : fetch image s1 = some (.base (.LHU .x31 .x31 0#12)) := by
      rw [CodeAt.fetch_at hcode 14 _ hlhu_code s1 hpc1, decode_lhu_x31_x31_0]
    have haddr_hw : s1.getReg .x31 + signExtend12 0#12 =
        ADDR_CNT + BitVec.ofNat 64 (128 * m_rem + 2 * (rem - d)) := by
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
      have hget : s1.getHalfword (ADDR_CNT + BitVec.ofNat 64 (128 * m_rem + 2 * (rem - d))) =
          s.getHalfword (ADDR_CNT + BitVec.ofNat 64 (128 * m_rem + 2 * (rem - d))) := by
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
      1 ≤ rem_iters → i + rem_iters = 3 → rem ≤ WCT_VC →
      r < dpBounded WCT_WC (rem_iters + 1) rem → r < 2 ^ 17 →
      s.pc = base + BitVec.ofNat 64 (4 * 7) →
      s.getReg .x5 = ADDR_CNT →
      s.getReg .x6 = ADDR_DIGITS →
      s.getReg .x7 = BitVec.ofNat 64 rem →
      s.getReg .x10 = BitVec.ofNat 64 r →
      s.getReg .x11 = 3#64 →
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
    have hsh7 : (7#64 : Word).toNat % 64 = 7 := rfl
    set m_rem := rem_iters' + 1
    -- 1. wuBlkIInit (4 steps): x29 = ADDR_CNT + 128 * m_rem, x30 = 0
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
      rw [show (3#64 : Word) = BitVec.ofNat 64 3 by rfl, bv_ofNat_sub (by omega) (by decide),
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
    have hs4_x11 : s4.getReg .x11 = 3#64 := by rw [hregs_s4 .x11 (by decide), hx11]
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
    have hslt_i : BitVec.slt (BitVec.ofNat 64 i + 1#64) 3#64 = decide (i + 1 < 3) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add,
          show (3#64 : Word) = BitVec.ofNat 64 3 by rfl, bv_ofNat_slt (by omega) (by decide)]
    have hstep1 : Steps image s (4 + (8 * p.1 + 5) + 1 + 1 + 3) (4 + (8 * p.1 + 5) + 1 + 1 + 3) s5 :=
      Steps.of_eq ((((hstII.trans hstD).trans hstFA).trans hstSb).trans hstNI) (by omega) (by omega)
    cases rem_iters' with
    | zero =>
      have hnotlt : ¬ (i + 1 < 3) := by omega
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
      have hlt : i + 1 < 3 := by omega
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

/-- Verified relocatable RV64IM specification for `wct_unrank` (26 instructions, `≤ 460` cycles). -/
theorem wctUnrank_spec {image : Image} {base : Word}
    (hcode : CodeAt image base wctUnrankCode)
    (rank : Fin WCT_M)
    (s : MachineState) (hpc : s.pc = base)
    (hcnt : WctCntTableValid s)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 rank.val) :
    ∃ (k : Nat) (t : MachineState),
      k ≤ 460 ∧
      Steps image s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ i : Fin 4, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = (wctUnrank rank i).val) ∧
      RegsPreserved wctUnrankClob s t ∧
      MemEqOutside wctUnrankMem s t := by
  have hlhu_code : wctUnrankCode[14]? = some 0x000fdf83#32 := rfl
  have hsb0_code : wctUnrankCode[20]? = some 0x01ef8023#32 := rfl
  have hsb3_code : wctUnrankCode[24]? = some 0x007301a3#32 := rfl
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
  -- 2. Outer loop i = 0..2
  have hrank_dp : rank.val < dpBounded WCT_WC 4 WCT_VC := by
    rw [wctCnt_4_51]; exact rank.isLt
  obtain ⟨kloop, s2, rem_final, hkloop, hstLoop, hpc2, hs2_x6, hs2_x7, hrem_lt, hdigs, _, hregs2, hmem2⟩ :=
    wuI_loop hcode hsubIInit hsubDAddr hsubDBr hsubDStep hsubFoundAddr hsubNextI hlhu_code hsb0_code
      3 0 WCT_VC rank.val s1 (by omega) rfl le_rfl hrank_dp (lt_trans rank.isLt (by decide)) hpc1
      (by simp [s1, wuSymInit.res, RegFile.get, E.eval, ADDR_CNT])
      (by simp [s1, wuSymInit.res, RegFile.get, E.eval, ADDR_DIGITS])
      (by simp [s1, wuSymInit.res, RegFile.get, E.eval, WCT_VC])
      (by rw [hregs1 .x10 (by decide), hx10])
      (by simp [s1, wuSymInit.res, RegFile.get, E.eval])
      (by simp [s1, wuSymInit.res, RegFile.get, E.eval])
      hcnt1
  -- 3. sb x7, 3(x6) (1 step)
  have hfsb3 : fetch image s2 = some (.base (.SB .x6 .x7 3#12)) := by
    rw [CodeAt.fetch_at hcode 24 _ hsb3_code s2 hpc2, decode_sb_x6_x7_3]
  have haddr3 : s2.getReg .x6 + signExtend12 3#12 = ADDR_DIGITS + BitVec.ofNat 64 3 := by
    rw [hs2_x6]; rfl
  have hval3 : accessValid (s2.getReg .x6 + signExtend12 3#12) 1 = true := by
    rw [haddr3]; exact accessValid_digits_byte (by omega)
  have hstSb3 := Steps.of_sb hfsb3 hval3
  set s3 := (s2.setByte (s2.getReg .x6 + signExtend12 3#12) ((s2.getReg .x7).truncate 8)).setPC (s2.pc + 4#64)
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
      dsimp only [s3]; rw [MachineState.getMem_setPC, haddr3]
      exact setByte_digits_wctMem s2 (by omega) _ a ha
    exact (hm1.trans hmem2).trans hm3
  have hmem_t : MemEqOutside wctUnrankMem s t :=
    hmem_s3.trans (setPC_memEqOutside wctUnrankMem s3 _)
  refine ⟨7 + kloop + 1 + 1, t, by simp [WCT_VC] at hkloop; omega,
    Steps.of_eq (((hstInit.trans hstLoop).trans hstSb3).trans hstRet) (by omega) (by omega),
    ?_, ?_, hregs_t, hmem_t⟩
  · change s3.getReg .x1 &&& ~~~1#64 = _; rw [hregs_s3 .x1 (by decide)]
  · intro i
    have hi := hdigs i
    change (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = wctUnrankRec 4 WCT_VC rank.val i
    have ht_byte : t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val) =
        (s2.setByte (ADDR_DIGITS + BitVec.ofNat 64 3) ((s2.getReg .x7).truncate 8)).getByte
          (ADDR_DIGITS + BitVec.ofNat 64 i.val) := by
      unfold MachineState.getByte; dsimp only [t, s3]
      rw [MachineState.getMem_setPC, MachineState.getMem_setPC, haddr3]
    rw [ht_byte]
    by_cases hlt3 : i.val < 3
    · rw [getByte_setByte_ne _ _ _ _ (digits_addr_ne (by omega) (by omega) (by omega))]
      simpa [hlt3] using hi
    · have hi3 : i.val = 3 := by omega
      rw [hi3, getByte_setByte_eq, hs2_x7, bv_truncate8_ofNat_toNat (by unfold WCT_WC at hrem_lt; omega)]
      simpa [hlt3] using hi

/-! ============================================================================
    SECTION 2: Verified Spec for `decode_wots` (Radix-72, `2 ≤ l`, `V = 508`, 34 insns)
    ============================================================================ -/

private theorem bv_ult_eq (a b : Word) : BitVec.ult a b = decide (a.toNat < b.toNat) := by
  simp [BitVec.ult]

private theorem rv64_divu_72 (n : Nat) (hn : n < 2 ^ 64) :
    rv64_divu (BitVec.ofNat 64 n) 72#64 = BitVec.ofNat 64 (n / 72) := by
  unfold rv64_divu
  have hne : ((72#64 : Word) == 0#64) = false := rfl
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, bv_ofNat_toNat_of_lt hn, show (72#64 : Word).toNat = 72 by rfl,
      bv_ofNat_toNat_of_lt (by omega)]

private theorem rv64_remu_72 (n : Nat) (hn : n < 2 ^ 64) :
    rv64_remu (BitVec.ofNat 64 n) 72#64 = BitVec.ofNat 64 (n % 72) := by
  unfold rv64_remu
  have hne : ((72#64 : Word) == 0#64) = false := rfl
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, bv_ofNat_toNat_of_lt hn, show (72#64 : Word).toNat = 72 by rfl,
      bv_ofNat_toNat_of_lt (by omega)]

/-- Exact set of registers clobbered by `decode_wots` and `decode_wots_l`. -/
def decodeWotsClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30, .x31]

/-- Memory range touched by `decode_wots` and `decode_wots_l`: `DIGITS[0..21)` inside `[0x1300, 0x1318)`. -/
def decodeWotsMem : List (Nat × Nat) := [(0x1300, 0x1318)]

private def dwBlkTop0 : List (BitVec 32) := (decodeWotsCode.drop 0).take 10
private def dwBlkTop1 : List (BitVec 32) := (decodeWotsCode.drop 10).take 1
private def dwBlkInit : List (BitVec 32) := (decodeWotsCode.drop 11).take 6
private def dwBlkLoopA : List (BitVec 32) := (decodeWotsCode.drop 17).take 3
private def dwBlkLoopB : List (BitVec 32) := (decodeWotsCode.drop 21).take 3
private def dwBlkLoopC : List (BitVec 32) := (decodeWotsCode.drop 25).take 3
private def dwBlkCheck : List (BitVec 32) := (decodeWotsCode.drop 28).take 2
private def dwBlkOk : List (BitVec 32) := (decodeWotsCode.drop 30).take 1
private def dwBlkFail : List (BitVec 32) := (decodeWotsCode.drop 32).take 1

shrincs_block dwSymTop0 := symRun {} dwBlkTop0 0x1000#64 12
shrincs_block dwSymTop1 := symRun {} dwBlkTop1 0x1000#64 4
shrincs_block dwSymInit := symRun {} dwBlkInit 0x1000#64 8
shrincs_block dwSymLoopA := symRun {} dwBlkLoopA 0x1000#64 8
shrincs_block dwSymLoopB := symRun {} dwBlkLoopB 0x1000#64 8
shrincs_block dwSymLoopC := symRun {} dwBlkLoopC 0x1000#64 8
shrincs_block dwSymCheck := symRun {} dwBlkCheck 0x1000#64 4
shrincs_block dwSymOk := symRun {} dwBlkOk 0x1000#64 4
shrincs_block dwSymFail := symRun {} dwBlkFail 0x1000#64 4

private theorem dwIndepTop0 : allPcIndep dwBlkTop0 = true := rfl
private theorem dwIndepTop1 : allPcIndep dwBlkTop1 = true := rfl
private theorem dwIndepInit : allPcIndep dwBlkInit = true := rfl
private theorem dwIndepLoopA : allPcIndep dwBlkLoopA = true := rfl
private theorem dwIndepLoopB : allPcIndep dwBlkLoopB = true := rfl
private theorem dwIndepLoopC : allPcIndep dwBlkLoopC = true := rfl
private theorem dwIndepCheck : allPcIndep dwBlkCheck = true := rfl
private theorem dwIndepOk : allPcIndep dwBlkOk = true := rfl
private theorem dwIndepFail : allPcIndep dwBlkFail = true := rfl

private theorem dwPresTop0 : regFilePreserved [.x5, .x6, .x7, .x28] dwSymTop0.res.st.regs = true := rfl
private theorem dwPresTop1 : regFilePreserved [] dwSymTop1.res.st.regs = true := rfl
private theorem dwPresInit : regFilePreserved [.x5, .x10, .x28, .x29, .x30] dwSymInit.res.st.regs = true := rfl
private theorem dwPresLoopA : regFilePreserved [.x11, .x28, .x31] dwSymLoopA.res.st.regs = true := rfl
private theorem dwPresLoopB : regFilePreserved [.x6, .x28, .x31] dwSymLoopB.res.st.regs = true := rfl
private theorem dwPresLoopC : regFilePreserved [.x7, .x29] dwSymLoopC.res.st.regs = true := rfl
private theorem dwPresCheck : regFilePreserved [.x30] dwSymCheck.res.st.regs = true := rfl
private theorem dwPresOk : regFilePreserved [.x10] dwSymOk.res.st.regs = true := rfl
private theorem dwPresFail : regFilePreserved [.x10] dwSymFail.res.st.regs = true := rfl

private theorem dwMemNilTop0 : dwSymTop0.res.st.mem = [] := rfl
private theorem dwMemNilTop1 : dwSymTop1.res.st.mem = [] := rfl
private theorem dwMemNilInit : dwSymInit.res.st.mem = [] := rfl
private theorem dwMemNilLoopA : dwSymLoopA.res.st.mem = [] := rfl
private theorem dwMemNilLoopB : dwSymLoopB.res.st.mem = [] := rfl
private theorem dwMemNilLoopC : dwSymLoopC.res.st.mem = [] := rfl
private theorem dwMemNilCheck : dwSymCheck.res.st.mem = [] := rfl
private theorem dwMemNilOk : dwSymOk.res.st.mem = [] := rfl
private theorem dwMemNilFail : dwSymFail.res.st.mem = [] := rfl

private theorem decode_sb_x11_x31_0 : decodeInstruction 0x01f58023#32 = some (.base (.SB .x11 .x31 0#12)) := rfl
private theorem decode_sb_x11_x31_10 : decodeInstruction 0x01f58523#32 = some (.base (.SB .x11 .x31 10#12)) := rfl

private theorem setByte_digits_wotsMem (s : MachineState) {n : Nat} (hn : n < 24) (b : BitVec 8) :
    MemEqOutside decodeWotsMem s (s.setByte (ADDR_DIGITS + BitVec.ofNat 64 n) b) := by
  apply setByte_memEqOutside
  intro addr haddr heq
  have h1 := haddr (0x1300, 0x1318) (by simp [decodeWotsMem])
  rw [heq, alignToDword_toNat, show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

private theorem extractWotsDigit_ge2_val (l : Nat) (hl : 2 ≤ l) (hld : l < D_LAYERS) (ans : BitVec 256) (i : Fin 21) :
    (extractWotsDigit l ans i).val =
      if i.val < 10 then ((ans.extractLsb' 0 64).toNat / 72 ^ i.val) % 72
      else if i.val < 20 then ((ans.extractLsb' 64 64).toNat / 72 ^ (i.val - 10)) % 72
      else 0 := by
  rcases (by unfold D_LAYERS at hld; omega : l = 2 ∨ l = 3 ∨ l = 4) with rfl | rfl | rfl <;>
    fin_cases i <;> rfl

private theorem decodeWots_ge2_eq (l : Nat) (hl : 2 ≤ l) (hld : l < D_LAYERS) (ans : BitVec 256) :
    decodeWots l ans =
      if (ans.extractLsb' 0 64).toNat < 72 ^ 10 ∧ (ans.extractLsb' 64 64).toNat < 72 ^ 10 then
        if wotsSum (extractWotsDigit l ans) = 508 then some (extractWotsDigit l ans) else none
      else none := by
  rcases (by unfold D_LAYERS at hld; omega : l = 2 ∨ l = 3 ∨ l = 4) with rfl | rfl | rfl <;> rfl

private theorem wotsSum_extractWotsDigit_ge2 (l : Nat) (hl : 2 ≤ l) (hld : l < D_LAYERS) (ans : BitVec 256) :
    wotsSum (extractWotsDigit l ans) =
      ∑ j ∈ Finset.range 10,
        (((ans.extractLsb' 0 64).toNat / 72 ^ j) % 72 +
         ((ans.extractLsb' 64 64).toNat / 72 ^ j) % 72) := by
  unfold wotsSum
  have h1 : (∑ i : Fin 21, (extractWotsDigit l ans i).val) =
      ∑ i : Fin 21, if h : i.val < 21 then (extractWotsDigit l ans ⟨i.val, h⟩).val else 0 :=
    Finset.sum_congr rfl fun i _ => by simp
  rw [h1, Fin.sum_univ_eq_sum_range (fun i => if h : i < 21 then (extractWotsDigit l ans ⟨i, h⟩).val else 0) 21,
      show Finset.range 21 = Finset.range (20 + 1) from rfl, Finset.sum_range_succ]
  have h20 : (if h : 20 < 21 then (extractWotsDigit l ans ⟨20, h⟩).val else 0) = 0 := by
    simp [extractWotsDigit_ge2_val l hl hld]
  rw [h20, Nat.add_zero, show Finset.range 20 = Finset.range (10 + 10) from rfl,
      Finset.sum_range_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j hj
  have hj10 : j < 10 := Finset.mem_range.mp hj
  simp [extractWotsDigit_ge2_val l hl hld, hj10,
        show j < 21 by omega, show 10 + j < 21 by omega, show 10 + j < 20 by omega,
        show ¬ (10 + j < 10) by omega]

private theorem wotsSum_lt (v : WotsDigits) : wotsSum v < 2 ^ 64 := by
  have hle : wotsSum v ≤ ∑ _i : Fin 21, 72 :=
    Finset.sum_le_sum fun i _ => le_of_lt (v i).isLt
  simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hle
  omega

private theorem dw_iter_spec {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode)
    (hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) dwBlkLoopA)
    (hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) dwBlkLoopB)
    (hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 25)) dwBlkLoopC)
    (hsb0_code : decodeWotsCode[20]? = some 0x01f58023#32)
    (hsb10_code : decodeWotsCode[24]? = some 0x01f58523#32)
    (w0 w1 : Word) (i acc : Nat) (hi : i < 10)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 17))
    (hx5 : s.getReg .x5 = ADDR_DIGITS)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 (w0.toNat / 72 ^ i))
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 (w1.toNat / 72 ^ i))
    (hx10 : s.getReg .x10 = 72#64)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 acc)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 i)
    (hx30 : s.getReg .x30 = 10#64) :
    let d0 := (w0.toNat / 72 ^ i) % 72
    let d1 := (w1.toNat / 72 ^ i) % 72
    ∃ t : MachineState,
      Steps image s 11 23 t ∧
      t.pc = (if i + 1 < 10 then base + BitVec.ofNat 64 (4 * 17) else base + BitVec.ofNat 64 (4 * 28)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (w0.toNat / 72 ^ (i + 1)) ∧
      t.getReg .x7 = BitVec.ofNat 64 (w1.toNat / 72 ^ (i + 1)) ∧
      t.getReg .x28 = BitVec.ofNat 64 (acc + (d0 + d1)) ∧
      t.getReg .x29 = BitVec.ofNat 64 (i + 1) ∧
      (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = d0 ∧
      (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (10 + i))).toNat = d1 ∧
      (∀ a : Word, a ≠ ADDR_DIGITS + BitVec.ofNat 64 i →
        a ≠ ADDR_DIGITS + BitVec.ofNat 64 (10 + i) → t.getByte a = s.getByte a) ∧
      RegsPreserved [.x6, .x7, .x11, .x28, .x29, .x31] s t ∧
      MemEqOutside decodeWotsMem s t := by
  have hw0_lt : w0.toNat / 72 ^ i < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) w0.isLt
  have hw1_lt : w1.toNat / 72 ^ i < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) w1.isLt
  set d0 := (w0.toNat / 72 ^ i) % 72
  set d1 := (w1.toNat / 72 ^ i) % 72
  have hd0_bv : rv64_remu (BitVec.ofNat 64 (w0.toNat / 72 ^ i)) 72#64 = BitVec.ofNat 64 d0 :=
    rv64_remu_72 _ hw0_lt
  have hd1_bv : rv64_remu (BitVec.ofNat 64 (w1.toNat / 72 ^ i)) 72#64 = BitVec.ofNat 64 d1 :=
    rv64_remu_72 _ hw1_lt
  have hq0_bv : rv64_divu (BitVec.ofNat 64 (w0.toNat / 72 ^ i)) 72#64 =
      BitVec.ofNat 64 (w0.toNat / 72 ^ (i + 1)) := by
    rw [rv64_divu_72 _ hw0_lt, Nat.div_div_eq_div_mul, ← pow_succ]
  have hq1_bv : rv64_divu (BitVec.ofNat 64 (w1.toNat / 72 ^ i)) 72#64 =
      BitVec.ofNat 64 (w1.toNat / 72 ^ (i + 1)) := by
    rw [rv64_divu_72 _ hw1_lt, Nat.div_div_eq_div_mul, ← pow_succ]
  -- 1. dwBlkLoopA (3 steps)
  have hstA : Steps image s 3 6 _ := symRun_reloc dwSymLoopA dwIndepLoopA hsubA s hpc trivial
  set s1 := dwSymLoopA.res.st.toState s
    (dwSymLoopA.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
  have hregs1 : RegsPreserved [.x11, .x28, .x31] s s1 := SymState.regsPreserved dwPresLoopA s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwMemNilLoopA s _
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 20) := by
    simp only [s1, SymState.toState_pc, dwSymLoopA.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 17)) 0xc#64
  have hs1_x11 : s1.getReg .x11 = ADDR_DIGITS + BitVec.ofNat 64 i := by
    simp only [s1, SymState.toState_getReg, dwSymLoopA.res, RegFile.get, E.eval, BinOp.eval, hx5, hx29]
  have hs1_x28 : s1.getReg .x28 = BitVec.ofNat 64 (acc + d0) := by
    simp only [s1, SymState.toState_getReg, dwSymLoopA.res, RegFile.get, E.eval, BinOp.eval,
      hx6, hx10, hx28, hd0_bv, bv_ofNat_add]
  have hs1_x31 : s1.getReg .x31 = BitVec.ofNat 64 d0 := by
    simp only [s1, SymState.toState_getReg, dwSymLoopA.res, RegFile.get, E.eval, BinOp.eval,
      hx6, hx10, hd0_bv]
  -- 2. sb x31, 0(x11) (1 step)
  have hfsb0 : fetch image s1 = some (.base (.SB .x11 .x31 0#12)) := by
    rw [CodeAt.fetch_at hcode 20 _ hsb0_code s1 hpc1, decode_sb_x11_x31_0]
  have haddr0 : s1.getReg .x11 + signExtend12 0#12 = ADDR_DIGITS + BitVec.ofNat 64 i := by
    rw [hs1_x11]; simp [signExtend12]
  have hval0 : accessValid (s1.getReg .x11 + signExtend12 0#12) 1 = true := by
    rw [haddr0]; exact accessValid_digits_byte (by omega)
  have hstSb0 := Steps.of_sb hfsb0 hval0
  set s2 := (s1.setByte (s1.getReg .x11 + signExtend12 0#12) ((s1.getReg .x31).truncate 8)).setPC (s1.pc + 4#64)
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 21) := by
    change s1.pc + 4#64 = _; rw [hpc1, BitVec.add_assoc]; rfl
  have hregs2 : RegsPreserved [] s1 s2 :=
    (setByte_regsPreserved [] s1 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (fun _ h => h)
  -- 3. dwBlkLoopB (3 steps)
  have hstB : Steps image s2 3 9 _ := symRun_reloc dwSymLoopB dwIndepLoopB hsubB s2 hpc2 trivial
  set s3 := dwSymLoopB.res.st.toState s2
    (dwSymLoopB.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 21) - 0x1000#64))
  have hregs3 : RegsPreserved [.x6, .x28, .x31] s2 s3 := SymState.regsPreserved dwPresLoopB s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil dwMemNilLoopB s2 _
  have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 24) := by
    simp only [s3, SymState.toState_pc, dwSymLoopB.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 21)) 0xc#64
  have hs2_x6 : s2.getReg .x6 = BitVec.ofNat 64 (w0.toNat / 72 ^ i) := by
    rw [hregs2 .x6 (by simp), hregs1 .x6 (by decide), hx6]
  have hs2_x7 : s2.getReg .x7 = BitVec.ofNat 64 (w1.toNat / 72 ^ i) := by
    rw [hregs2 .x7 (by simp), hregs1 .x7 (by decide), hx7]
  have hs2_x10 : s2.getReg .x10 = 72#64 := by
    rw [hregs2 .x10 (by simp), hregs1 .x10 (by decide), hx10]
  have hs2_x28 : s2.getReg .x28 = BitVec.ofNat 64 (acc + d0) := by
    rw [hregs2 .x28 (by simp), hs1_x28]
  have hs2_x11 : s2.getReg .x11 = ADDR_DIGITS + BitVec.ofNat 64 i := by
    rw [hregs2 .x11 (by simp), hs1_x11]
  have hs3_x6 : s3.getReg .x6 = BitVec.ofNat 64 (w0.toNat / 72 ^ (i + 1)) := by
    simp only [s3, SymState.toState_getReg, dwSymLoopB.res, RegFile.get, E.eval, BinOp.eval,
      hs2_x6, hs2_x10, hq0_bv]
  have hs3_x28 : s3.getReg .x28 = BitVec.ofNat 64 (acc + (d0 + d1)) := by
    simp only [s3, SymState.toState_getReg, dwSymLoopB.res, RegFile.get, E.eval, BinOp.eval,
      hs2_x7, hs2_x10, hs2_x28, hd1_bv, bv_ofNat_add]
    congr 1; omega
  have hs3_x31 : s3.getReg .x31 = BitVec.ofNat 64 d1 := by
    simp only [s3, SymState.toState_getReg, dwSymLoopB.res, RegFile.get, E.eval, BinOp.eval,
      hs2_x7, hs2_x10, hd1_bv]
  have hs3_x11 : s3.getReg .x11 = ADDR_DIGITS + BitVec.ofNat 64 i := by
    rw [hregs3 .x11 (by decide), hs2_x11]
  -- 4. sb x31, 10(x11) (1 step)
  have hfsb10 : fetch image s3 = some (.base (.SB .x11 .x31 10#12)) := by
    rw [CodeAt.fetch_at hcode 24 _ hsb10_code s3 hpc3, decode_sb_x11_x31_10]
  have haddr10 : s3.getReg .x11 + signExtend12 10#12 = ADDR_DIGITS + BitVec.ofNat 64 (10 + i) := by
    rw [hs3_x11, show signExtend12 10#12 = BitVec.ofNat 64 10 by rfl, BitVec.add_assoc, bv_ofNat_add]
    congr 2; omega
  have hval10 : accessValid (s3.getReg .x11 + signExtend12 10#12) 1 = true := by
    rw [haddr10]; exact accessValid_digits_byte (by omega)
  have hstSb10 := Steps.of_sb hfsb10 hval10
  set s4 := (s3.setByte (s3.getReg .x11 + signExtend12 10#12) ((s3.getReg .x31).truncate 8)).setPC (s3.pc + 4#64)
  have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 25) := by
    change s3.pc + 4#64 = _; rw [hpc3, BitVec.add_assoc]; rfl
  have hregs4 : RegsPreserved [] s3 s4 :=
    (setByte_regsPreserved [] s3 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (fun _ h => h)
  -- 5. dwBlkLoopC (3 steps)
  have hstC : Steps image s4 3 6 _ := symRun_reloc dwSymLoopC dwIndepLoopC hsubC s4 hpc4 trivial
  set s5 := dwSymLoopC.res.st.toState s4
    (dwSymLoopC.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 25) - 0x1000#64))
  have hregs5 : RegsPreserved [.x7, .x29] s4 s5 := SymState.regsPreserved dwPresLoopC s4 _
  have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil dwMemNilLoopC s4 _
  have hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 (w1.toNat / 72 ^ i) := by
    rw [hregs4 .x7 (by simp), hregs3 .x7 (by decide), hs2_x7]
  have hs4_x10 : s4.getReg .x10 = 72#64 := by
    rw [hregs4 .x10 (by simp), hregs3 .x10 (by decide), hs2_x10]
  have hs4_x29 : s4.getReg .x29 = BitVec.ofNat 64 i := by
    rw [hregs4 .x29 (by simp), hregs3 .x29 (by decide), hregs2 .x29 (by simp),
        hregs1 .x29 (by decide), hx29]
  have hs4_x30 : s4.getReg .x30 = 10#64 := by
    rw [hregs4 .x30 (by simp), hregs3 .x30 (by decide), hregs2 .x30 (by simp),
        hregs1 .x30 (by decide), hx30]
  have hslt_i : BitVec.slt (BitVec.ofNat 64 (i + 1)) 10#64 = decide (i + 1 < 10) :=
    bv_ofNat_slt (by omega) (by decide)
  have hpc5 : s5.pc = (if i + 1 < 10 then base + BitVec.ofNat 64 (4 * 17)
      else base + BitVec.ofNat 64 (4 * 28)) := by
    simp only [s5, SymState.toState_pc, dwSymLoopC.res, E.eval, CmpOp.eval, BinOp.eval,
      hs4_x29, hs4_x30, bv_ofNat_add, hslt_i]
    by_cases h : i + 1 < 10
    · simp only [h, decide_true, ↓reduceIte]
      simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 25)) 0xffffffffffffffe0#64
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 25)) 0xc#64
  have hregs_s5 : RegsPreserved [.x6, .x7, .x11, .x28, .x29, .x31] s s5 :=
    (((hregs1.trans hregs2 (fun _ h => h) (by simp)).trans hregs3 (by decide) (by decide)).trans
      hregs4 (fun _ h => h) (by simp)).trans hregs5 (fun _ h => h) (by decide)
  have hgetByte5 : ∀ a, s5.getByte a =
      ((s1.setByte (ADDR_DIGITS + BitVec.ofNat 64 i) ((BitVec.ofNat 64 d0).truncate 8)).setByte
        (ADDR_DIGITS + BitVec.ofNat 64 (10 + i)) ((BitVec.ofNat 64 d1).truncate 8)).getByte a := by
    intro a
    unfold MachineState.getByte
    rw [hmem5]; dsimp only [s4]; rw [MachineState.getMem_setPC, haddr10, hs3_x31]
    have hmeq : s3.getMem = (s1.setByte (ADDR_DIGITS + BitVec.ofNat 64 i)
        ((BitVec.ofNat 64 d0).truncate 8)).getMem := by
      funext x; rw [hmem3]; dsimp only [s2]; rw [MachineState.getMem_setPC, haddr0, hs1_x31]
    have hset : (s3.setByte (ADDR_DIGITS + BitVec.ofNat 64 (10 + i)) ((BitVec.ofNat 64 d1).truncate 8)).getMem =
        ((s1.setByte (ADDR_DIGITS + BitVec.ofNat 64 i) ((BitVec.ofNat 64 d0).truncate 8)).setByte
          (ADDR_DIGITS + BitVec.ofNat 64 (10 + i)) ((BitVec.ofNat 64 d1).truncate 8)).getMem := by
      have hmemEq : s3.mem = (s1.setByte (ADDR_DIGITS + BitVec.ofNat 64 i)
          ((BitVec.ofNat 64 d0).truncate 8)).mem := hmeq
      funext x
      simp only [MachineState.getMem, MachineState.setByte, MachineState.setMem, hmemEq]
    rw [congrFun hset]
  have hmem_s5 : MemEqOutside decodeWotsMem s s5 := by
    intro a ha
    rw [hmem5]; dsimp only [s4]; rw [MachineState.getMem_setPC, haddr10]
    rw [setByte_digits_wotsMem s3 (by omega) _ a ha, hmem3 a]
    dsimp only [s2]; rw [MachineState.getMem_setPC, haddr0]
    rw [setByte_digits_wotsMem s1 (by omega) _ a ha, hmem1 a]
  refine ⟨s5, Steps.of_eq ((((hstA.trans hstSb0).trans hstB).trans hstSb10).trans hstC) rfl rfl,
    hpc5,
    by rw [hregs5 .x6 (by decide), hregs4 .x6 (by simp), hs3_x6],
    by simp only [s5, SymState.toState_getReg, dwSymLoopC.res, RegFile.get, E.eval, BinOp.eval,
         hs4_x7, hs4_x10, hq1_bv],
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
    (hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) dwBlkLoopA)
    (hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) dwBlkLoopB)
    (hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 25)) dwBlkLoopC)
    (hsb0_code : decodeWotsCode[20]? = some 0x01f58023#32)
    (hsb10_code : decodeWotsCode[24]? = some 0x01f58523#32)
    (w0 w1 : Word) :
    ∀ (rem i acc : Nat) (s : MachineState),
      1 ≤ rem → i + rem = 10 →
      s.pc = base + BitVec.ofNat 64 (4 * 17) →
      s.getReg .x5 = ADDR_DIGITS →
      s.getReg .x6 = BitVec.ofNat 64 (w0.toNat / 72 ^ i) →
      s.getReg .x7 = BitVec.ofNat 64 (w1.toNat / 72 ^ i) →
      s.getReg .x10 = 72#64 →
      s.getReg .x28 = BitVec.ofNat 64 acc →
      s.getReg .x29 = BitVec.ofNat 64 i →
      s.getReg .x30 = 10#64 →
      ∃ t : MachineState,
        Steps image s (11 * rem) (23 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 28) ∧
        t.getReg .x28 = BitVec.ofNat 64 (acc + ∑ k ∈ Finset.range rem,
          ((w0.toNat / 72 ^ (i + k)) % 72 + (w1.toNat / 72 ^ (i + k)) % 72)) ∧
        (∀ k < rem,
          (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (i + k))).toNat = (w0.toNat / 72 ^ (i + k)) % 72 ∧
          (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (10 + (i + k)))).toNat = (w1.toNat / 72 ^ (i + k)) % 72) ∧
        (∀ a : Word, (∀ k < rem, a ≠ ADDR_DIGITS + BitVec.ofNat 64 (i + k) ∧
          a ≠ ADDR_DIGITS + BitVec.ofNat 64 (10 + (i + k))) → t.getByte a = s.getByte a) ∧
        RegsPreserved [.x6, .x7, .x11, .x28, .x29, .x31] s t ∧
        MemEqOutside decodeWotsMem s t := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro i acc s _ hir hpc hx5 hx6 hx7 hx10 hx28 hx29 hx30
    obtain ⟨s1, hst1, hpc1, hs1_6, hs1_7, hs1_28, hs1_29, hb0, hb10, hbne, hregs1, hmem1⟩ :=
      dw_iter_spec hcode hsubA hsubB hsubC hsb0_code hsb10_code w0 w1 i acc (by omega)
        s hpc hx5 hx6 hx7 hx10 hx28 hx29 hx30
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
      set d0 := (w0.toNat / 72 ^ i) % 72
      set d1 := (w1.toNat / 72 ^ i) % 72
      obtain ⟨t, hstRest, hpct, ht28, hdigsRest, hbytesRest, hregsRest, hmemRest⟩ :=
        ih (i + 1) (acc + (d0 + d1)) s1 (by omega) (by omega) hpc1
          (by rw [hregs1 .x5 (by decide), hx5]) hs1_6 hs1_7
          (by rw [hregs1 .x10 (by decide), hx10]) hs1_28 hs1_29
          (by rw [hregs1 .x30 (by decide), hx30])
      refine ⟨t, Steps.of_eq (hst1.trans hstRest) (by omega) (by omega), hpct, ?_, ?_, ?_,
        hregs1.trans hregsRest (fun _ h => h) (fun _ h => h), hmem1.trans hmemRest⟩
      · rw [ht28]; congr 1
        have hshift : (∑ k ∈ Finset.range (rem'' + 1),
              ((w0.toNat / 72 ^ (i + (k + 1))) % 72 + (w1.toNat / 72 ^ (i + (k + 1))) % 72)) =
            ∑ k ∈ Finset.range (rem'' + 1),
              ((w0.toNat / 72 ^ (i + 1 + k)) % 72 + (w1.toNat / 72 ^ (i + 1 + k)) % 72) := by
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

private theorem dw_fail_finish {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode)
    (hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * 32)) dwBlkFail)
    (hretFail_code : decodeWotsCode[33]? = some 0x00008067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 32)) :
    ∃ t : MachineState,
      Steps image s 2 2 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = 0#64 ∧
      RegsPreserved [.x10] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hstFail : Steps image s 1 1 _ := symRun_reloc dwSymFail dwIndepFail hsubFail s hpc trivial
  set s2 := dwSymFail.res.st.toState s
    (dwSymFail.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 32) - 0x1000#64))
  have hregs2 : RegsPreserved [.x10] s s2 := SymState.regsPreserved dwPresFail s _
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := SymState.memEq_of_nil dwMemNilFail s _
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 33) := by
    simp only [s2, SymState.toState_pc, dwSymFail.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 32)) 4#64
  have hstRet := Steps.of_ret hcode 33 hretFail_code s2 hpc2
  set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
  refine ⟨t, Steps.of_eq (hstFail.trans hstRet) rfl rfl,
    by change s2.getReg .x1 &&& ~~~1#64 = _; rw [hregs2 .x1 (by decide)],
    by dsimp only [t]; rw [MachineState.getReg_setPC]; simp [s2, dwSymFail.res, RegFile.get, E.eval],
    hregs2.trans (setPC_regsPreserved [] s2 _) (fun _ h => h) (by simp),
    fun a => by dsimp only [t]; rw [MachineState.getMem_setPC, hmem2]⟩

/-- Verified relocatable RV64IM specification for `decode_wots` (`2 ≤ l < D_LAYERS`, `V = 508`, 34 instructions, `≤ 131` steps, `≤ 251` cycles). -/
theorem decodeWots_spec {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode)
    (l : Nat) (hl : 2 ≤ l) (hld : l < D_LAYERS) (ans : BitVec 256)
    (s : MachineState) (hpc : s.pc = base)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 131 ∧ c ≤ 251 ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (match decodeWots l ans with
       | some v => t.getReg .x10 = 1#64 ∧
           ∀ i : Fin 21, i.val < htL l →
             (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = (v i).val
       | none => t.getReg .x10 = 0#64) ∧
      RegsPreserved decodeWotsClob s t ∧
      MemEqOutside decodeWotsMem s t := by
  have hnl2 : ¬ l < 2 := by omega
  have hhtL_eq : htL l = 20 := by simp [htL, hnl2]
  have hhtV_eq : htV l = 508 := by simp [htV, hnl2]
  have hdec_eq := decodeWots_ge2_eq l hl hld ans
  have hsb0_code : decodeWotsCode[20]? = some 0x01f58023#32 := rfl
  have hsb10_code : decodeWotsCode[24]? = some 0x01f58523#32 := rfl
  have hretOk_code : decodeWotsCode[31]? = some 0x00008067#32 := rfl
  have hretFail_code : decodeWotsCode[33]? = some 0x00008067#32 := rfl
  have hsubTop0 : CodeAt image base dwBlkTop0 := by simpa [dwBlkTop0] using CodeAt.sub hcode 0 10 (by decide)
  have hsubTop1 : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) dwBlkTop1 := CodeAt.sub hcode 10 1 (by decide)
  have hsubInit : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) dwBlkInit := CodeAt.sub hcode 11 6 (by decide)
  have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) dwBlkLoopA := CodeAt.sub hcode 17 3 (by decide)
  have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) dwBlkLoopB := CodeAt.sub hcode 21 3 (by decide)
  have hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 25)) dwBlkLoopC := CodeAt.sub hcode 25 3 (by decide)
  have hsubCheck : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) dwBlkCheck := CodeAt.sub hcode 28 2 (by decide)
  have hsubOk : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) dwBlkOk := CodeAt.sub hcode 30 1 (by decide)
  have hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * 32)) dwBlkFail := CodeAt.sub hcode 32 1 (by decide)
  set w0 := ans.extractLsb' 0 64
  set w1 := ans.extractLsb' 64 64
  have hm0' : s.getMem 0x1200#64 = w0 := hm0
  have hm1' : s.getMem 0x1208#64 = w1 := hm1
  have hcap_val : (0x33f506e440000000#64 : Word).toNat = 72 ^ 10 := by decide
  -- 1. dwBlkTop0 (10 steps): load w0, w1, compute cap = 72^10, bgeu w0, cap, dw_fail
  have hoblTop0 : dwSymTop0.res.obligs s := by
    simp [Result.obligs, dwSymTop0.res, Oblig.all]
  have hstTop0 : Steps image s 10 10 _ := symRun_reloc dwSymTop0 dwIndepTop0 hsubTop0 s hpc hoblTop0
  set s1 := dwSymTop0.res.st.toState s (dwSymTop0.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6, .x7, .x28] s s1 := SymState.regsPreserved dwPresTop0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwMemNilTop0 s _
  have hult0 : BitVec.ult w0 0x33f506e440000000#64 = decide (w0.toNat < 72 ^ 10) := by
    rw [bv_ult_eq, hcap_val]
  by_cases hw0 : w0.toNat < 72 ^ 10
  · have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 10) := by
      simp only [s1, SymState.toState_pc, dwSymTop0.res, E.eval, CmpOp.eval,
        hm0', hult0, hw0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc0 base 0x28#64
    have hs1_x6 : s1.getReg .x6 = w0 := by
      simp [s1, dwSymTop0.res, RegFile.get, E.eval, hm0']
    have hs1_x7 : s1.getReg .x7 = w1 := by
      simp [s1, dwSymTop0.res, RegFile.get, E.eval, hm1']
    have hs1_x28 : s1.getReg .x28 = 0x33f506e440000000#64 := by
      simp [s1, dwSymTop0.res, RegFile.get, E.eval]
    -- 2. dwBlkTop1 (1 step): bgeu w1, cap, dw_fail
    have hstTop1 : Steps image s1 1 1 _ := symRun_reloc dwSymTop1 dwIndepTop1 hsubTop1 s1 hpc1 trivial
    set s1b := dwSymTop1.res.st.toState s1
      (dwSymTop1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 10) - 0x1000#64))
    have hregs1b : RegsPreserved [] s1 s1b := SymState.regsPreserved dwPresTop1 s1 _
    have hmem1b : ∀ a, s1b.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil dwMemNilTop1 s1 _ a).trans (hmem1 a)
    have hregs_1b : RegsPreserved [.x5, .x6, .x7, .x28] s s1b :=
      hregs1.trans hregs1b (fun _ h => h) (by simp)
    have hult1 : BitVec.ult w1 0x33f506e440000000#64 = decide (w1.toNat < 72 ^ 10) := by
      rw [bv_ult_eq, hcap_val]
    by_cases hw1 : w1.toNat < 72 ^ 10
    · have hpc1b : s1b.pc = base + BitVec.ofNat 64 (4 * 11) := by
        simp only [s1b, SymState.toState_pc, dwSymTop1.res, E.eval, CmpOp.eval,
          hs1_x7, hs1_x28, hult1, hw1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 10)) 4#64
      -- 3. dwBlkInit (6 steps)
      have hstInit : Steps image s1b 6 6 _ := symRun_reloc dwSymInit dwIndepInit hsubInit s1b hpc1b trivial
      set s2 := dwSymInit.res.st.toState s1b
        (dwSymInit.res.pc.eval s1b + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
      have hregs2 : RegsPreserved [.x5, .x10, .x28, .x29, .x30] s1b s2 := SymState.regsPreserved dwPresInit s1b _
      have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil dwMemNilInit s1b _ a).trans (hmem1b a)
      have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 17) := by
        simp only [s2, SymState.toState_pc, dwSymInit.res, E.eval]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 11)) 0x18#64
      -- 4. dw_loop (110 steps)
      obtain ⟨s3, hstLoop, hpc3, hs3_28, hdigs, _, hregs3, hmem3⟩ :=
        dw_loop hcode hsubA hsubB hsubC hsb0_code hsb10_code w0 w1 10 0 0 s2 (by omega) rfl hpc2
          (by simp [s2, dwSymInit.res, RegFile.get, E.eval, ADDR_DIGITS])
          (by rw [hregs2 .x6 (by decide), hregs1b .x6 (by simp), hs1_x6]; simp [BitVec.ofNat_toNat])
          (by rw [hregs2 .x7 (by decide), hregs1b .x7 (by simp), hs1_x7]; simp [BitVec.ofNat_toNat])
          (by simp [s2, dwSymInit.res, RegFile.get, E.eval])
          (by simp [s2, dwSymInit.res, RegFile.get, E.eval])
          (by simp [s2, dwSymInit.res, RegFile.get, E.eval])
          (by simp [s2, dwSymInit.res, RegFile.get, E.eval])
      have hs3_28' : s3.getReg .x28 = BitVec.ofNat 64 (wotsSum (extractWotsDigit l ans)) := by
        rw [wotsSum_extractWotsDigit_ge2 l hl hld]; simpa [w0, w1] using hs3_28
      -- 5. dwBlkCheck (2 steps): compare sum with htV l = 508
      have hstChk : Steps image s3 2 2 _ := symRun_reloc dwSymCheck dwIndepCheck hsubCheck s3 hpc3 trivial
      set s4 := dwSymCheck.res.st.toState s3
        (dwSymCheck.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 28) - 0x1000#64))
      have hregs4 : RegsPreserved [.x30] s3 s4 := SymState.regsPreserved dwPresCheck s3 _
      have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil dwMemNilCheck s3 _
      have hregs_s4 : RegsPreserved decodeWotsClob s s4 :=
        ((hregs_1b.trans hregs2 (by decide) (by decide)).trans hregs3 (fun _ h => h) (by decide)).trans
          hregs4 (fun _ h => h) (by decide)
      have hmem_s2 : MemEqOutside decodeWotsMem s s2 := fun a _ => hmem2 a
      have hmem_s4 : MemEqOutside decodeWotsMem s s4 :=
        hmem_s2.trans (hmem3.trans (fun a _ => hmem4 a))
      have hsum_bv_iff : (BitVec.ofNat 64 (wotsSum (extractWotsDigit l ans)) == BitVec.ofNat 64 (htV l)) =
          decide (wotsSum (extractWotsDigit l ans) = htV l) := by
        have hlt1 := wotsSum_lt (extractWotsDigit l ans)
        have hlt2 : htV l < 2 ^ 64 := by rw [hhtV_eq]; omega
        by_cases heq : wotsSum (extractWotsDigit l ans) = htV l
        · simp [heq]
        · simp only [heq, decide_false]
          rw [beq_eq_false_iff_ne]
          intro hbv
          have htn := congrArg BitVec.toNat hbv
          rw [bv_ofNat_toNat_of_lt hlt1, bv_ofNat_toNat_of_lt hlt2] at htn
          exact heq htn
      have hhtv_bv : (0x1fc#64 : Word) = BitVec.ofNat 64 (htV l) := by rw [hhtV_eq]
      by_cases hsum : wotsSum (extractWotsDigit l ans) = htV l
      · have hdec : decodeWots l ans = some (extractWotsDigit l ans) := by
          rw [hdec_eq, if_pos ⟨hw0, hw1⟩, if_pos (by rw [← hhtV_eq]; exact hsum)]
        have hne_false : (BitVec.ofNat 64 (wotsSum (extractWotsDigit l ans)) != 0x1fc#64) = false := by
          simp [bne, hhtv_bv, hsum]
        have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 30) := by
          simp only [s4, SymState.toState_pc, dwSymCheck.res, E.eval, CmpOp.eval,
            hs3_28', hne_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 28)) 8#64
        have hstOk : Steps image s4 1 1 _ := symRun_reloc dwSymOk dwIndepOk hsubOk s4 hpc4 trivial
        set s5 := dwSymOk.res.st.toState s4
          (dwSymOk.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 30) - 0x1000#64))
        have hregs5 : RegsPreserved [.x10] s4 s5 := SymState.regsPreserved dwPresOk s4 _
        have hmem5 : ∀ a, s5.getMem a = s3.getMem a := fun a =>
          (SymState.memEq_of_nil dwMemNilOk s4 _ a).trans (hmem4 a)
        have hpc5 : s5.pc = base + BitVec.ofNat 64 (4 * 31) := by
          simp only [s5, SymState.toState_pc, dwSymOk.res, E.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 30)) 4#64
        have hstRet := Steps.of_ret hcode 31 hretOk_code s5 hpc5
        set t := s5.setPC (s5.getReg .x1 &&& ~~~1#64)
        have hregs_s5 : RegsPreserved decodeWotsClob s s5 :=
          hregs_s4.trans hregs5 (fun _ h => h) (by decide)
        refine ⟨10 + 1 + 6 + 11 * 10 + 2 + 1 + 1, 10 + 1 + 6 + 23 * 10 + 2 + 1 + 1, t, by omega, by omega,
          Steps.of_eq ((((((hstTop0.trans hstTop1).trans hstInit).trans hstLoop).trans hstChk).trans hstOk).trans hstRet)
            (by omega) (by omega),
          ?_, ?_,
          hregs_s5.trans (setPC_regsPreserved [] s5 _) (fun _ h => h) (by simp),
          (hmem_s4.trans (fun a _ => (hmem5 a).trans (hmem4 a).symm)).trans (setPC_memEqOutside decodeWotsMem s5 _)⟩
        · change s5.getReg .x1 &&& ~~~1#64 = _; rw [hregs_s5 .x1 (by decide)]
        · rw [hdec]; refine ⟨?_, ?_⟩
          · dsimp only [t]; rw [MachineState.getReg_setPC]; simp [s5, dwSymOk.res, RegFile.get, E.eval]
          · intro i hi
            have hi20 : i.val < 20 := by rw [hhtL_eq] at hi; exact hi
            have htbyte : t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val) =
                s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val) := by
              unfold MachineState.getByte; dsimp only [t]; rw [MachineState.getMem_setPC, hmem5]
            rw [htbyte]
            by_cases hi10 : i.val < 10
            · have hdi := (hdigs i.val hi10).1
              simpa [extractWotsDigit_ge2_val l hl hld, hi10, w0, w1] using hdi
            · have hdi := (hdigs (i.val - 10) (by omega)).2
              have hidx : 10 + (0 + (i.val - 10)) = i.val := by omega
              rw [hidx] at hdi
              simpa [extractWotsDigit_ge2_val l hl hld, hi10, hi20, w0, w1] using hdi
      · have hdec : decodeWots l ans = none := by
          rw [hdec_eq, if_pos ⟨hw0, hw1⟩, if_neg (by rw [← hhtV_eq]; exact hsum)]
        have hne_true : (BitVec.ofNat 64 (wotsSum (extractWotsDigit l ans)) != 0x1fc#64) = true := by
          simp [bne, hhtv_bv, hsum_bv_iff, hsum]
        have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 32) := by
          simp only [s4, SymState.toState_pc, dwSymCheck.res, E.eval, CmpOp.eval,
            hs3_28', hne_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 28)) 0x10#64
        obtain ⟨t, hstF, hpct, ht10, hregsF, hmemF⟩ :=
          dw_fail_finish hcode hsubFail hretFail_code s4 hpc4
        refine ⟨10 + 1 + 6 + 11 * 10 + 2 + 2, 10 + 1 + 6 + 23 * 10 + 2 + 2, t, by omega, by omega,
          Steps.of_eq (((((hstTop0.trans hstTop1).trans hstInit).trans hstLoop).trans hstChk).trans hstF)
            (by omega) (by omega),
          by rw [hpct, hregs_s4 .x1 (by decide)],
          by rw [hdec]; exact ht10,
          hregs_s4.trans hregsF (fun _ h => h) (by decide),
          hmem_s4.trans (fun a _ => hmemF a)⟩
    · -- w1 >= 72^10 -> jump to dw_fail
      have hdec : decodeWots l ans = none := by
        rw [hdec_eq, if_neg (fun h => hw1 h.2)]
      have hpc1b : s1b.pc = base + BitVec.ofNat 64 (4 * 32) := by
        simp only [s1b, SymState.toState_pc, dwSymTop1.res, E.eval, CmpOp.eval,
          hs1_x7, hs1_x28, hult1, hw1, decide_false, Bool.not_false, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 10)) 0x58#64
      obtain ⟨t, hstF, hpct, ht10, hregsF, hmemF⟩ :=
        dw_fail_finish hcode hsubFail hretFail_code s1b hpc1b
      refine ⟨10 + 1 + 2, 10 + 1 + 2, t, by omega, by omega,
        Steps.of_eq ((hstTop0.trans hstTop1).trans hstF) (by omega) (by omega),
        by rw [hpct, hregs_1b .x1 (by decide)],
        by rw [hdec]; exact ht10,
        hregs_1b.trans hregsF (by decide) (by decide),
        fun a _ => (hmemF a).trans (hmem1b a)⟩
  · -- w0 >= 72^10 -> jump to dw_fail
    have hdec : decodeWots l ans = none := by
      rw [hdec_eq, if_neg (fun h => hw0 h.1)]
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 32) := by
      simp only [s1, SymState.toState_pc, dwSymTop0.res, E.eval, CmpOp.eval,
        hm0', hult0, hw0, decide_false, Bool.not_false, ↓reduceIte]
      exact bv_reloc_pc0 base 0x80#64
    obtain ⟨t, hstF, hpct, ht10, hregsF, hmemF⟩ :=
      dw_fail_finish hcode hsubFail hretFail_code s1 hpc1
    refine ⟨10 + 2, 10 + 2, t, by omega, by omega,
      Steps.of_eq (hstTop0.trans hstF) (by omega) (by omega),
      by rw [hpct, hregs1 .x1 (by decide)],
      by rw [hdec]; exact ht10,
      hregs1.trans hregsF (by decide) (by decide),
      fun a _ => (hmemF a).trans (hmem1 a)⟩

/-! ============================================================================
    SECTION 2B: Verified Spec for `decode_wots_56` (Radix-56, `l < 2`, `L = 21, V = 446`, 37 insns)
                and Per-Layer Dispatchers (`SG_PC_decode_wots_l`, `VR_PC_vdecode_wots_l`)
    ============================================================================ -/

/-- Shared relocatable radix-56 WOTS+C decoder body (37 instructions, identical in sign and verify). -/
def decodeWots56Code : List (BitVec 32) := (signCode.drop 673).take 37

/-- 2-instruction layer dispatcher at `SG_PC_decode_wots_l` (layer in `x3`). -/
def decodeWotsLSignDisp : List (BitVec 32) := (signCode.drop 671).take 2

/-- 2-instruction layer dispatcher at `VR_PC_vdecode_wots_l` (layer in `x22`). -/
def decodeWotsLVerifyDisp : List (BitVec 32) := (verifyCode.drop 572).take 2

set_option maxRecDepth 8000 in
theorem codeAt_decodeWots56_sign : CodeAt signImage (SG_PC_decode_wots_l + 8#64) decodeWots56Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

set_option maxRecDepth 8000 in
theorem codeAt_decodeWots56_verify : CodeAt verifyImage (VR_PC_vdecode_wots_l + 8#64) decodeWots56Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

set_option maxRecDepth 8000 in
theorem codeAt_decodeWotsLSignDisp : CodeAt signImage SG_PC_decode_wots_l decodeWotsLSignDisp :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

set_option maxRecDepth 8000 in
theorem codeAt_decodeWotsLVerifyDisp : CodeAt verifyImage VR_PC_vdecode_wots_l decodeWotsLVerifyDisp :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem rv64_divu_56 (n : Nat) (hn : n < 2 ^ 64) :
    rv64_divu (BitVec.ofNat 64 n) 56#64 = BitVec.ofNat 64 (n / 56) := by
  unfold rv64_divu
  have hne : ((56#64 : Word) == 0#64) = false := rfl
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, bv_ofNat_toNat_of_lt hn, show (56#64 : Word).toNat = 56 by rfl,
      bv_ofNat_toNat_of_lt (by omega)]

private theorem rv64_remu_56 (n : Nat) (hn : n < 2 ^ 64) :
    rv64_remu (BitVec.ofNat 64 n) 56#64 = BitVec.ofNat 64 (n % 56) := by
  unfold rv64_remu
  have hne : ((56#64 : Word) == 0#64) = false := rfl
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, bv_ofNat_toNat_of_lt hn, show (56#64 : Word).toNat = 56 by rfl,
      bv_ofNat_toNat_of_lt (by omega)]

private def d56BlkTop0  : List (BitVec 32) := (decodeWots56Code.drop 0).take 8
private def d56BlkTop1  : List (BitVec 32) := (decodeWots56Code.drop 8).take 4
private def d56BlkInit  : List (BitVec 32) := (decodeWots56Code.drop 12).take 6
private def d56BlkLoopA : List (BitVec 32) := (decodeWots56Code.drop 18).take 3
private def d56BlkLoopB : List (BitVec 32) := (decodeWots56Code.drop 22).take 3
private def d56BlkLoopC : List (BitVec 32) := (decodeWots56Code.drop 26).take 3
private def d56BlkPost0 : List (BitVec 32) := (decodeWots56Code.drop 29).take 1
private def d56BlkCheck : List (BitVec 32) := (decodeWots56Code.drop 31).take 2
private def d56BlkOk    : List (BitVec 32) := (decodeWots56Code.drop 33).take 1
private def d56BlkFail  : List (BitVec 32) := (decodeWots56Code.drop 35).take 1

shrincs_block d56SymTop0  := symRun {} d56BlkTop0 0x1000#64 10
shrincs_block d56SymTop1  := symRun {} d56BlkTop1 0x1000#64 6
shrincs_block d56SymInit  := symRun {} d56BlkInit 0x1000#64 8
shrincs_block d56SymLoopA := symRun {} d56BlkLoopA 0x1000#64 8
shrincs_block d56SymLoopB := symRun {} d56BlkLoopB 0x1000#64 8
shrincs_block d56SymLoopC := symRun {} d56BlkLoopC 0x1000#64 8
shrincs_block d56SymPost0 := symRun {} d56BlkPost0 0x1000#64 4
shrincs_block d56SymCheck := symRun {} d56BlkCheck 0x1000#64 4
shrincs_block d56SymOk    := symRun {} d56BlkOk 0x1000#64 4
shrincs_block d56SymFail  := symRun {} d56BlkFail 0x1000#64 4
shrincs_block dwlSymSignDisp   := symRun {} decodeWotsLSignDisp 0x1000#64 4
shrincs_block dwlSymVerifyDisp := symRun {} decodeWotsLVerifyDisp 0x1000#64 4

private theorem d56IndepTop0  : allPcIndep d56BlkTop0 = true := rfl
private theorem d56IndepTop1  : allPcIndep d56BlkTop1 = true := rfl
private theorem d56IndepInit  : allPcIndep d56BlkInit = true := rfl
private theorem d56IndepLoopA : allPcIndep d56BlkLoopA = true := rfl
private theorem d56IndepLoopB : allPcIndep d56BlkLoopB = true := rfl
private theorem d56IndepLoopC : allPcIndep d56BlkLoopC = true := rfl
private theorem d56IndepPost0 : allPcIndep d56BlkPost0 = true := rfl
private theorem d56IndepCheck : allPcIndep d56BlkCheck = true := rfl
private theorem d56IndepOk    : allPcIndep d56BlkOk = true := rfl
private theorem d56IndepFail  : allPcIndep d56BlkFail = true := rfl
private theorem dwlIndepSignDisp   : allPcIndep decodeWotsLSignDisp = true := rfl
private theorem dwlIndepVerifyDisp : allPcIndep decodeWotsLVerifyDisp = true := rfl

private theorem d56PresTop0  : regFilePreserved [.x5, .x6, .x7, .x28] d56SymTop0.res.st.regs = true := rfl
private theorem d56PresTop1  : regFilePreserved [.x28] d56SymTop1.res.st.regs = true := rfl
private theorem d56PresInit  : regFilePreserved [.x5, .x10, .x28, .x29, .x30] d56SymInit.res.st.regs = true := rfl
private theorem d56PresLoopA : regFilePreserved [.x11, .x28, .x31] d56SymLoopA.res.st.regs = true := rfl
private theorem d56PresLoopB : regFilePreserved [.x6, .x28, .x31] d56SymLoopB.res.st.regs = true := rfl
private theorem d56PresLoopC : regFilePreserved [.x7, .x29] d56SymLoopC.res.st.regs = true := rfl
private theorem d56PresPost0 : regFilePreserved [.x28] d56SymPost0.res.st.regs = true := rfl
private theorem d56PresCheck : regFilePreserved [.x30] d56SymCheck.res.st.regs = true := rfl
private theorem d56PresOk    : regFilePreserved [.x10] d56SymOk.res.st.regs = true := rfl
private theorem d56PresFail  : regFilePreserved [.x10] d56SymFail.res.st.regs = true := rfl
private theorem dwlPresSignDisp   : regFilePreserved [.x5] dwlSymSignDisp.res.st.regs = true := rfl
private theorem dwlPresVerifyDisp : regFilePreserved [.x5] dwlSymVerifyDisp.res.st.regs = true := rfl

private theorem d56MemNilTop0  : d56SymTop0.res.st.mem = [] := rfl
private theorem d56MemNilTop1  : d56SymTop1.res.st.mem = [] := rfl
private theorem d56MemNilInit  : d56SymInit.res.st.mem = [] := rfl
private theorem d56MemNilLoopA : d56SymLoopA.res.st.mem = [] := rfl
private theorem d56MemNilLoopB : d56SymLoopB.res.st.mem = [] := rfl
private theorem d56MemNilLoopC : d56SymLoopC.res.st.mem = [] := rfl
private theorem d56MemNilPost0 : d56SymPost0.res.st.mem = [] := rfl
private theorem d56MemNilCheck : d56SymCheck.res.st.mem = [] := rfl
private theorem d56MemNilOk    : d56SymOk.res.st.mem = [] := rfl
private theorem d56MemNilFail  : d56SymFail.res.st.mem = [] := rfl
private theorem dwlMemNilSignDisp   : dwlSymSignDisp.res.st.mem = [] := rfl
private theorem dwlMemNilVerifyDisp : dwlSymVerifyDisp.res.st.mem = [] := rfl

private theorem decode_sb_x11_x31_11 : decodeInstruction 0x01f585a3#32 = some (.base (.SB .x11 .x31 11#12)) := rfl
private theorem decode_sb_x5_x6_10   : decodeInstruction 0x00628523#32 = some (.base (.SB .x5 .x6 10#12)) := rfl

private theorem extractWotsDigit_lt2_val (l : Nat) (hl : l < 2) (ans : BitVec 256) (i : Fin 21) :
    (extractWotsDigit l ans i).val =
      if i.val < 11 then ((ans.extractLsb' 0 64).toNat / 56 ^ i.val) % 56
      else ((ans.extractLsb' 64 64).toNat / 56 ^ (i.val - 11)) % 56 := by
  rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;> fin_cases i <;> rfl

private theorem decodeWots_lt2_eq (l : Nat) (hl : l < 2) (ans : BitVec 256) :
    decodeWots l ans =
      if (ans.extractLsb' 0 64).toNat < 56 ^ 11 ∧ (ans.extractLsb' 64 64).toNat < 56 ^ 10 then
        if wotsSum (extractWotsDigit l ans) = 446 then some (extractWotsDigit l ans) else none
      else none := by
  rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;> rfl

private theorem wotsSum_extractWotsDigit_lt2 (l : Nat) (hl : l < 2) (ans : BitVec 256)
    (hw0 : (ans.extractLsb' 0 64).toNat < 56 ^ 11) :
    wotsSum (extractWotsDigit l ans) =
      (∑ j ∈ Finset.range 10,
        (((ans.extractLsb' 0 64).toNat / 56 ^ j) % 56 +
         ((ans.extractLsb' 64 64).toNat / 56 ^ j) % 56)) +
      (ans.extractLsb' 0 64).toNat / 56 ^ 10 := by
  unfold wotsSum
  have h1 : (∑ i : Fin 21, (extractWotsDigit l ans i).val) =
      ∑ i : Fin 21, if h : i.val < 21 then (extractWotsDigit l ans ⟨i.val, h⟩).val else 0 :=
    Finset.sum_congr rfl fun i _ => by simp
  rw [h1, Fin.sum_univ_eq_sum_range (fun i => if h : i < 21 then (extractWotsDigit l ans ⟨i, h⟩).val else 0) 21,
      show Finset.range 21 = Finset.range (11 + 10) from rfl, Finset.sum_range_add,
      show Finset.range 11 = Finset.range (10 + 1) from rfl, Finset.sum_range_succ]
  have hdig10 : (if h : 10 < 21 then (extractWotsDigit l ans ⟨10, h⟩).val else 0) =
      (ans.extractLsb' 0 64).toNat / 56 ^ 10 := by
    have hlt56 : (ans.extractLsb' 0 64).toNat / 56 ^ 10 < 56 := by
      have : 56 ^ 11 = 56 ^ 10 * 56 := by decide
      omega
    rw [dif_pos (by decide), extractWotsDigit_lt2_val l hl, if_pos (by decide)]
    exact Nat.mod_eq_of_lt hlt56
  have hlo : (∑ j ∈ Finset.range 10, if h : j < 21 then (extractWotsDigit l ans ⟨j, h⟩).val else 0) =
      ∑ j ∈ Finset.range 10, ((ans.extractLsb' 0 64).toNat / 56 ^ j) % 56 := by
    apply Finset.sum_congr rfl; intro j hj
    have hj10 : j < 10 := Finset.mem_range.mp hj
    simp [extractWotsDigit_lt2_val l hl, show j < 21 by omega, show j < 11 by omega]
  have hhi : (∑ j ∈ Finset.range 10, if h : 11 + j < 21 then (extractWotsDigit l ans ⟨11 + j, h⟩).val else 0) =
      ∑ j ∈ Finset.range 10, ((ans.extractLsb' 64 64).toNat / 56 ^ j) % 56 := by
    apply Finset.sum_congr rfl; intro j hj
    have hj10 : j < 10 := Finset.mem_range.mp hj
    simp [extractWotsDigit_lt2_val l hl, show 11 + j < 21 by omega, show ¬ (11 + j < 11) by omega]
  rw [hdig10, hlo, hhi, Finset.sum_add_distrib]; omega

private theorem d56_iter_spec {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWots56Code)
    (hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) d56BlkLoopA)
    (hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) d56BlkLoopB)
    (hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) d56BlkLoopC)
    (hsb0_code : decodeWots56Code[21]? = some 0x01f58023#32)
    (hsb11_code : decodeWots56Code[25]? = some 0x01f585a3#32)
    (w0 w1 : Word) (i acc : Nat) (hi : i < 10)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 18))
    (hx5 : s.getReg .x5 = ADDR_DIGITS)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 (w0.toNat / 56 ^ i))
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 (w1.toNat / 56 ^ i))
    (hx10 : s.getReg .x10 = 56#64)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 acc)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 i)
    (hx30 : s.getReg .x30 = 10#64) :
    let d0 := (w0.toNat / 56 ^ i) % 56
    let d1 := (w1.toNat / 56 ^ i) % 56
    ∃ t : MachineState,
      Steps image s 11 23 t ∧
      t.pc = (if i + 1 < 10 then base + BitVec.ofNat 64 (4 * 18) else base + BitVec.ofNat 64 (4 * 29)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (w0.toNat / 56 ^ (i + 1)) ∧
      t.getReg .x7 = BitVec.ofNat 64 (w1.toNat / 56 ^ (i + 1)) ∧
      t.getReg .x28 = BitVec.ofNat 64 (acc + (d0 + d1)) ∧
      t.getReg .x29 = BitVec.ofNat 64 (i + 1) ∧
      (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = d0 ∧
      (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (11 + i))).toNat = d1 ∧
      (∀ a : Word, a ≠ ADDR_DIGITS + BitVec.ofNat 64 i →
        a ≠ ADDR_DIGITS + BitVec.ofNat 64 (11 + i) → t.getByte a = s.getByte a) ∧
      RegsPreserved [.x6, .x7, .x11, .x28, .x29, .x31] s t ∧
      MemEqOutside decodeWotsMem s t := by
  have hw0_lt : w0.toNat / 56 ^ i < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) w0.isLt
  have hw1_lt : w1.toNat / 56 ^ i < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) w1.isLt
  set d0 := (w0.toNat / 56 ^ i) % 56
  set d1 := (w1.toNat / 56 ^ i) % 56
  have hd0_bv : rv64_remu (BitVec.ofNat 64 (w0.toNat / 56 ^ i)) 56#64 = BitVec.ofNat 64 d0 :=
    rv64_remu_56 _ hw0_lt
  have hd1_bv : rv64_remu (BitVec.ofNat 64 (w1.toNat / 56 ^ i)) 56#64 = BitVec.ofNat 64 d1 :=
    rv64_remu_56 _ hw1_lt
  have hq0_bv : rv64_divu (BitVec.ofNat 64 (w0.toNat / 56 ^ i)) 56#64 =
      BitVec.ofNat 64 (w0.toNat / 56 ^ (i + 1)) := by
    rw [rv64_divu_56 _ hw0_lt, Nat.div_div_eq_div_mul, ← pow_succ]
  have hq1_bv : rv64_divu (BitVec.ofNat 64 (w1.toNat / 56 ^ i)) 56#64 =
      BitVec.ofNat 64 (w1.toNat / 56 ^ (i + 1)) := by
    rw [rv64_divu_56 _ hw1_lt, Nat.div_div_eq_div_mul, ← pow_succ]
  -- 1. d56BlkLoopA (3 steps)
  have hstA : Steps image s 3 6 _ := symRun_reloc d56SymLoopA d56IndepLoopA hsubA s hpc trivial
  set s1 := d56SymLoopA.res.st.toState s
    (d56SymLoopA.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 18) - 0x1000#64))
  have hregs1 : RegsPreserved [.x11, .x28, .x31] s s1 := SymState.regsPreserved d56PresLoopA s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil d56MemNilLoopA s _
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 21) := by
    simp only [s1, SymState.toState_pc, d56SymLoopA.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 18)) 0xc#64
  have hs1_x11 : s1.getReg .x11 = ADDR_DIGITS + BitVec.ofNat 64 i := by
    simp only [s1, SymState.toState_getReg, d56SymLoopA.res, RegFile.get, E.eval, BinOp.eval, hx5, hx29]
  have hs1_x28 : s1.getReg .x28 = BitVec.ofNat 64 (acc + d0) := by
    simp only [s1, SymState.toState_getReg, d56SymLoopA.res, RegFile.get, E.eval, BinOp.eval,
      hx6, hx10, hx28, hd0_bv, bv_ofNat_add]
  have hs1_x31 : s1.getReg .x31 = BitVec.ofNat 64 d0 := by
    simp only [s1, SymState.toState_getReg, d56SymLoopA.res, RegFile.get, E.eval, BinOp.eval,
      hx6, hx10, hd0_bv]
  -- 2. sb x31, 0(x11) (1 step)
  have hfsb0 : fetch image s1 = some (.base (.SB .x11 .x31 0#12)) := by
    rw [CodeAt.fetch_at hcode 21 _ hsb0_code s1 hpc1, decode_sb_x11_x31_0]
  have haddr0 : s1.getReg .x11 + signExtend12 0#12 = ADDR_DIGITS + BitVec.ofNat 64 i := by
    rw [hs1_x11]; simp [signExtend12]
  have hval0 : accessValid (s1.getReg .x11 + signExtend12 0#12) 1 = true := by
    rw [haddr0]; exact accessValid_digits_byte (by omega)
  have hstSb0 := Steps.of_sb hfsb0 hval0
  set s2 := (s1.setByte (s1.getReg .x11 + signExtend12 0#12) ((s1.getReg .x31).truncate 8)).setPC (s1.pc + 4#64)
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 22) := by
    change s1.pc + 4#64 = _; rw [hpc1, BitVec.add_assoc]; rfl
  have hregs2 : RegsPreserved [] s1 s2 :=
    (setByte_regsPreserved [] s1 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (fun _ h => h)
  -- 3. d56BlkLoopB (3 steps)
  have hstB : Steps image s2 3 9 _ := symRun_reloc d56SymLoopB d56IndepLoopB hsubB s2 hpc2 trivial
  set s3 := d56SymLoopB.res.st.toState s2
    (d56SymLoopB.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 22) - 0x1000#64))
  have hregs3 : RegsPreserved [.x6, .x28, .x31] s2 s3 := SymState.regsPreserved d56PresLoopB s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil d56MemNilLoopB s2 _
  have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 25) := by
    simp only [s3, SymState.toState_pc, d56SymLoopB.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 22)) 0xc#64
  have hs2_x6 : s2.getReg .x6 = BitVec.ofNat 64 (w0.toNat / 56 ^ i) := by
    rw [hregs2 .x6 (by simp), hregs1 .x6 (by decide), hx6]
  have hs2_x7 : s2.getReg .x7 = BitVec.ofNat 64 (w1.toNat / 56 ^ i) := by
    rw [hregs2 .x7 (by simp), hregs1 .x7 (by decide), hx7]
  have hs2_x10 : s2.getReg .x10 = 56#64 := by
    rw [hregs2 .x10 (by simp), hregs1 .x10 (by decide), hx10]
  have hs2_x28 : s2.getReg .x28 = BitVec.ofNat 64 (acc + d0) := by
    rw [hregs2 .x28 (by simp), hs1_x28]
  have hs2_x11 : s2.getReg .x11 = ADDR_DIGITS + BitVec.ofNat 64 i := by
    rw [hregs2 .x11 (by simp), hs1_x11]
  have hs3_x6 : s3.getReg .x6 = BitVec.ofNat 64 (w0.toNat / 56 ^ (i + 1)) := by
    simp only [s3, SymState.toState_getReg, d56SymLoopB.res, RegFile.get, E.eval, BinOp.eval,
      hs2_x6, hs2_x10, hq0_bv]
  have hs3_x28 : s3.getReg .x28 = BitVec.ofNat 64 (acc + (d0 + d1)) := by
    simp only [s3, SymState.toState_getReg, d56SymLoopB.res, RegFile.get, E.eval, BinOp.eval,
      hs2_x7, hs2_x10, hs2_x28, hd1_bv, bv_ofNat_add]
    congr 1; omega
  have hs3_x31 : s3.getReg .x31 = BitVec.ofNat 64 d1 := by
    simp only [s3, SymState.toState_getReg, d56SymLoopB.res, RegFile.get, E.eval, BinOp.eval,
      hs2_x7, hs2_x10, hd1_bv]
  have hs3_x11 : s3.getReg .x11 = ADDR_DIGITS + BitVec.ofNat 64 i := by
    rw [hregs3 .x11 (by decide), hs2_x11]
  -- 4. sb x31, 11(x11) (1 step)
  have hfsb11 : fetch image s3 = some (.base (.SB .x11 .x31 11#12)) := by
    rw [CodeAt.fetch_at hcode 25 _ hsb11_code s3 hpc3, decode_sb_x11_x31_11]
  have haddr11 : s3.getReg .x11 + signExtend12 11#12 = ADDR_DIGITS + BitVec.ofNat 64 (11 + i) := by
    rw [hs3_x11, show signExtend12 11#12 = BitVec.ofNat 64 11 by rfl, BitVec.add_assoc, bv_ofNat_add]
    congr 2; omega
  have hval11 : accessValid (s3.getReg .x11 + signExtend12 11#12) 1 = true := by
    rw [haddr11]; exact accessValid_digits_byte (by omega)
  have hstSb11 := Steps.of_sb hfsb11 hval11
  set s4 := (s3.setByte (s3.getReg .x11 + signExtend12 11#12) ((s3.getReg .x31).truncate 8)).setPC (s3.pc + 4#64)
  have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 26) := by
    change s3.pc + 4#64 = _; rw [hpc3, BitVec.add_assoc]; rfl
  have hregs4 : RegsPreserved [] s3 s4 :=
    (setByte_regsPreserved [] s3 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (fun _ h => h)
  -- 5. d56BlkLoopC (3 steps)
  have hstC : Steps image s4 3 6 _ := symRun_reloc d56SymLoopC d56IndepLoopC hsubC s4 hpc4 trivial
  set s5 := d56SymLoopC.res.st.toState s4
    (d56SymLoopC.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 26) - 0x1000#64))
  have hregs5 : RegsPreserved [.x7, .x29] s4 s5 := SymState.regsPreserved d56PresLoopC s4 _
  have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil d56MemNilLoopC s4 _
  have hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 (w1.toNat / 56 ^ i) := by
    rw [hregs4 .x7 (by simp), hregs3 .x7 (by decide), hs2_x7]
  have hs4_x10 : s4.getReg .x10 = 56#64 := by
    rw [hregs4 .x10 (by simp), hregs3 .x10 (by decide), hs2_x10]
  have hs4_x29 : s4.getReg .x29 = BitVec.ofNat 64 i := by
    rw [hregs4 .x29 (by simp), hregs3 .x29 (by decide), hregs2 .x29 (by simp),
        hregs1 .x29 (by decide), hx29]
  have hs4_x30 : s4.getReg .x30 = 10#64 := by
    rw [hregs4 .x30 (by simp), hregs3 .x30 (by decide), hregs2 .x30 (by simp),
        hregs1 .x30 (by decide), hx30]
  have hslt_i : BitVec.slt (BitVec.ofNat 64 (i + 1)) 10#64 = decide (i + 1 < 10) :=
    bv_ofNat_slt (by omega) (by decide)
  have hpc5 : s5.pc = (if i + 1 < 10 then base + BitVec.ofNat 64 (4 * 18)
      else base + BitVec.ofNat 64 (4 * 29)) := by
    simp only [s5, SymState.toState_pc, d56SymLoopC.res, E.eval, CmpOp.eval, BinOp.eval,
      hs4_x29, hs4_x30, bv_ofNat_add, hslt_i]
    by_cases h : i + 1 < 10
    · simp only [h, decide_true, ↓reduceIte]
      simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) 0xffffffffffffffe0#64
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) 0xc#64
  have hregs_s5 : RegsPreserved [.x6, .x7, .x11, .x28, .x29, .x31] s s5 :=
    (((hregs1.trans hregs2 (fun _ h => h) (by simp)).trans hregs3 (by decide) (by decide)).trans
      hregs4 (fun _ h => h) (by simp)).trans hregs5 (fun _ h => h) (by decide)
  have hgetByte5 : ∀ a, s5.getByte a =
      ((s1.setByte (ADDR_DIGITS + BitVec.ofNat 64 i) ((BitVec.ofNat 64 d0).truncate 8)).setByte
        (ADDR_DIGITS + BitVec.ofNat 64 (11 + i)) ((BitVec.ofNat 64 d1).truncate 8)).getByte a := by
    intro a
    unfold MachineState.getByte
    rw [hmem5]; dsimp only [s4]; rw [MachineState.getMem_setPC, haddr11, hs3_x31]
    have hmeq : s3.getMem = (s1.setByte (ADDR_DIGITS + BitVec.ofNat 64 i)
        ((BitVec.ofNat 64 d0).truncate 8)).getMem := by
      funext x; rw [hmem3]; dsimp only [s2]; rw [MachineState.getMem_setPC, haddr0, hs1_x31]
    have hset : (s3.setByte (ADDR_DIGITS + BitVec.ofNat 64 (11 + i)) ((BitVec.ofNat 64 d1).truncate 8)).getMem =
        ((s1.setByte (ADDR_DIGITS + BitVec.ofNat 64 i) ((BitVec.ofNat 64 d0).truncate 8)).setByte
          (ADDR_DIGITS + BitVec.ofNat 64 (11 + i)) ((BitVec.ofNat 64 d1).truncate 8)).getMem := by
      have hmemEq : s3.mem = (s1.setByte (ADDR_DIGITS + BitVec.ofNat 64 i)
          ((BitVec.ofNat 64 d0).truncate 8)).mem := hmeq
      funext x
      simp only [MachineState.getMem, MachineState.setByte, MachineState.setMem, hmemEq]
    rw [congrFun hset]
  have hmem_s5 : MemEqOutside decodeWotsMem s s5 := by
    intro a ha
    rw [hmem5]; dsimp only [s4]; rw [MachineState.getMem_setPC, haddr11]
    rw [setByte_digits_wotsMem s3 (by omega) _ a ha, hmem3 a]
    dsimp only [s2]; rw [MachineState.getMem_setPC, haddr0]
    rw [setByte_digits_wotsMem s1 (by omega) _ a ha, hmem1 a]
  refine ⟨s5, Steps.of_eq ((((hstA.trans hstSb0).trans hstB).trans hstSb11).trans hstC) rfl rfl,
    hpc5,
    by rw [hregs5 .x6 (by decide), hregs4 .x6 (by simp), hs3_x6],
    by simp only [s5, SymState.toState_getReg, d56SymLoopC.res, RegFile.get, E.eval, BinOp.eval,
         hs4_x7, hs4_x10, hq1_bv],
    by rw [hregs5 .x28 (by decide), hregs4 .x28 (by simp), hs3_x28],
    by simp only [s5, SymState.toState_getReg, d56SymLoopC.res, RegFile.get, E.eval, BinOp.eval,
         hs4_x29, bv_ofNat_add],
    ?_, ?_, ?_, hregs_s5, hmem_s5⟩
  · rw [hgetByte5, getByte_setByte_ne _ _ _ _ (digits_addr_ne (by omega) (by omega) (by omega)),
        getByte_setByte_eq]
    exact bv_truncate8_ofNat_toNat (lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  · rw [hgetByte5, getByte_setByte_eq]
    exact bv_truncate8_ofNat_toNat (lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  · intro a hne0 hne11
    rw [hgetByte5, getByte_setByte_ne _ _ _ _ hne11, getByte_setByte_ne _ _ _ _ hne0]
    unfold MachineState.getByte; rw [hmem1]

private theorem d56_loop {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWots56Code)
    (hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) d56BlkLoopA)
    (hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) d56BlkLoopB)
    (hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) d56BlkLoopC)
    (hsb0_code : decodeWots56Code[21]? = some 0x01f58023#32)
    (hsb11_code : decodeWots56Code[25]? = some 0x01f585a3#32)
    (w0 w1 : Word) :
    ∀ (rem i acc : Nat) (s : MachineState),
      1 ≤ rem → i + rem = 10 →
      s.pc = base + BitVec.ofNat 64 (4 * 18) →
      s.getReg .x5 = ADDR_DIGITS →
      s.getReg .x6 = BitVec.ofNat 64 (w0.toNat / 56 ^ i) →
      s.getReg .x7 = BitVec.ofNat 64 (w1.toNat / 56 ^ i) →
      s.getReg .x10 = 56#64 →
      s.getReg .x28 = BitVec.ofNat 64 acc →
      s.getReg .x29 = BitVec.ofNat 64 i →
      s.getReg .x30 = 10#64 →
      ∃ t : MachineState,
        Steps image s (11 * rem) (23 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 29) ∧
        t.getReg .x6 = BitVec.ofNat 64 (w0.toNat / 56 ^ (i + rem)) ∧
        t.getReg .x28 = BitVec.ofNat 64 (acc + ∑ k ∈ Finset.range rem,
          ((w0.toNat / 56 ^ (i + k)) % 56 + (w1.toNat / 56 ^ (i + k)) % 56)) ∧
        (∀ k < rem,
          (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (i + k))).toNat = (w0.toNat / 56 ^ (i + k)) % 56 ∧
          (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (11 + (i + k)))).toNat = (w1.toNat / 56 ^ (i + k)) % 56) ∧
        (∀ a : Word, (∀ k < rem, a ≠ ADDR_DIGITS + BitVec.ofNat 64 (i + k) ∧
          a ≠ ADDR_DIGITS + BitVec.ofNat 64 (11 + (i + k))) → t.getByte a = s.getByte a) ∧
        RegsPreserved [.x6, .x7, .x11, .x28, .x29, .x31] s t ∧
        MemEqOutside decodeWotsMem s t := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro i acc s _ hir hpc hx5 hx6 hx7 hx10 hx28 hx29 hx30
    obtain ⟨s1, hst1, hpc1, hs1_6, hs1_7, hs1_28, hs1_29, hb0, hb11, hbne, hregs1, hmem1⟩ :=
      d56_iter_spec hcode hsubA hsubB hsubC hsb0_code hsb11_code w0 w1 i acc (by omega)
        s hpc hx5 hx6 hx7 hx10 hx28 hx29 hx30
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero]
    cases rem' with
    | zero =>
      have hnotlt : ¬ (i + 1 < 10) := by omega
      simp only [hnotlt, ↓reduceIte] at hpc1
      refine ⟨s1, Steps.of_eq hst1 (by omega) (by omega), hpc1, hs1_6,
        by simpa using hs1_28,
        fun k hk => by have hk0 : k = 0 := (by omega); subst hk0; simpa using ⟨hb0, hb11⟩,
        fun a ha => hbne a (by simpa using (ha 0 (by omega)).1) (by simpa using (ha 0 (by omega)).2),
        hregs1, hmem1⟩
    | succ rem'' =>
      have hlt : i + 1 < 10 := by omega
      simp only [hlt, ↓reduceIte] at hpc1
      set d0 := (w0.toNat / 56 ^ i) % 56
      set d1 := (w1.toNat / 56 ^ i) % 56
      obtain ⟨t, hstRest, hpct, ht6, ht28, hdigsRest, hbytesRest, hregsRest, hmemRest⟩ :=
        ih (i + 1) (acc + (d0 + d1)) s1 (by omega) (by omega) hpc1
          (by rw [hregs1 .x5 (by decide), hx5]) hs1_6 hs1_7
          (by rw [hregs1 .x10 (by decide), hx10]) hs1_28 hs1_29
          (by rw [hregs1 .x30 (by decide), hx30])
      refine ⟨t, Steps.of_eq (hst1.trans hstRest) (by omega) (by omega), hpct,
        by simpa [show i + 1 + (rem'' + 1) = i + (rem'' + 1 + 1) by omega] using ht6,
        ?_, ?_, ?_,
        hregs1.trans hregsRest (fun _ h => h) (fun _ h => h), hmem1.trans hmemRest⟩
      · rw [ht28]; congr 1
        have hshift : (∑ k ∈ Finset.range (rem'' + 1),
              ((w0.toNat / 56 ^ (i + (k + 1))) % 56 + (w1.toNat / 56 ^ (i + (k + 1))) % 56)) =
            ∑ k ∈ Finset.range (rem'' + 1),
              ((w0.toNat / 56 ^ (i + 1 + k)) % 56 + (w1.toNat / 56 ^ (i + 1 + k)) % 56) := by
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
          have hkeep11 : t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (11 + i)) = s1.getByte (ADDR_DIGITS + BitVec.ofNat 64 (11 + i)) :=
            hbytesRest _ fun k' hk' =>
              ⟨digits_addr_ne (by omega) (by omega) (by omega),
               digits_addr_ne (by omega) (by omega) (by omega)⟩
          rw [hkeep0, hkeep11]; exact ⟨hb0, hb11⟩
        | succ k' =>
          have hsub := hdigsRest k' (by omega)
          rwa [show i + 1 + k' = i + (k' + 1) by omega] at hsub
      · intro a ha
        rw [hbytesRest a fun k hk => by
          simpa [show i + (k + 1) = i + 1 + k by omega] using ha (k + 1) (by omega)]
        exact hbne a (by simpa using (ha 0 (by omega)).1) (by simpa using (ha 0 (by omega)).2)

private theorem d56_fail_finish {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWots56Code)
    (hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * 35)) d56BlkFail)
    (hretFail_code : decodeWots56Code[36]? = some 0x00008067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 35)) :
    ∃ t : MachineState,
      Steps image s 2 2 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = 0#64 ∧
      RegsPreserved [.x10] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hstFail : Steps image s 1 1 _ := symRun_reloc d56SymFail d56IndepFail hsubFail s hpc trivial
  set s2 := d56SymFail.res.st.toState s
    (d56SymFail.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 35) - 0x1000#64))
  have hregs2 : RegsPreserved [.x10] s s2 := SymState.regsPreserved d56PresFail s _
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := SymState.memEq_of_nil d56MemNilFail s _
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 36) := by
    simp only [s2, SymState.toState_pc, d56SymFail.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 35)) 4#64
  have hstRet := Steps.of_ret hcode 36 hretFail_code s2 hpc2
  set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
  refine ⟨t, Steps.of_eq (hstFail.trans hstRet) rfl rfl,
    by change s2.getReg .x1 &&& ~~~1#64 = _; rw [hregs2 .x1 (by decide)],
    by dsimp only [t]; rw [MachineState.getReg_setPC]; simp [s2, d56SymFail.res, RegFile.get, E.eval],
    hregs2.trans (setPC_regsPreserved [] s2 _) (fun _ h => h) (by simp),
    fun a => by dsimp only [t]; rw [MachineState.getMem_setPC, hmem2]⟩

/-- Verified relocatable RV64IM specification for the radix-56 WOTS+C decoder (`l < 2`, `L = 21, V = 446`, 37 insns, `≤ 134` steps, `≤ 254` cycles). -/
theorem decodeWots56_spec {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWots56Code)
    (l : Nat) (hl : l < 2) (ans : BitVec 256)
    (s : MachineState) (hpc : s.pc = base)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 134 ∧ c ≤ 254 ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (match decodeWots l ans with
       | some v => t.getReg .x10 = 1#64 ∧
           ∀ i : Fin 21, i.val < htL l →
             (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = (v i).val
       | none => t.getReg .x10 = 0#64) ∧
      RegsPreserved decodeWotsClob s t ∧
      MemEqOutside decodeWotsMem s t := by
  have hhtV_eq : htV l = 446 := by simp [htV, hl]
  have hdec_eq := decodeWots_lt2_eq l hl ans
  have hsb0_code : decodeWots56Code[21]? = some 0x01f58023#32 := rfl
  have hsb11_code : decodeWots56Code[25]? = some 0x01f585a3#32 := rfl
  have hsb10_code : decodeWots56Code[30]? = some 0x00628523#32 := rfl
  have hretOk_code : decodeWots56Code[34]? = some 0x00008067#32 := rfl
  have hretFail_code : decodeWots56Code[36]? = some 0x00008067#32 := rfl
  have hsubTop0  : CodeAt image base d56BlkTop0 := by simpa [d56BlkTop0] using CodeAt.sub hcode 0 8 (by decide)
  have hsubTop1  : CodeAt image (base + BitVec.ofNat 64 (4 * 8)) d56BlkTop1 := CodeAt.sub hcode 8 4 (by decide)
  have hsubInit  : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) d56BlkInit := CodeAt.sub hcode 12 6 (by decide)
  have hsubA     : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) d56BlkLoopA := CodeAt.sub hcode 18 3 (by decide)
  have hsubB     : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) d56BlkLoopB := CodeAt.sub hcode 22 3 (by decide)
  have hsubC     : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) d56BlkLoopC := CodeAt.sub hcode 26 3 (by decide)
  have hsubPost0 : CodeAt image (base + BitVec.ofNat 64 (4 * 29)) d56BlkPost0 := CodeAt.sub hcode 29 1 (by decide)
  have hsubCheck : CodeAt image (base + BitVec.ofNat 64 (4 * 31)) d56BlkCheck := CodeAt.sub hcode 31 2 (by decide)
  have hsubOk    : CodeAt image (base + BitVec.ofNat 64 (4 * 33)) d56BlkOk := CodeAt.sub hcode 33 1 (by decide)
  have hsubFail  : CodeAt image (base + BitVec.ofNat 64 (4 * 35)) d56BlkFail := CodeAt.sub hcode 35 1 (by decide)
  set w0 := ans.extractLsb' 0 64
  set w1 := ans.extractLsb' 64 64
  have hm0' : s.getMem 0x1200#64 = w0 := hm0
  have hm1' : s.getMem 0x1208#64 = w1 := hm1
  have hcap0_val : (0xebb7392e00000000#64 : Word).toNat = 56 ^ 11 := by decide
  have hcap1_val : (0x04358ebc40000000#64 : Word).toNat = 56 ^ 10 := by decide
  -- 1. d56BlkTop0 (8 steps): load w0, w1, cap0 = 56^11, bgeu w0, cap0, fail
  have hoblTop0 : d56SymTop0.res.obligs s := by
    simp [Result.obligs, d56SymTop0.res, Oblig.all]
  have hstTop0 : Steps image s 8 8 _ := symRun_reloc d56SymTop0 d56IndepTop0 hsubTop0 s hpc hoblTop0
  set s1 := d56SymTop0.res.st.toState s (d56SymTop0.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6, .x7, .x28] s s1 := SymState.regsPreserved d56PresTop0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil d56MemNilTop0 s _
  have hult0 : BitVec.ult w0 0xebb7392e00000000#64 = decide (w0.toNat < 56 ^ 11) := by
    rw [bv_ult_eq, hcap0_val]
  by_cases hw0 : w0.toNat < 56 ^ 11
  · have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 8) := by
      simp only [s1, SymState.toState_pc, d56SymTop0.res, E.eval, CmpOp.eval,
        hm0', hult0, hw0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc0 base 0x20#64
    have hs1_x6 : s1.getReg .x6 = w0 := by
      simp [s1, d56SymTop0.res, RegFile.get, E.eval, hm0']
    have hs1_x7 : s1.getReg .x7 = w1 := by
      simp [s1, d56SymTop0.res, RegFile.get, E.eval, hm1']
    -- 2. d56BlkTop1 (4 steps): cap1 = 56^10, bgeu w1, cap1, fail
    have hstTop1 : Steps image s1 4 4 _ := symRun_reloc d56SymTop1 d56IndepTop1 hsubTop1 s1 hpc1 trivial
    set s1b := d56SymTop1.res.st.toState s1
      (d56SymTop1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 8) - 0x1000#64))
    have hregs1b : RegsPreserved [.x28] s1 s1b := SymState.regsPreserved d56PresTop1 s1 _
    have hmem1b : ∀ a, s1b.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil d56MemNilTop1 s1 _ a).trans (hmem1 a)
    have hregs_1b : RegsPreserved [.x5, .x6, .x7, .x28] s s1b :=
      hregs1.trans hregs1b (fun _ h => h) (by decide)
    have hult1 : BitVec.ult w1 0x04358ebc40000000#64 = decide (w1.toNat < 56 ^ 10) := by
      rw [bv_ult_eq, hcap1_val]
    by_cases hw1 : w1.toNat < 56 ^ 10
    · have hpc1b : s1b.pc = base + BitVec.ofNat 64 (4 * 12) := by
        simp only [s1b, SymState.toState_pc, d56SymTop1.res, E.eval, CmpOp.eval,
          hs1_x7, hult1, hw1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 8)) 0x10#64
      -- 3. d56BlkInit (6 steps)
      have hstInit : Steps image s1b 6 6 _ := symRun_reloc d56SymInit d56IndepInit hsubInit s1b hpc1b trivial
      set s2 := d56SymInit.res.st.toState s1b
        (d56SymInit.res.pc.eval s1b + (base + BitVec.ofNat 64 (4 * 12) - 0x1000#64))
      have hregs2 : RegsPreserved [.x5, .x10, .x28, .x29, .x30] s1b s2 := SymState.regsPreserved d56PresInit s1b _
      have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil d56MemNilInit s1b _ a).trans (hmem1b a)
      have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 18) := by
        simp only [s2, SymState.toState_pc, d56SymInit.res, E.eval]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 12)) 0x18#64
      have hs2_x5 : s2.getReg .x5 = ADDR_DIGITS := by simp [s2, d56SymInit.res, RegFile.get, E.eval, ADDR_DIGITS]
      -- 4. d56_loop (110 steps, 230 cycles)
      obtain ⟨s3, hstLoop, hpc3, hs3_6, hs3_28, hdigs, _, hregs3, hmem3⟩ :=
        d56_loop hcode hsubA hsubB hsubC hsb0_code hsb11_code w0 w1 10 0 0 s2 (by omega) rfl hpc2
          hs2_x5
          (by rw [hregs2 .x6 (by decide), hregs1b .x6 (by decide), hs1_x6]; simp [BitVec.ofNat_toNat])
          (by rw [hregs2 .x7 (by decide), hregs1b .x7 (by decide), hs1_x7]; simp [BitVec.ofNat_toNat])
          (by simp [s2, d56SymInit.res, RegFile.get, E.eval])
          (by simp [s2, d56SymInit.res, RegFile.get, E.eval])
          (by simp [s2, d56SymInit.res, RegFile.get, E.eval])
          (by simp [s2, d56SymInit.res, RegFile.get, E.eval])
      -- 5a. d56BlkPost0 (1 step): x28 += x6 (remaining digit 10)
      have hstPost0 : Steps image s3 1 1 _ := symRun_reloc d56SymPost0 d56IndepPost0 hsubPost0 s3 hpc3 trivial
      set s3a := d56SymPost0.res.st.toState s3
        (d56SymPost0.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 29) - 0x1000#64))
      have hregs3a : RegsPreserved [.x28] s3 s3a := SymState.regsPreserved d56PresPost0 s3 _
      have hmem3a : ∀ a, s3a.getMem a = s3.getMem a := SymState.memEq_of_nil d56MemNilPost0 s3 _
      have hpc3a : s3a.pc = base + BitVec.ofNat 64 (4 * 30) := by
        simp only [s3a, SymState.toState_pc, d56SymPost0.res, E.eval]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 29)) 4#64
      have hs3a_x5 : s3a.getReg .x5 = ADDR_DIGITS := by
        rw [hregs3a .x5 (by decide), hregs3 .x5 (by decide), hs2_x5]
      have hs3a_x6 : s3a.getReg .x6 = BitVec.ofNat 64 (w0.toNat / 56 ^ 10) := by
        rw [hregs3a .x6 (by decide)]; simpa using hs3_6
      have hs3a_x28 : s3a.getReg .x28 = BitVec.ofNat 64 (wotsSum (extractWotsDigit l ans)) := by
        simp only [s3a, SymState.toState_getReg, d56SymPost0.res, RegFile.get, E.eval, BinOp.eval,
          hs3_28, hs3_6, bv_ofNat_add]
        rw [wotsSum_extractWotsDigit_lt2 l hl ans hw0]; simp [w0, w1]
      -- 5b. sb x6, 10(x5) (1 step): write digit 10 to ADDR_DIGITS + 10
      have hfsb10 : fetch image s3a = some (.base (.SB .x5 .x6 10#12)) := by
        rw [CodeAt.fetch_at hcode 30 _ hsb10_code s3a hpc3a, decode_sb_x5_x6_10]
      have haddr10 : s3a.getReg .x5 + signExtend12 10#12 = ADDR_DIGITS + BitVec.ofNat 64 10 := by
        rw [hs3a_x5]; rfl
      have hval10 : accessValid (s3a.getReg .x5 + signExtend12 10#12) 1 = true := by
        rw [haddr10]; exact accessValid_digits_byte (by omega)
      have hstSb10 := Steps.of_sb hfsb10 hval10
      set s3b := (s3a.setByte (s3a.getReg .x5 + signExtend12 10#12) ((s3a.getReg .x6).truncate 8)).setPC (s3a.pc + 4#64)
      have hpc3b : s3b.pc = base + BitVec.ofNat 64 (4 * 31) := by
        change s3a.pc + 4#64 = _; rw [hpc3a, BitVec.add_assoc]; rfl
      have hregs3b : RegsPreserved [] s3a s3b :=
        (setByte_regsPreserved [] s3a _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (fun _ h => h)
      have hs3b_x28 : s3b.getReg .x28 = BitVec.ofNat 64 (wotsSum (extractWotsDigit l ans)) := by
        rw [hregs3b .x28 (by simp), hs3a_x28]
      -- 6. d56BlkCheck (2 steps): compare sum with htV l = 446
      have hstChk : Steps image s3b 2 2 _ := symRun_reloc d56SymCheck d56IndepCheck hsubCheck s3b hpc3b trivial
      set s4 := d56SymCheck.res.st.toState s3b
        (d56SymCheck.res.pc.eval s3b + (base + BitVec.ofNat 64 (4 * 31) - 0x1000#64))
      have hregs4 : RegsPreserved [.x30] s3b s4 := SymState.regsPreserved d56PresCheck s3b _
      have hmem4 : ∀ a, s4.getMem a = s3b.getMem a := SymState.memEq_of_nil d56MemNilCheck s3b _
      have hregs_s4 : RegsPreserved decodeWotsClob s s4 :=
        ((((hregs_1b.trans hregs2 (by decide) (by decide)).trans hregs3 (fun _ h => h) (by decide)).trans
          hregs3a (fun _ h => h) (by decide)).trans hregs3b (fun _ h => h) (by simp)).trans
            hregs4 (fun _ h => h) (by decide)
      have hmem_s2 : MemEqOutside decodeWotsMem s s2 := fun a _ => hmem2 a
      have hmem_s3b : MemEqOutside decodeWotsMem s3 s3b := fun a ha => by
        dsimp only [s3b]; rw [MachineState.getMem_setPC, haddr10]
        rw [setByte_digits_wotsMem s3a (by omega) _ a ha, hmem3a a]
      have hmem_s4 : MemEqOutside decodeWotsMem s s4 :=
        (hmem_s2.trans (hmem3.trans hmem_s3b)).trans (fun a _ => hmem4 a)
      have hsum_bv_iff : (BitVec.ofNat 64 (wotsSum (extractWotsDigit l ans)) == BitVec.ofNat 64 (htV l)) =
          decide (wotsSum (extractWotsDigit l ans) = htV l) := by
        have hlt1 := wotsSum_lt (extractWotsDigit l ans)
        have hlt2 : htV l < 2 ^ 64 := by rw [hhtV_eq]; omega
        by_cases heq : wotsSum (extractWotsDigit l ans) = htV l
        · simp [heq]
        · simp only [heq, decide_false]
          rw [beq_eq_false_iff_ne]
          intro hbv
          have htn := congrArg BitVec.toNat hbv
          rw [bv_ofNat_toNat_of_lt hlt1, bv_ofNat_toNat_of_lt hlt2] at htn
          exact heq htn
      have hhtv_bv : (0x1be#64 : Word) = BitVec.ofNat 64 (htV l) := by rw [hhtV_eq]
      by_cases hsum : wotsSum (extractWotsDigit l ans) = htV l
      · have hdec : decodeWots l ans = some (extractWotsDigit l ans) := by
          rw [hdec_eq, if_pos ⟨hw0, hw1⟩, if_pos (by rw [← hhtV_eq]; exact hsum)]
        have hne_false : (BitVec.ofNat 64 (wotsSum (extractWotsDigit l ans)) != 0x1be#64) = false := by
          simp [bne, hhtv_bv, hsum]
        have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 33) := by
          simp only [s4, SymState.toState_pc, d56SymCheck.res, E.eval, CmpOp.eval,
            hs3b_x28, hne_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 31)) 8#64
        have hstOk : Steps image s4 1 1 _ := symRun_reloc d56SymOk d56IndepOk hsubOk s4 hpc4 trivial
        set s5 := d56SymOk.res.st.toState s4
          (d56SymOk.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 33) - 0x1000#64))
        have hregs5 : RegsPreserved [.x10] s4 s5 := SymState.regsPreserved d56PresOk s4 _
        have hmem5 : ∀ a, s5.getMem a = s3b.getMem a := fun a =>
          (SymState.memEq_of_nil d56MemNilOk s4 _ a).trans (hmem4 a)
        have hpc5 : s5.pc = base + BitVec.ofNat 64 (4 * 34) := by
          simp only [s5, SymState.toState_pc, d56SymOk.res, E.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 33)) 4#64
        have hstRet := Steps.of_ret hcode 34 hretOk_code s5 hpc5
        set t := s5.setPC (s5.getReg .x1 &&& ~~~1#64)
        have hregs_s5 : RegsPreserved decodeWotsClob s s5 :=
          hregs_s4.trans hregs5 (fun _ h => h) (by decide)
        refine ⟨8 + 4 + 6 + 11 * 10 + 1 + 1 + 2 + 1 + 1, 8 + 4 + 6 + 23 * 10 + 1 + 1 + 2 + 1 + 1, t,
          by omega, by omega,
          Steps.of_eq ((((((((hstTop0.trans hstTop1).trans hstInit).trans hstLoop).trans hstPost0).trans hstSb10).trans hstChk).trans hstOk).trans hstRet)
            (by omega) (by omega),
          ?_, ?_,
          hregs_s5.trans (setPC_regsPreserved [] s5 _) (fun _ h => h) (by simp),
          (hmem_s4.trans (fun a _ => (hmem5 a).trans (hmem4 a).symm)).trans (setPC_memEqOutside decodeWotsMem s5 _)⟩
        · change s5.getReg .x1 &&& ~~~1#64 = _; rw [hregs_s5 .x1 (by decide)]
        · rw [hdec]; refine ⟨?_, ?_⟩
          · dsimp only [t]; rw [MachineState.getReg_setPC]; simp [s5, d56SymOk.res, RegFile.get, E.eval]
          · intro i _
            have htbyte : t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val) =
                (s3a.setByte (ADDR_DIGITS + BitVec.ofNat 64 10) ((s3a.getReg .x6).truncate 8)).getByte
                  (ADDR_DIGITS + BitVec.ofNat 64 i.val) := by
              unfold MachineState.getByte; dsimp only [t]; rw [MachineState.getMem_setPC, hmem5]
              dsimp only [s3b]; rw [MachineState.getMem_setPC, haddr10]
            rw [htbyte]
            by_cases hi10 : i.val < 10
            · rw [getByte_setByte_ne _ _ _ _ (digits_addr_ne (by omega) (by omega) (by omega))]
              have hkeep : s3a.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val) =
                  s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val) := by
                unfold MachineState.getByte; rw [hmem3a]
              rw [hkeep]
              have hdi := (hdigs i.val hi10).1
              simpa [extractWotsDigit_lt2_val l hl, show i.val < 11 by omega, w0, w1] using hdi
            · by_cases hieq : i.val = 10
              · have hlt56 : w0.toNat / 56 ^ 10 < 56 := by
                  have : 56 ^ 11 = 56 ^ 10 * 56 := by decide
                  omega
                rw [hieq, getByte_setByte_eq, hs3a_x6, bv_truncate8_ofNat_toNat (by omega),
                    extractWotsDigit_lt2_val l hl, if_pos (by omega), hieq]
                exact (Nat.mod_eq_of_lt hlt56).symm
              · rw [getByte_setByte_ne _ _ _ _ (digits_addr_ne (by omega) (by omega) (by omega))]
                have hkeep : s3a.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val) =
                    s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val) := by
                  unfold MachineState.getByte; rw [hmem3a]
                rw [hkeep]
                have hdi := (hdigs (i.val - 11) (by omega)).2
                have hidx : 11 + (0 + (i.val - 11)) = i.val := by omega
                rw [hidx] at hdi
                simpa [extractWotsDigit_lt2_val l hl,
                  show ¬ (i.val < 11) by omega, w0, w1] using hdi
      · have hdec : decodeWots l ans = none := by
          rw [hdec_eq, if_pos ⟨hw0, hw1⟩, if_neg (by rw [← hhtV_eq]; exact hsum)]
        have hne_true : (BitVec.ofNat 64 (wotsSum (extractWotsDigit l ans)) != 0x1be#64) = true := by
          simp [bne, hhtv_bv, hsum_bv_iff, hsum]
        have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 35) := by
          simp only [s4, SymState.toState_pc, d56SymCheck.res, E.eval, CmpOp.eval,
            hs3b_x28, hne_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 31)) 0x10#64
        obtain ⟨t, hstF, hpct, ht10, hregsF, hmemF⟩ :=
          d56_fail_finish hcode hsubFail hretFail_code s4 hpc4
        refine ⟨8 + 4 + 6 + 11 * 10 + 1 + 1 + 2 + 2, 8 + 4 + 6 + 23 * 10 + 1 + 1 + 2 + 2, t,
          by omega, by omega,
          Steps.of_eq (((((((hstTop0.trans hstTop1).trans hstInit).trans hstLoop).trans hstPost0).trans hstSb10).trans hstChk).trans hstF)
            (by omega) (by omega),
          by rw [hpct, hregs_s4 .x1 (by decide)],
          by rw [hdec]; exact ht10,
          hregs_s4.trans hregsF (fun _ h => h) (by decide),
          hmem_s4.trans (fun a _ => hmemF a)⟩
    · -- w1 >= 56^10 -> jump to d56_fail
      have hdec : decodeWots l ans = none := by
        rw [hdec_eq, if_neg (fun h => hw1 h.2)]
      have hpc1b : s1b.pc = base + BitVec.ofNat 64 (4 * 35) := by
        simp only [s1b, SymState.toState_pc, d56SymTop1.res, E.eval, CmpOp.eval,
          hs1_x7, hult1, hw1, decide_false, Bool.not_false, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 8)) 0x6c#64
      obtain ⟨t, hstF, hpct, ht10, hregsF, hmemF⟩ :=
        d56_fail_finish hcode hsubFail hretFail_code s1b hpc1b
      refine ⟨8 + 4 + 2, 8 + 4 + 2, t, by omega, by omega,
        Steps.of_eq ((hstTop0.trans hstTop1).trans hstF) (by omega) (by omega),
        by rw [hpct, hregs_1b .x1 (by decide)],
        by rw [hdec]; exact ht10,
        hregs_1b.trans hregsF (by decide) (by decide),
        fun a _ => (hmemF a).trans (hmem1b a)⟩
  · -- w0 >= 56^11 -> jump to d56_fail
    have hdec : decodeWots l ans = none := by
      rw [hdec_eq, if_neg (fun h => hw0 h.1)]
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 35) := by
      simp only [s1, SymState.toState_pc, d56SymTop0.res, E.eval, CmpOp.eval,
        hm0', hult0, hw0, decide_false, Bool.not_false, ↓reduceIte]
      exact bv_reloc_pc0 base 0x8c#64
    obtain ⟨t, hstF, hpct, ht10, hregsF, hmemF⟩ :=
      d56_fail_finish hcode hsubFail hretFail_code s1 hpc1
    refine ⟨8 + 2, 8 + 2, t, by omega, by omega,
      Steps.of_eq (hstTop0.trans hstF) (by omega) (by omega),
      by rw [hpct, hregs1 .x1 (by decide)],
      by rw [hdec]; exact ht10,
      hregs1.trans hregsF (by decide) (by decide),
      fun a _ => (hmemF a).trans (hmem1 a)⟩

/-- Verified RV64IM specification for `decode_wots_l` in `signImage` (layer in `x3`, `≤ 140` steps, `≤ 260` cycles). -/
theorem decodeWotsL_sign_spec (l : Nat) (hl : l < D_LAYERS) (ans : BitVec 256)
    (s : MachineState) (hpc : s.pc = SG_PC_decode_wots_l)
    (hlayer : s.getReg .x3 = BitVec.ofNat 64 l)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 140 ∧ c ≤ 260 ∧
      Steps signImage s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (match decodeWots l ans with
       | some v => t.getReg .x10 = 1#64 ∧
           ∀ i : Fin 21, i.val < htL l →
             (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = (v i).val
       | none => t.getReg .x10 = 0#64) ∧
      RegsPreserved decodeWotsClob s t ∧
      MemEqOutside decodeWotsMem s t := by
  have hstDisp : Steps signImage s 2 2 _ :=
    symRun_reloc dwlSymSignDisp dwlIndepSignDisp codeAt_decodeWotsLSignDisp s hpc trivial
  set s1 := dwlSymSignDisp.res.st.toState s
    (dwlSymSignDisp.res.pc.eval s + (SG_PC_decode_wots_l - 0x1000#64))
  have hregs1 : RegsPreserved [.x5] s s1 := SymState.regsPreserved dwlPresSignDisp s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwlMemNilSignDisp s _
  have hult : BitVec.ult (BitVec.ofNat 64 l) 2#64 = decide (l < 2) := by
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by unfold D_LAYERS at hl; omega)]; rfl
  by_cases hl2 : l < 2
  · have hpc1 : s1.pc = SG_PC_decode_wots_l + 8#64 := by
      simp only [s1, SymState.toState_pc, dwlSymSignDisp.res, E.eval, CmpOp.eval,
        hlayer, hult, hl2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      decide
    obtain ⟨k, c, t, hk, hc, hst, hpct, hpost, hregs2, hmem2⟩ :=
      decodeWots56_spec codeAt_decodeWots56_sign l hl2 ans s1 hpc1
        (by rw [hmem1]; exact hm0) (by rw [hmem1]; exact hm1)
    refine ⟨2 + k, 2 + c, t, by omega, by omega, hstDisp.trans hst,
      by rw [hpct, hregs1 .x1 (by decide)], hpost,
      hregs1.trans hregs2 (by decide) (fun _ h => h),
      (fun a ha => (hmem2 a ha).trans (hmem1 a))⟩
  · have hpc1 : s1.pc = SG_PC_decode_wots := by
      simp only [s1, SymState.toState_pc, dwlSymSignDisp.res, E.eval, CmpOp.eval,
        hlayer, hult, hl2, decide_false, Bool.not_false, ↓reduceIte]
      decide
    obtain ⟨k, c, t, hk, hc, hst, hpct, hpost, hregs2, hmem2⟩ :=
      decodeWots_spec codeAt_decodeWots_sign l (by omega) hl ans s1 hpc1
        (by rw [hmem1]; exact hm0) (by rw [hmem1]; exact hm1)
    refine ⟨2 + k, 2 + c, t, by omega, by omega, hstDisp.trans hst,
      by rw [hpct, hregs1 .x1 (by decide)], hpost,
      hregs1.trans hregs2 (by decide) (fun _ h => h),
      (fun a ha => (hmem2 a ha).trans (hmem1 a))⟩

/-- Verified RV64IM specification for `vdecode_wots_l` in `verifyImage` (layer in `x22`, `≤ 140` steps, `≤ 260` cycles). -/
theorem decodeWotsL_verify_spec (l : Nat) (hl : l < D_LAYERS) (ans : BitVec 256)
    (s : MachineState) (hpc : s.pc = VR_PC_vdecode_wots_l)
    (hlayer : s.getReg .x22 = BitVec.ofNat 64 l)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 140 ∧ c ≤ 260 ∧
      Steps verifyImage s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (match decodeWots l ans with
       | some v => t.getReg .x10 = 1#64 ∧
           ∀ i : Fin 21, i.val < htL l →
             (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = (v i).val
       | none => t.getReg .x10 = 0#64) ∧
      RegsPreserved decodeWotsClob s t ∧
      MemEqOutside decodeWotsMem s t := by
  have hstDisp : Steps verifyImage s 2 2 _ :=
    symRun_reloc dwlSymVerifyDisp dwlIndepVerifyDisp codeAt_decodeWotsLVerifyDisp s hpc trivial
  set s1 := dwlSymVerifyDisp.res.st.toState s
    (dwlSymVerifyDisp.res.pc.eval s + (VR_PC_vdecode_wots_l - 0x1000#64))
  have hregs1 : RegsPreserved [.x5] s s1 := SymState.regsPreserved dwlPresVerifyDisp s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwlMemNilVerifyDisp s _
  have hult : BitVec.ult (BitVec.ofNat 64 l) 2#64 = decide (l < 2) := by
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by unfold D_LAYERS at hl; omega)]; rfl
  by_cases hl2 : l < 2
  · have hpc1 : s1.pc = VR_PC_vdecode_wots_l + 8#64 := by
      simp only [s1, SymState.toState_pc, dwlSymVerifyDisp.res, E.eval, CmpOp.eval,
        hlayer, hult, hl2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      decide
    obtain ⟨k, c, t, hk, hc, hst, hpct, hpost, hregs2, hmem2⟩ :=
      decodeWots56_spec codeAt_decodeWots56_verify l hl2 ans s1 hpc1
        (by rw [hmem1]; exact hm0) (by rw [hmem1]; exact hm1)
    refine ⟨2 + k, 2 + c, t, by omega, by omega, hstDisp.trans hst,
      by rw [hpct, hregs1 .x1 (by decide)], hpost,
      hregs1.trans hregs2 (by decide) (fun _ h => h),
      (fun a ha => (hmem2 a ha).trans (hmem1 a))⟩
  · have hpc1 : s1.pc = VR_PC_decode_wots := by
      simp only [s1, SymState.toState_pc, dwlSymVerifyDisp.res, E.eval, CmpOp.eval,
        hlayer, hult, hl2, decide_false, Bool.not_false, ↓reduceIte]
      decide
    obtain ⟨k, c, t, hk, hc, hst, hpct, hpost, hregs2, hmem2⟩ :=
      decodeWots_spec codeAt_decodeWots_verify l (by omega) hl ans s1 hpc1
        (by rw [hmem1]; exact hm0) (by rw [hmem1]; exact hm1)
    refine ⟨2 + k, 2 + c, t, by omega, by omega, hstDisp.trans hst,
      by rw [hpct, hregs1 .x1 (by decide)], hpost,
      hregs1.trans hregs2 (by decide) (fun _ h => h),
      (fun a ha => (hmem2 a ha).trans (hmem1 a))⟩

/-! ============================================================================
    SECTION 3: Verified Spec for `check_hmsg` (29 insns, 0 mem writes, 15-bit gate, `WCT_M = 24144`)
    ============================================================================ -/

/-- Exact set of registers clobbered by `check_hmsg`. -/
def checkHMsgClob : List Reg := [.x5, .x6, .x7, .x10, .x28]

private def chBlk0 : List (BitVec 32) := (checkHMsgCode.drop 0).take 5
private def chBlk1 : List (BitVec 32) := (checkHMsgCode.drop 5).take 6
private def chBlk2 : List (BitVec 32) := (checkHMsgCode.drop 11).take 3
private def chBlk3 : List (BitVec 32) := (checkHMsgCode.drop 14).take 4
private def chBlk4 : List (BitVec 32) := (checkHMsgCode.drop 18).take 3
private def chBlk5 : List (BitVec 32) := (checkHMsgCode.drop 21).take 4
private def chBlkOk : List (BitVec 32) := (checkHMsgCode.drop 25).take 1
private def chBlkFail : List (BitVec 32) := (checkHMsgCode.drop 27).take 1

shrincs_block chSym0 := symRun {} chBlk0 0x1000#64 8
shrincs_block chSym1 := symRun {} chBlk1 0x1000#64 8
shrincs_block chSym2 := symRun {} chBlk2 0x1000#64 6
shrincs_block chSym3 := symRun {} chBlk3 0x1000#64 6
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

private theorem chPres0 : regFilePreserved [.x5, .x6] chSym0.res.st.regs = true := rfl
private theorem chPres1 : regFilePreserved [.x6, .x7, .x28] chSym1.res.st.regs = true := rfl
private theorem chPres2 : regFilePreserved [.x6] chSym2.res.st.regs = true := rfl
private theorem chPres3 : regFilePreserved [.x6, .x7] chSym3.res.st.regs = true := rfl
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

private theorem hmsg_gate_shl49_iff (ans : BitVec 256) :
    ((ans.extractLsb' 0 64) <<< 49) = 0#64 ↔ ans.extractLsb' 0 15 = 0#15 := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun x : Word => x.getLsbD (i + 49)) h
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero,
      show i + 49 < 64 by omega, decide_true, Bool.true_and,
      show ¬ (i + 49 < 49) by omega, decide_false, Bool.not_false,
      show i + 49 - 49 = i by omega, BitVec.getLsbD_extractLsb',
      show i < 64 by omega, Nat.zero_add] at hb
    simpa [BitVec.getLsbD_extractLsb', hi] using hb
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    by_cases hlt : i < 49
    · simp [hlt]
    · have hb := congrArg (fun x : BitVec 15 => x.getLsbD (i - 49)) h
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero,
        show i - 49 < 15 by omega, decide_true, Bool.true_and, Nat.zero_add] at hb
      simp [hlt, show i - 49 < 64 by omega, hb]

private theorem hmsg_cw_slot (ans : BitVec 256) (k shl off : Nat)
    (hrel : shl + off = 49) (_hoff : off + 15 ≤ 64) :
    (((ans.extractLsb' (64 * k) 64) <<< shl) >>> 49).toNat =
      (ans.extractLsb' (64 * k + off) 15).toNat := by
  have heq : (((ans.extractLsb' (64 * k) 64) <<< shl) >>> 49) =
      (ans.extractLsb' (64 * k + off) 15).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    by_cases h15 : i < 15
    · simp only [show 49 + i < 64 by omega, show ¬ (49 + i < shl) by omega,
        show 49 + i - shl < 64 by omega, h15, decide_true, decide_false, Bool.not_false,
        Bool.true_and, show 64 * k + (49 + i - shl) = 64 * k + off + i by omega]
    · simp [show ¬ (49 + i < 64) by omega, h15]
  rw [heq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (ans.extractLsb' _ 15).isLt (by decide))]

private theorem ch_fail_finish {image : Image} {base : Word}
    (hcode : CodeAt image base checkHMsgCode)
    (hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) chBlkFail)
    (hretFail_code : checkHMsgCode[28]? = some 0x00008067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 27)) :
    ∃ t : MachineState,
      Steps image s 2 2 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = 0#64 ∧
      RegsPreserved [.x10] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hstFail : Steps image s 1 1 _ := symRun_reloc chSymFail chIndepFail hsubFail s hpc trivial
  set s2 := chSymFail.res.st.toState s
    (chSymFail.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 27) - 0x1000#64))
  have hregs2 : RegsPreserved [.x10] s s2 := SymState.regsPreserved chPresFail s _
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := SymState.memEq_of_nil chMemNilFail s _
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 28) := by
    simp only [s2, SymState.toState_pc, chSymFail.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 27)) 4#64
  have hstRet := Steps.of_ret hcode 28 hretFail_code s2 hpc2
  set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
  refine ⟨t, Steps.of_eq (hstFail.trans hstRet) rfl rfl,
    by change s2.getReg .x1 &&& ~~~1#64 = _; rw [hregs2 .x1 (by decide)],
    by dsimp only [t]; rw [MachineState.getReg_setPC]; simp [s2, chSymFail.res, RegFile.get, E.eval],
    hregs2.trans (setPC_regsPreserved [] s2 _) (fun _ h => h) (by simp),
    fun a => by dsimp only [t]; rw [MachineState.getMem_setPC, hmem2]⟩

private theorem decodeHMsg_isSome_iff (ans : BitVec 256) :
    (decodeHMsg ans).isSome = true ↔
      ans.extractLsb' 0 15 = 0#15 ∧
      (extractRawCoord ans ⟨0, by decide⟩).2.val < WCT_M ∧
      (extractRawCoord ans ⟨1, by decide⟩).2.val < WCT_M ∧
      (extractRawCoord ans ⟨2, by decide⟩).2.val < WCT_M ∧
      (extractRawCoord ans ⟨3, by decide⟩).2.val < WCT_M ∧
      (extractRawCoord ans ⟨4, by decide⟩).2.val < WCT_M := by
  unfold decodeHMsg
  split_ifs with h
  · simp only [Option.isSome_some, true_iff]
    exact ⟨h.1, h.2 ⟨0, by decide⟩, h.2 ⟨1, by decide⟩, h.2 ⟨2, by decide⟩,
      h.2 ⟨3, by decide⟩, h.2 ⟨4, by decide⟩⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨hg, h0, h1, h2, h3, h4⟩
    apply h; refine ⟨hg, fun j => ?_⟩
    fin_cases j <;> assumption

/-- Verified relocatable RV64IM specification for `check_hmsg` (29 instructions, `≤ 27` cycles). -/
theorem checkHMsg_spec {image : Image} {base : Word}
    (hcode : CodeAt image base checkHMsgCode)
    (ans : BitVec 256)
    (s : MachineState) (hpc : s.pc = base)
    (hm0 : s.getMem ADDR_DIG = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_DIG + 8#64) = ans.extractLsb' 64 64)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = ans.extractLsb' 128 64)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = ans.extractLsb' 192 64) :
    ∃ (k : Nat) (t : MachineState),
      k ≤ 27 ∧
      Steps image s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if (decodeHMsg ans).isSome then 1#64 else 0#64) ∧
      RegsPreserved checkHMsgClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hretOk_code : checkHMsgCode[26]? = some 0x00008067#32 := rfl
  have hretFail_code : checkHMsgCode[28]? = some 0x00008067#32 := rfl
  have hsub0 : CodeAt image base chBlk0 := by simpa [chBlk0] using CodeAt.sub hcode 0 5 (by decide)
  have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 5)) chBlk1 := CodeAt.sub hcode 5 6 (by decide)
  have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) chBlk2 := CodeAt.sub hcode 11 3 (by decide)
  have hsub3 : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) chBlk3 := CodeAt.sub hcode 14 4 (by decide)
  have hsub4 : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) chBlk4 := CodeAt.sub hcode 18 3 (by decide)
  have hsub5 : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) chBlk5 := CodeAt.sub hcode 21 4 (by decide)
  have hsubOk : CodeAt image (base + BitVec.ofNat 64 (4 * 25)) chBlkOk := CodeAt.sub hcode 25 1 (by decide)
  have hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) chBlkFail := CodeAt.sub hcode 27 1 (by decide)
  set w0 := ans.extractLsb' 0 64
  set w1 := ans.extractLsb' 64 64
  set w2 := ans.extractLsb' 128 64
  set w3 := ans.extractLsb' 192 64
  have hm0' : s.getMem 0x1240#64 = w0 := hm0
  have hm1' : s.getMem 0x1248#64 = w1 := hm1
  have hm2' : s.getMem 0x1250#64 = w2 := hm2
  have hm3' : s.getMem 0x1258#64 = w3 := hm3
  have hm_val : (0x5e50#64 : Word).toNat = WCT_M := by decide
  have hsh49 : (49#64 : Word).toNat % 64 = 49 := rfl
  have hsh39 : (39#64 : Word).toNat % 64 = 39 := rfl
  have hsh40 : (40#64 : Word).toNat % 64 = 40 := rfl
  have hsh8  : (8#64 : Word).toNat % 64 = 8 := rfl
  have hcw0 : ((w1 <<< 39) >>> 49).toNat = (extractRawCoord ans ⟨0, by decide⟩).2.val :=
    hmsg_cw_slot ans 1 39 10 (by decide) (by decide)
  have hcw1 : ((w1 <<< 8) >>> 49).toNat = (extractRawCoord ans ⟨1, by decide⟩).2.val :=
    hmsg_cw_slot ans 1 8 41 (by decide) (by decide)
  have hcw2 : ((w2 <<< 40) >>> 49).toNat = (extractRawCoord ans ⟨2, by decide⟩).2.val :=
    hmsg_cw_slot ans 2 40 9 (by decide) (by decide)
  have hcw3 : ((w2 <<< 8) >>> 49).toNat = (extractRawCoord ans ⟨3, by decide⟩).2.val :=
    hmsg_cw_slot ans 2 8 41 (by decide) (by decide)
  have hcw4 : ((w3 <<< 40) >>> 49).toNat = (extractRawCoord ans ⟨4, by decide⟩).2.val :=
    hmsg_cw_slot ans 3 40 9 (by decide) (by decide)
  -- Block 0: gate check (5 steps)
  have hobl0 : chSym0.res.obligs s := by simp [Result.obligs, chSym0.res, Oblig.all]
  have hst0 : Steps image s 5 5 _ := symRun_reloc chSym0 chIndep0 hsub0 s hpc hobl0
  set s1 := chSym0.res.st.toState s (chSym0.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6] s s1 := SymState.regsPreserved chPres0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil chMemNil0 s _
  by_cases hg : ans.extractLsb' 0 15 = 0#15
  · have hg0 : w0 <<< 49 = 0#64 := (hmsg_gate_shl49_iff ans).mpr hg
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 5) := by
      simp only [s1, SymState.toState_pc, chSym0.res, E.eval, CmpOp.eval, BinOp.eval,
        hm0', hsh49, hg0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc0 base 0x14#64
    have hs1_x5 : s1.getReg .x5 = 0x1240#64 := by simp [s1, chSym0.res, RegFile.get, E.eval]
    -- Block 1: cw_0 < WCT_M (6 steps)
    have hobl1 : chSym1.res.obligs s1 := by
      simp [Result.obligs, chSym1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1_x5]; decide
    have hst1 : Steps image s1 6 6 _ := symRun_reloc chSym1 chIndep1 hsub1 s1 hpc1 hobl1
    set s2 := chSym1.res.st.toState s1 (chSym1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 5) - 0x1000#64))
    have hregs2 : RegsPreserved [.x6, .x7, .x28] s1 s2 := SymState.regsPreserved chPres1 s1 _
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil chMemNil1 s1 _ a).trans (hmem1 a)
    have hregs12 : RegsPreserved [.x5, .x6, .x7, .x28] s s2 := hregs1.trans hregs2 (by decide) (by decide)
    have hult0 : BitVec.ult ((w1 <<< 39) >>> 49) 0x5e50#64 =
        decide ((extractRawCoord ans ⟨0, by decide⟩).2.val < WCT_M) := by
      rw [bv_ult_eq, hcw0, hm_val]
    have hs1_m1 : s1.getMem (0x1240#64 + 8#64) = w1 := by rw [hmem1]; exact hm1
    by_cases h0 : (extractRawCoord ans ⟨0, by decide⟩).2.val < WCT_M
    · have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 11) := by
        simp only [s2, SymState.toState_pc, chSym1.res, E.eval, CmpOp.eval, BinOp.eval,
          hs1_x5, hs1_m1, hsh39, hsh49, hult0, h0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 5)) 0x18#64
      have hs2_x5 : s2.getReg .x5 = 0x1240#64 := by rw [hregs2 .x5 (by decide), hs1_x5]
      have hs2_x7 : s2.getReg .x7 = w1 := by simp [s2, chSym1.res, RegFile.get, E.eval, BinOp.eval, hs1_x5, hmem1, hm1']
      have hs2_x28 : s2.getReg .x28 = 0x5e50#64 := by simp [s2, chSym1.res, RegFile.get, E.eval]
      -- Block 2: cw_1 < WCT_M (3 steps)
      have hst2 : Steps image s2 3 3 _ := symRun_reloc chSym2 chIndep2 hsub2 s2 hpc2 trivial
      set s3 := chSym2.res.st.toState s2 (chSym2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
      have hregs3 : RegsPreserved [.x6] s2 s3 := SymState.regsPreserved chPres2 s2 _
      have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil chMemNil2 s2 _ a).trans (hmem2 a)
      have hregs13 : RegsPreserved [.x5, .x6, .x7, .x28] s s3 := hregs12.trans hregs3 (fun _ h => h) (by decide)
      have hult1 : BitVec.ult ((w1 <<< 8) >>> 49) 0x5e50#64 =
          decide ((extractRawCoord ans ⟨1, by decide⟩).2.val < WCT_M) := by
        rw [bv_ult_eq, hcw1, hm_val]
      by_cases h1 : (extractRawCoord ans ⟨1, by decide⟩).2.val < WCT_M
      · have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 14) := by
          simp only [s3, SymState.toState_pc, chSym2.res, E.eval, CmpOp.eval, BinOp.eval,
            hs2_x7, hs2_x28, hsh8, hsh49, hult1, h1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 11)) 0xc#64
        have hs3_x5 : s3.getReg .x5 = 0x1240#64 := by rw [hregs3 .x5 (by decide), hs2_x5]
        have hs3_x28 : s3.getReg .x28 = 0x5e50#64 := by rw [hregs3 .x28 (by decide), hs2_x28]
        -- Block 3: cw_2 < WCT_M (4 steps)
        have hobl3 : chSym3.res.obligs s3 := by
          simp [Result.obligs, chSym3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_x5]; decide
        have hst3 : Steps image s3 4 4 _ := symRun_reloc chSym3 chIndep3 hsub3 s3 hpc3 hobl3
        set s4 := chSym3.res.st.toState s3 (chSym3.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 14) - 0x1000#64))
        have hregs4 : RegsPreserved [.x6, .x7] s3 s4 := SymState.regsPreserved chPres3 s3 _
        have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil chMemNil3 s3 _ a).trans (hmem3 a)
        have hregs14 : RegsPreserved [.x5, .x6, .x7, .x28] s s4 := hregs13.trans hregs4 (fun _ h => h) (by decide)
        have hult2 : BitVec.ult ((w2 <<< 40) >>> 49) 0x5e50#64 =
            decide ((extractRawCoord ans ⟨2, by decide⟩).2.val < WCT_M) := by
          rw [bv_ult_eq, hcw2, hm_val]
        have hs3_m2 : s3.getMem (0x1240#64 + 16#64) = w2 := by rw [hmem3]; exact hm2
        by_cases h2 : (extractRawCoord ans ⟨2, by decide⟩).2.val < WCT_M
        · have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 18) := by
            simp only [s4, SymState.toState_pc, chSym3.res, E.eval, CmpOp.eval, BinOp.eval,
              hs3_x5, hs3_x28, hs3_m2, hsh40, hsh49, hult2, h2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 14)) 0x10#64
          have hs4_x5 : s4.getReg .x5 = 0x1240#64 := by rw [hregs4 .x5 (by decide), hs3_x5]
          have hs4_x7 : s4.getReg .x7 = w2 := by simp [s4, chSym3.res, RegFile.get, E.eval, BinOp.eval, hs3_x5, hmem3, hm2']
          have hs4_x28 : s4.getReg .x28 = 0x5e50#64 := by rw [hregs4 .x28 (by decide), hs3_x28]
          -- Block 4: cw_3 < WCT_M (3 steps)
          have hst4 : Steps image s4 3 3 _ := symRun_reloc chSym4 chIndep4 hsub4 s4 hpc4 trivial
          set s5 := chSym4.res.st.toState s4 (chSym4.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 18) - 0x1000#64))
          have hregs5 : RegsPreserved [.x6] s4 s5 := SymState.regsPreserved chPres4 s4 _
          have hmem5 : ∀ a, s5.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil chMemNil4 s4 _ a).trans (hmem4 a)
          have hregs15 : RegsPreserved [.x5, .x6, .x7, .x28] s s5 := hregs14.trans hregs5 (fun _ h => h) (by decide)
          have hult3 : BitVec.ult ((w2 <<< 8) >>> 49) 0x5e50#64 =
              decide ((extractRawCoord ans ⟨3, by decide⟩).2.val < WCT_M) := by
            rw [bv_ult_eq, hcw3, hm_val]
          by_cases h3 : (extractRawCoord ans ⟨3, by decide⟩).2.val < WCT_M
          · have hpc5 : s5.pc = base + BitVec.ofNat 64 (4 * 21) := by
              simp only [s5, SymState.toState_pc, chSym4.res, E.eval, CmpOp.eval, BinOp.eval,
                hs4_x7, hs4_x28, hsh8, hsh49, hult3, h3, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 18)) 0xc#64
            have hs5_x5 : s5.getReg .x5 = 0x1240#64 := by rw [hregs5 .x5 (by decide), hs4_x5]
            have hs5_x28 : s5.getReg .x28 = 0x5e50#64 := by rw [hregs5 .x28 (by decide), hs4_x28]
            -- Block 5: cw_4 < WCT_M (4 steps)
            have hobl5 : chSym5.res.obligs s5 := by
              simp [Result.obligs, chSym5.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs5_x5]; decide
            have hst5 : Steps image s5 4 4 _ := symRun_reloc chSym5 chIndep5 hsub5 s5 hpc5 hobl5
            set s6 := chSym5.res.st.toState s5 (chSym5.res.pc.eval s5 + (base + BitVec.ofNat 64 (4 * 21) - 0x1000#64))
            have hregs6 : RegsPreserved [.x6, .x7] s5 s6 := SymState.regsPreserved chPres5 s5 _
            have hmem6 : ∀ a, s6.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil chMemNil5 s5 _ a).trans (hmem5 a)
            have hregs16 : RegsPreserved [.x5, .x6, .x7, .x28] s s6 := hregs15.trans hregs6 (fun _ h => h) (by decide)
            have hult4 : BitVec.ult ((w3 <<< 40) >>> 49) 0x5e50#64 =
                decide ((extractRawCoord ans ⟨4, by decide⟩).2.val < WCT_M) := by
              rw [bv_ult_eq, hcw4, hm_val]
            have hs5_m3 : s5.getMem (0x1240#64 + 24#64) = w3 := by rw [hmem5]; exact hm3
            by_cases h4 : (extractRawCoord ans ⟨4, by decide⟩).2.val < WCT_M
            · have hisSome : (decodeHMsg ans).isSome = true :=
                (decodeHMsg_isSome_iff ans).mpr ⟨hg, h0, h1, h2, h3, h4⟩
              have hpc6 : s6.pc = base + BitVec.ofNat 64 (4 * 25) := by
                simp only [s6, SymState.toState_pc, chSym5.res, E.eval, CmpOp.eval, BinOp.eval,
                  hs5_x5, hs5_x28, hs5_m3, hsh40, hsh49, hult4, h4, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 21)) 0x10#64
              have hstOk : Steps image s6 1 1 _ := symRun_reloc chSymOk chIndepOk hsubOk s6 hpc6 trivial
              set s7 := chSymOk.res.st.toState s6 (chSymOk.res.pc.eval s6 + (base + BitVec.ofNat 64 (4 * 25) - 0x1000#64))
              have hregs7 : RegsPreserved [.x10] s6 s7 := SymState.regsPreserved chPresOk s6 _
              have hmem7 : ∀ a, s7.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil chMemNilOk s6 _ a).trans (hmem6 a)
              have hpc7 : s7.pc = base + BitVec.ofNat 64 (4 * 26) := by
                simp only [s7, SymState.toState_pc, chSymOk.res, E.eval]
                exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 25)) 4#64
              have hstRet := Steps.of_ret hcode 26 hretOk_code s7 hpc7
              set t := s7.setPC (s7.getReg .x1 &&& ~~~1#64)
              have hregs_s7 : RegsPreserved checkHMsgClob s s7 := hregs16.trans hregs7 (by decide) (by decide)
              refine ⟨27, t, le_rfl,
                Steps.of_eq (((((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hst5).trans hstOk).trans hstRet)
                  rfl rfl,
                by change s7.getReg .x1 &&& ~~~1#64 = _; rw [hregs_s7 .x1 (by decide)],
                by rw [hisSome]; dsimp only [t]; rw [MachineState.getReg_setPC]; simp [s7, chSymOk.res, RegFile.get, E.eval],
                hregs_s7.trans (setPC_regsPreserved [] s7 _) (fun _ h => h) (by simp),
                fun a => by dsimp only [t]; rw [MachineState.getMem_setPC, hmem7]⟩
            · have hisNone : (decodeHMsg ans).isSome = false := by
                cases h : (decodeHMsg ans).isSome
                · rfl
                · exact absurd ((decodeHMsg_isSome_iff ans).mp h).2.2.2.2.2 h4
              have hpc6 : s6.pc = base + BitVec.ofNat 64 (4 * 27) := by
                simp only [s6, SymState.toState_pc, chSym5.res, E.eval, CmpOp.eval, BinOp.eval,
                  hs5_x5, hs5_x28, hs5_m3, hsh40, hsh49, hult4, h4, decide_false, Bool.not_false, ↓reduceIte]
                exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 21)) 0x18#64
              obtain ⟨t, hstF, hpct, ht10, hregsF, hmemF⟩ := ch_fail_finish hcode hsubFail hretFail_code s6 hpc6
              refine ⟨27, t, le_rfl,
                Steps.of_eq ((((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hst5).trans hstF) rfl rfl,
                by rw [hpct, hregs16 .x1 (by decide)],
                by rw [hisNone]; simpa using ht10,
                hregs16.trans hregsF (by decide) (by decide),
                fun a => (hmemF a).trans (hmem6 a)⟩
          · have hisNone : (decodeHMsg ans).isSome = false := by
              cases h : (decodeHMsg ans).isSome
              · rfl
              · exact absurd ((decodeHMsg_isSome_iff ans).mp h).2.2.2.2.1 h3
            have hpc5 : s5.pc = base + BitVec.ofNat 64 (4 * 27) := by
              simp only [s5, SymState.toState_pc, chSym4.res, E.eval, CmpOp.eval, BinOp.eval,
                hs4_x7, hs4_x28, hsh8, hsh49, hult3, h3, decide_false, Bool.not_false, ↓reduceIte]
              exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 18)) 0x24#64
            obtain ⟨t, hstF, hpct, ht10, hregsF, hmemF⟩ := ch_fail_finish hcode hsubFail hretFail_code s5 hpc5
            refine ⟨23, t, by omega,
              Steps.of_eq (((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hstF) rfl rfl,
              by rw [hpct, hregs15 .x1 (by decide)],
              by rw [hisNone]; simpa using ht10,
              hregs15.trans hregsF (by decide) (by decide),
              fun a => (hmemF a).trans (hmem5 a)⟩
        · have hisNone : (decodeHMsg ans).isSome = false := by
            cases h : (decodeHMsg ans).isSome
            · rfl
            · exact absurd ((decodeHMsg_isSome_iff ans).mp h).2.2.2.1 h2
          have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 27) := by
            simp only [s4, SymState.toState_pc, chSym3.res, E.eval, CmpOp.eval, BinOp.eval,
              hs3_x5, hs3_x28, hs3_m2, hsh40, hsh49, hult2, h2, decide_false, Bool.not_false, ↓reduceIte]
            exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 14)) 0x34#64
          obtain ⟨t, hstF, hpct, ht10, hregsF, hmemF⟩ := ch_fail_finish hcode hsubFail hretFail_code s4 hpc4
          refine ⟨20, t, by omega,
            Steps.of_eq ((((hst0.trans hst1).trans hst2).trans hst3).trans hstF) rfl rfl,
            by rw [hpct, hregs14 .x1 (by decide)],
            by rw [hisNone]; simpa using ht10,
            hregs14.trans hregsF (by decide) (by decide),
            fun a => (hmemF a).trans (hmem4 a)⟩
      · have hisNone : (decodeHMsg ans).isSome = false := by
          cases h : (decodeHMsg ans).isSome
          · rfl
          · exact absurd ((decodeHMsg_isSome_iff ans).mp h).2.2.1 h1
        have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 27) := by
          simp only [s3, SymState.toState_pc, chSym2.res, E.eval, CmpOp.eval, BinOp.eval,
            hs2_x7, hs2_x28, hsh8, hsh49, hult1, h1, decide_false, Bool.not_false, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 11)) 0x40#64
        obtain ⟨t, hstF, hpct, ht10, hregsF, hmemF⟩ := ch_fail_finish hcode hsubFail hretFail_code s3 hpc3
        refine ⟨16, t, by omega,
          Steps.of_eq (((hst0.trans hst1).trans hst2).trans hstF) rfl rfl,
          by rw [hpct, hregs13 .x1 (by decide)],
          by rw [hisNone]; simpa using ht10,
          hregs13.trans hregsF (by decide) (by decide),
          fun a => (hmemF a).trans (hmem3 a)⟩
    · have hisNone : (decodeHMsg ans).isSome = false := by
        cases h : (decodeHMsg ans).isSome
        · rfl
        · exact absurd ((decodeHMsg_isSome_iff ans).mp h).2.1 h0
      have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 27) := by
        simp only [s2, SymState.toState_pc, chSym1.res, E.eval, CmpOp.eval, BinOp.eval,
          hs1_x5, hs1_m1, hsh39, hsh49, hult0, h0, decide_false, Bool.not_false, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 5)) 0x58#64
      obtain ⟨t, hstF, hpct, ht10, hregsF, hmemF⟩ := ch_fail_finish hcode hsubFail hretFail_code s2 hpc2
      refine ⟨13, t, by omega,
        Steps.of_eq ((hst0.trans hst1).trans hstF) rfl rfl,
        by rw [hpct, hregs12 .x1 (by decide)],
        by rw [hisNone]; simpa using ht10,
        hregs12.trans hregsF (by decide) (by decide),
        fun a => (hmemF a).trans (hmem2 a)⟩
  · have hisNone : (decodeHMsg ans).isSome = false := by
      cases h : (decodeHMsg ans).isSome
      · rfl
      · exact absurd ((decodeHMsg_isSome_iff ans).mp h).1 hg
    have hgne : ((w0 <<< 49) != 0#64) = true := bne_iff_ne.mpr (fun h => hg ((hmsg_gate_shl49_iff ans).mp h))
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 27) := by
      simp only [s1, SymState.toState_pc, chSym0.res, E.eval, CmpOp.eval, BinOp.eval,
        hm0', hsh49, hgne, ↓reduceIte]
      exact bv_reloc_pc0 base 0x6c#64
    obtain ⟨t, hstF, hpct, ht10, hregsF, hmemF⟩ := ch_fail_finish hcode hsubFail hretFail_code s1 hpc1
    refine ⟨7, t, by omega,
      Steps.of_eq (hst0.trans hstF) rfl rfl,
      by rw [hpct, hregs1 .x1 (by decide)],
      by rw [hisNone]; simpa using ht10,
      hregs1.trans hregsF (by decide) (by decide),
      fun a => (hmemF a).trans (hmem1 a)⟩

end ShrincsGolfCandidate.Wct5.Machine.CodebookHelpers
