import ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
import ShrincsGolfCandidate.M167_2832.Machine.Rodata

/-!
# `M167_2832` `build_cum_a` Specification (`SgWotsCumAProof.lean`)

Proves `buildCumA_spec` for the S=2802 `C = 2` cumulative prefix table builder
(`CODE_SG_build_cum_a` stub at `0x1df0` → `CODE_SG_build_cum_a_c2`, 72 insns at `0x36c8`),
building `CumATableAt` (`400` 128-bit entries at `ADDR_CUM_A = 0x40000`) from
`Dp0TableAt s ADDR_DP0_A 11 43 398`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgWotsCumAProof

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

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

structure SgCumACode (image : Image) : Prop where
  stub : CodeAt image SG_PC_build_cum_a CODE_SG_build_cum_a
  c2   : CodeAt image SG_PC_build_cum_a_c2 CODE_SG_build_cum_a_c2

theorem sgCumACode_SG : SgCumACode signImage :=
  ⟨codeAt_SG_build_cum_a, codeAt_SG_build_cum_a_c2⟩

private def bcaPro  : List (BitVec 32) := CODE_SG_build_cum_a_c2.take 5
private def bcaInit : List (BitVec 32) := (CODE_SG_build_cum_a_c2.drop 5).take 20
private def bcaPrep : List (BitVec 32) := (CODE_SG_build_cum_a_c2.drop 25).take 7
private def bcaT0   : List (BitVec 32) := (CODE_SG_build_cum_a_c2.drop 32).take 7
private def bcaT1   : List (BitVec 32) := (CODE_SG_build_cum_a_c2.drop 39).take 8
private def bcaT2   : List (BitVec 32) := (CODE_SG_build_cum_a_c2.drop 47).take 8
private def bcaNext : List (BitVec 32) := (CODE_SG_build_cum_a_c2.drop 55).take 11
private def bcaEp   : List (BitVec 32) := (CODE_SG_build_cum_a_c2.drop 66).take 5

shrincs_block bcaProSym  := symRun {} bcaPro  0x1000#64 8
shrincs_block bcaInitSym := symRun {} bcaInit 0x1000#64 25
shrincs_block bcaPrepSym := symRun {} bcaPrep 0x1000#64 10
shrincs_block bcaT0Sym   := symRun {} bcaT0   0x1000#64 10
shrincs_block bcaT1Sym   := symRun {} bcaT1   0x1000#64 12
shrincs_block bcaT2Sym   := symRun {} bcaT2   0x1000#64 12
shrincs_block bcaNextSym := symRun {} bcaNext 0x1000#64 15
shrincs_block bcaEpSym   := symRun {} bcaEp   0x1000#64 8

private theorem bcaIndepPro  : allPcIndep bcaPro  = true := rfl
private theorem bcaIndepInit : allPcIndep bcaInit = true := rfl
private theorem bcaIndepPrep : allPcIndep bcaPrep = true := rfl
private theorem bcaIndepT0   : allPcIndep bcaT0   = true := rfl
private theorem bcaIndepT1   : allPcIndep bcaT1   = true := rfl
private theorem bcaIndepT2   : allPcIndep bcaT2   = true := rfl
private theorem bcaIndepNext : allPcIndep bcaNext = true := rfl
private theorem bcaIndepEp   : allPcIndep bcaEp   = true := rfl

def buildCumAClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

theorem buildCumAClob_sub_callerClob : ∀ r, r ∈ buildCumAClob → r ∈ callerClob := by decide

private def bcaLoopClob : List Reg :=
  [.x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x28, .x29, .x30, .x31]

private def bcaPrepClob : List Reg := [.x6, .x7, .x28, .x29]
private def bcaTermClob : List Reg := [.x5, .x11, .x12, .x30, .x31]
private def bcaNextClob : List Reg := [.x8, .x9, .x10, .x13, .x14, .x15, .x16, .x17]
private def bcaEpClob   : List Reg := [.x2, .x8, .x9, .x18, .x19]

private theorem bcaPresPro  : regFilePreserved [.x2]        bcaProSym.res.st.regs  = true := rfl
private theorem bcaPresInit : regFilePreserved bcaLoopClob  bcaInitSym.res.st.regs = true := rfl
private theorem bcaPresPrep : regFilePreserved bcaPrepClob  bcaPrepSym.res.st.regs = true := rfl
private theorem bcaPresT0   : regFilePreserved bcaTermClob  bcaT0Sym.res.st.regs   = true := rfl
private theorem bcaPresT1   : regFilePreserved bcaTermClob  bcaT1Sym.res.st.regs   = true := rfl
private theorem bcaPresT2   : regFilePreserved bcaTermClob  bcaT2Sym.res.st.regs   = true := rfl
private theorem bcaPresNext : regFilePreserved bcaNextClob  bcaNextSym.res.st.regs = true := rfl
private theorem bcaPresEp   : regFilePreserved bcaEpClob    bcaEpSym.res.st.regs   = true := rfl

private theorem bcaMemPrep : bcaPrepSym.res.st.mem = [] := rfl
private theorem bcaMemT0   : bcaT0Sym.res.st.mem   = [] := rfl
private theorem bcaMemT1   : bcaT1Sym.res.st.mem   = [] := rfl
private theorem bcaMemT2   : bcaT2Sym.res.st.mem   = [] := rfl
private theorem bcaMemEp   : bcaEpSym.res.st.mem   = [] := rfl

private theorem dpA_read1_mul {s : MachineState} {t : Nat} (ht : t ≤ 398)
    (hdp : Dp0TableAt s ADDR_DP0_A 11 43 398) :
    s.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * t) - BitVec.ofNat 64 (8 * 41)) * 11#64 =
      BitVec.ofNat 64 (dpCnt 43 41 11 1 t) := by
  have hraw := (hdp 10 (by decide)).read_sub (t := t) (d := 41) (by unfold dp0RowLen; omega) (by decide)
  rw [hraw, dpCnt_one_eq 43 41 (by decide) 11 t]
  split_ifs with h41
  · apply BitVec.eq_of_toNat_eq
    have hlt1 : dpCnt 43 41 10 0 (t - 41) < 2 ^ 63 :=
      dpCnt_zero_lt_pow63 (w := 43) (k := 10) (s := t - 41) (by decide) (by decide) (by decide)
    have hlt2 : 11 * dpCnt 43 41 10 0 (t - 41) < 2 ^ 63 := by
      have h := dpCnt_one_lt_pow63 (w := 43) (k := 11) (s := t) (by decide) (by decide) (by decide)
      rwa [show 43 - 2 = 41 from rfl, dpCnt_one_eq 43 41 (by decide) 11 t, if_pos h41] at h
    rw [show 43 - 2 = 41 from rfl, BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), show (11#64 : Word).toNat = 11 from rfl,
      show 11 - 1 = 10 from rfl, bv_ofNat_toNat_of_lt (by omega), Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  · simp

private theorem dpA_read2_mul {s : MachineState} {t : Nat} (ht : t ≤ 398)
    (hdp : Dp0TableAt s ADDR_DP0_A 11 43 398) :
    s.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * t) - BitVec.ofNat 64 (8 * 82)) * 55#64 =
      BitVec.ofNat 64 (dpCnt 43 41 11 2 t) := by
  have hraw := hdp.read_sub2 (k := 9) (t := t) (d := 82) (by decide) (by decide) (by decide)
    (by unfold dp0RowLen; omega) (by decide)
  rw [hraw, dpCnt_two_eq 43 41 (by decide) 11 t]
  split_ifs with h82
  · apply BitVec.eq_of_toNat_eq
    have hlt1 : dpCnt 43 41 9 0 (t - 82) < 2 ^ 63 :=
      dpCnt_zero_lt_pow63 (w := 43) (k := 9) (s := t - 82) (by decide) (by decide) (by decide)
    have hlt2 : 55 * dpCnt 43 41 9 0 (t - 82) < 2 ^ 63 := by
      have h := dpCnt_two_lt_pow63 (w := 43) (k := 11) (s := t) (by decide) (by decide) (by decide)
      rw [show 43 - 2 = 41 from rfl, dpCnt_two_eq 43 41 (by decide) 11 t, if_pos h82] at h
      simpa only [show 11 * (11 - 1) / 2 = 55 from rfl, show 11 - 2 = 9 from rfl, show 2 * 41 = 82 from rfl] using h
    rw [show 43 - 2 = 41 from rfl, BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), show (55#64 : Word).toNat = 55 from rfl,
      show 11 * (11 - 1) / 2 = 55 from rfl, show 11 - 2 = 9 from rfl, show 2 * 41 = 82 from rfl,
      bv_ofNat_toNat_of_lt (by omega), Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  · simp

private theorem dpA_sub_toNat {k t d : Nat} (hk : k ≤ 11) (ht : t ≤ 398) (hd : 8 * d ≤ 8192 * k + 512) :
    (ADDR_DP0_A + BitVec.ofNat 64 (8192 * k + 512 + 8 * t) - BitVec.ofNat 64 (8 * d)).toNat =
      0x10000 + (8192 * k + 512 + 8 * t - 8 * d) := by
  have heq : ADDR_DP0_A + BitVec.ofNat 64 (8192 * k + 512 + 8 * t) - BitVec.ofNat 64 (8 * d) =
      ADDR_DP0_A + BitVec.ofNat 64 (8192 * k + 512 + 8 * t - 8 * d) := by
    rw [add_sub_assoc]; congr 1
    have h := bv_ofNat_add (a := 8192 * k + 512 + 8 * t - 8 * d) (b := 8 * d)
    rw [show 8192 * k + 512 + 8 * t - 8 * d + 8 * d = 8192 * k + 512 + 8 * t by omega] at h
    rw [← h]; abel
  rw [heq, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_DP0_A]; omega

/-- One iteration of `bcuma2_loop` (`25..65`), writing `CUM_A[s0 + 1]`. -/
private theorem bcuma_step {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_SG_build_cum_a_c2)
    (r' s0 : Nat) (hs0r : s0 + (r' + 1) = 399)
    (s : MachineState)
    (hpc : s.pc = base + 0x64#64)
    (hdp : Dp0TableAt s ADDR_DP0_A 11 43 398)
    (h10 : s.getReg .x10 = ADDR_CUM_A + BitVec.ofNat 64 (16 * s0))
    (h11 : s.getReg .x11 = BitVec.ofNat 64 (cumAVal s0))
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (cumAVal s0 / 2 ^ 64))
    (h13 : s.getReg .x13 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * s0))
    (h14 : s.getReg .x14 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 41))
    (h8  : s.getReg .x8  = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 82))
    (h15 : s.getReg .x15 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (398 - s0)))
    (h16 : s.getReg .x16 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (398 - s0)) - BitVec.ofNat 64 (8 * 41))
    (h9  : s.getReg .x9  = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * (398 - s0)) - BitVec.ofNat 64 (8 * 82))
    (h17 : s.getReg .x17 = BitVec.ofNat 64 (r' + 1))
    (h18 : s.getReg .x18 = 11#64)
    (h19 : s.getReg .x19 = 55#64) :
    ∃ s5 : MachineState,
      Steps image s 41 71 s5 ∧
      s5.pc = (if r' = 0 then base + 0x108#64 else base + 0x64#64) ∧
      RegsPreserved bcaLoopClob s s5 ∧
      MemEqOutside [(0x40000 + 16 * s0 + 16, 0x40000 + 16 * s0 + 32)] s s5 ∧
      s5.getReg .x10 = ADDR_CUM_A + BitVec.ofNat 64 (16 * (s0 + 1)) ∧
      s5.getReg .x11 = BitVec.ofNat 64 (cumAVal (s0 + 1)) ∧
      s5.getReg .x12 = BitVec.ofNat 64 (cumAVal (s0 + 1) / 2 ^ 64) ∧
      s5.getReg .x13 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (s0 + 1)) ∧
      s5.getReg .x14 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (s0 + 1)) - BitVec.ofNat 64 (8 * 41) ∧
      s5.getReg .x8  = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * (s0 + 1)) - BitVec.ofNat 64 (8 * 82) ∧
      (0 < r' → s5.getReg .x15 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (398 - (s0 + 1)))) ∧
      (0 < r' → s5.getReg .x16 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (398 - (s0 + 1))) - BitVec.ofNat 64 (8 * 41)) ∧
      (0 < r' → s5.getReg .x9  = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * (398 - (s0 + 1))) - BitVec.ofNat 64 (8 * 82)) ∧
      s5.getReg .x17 = BitVec.ofNat 64 r' ∧
      s5.getReg .x18 = 11#64 ∧
      s5.getReg .x19 = 55#64 ∧
      s5.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (s0 + 1))) = BitVec.ofNat 64 (cumAVal (s0 + 1)) ∧
      s5.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (s0 + 1) + 8)) = BitVec.ofNat 64 (cumAVal (s0 + 1) / 2 ^ 64) := by
  set s1_idx := 398 - s0
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have ha10_nat : (s.getReg .x10).toNat = 0x40000 + 16 * s0 := by
    rw [h10, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_CUM_A]; omega
  have ha10_16 : (s.getReg .x10 + 16#64).toNat = 0x40000 + 16 * s0 + 16 := by
    rw [BitVec.toNat_add, ha10_nat, show (16#64 : Word).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
  have ha10_24 : (s.getReg .x10 + 24#64).toNat = 0x40000 + 16 * s0 + 24 := by
    rw [BitVec.toNat_add, ha10_nat, show (24#64 : Word).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]
  have ha13_nat : (s.getReg .x13).toNat = 0x10000 + (8192 * 11 + 512 + 8 * s0) := by
    rw [h13, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_DP0_A]; omega
  have ha14_nat : (s.getReg .x14).toNat = 0x10000 + (8192 * 10 + 512 + 8 * s0 - 8 * 41) := by
    rw [h14]; exact dpA_sub_toNat (by decide) (by omega) (by decide)
  have ha8_nat : (s.getReg .x8).toNat = 0x10000 + (8192 * 9 + 512 + 8 * s0 - 8 * 82) := by
    rw [h8]; exact dpA_sub_toNat (by decide) (by omega) (by decide)
  have ha15_nat : (s.getReg .x15).toNat = 0x10000 + (8192 * 11 + 512 + 8 * s1_idx) := by
    rw [h15, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_DP0_A]; omega
  have ha16_nat : (s.getReg .x16).toNat = 0x10000 + (8192 * 10 + 512 + 8 * s1_idx - 8 * 41) := by
    rw [h16]; exact dpA_sub_toNat (by decide) (by omega) (by decide)
  have ha9_nat : (s.getReg .x9).toNat = 0x10000 + (8192 * 9 + 512 + 8 * s1_idx - 8 * 82) := by
    rw [h9]; exact dpA_sub_toNat (by decide) (by omega) (by decide)
  -- Values from DP0_A
  have hl0_val : s.getMem (s.getReg .x13) = BitVec.ofNat 64 (dpCnt 43 41 11 0 s0) := by
    rw [h13]; exact (hdp 11 le_rfl).2.1 s0 (by unfold dp0RowLen; omega)
  have hl1_mul : s.getMem (s.getReg .x14) * 11#64 = BitVec.ofNat 64 (dpCnt 43 41 11 1 s0) := by
    rw [h14]; exact dpA_read1_mul (by omega) hdp
  have hl2_mul : s.getMem (s.getReg .x8) * 55#64 = BitVec.ofNat 64 (dpCnt 43 41 11 2 s0) := by
    rw [h8]; exact dpA_read2_mul (by omega) hdp
  have hr0_val : s.getMem (s.getReg .x15) = BitVec.ofNat 64 (dpCnt 43 41 11 0 s1_idx) := by
    rw [h15]; exact (hdp 11 le_rfl).2.1 s1_idx (by unfold dp0RowLen; omega)
  have hr1_mul : s.getMem (s.getReg .x16) * 11#64 = BitVec.ofNat 64 (dpCnt 43 41 11 1 s1_idx) := by
    rw [h16]; exact dpA_read1_mul (by omega) hdp
  have hr2_mul : s.getMem (s.getReg .x9) * 55#64 = BitVec.ofNat 64 (dpCnt 43 41 11 2 s1_idx) := by
    rw [h9]; exact dpA_read2_mul (by omega) hdp
  have hr01_val : s.getMem (s.getReg .x15) + s.getMem (s.getReg .x16) * 11#64 =
      BitVec.ofNat 64 (dpAtMost 43 41 11 1 s1_idx) := by rw [hr0_val, hr1_mul, bv_ofNat_add]; rfl
  have hr012_val : s.getMem (s.getReg .x15) + s.getMem (s.getReg .x16) * 11#64 + s.getMem (s.getReg .x9) * 55#64 =
      BitVec.ofNat 64 (dpAtMost 43 41 11 2 s1_idx) := by
    rw [hr01_val, hr2_mul, bv_ofNat_add]; rfl
  -- Intermediate cumulative values
  set a0 := cumAVal s0
  set t0 := mitmCnt0 43 41 11 11 2 398 s0
  set t1 := mitmCnt1 43 41 11 11 2 398 s0
  set t2 := mitmCnt2 43 41 11 11 2 398 s0
  have ha_next : a0 + t0 + t1 + t2 = cumAVal (s0 + 1) := by
    simp only [a0, t0, t1, t2, cumAVal, mitmPref, mitmCnt]; omega
  have hlt128 : cumAVal (s0 + 1) < 2 ^ 128 := cumAVal_lt_pow128 (by omega)
  have ht0_eq : t0 = dpCnt 43 41 11 0 s0 * dpAtMost 43 41 11 2 s1_idx := rfl
  have ht1_eq : t1 = dpCnt 43 41 11 1 s0 * dpAtMost 43 41 11 1 s1_idx := by simp [t1, mitmCnt1, s1_idx]
  have ht2_eq : t2 = dpCnt 43 41 11 2 s0 * dpCnt 43 41 11 0 s1_idx := by simp [t2, mitmCnt2, dpAtMost, s1_idx]
  -- 1. bcaPrep (`25..31`)
  have hblkP := symRun_reloc bcaPrepSym bcaIndepPrep (CodeAt.sub hcode 25 7 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, bcaPrepSym.res, Oblig.holds, Addr.eval, E.eval]
        refine ⟨?_, ?_, ?_⟩
        · rw [BitVec.add_zero]; exact accessValid_of_align8 (by omega) (by omega)
        · rw [BitVec.add_zero]; exact accessValid_of_align8 (by omega) (by omega)
        · rw [BitVec.add_zero]; exact accessValid_of_align8 (by omega) (by omega))
  set s1 := bcaPrepSym.res.st.toState s (bcaPrepSym.res.pc.eval s + ((base + 0x64#64) - 0x1000#64))
  have hs1_pc : s1.pc = base + 0x80#64 := by
    rw [SymState.toState_pc]; dsimp only [bcaPrepSym.res, E.eval]
    exact bv_reloc_off base 0x64#64 0x101c#64 0x80#64 (by decide)
  have hs1_m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty bcaMemPrep s _
  have hs1_pr : RegsPreserved bcaPrepClob s s1 := regsPreserved_of_sym bcaPresPrep s _
  have hs1_6 : s1.getReg .x6 = BitVec.ofNat 64 (dpCnt 43 41 11 0 s1_idx) := by
    rw [SymState.toState_getReg]; dsimp only [bcaPrepSym.res, RegFile.get, E.eval, Addr.eval]; exact hr0_val
  have hs1_28 : s1.getReg .x28 = BitVec.ofNat 64 (dpAtMost 43 41 11 1 s1_idx) := by
    rw [SymState.toState_getReg]; dsimp only [bcaPrepSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [h18]; exact hr01_val
  have hs1_29 : s1.getReg .x29 = BitVec.ofNat 64 (dpAtMost 43 41 11 2 s1_idx) := by
    rw [SymState.toState_getReg]; dsimp only [bcaPrepSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [h18, h19]; exact hr012_val
  -- 2. bcaT0 (`32..38`)
  have hblk0 := symRun_reloc bcaT0Sym bcaIndepT0 (CodeAt.sub hcode 32 7 (by decide)) s1 hs1_pc
    (by dsimp only [Result.obligs, Oblig.all, bcaT0Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs1_pr .x13 (by decide), BitVec.add_zero]
        exact accessValid_of_align8 (by omega) (by omega))
  set s2 := bcaT0Sym.res.st.toState s1 (bcaT0Sym.res.pc.eval s1 + ((base + 0x80#64) - 0x1000#64))
  have hs2_pc : s2.pc = base + 0x9c#64 := by
    rw [SymState.toState_pc]; dsimp only [bcaT0Sym.res, E.eval]
    exact bv_reloc_off base 0x80#64 0x101c#64 0x9c#64 (by decide)
  have hs2_m : MemEqOutside [] s1 s2 := memEqOutside_of_sym_empty bcaMemT0 s1 _
  have hs2_pr : RegsPreserved bcaTermClob s1 s2 := regsPreserved_of_sym bcaPresT0 s1 _
  have hmul0 := u128_add_mul (acc := a0) (x := dpCnt 43 41 11 0 s0) (y := dpAtMost 43 41 11 2 s1_idx)
    (lt_trans (dpCnt_zero_lt_pow63 (by decide) (by decide) (by decide)) (by decide))
    (lt_trans (dpAtMost_lt_pow63 (by decide) (by decide) (by decide)) (by decide)) (by omega)
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (a0 + t0) := by
    rw [SymState.toState_getReg]; dsimp only [bcaT0Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [hs1_pr .x11 (by decide), hs1_pr .x13 (by decide), hs1_m _ (by simp), h11, hl0_val, hs1_29, ht0_eq]
    exact hmul0.1
  have hs2_12 : s2.getReg .x12 = BitVec.ofNat 64 ((a0 + t0) / 2 ^ 64) := by
    rw [SymState.toState_getReg]
    change s1.getReg .x12 + rv64_mulhu (s1.getMem (s1.getReg .x13)) (s1.getReg .x29) +
      (if BitVec.ult (s1.getReg .x11 + s1.getMem (s1.getReg .x13) * s1.getReg .x29)
          (s1.getMem (s1.getReg .x13) * s1.getReg .x29) then 1#64 else 0#64) = _
    rw [hs1_pr .x11 (by decide), hs1_pr .x12 (by decide), hs1_pr .x13 (by decide), hs1_m _ (by simp),
      h11, h12, hl0_val, hs1_29, ht0_eq]
    exact hmul0.2
  -- 3. bcaT1 (`39..46`)
  have hblk1 := symRun_reloc bcaT1Sym bcaIndepT1 (CodeAt.sub hcode 39 8 (by decide)) s2 hs2_pc
    (by dsimp only [Result.obligs, Oblig.all, bcaT1Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs2_pr .x14 (by decide), hs1_pr .x14 (by decide), BitVec.add_zero]
        exact accessValid_of_align8 (by omega) (by omega))
  set s3 := bcaT1Sym.res.st.toState s2 (bcaT1Sym.res.pc.eval s2 + ((base + 0x9c#64) - 0x1000#64))
  have hs3_pc : s3.pc = base + 0xbc#64 := by
    rw [SymState.toState_pc]; dsimp only [bcaT1Sym.res, E.eval]
    exact bv_reloc_off base 0x9c#64 0x1020#64 0xbc#64 (by decide)
  have hs3_m : MemEqOutside [] s2 s3 := memEqOutside_of_sym_empty bcaMemT1 s2 _
  have hs3_pr : RegsPreserved bcaTermClob s2 s3 := regsPreserved_of_sym bcaPresT1 s2 _
  have hmul1 := u128_add_mul (acc := a0 + t0) (x := dpCnt 43 41 11 1 s0) (y := dpAtMost 43 41 11 1 s1_idx)
    (lt_trans (dpCnt_one_lt_pow63 (by decide) (by decide) (by decide)) (by decide))
    (lt_trans (dpAtMost_lt_pow63 (by decide) (by decide) (by decide)) (by decide)) (by omega)
  have hs2_14 : s2.getReg .x14 = s.getReg .x14 := (hs2_pr .x14 (by decide)).trans (hs1_pr .x14 (by decide))
  have hs2_18 : s2.getReg .x18 = 11#64 := (hs2_pr .x18 (by decide)).trans ((hs1_pr .x18 (by decide)).trans h18)
  have hs2_28 : s2.getReg .x28 = BitVec.ofNat 64 (dpAtMost 43 41 11 1 s1_idx) := (hs2_pr .x28 (by decide)).trans hs1_28
  have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 (a0 + t0 + t1) := by
    rw [SymState.toState_getReg]; dsimp only [bcaT1Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [hs2_11, hs2_14, hs2_18, hs2_28, (hs1_m.trans hs2_m) _ (by simp), hl1_mul, ht1_eq]
    exact hmul1.1
  have hs3_12 : s3.getReg .x12 = BitVec.ofNat 64 ((a0 + t0 + t1) / 2 ^ 64) := by
    rw [SymState.toState_getReg]
    change s2.getReg .x12 + rv64_mulhu (s2.getMem (s2.getReg .x14) * s2.getReg .x18) (s2.getReg .x28) +
      (if BitVec.ult (s2.getReg .x11 + s2.getMem (s2.getReg .x14) * s2.getReg .x18 * s2.getReg .x28)
          (s2.getMem (s2.getReg .x14) * s2.getReg .x18 * s2.getReg .x28) then 1#64 else 0#64) = _
    rw [hs2_11, hs2_12, hs2_14, hs2_18, hs2_28, (hs1_m.trans hs2_m) _ (by simp), hl1_mul, ht1_eq]
    exact hmul1.2
  -- 4. bcaT2 (`47..54`)
  have hblk2 := symRun_reloc bcaT2Sym bcaIndepT2 (CodeAt.sub hcode 47 8 (by decide)) s3 hs3_pc
    (by dsimp only [Result.obligs, Oblig.all, bcaT2Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs3_pr .x8 (by decide), hs2_pr .x8 (by decide), hs1_pr .x8 (by decide), BitVec.add_zero]
        exact accessValid_of_align8 (by omega) (by omega))
  set s4 := bcaT2Sym.res.st.toState s3 (bcaT2Sym.res.pc.eval s3 + ((base + 0xbc#64) - 0x1000#64))
  have hs4_pc : s4.pc = base + 0xdc#64 := by
    rw [SymState.toState_pc]; dsimp only [bcaT2Sym.res, E.eval]
    exact bv_reloc_off base 0xbc#64 0x1020#64 0xdc#64 (by decide)
  have hs4_m : MemEqOutside [] s3 s4 := memEqOutside_of_sym_empty bcaMemT2 s3 _
  have hs4_pr : RegsPreserved bcaTermClob s3 s4 := regsPreserved_of_sym bcaPresT2 s3 _
  have hmul2 := u128_add_mul (acc := a0 + t0 + t1) (x := dpCnt 43 41 11 2 s0) (y := dpCnt 43 41 11 0 s1_idx)
    (lt_trans (dpCnt_two_lt_pow63 (by decide) (by decide) (by decide)) (by decide))
    (lt_trans (dpCnt_zero_lt_pow63 (by decide) (by decide) (by decide)) (by decide)) (by omega)
  have hs3_8 : s3.getReg .x8 = s.getReg .x8 := (hs3_pr .x8 (by decide)).trans ((hs2_pr .x8 (by decide)).trans (hs1_pr .x8 (by decide)))
  have hs3_19 : s3.getReg .x19 = 55#64 := (hs3_pr .x19 (by decide)).trans ((hs2_pr .x19 (by decide)).trans ((hs1_pr .x19 (by decide)).trans h19))
  have hs3_6 : s3.getReg .x6 = BitVec.ofNat 64 (dpCnt 43 41 11 0 s1_idx) := (hs3_pr .x6 (by decide)).trans ((hs2_pr .x6 (by decide)).trans hs1_6)
  have hm_s_s3 : MemEqOutside [] s s3 := (hs1_m.trans hs2_m).trans hs3_m
  have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 (cumAVal (s0 + 1)) := by
    rw [SymState.toState_getReg]; dsimp only [bcaT2Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [hs3_11, hs3_8, hs3_19, hs3_6, hm_s_s3 _ (by simp), hl2_mul, ← ha_next, ht2_eq]
    exact hmul2.1
  have hs4_12 : s4.getReg .x12 = BitVec.ofNat 64 (cumAVal (s0 + 1) / 2 ^ 64) := by
    rw [SymState.toState_getReg]
    change s3.getReg .x12 + rv64_mulhu (s3.getMem (s3.getReg .x8) * s3.getReg .x19) (s3.getReg .x6) +
      (if BitVec.ult (s3.getReg .x11 + s3.getMem (s3.getReg .x8) * s3.getReg .x19 * s3.getReg .x6)
          (s3.getMem (s3.getReg .x8) * s3.getReg .x19 * s3.getReg .x6) then 1#64 else 0#64) = _
    rw [hs3_11, hs3_12, hs3_8, hs3_19, hs3_6, hm_s_s3 _ (by simp), hl2_mul, ← ha_next, ht2_eq]
    exact hmul2.2
  -- Register preservation s -> s4
  have hpr_s_s4 : RegsPreserved [.x5, .x6, .x7, .x11, .x12, .x28, .x29, .x30, .x31] s s4 :=
    (((hs1_pr.sgWeaken (by decide)).sgComp (hs2_pr.sgWeaken (by decide))).sgComp (hs3_pr.sgWeaken (by decide))).sgComp
      (hs4_pr.sgWeaken (by decide))
  have hs4_10 : s4.getReg .x10 = s.getReg .x10 := hpr_s_s4 .x10 (by decide)
  have hs4_13 : s4.getReg .x13 = s.getReg .x13 := hpr_s_s4 .x13 (by decide)
  have hs4_14 : s4.getReg .x14 = s.getReg .x14 := hpr_s_s4 .x14 (by decide)
  have hs4_8  : s4.getReg .x8  = s.getReg .x8  := hpr_s_s4 .x8  (by decide)
  have hs4_15 : s4.getReg .x15 = s.getReg .x15 := hpr_s_s4 .x15 (by decide)
  have hs4_16 : s4.getReg .x16 = s.getReg .x16 := hpr_s_s4 .x16 (by decide)
  have hs4_9  : s4.getReg .x9  = s.getReg .x9  := hpr_s_s4 .x9  (by decide)
  have hs4_17 : s4.getReg .x17 = BitVec.ofNat 64 (r' + 1) := (hpr_s_s4 .x17 (by decide)).trans h17
  -- 5. bcaNext (`55..65`)
  have hblkN := symRun_reloc bcaNextSym bcaIndepNext (CodeAt.sub hcode 55 11 (by decide)) s4 hs4_pc
    (by dsimp only [Result.obligs, Oblig.all, bcaNextSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs4_10]
        exact ⟨accessValid_of_align8 (by rw [ha10_24]; omega) (by rw [ha10_24]; omega),
               accessValid_of_align8 (by rw [ha10_16]; omega) (by rw [ha10_16]; omega)⟩)
  set s5 := bcaNextSym.res.st.toState s4 (bcaNextSym.res.pc.eval s4 + ((base + 0xdc#64) - 0x1000#64))
  have hs5_pr4 : RegsPreserved bcaNextClob s4 s5 := regsPreserved_of_sym bcaPresNext s4 _
  have hs5_m4 : MemEqOutside [(0x40000 + 16 * s0 + 16, 0x40000 + 16 * s0 + 32)] s4 s5 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [bcaNextSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl
    · dsimp only [Addr.eval, E.eval]; rw [hs4_10]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (rw [ha10_24] at h; omega)
    · dsimp only [Addr.eval, E.eval]; rw [hs4_10]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (rw [ha10_16] at h; omega)
  have h17_next : s4.getReg .x17 + (0xffffffffffffffff#64 : Word) = BitVec.ofNat 64 r' := by
    rw [hs4_17, show (0xffffffffffffffff#64 : Word) = -BitVec.ofNat 64 1 from rfl, ← BitVec.sub_eq_add_neg,
      bv_ofNat_sub (by omega) (by omega)]; simp
  have hs5_pc : s5.pc = (if r' = 0 then base + 0x108#64 else base + 0x64#64) := by
    rw [SymState.toState_pc]; dsimp only [bcaNextSym.res]
    cases r' with
    | zero =>
      simp only [↓reduceIte]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h17_next]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base 0xdc#64 0x102c#64 0x108#64 (by decide)
    | succ r'' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h17_next]
                              simp only [bne_iff_ne, ne_eq]
                              intro h; have := congrArg BitVec.toNat h
                              rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this)]
      dsimp only [E.eval]; exact bv_reloc_off base 0xdc#64 0xf88#64 0x64#64 (by decide)
  have hs5_10 : s5.getReg .x10 = ADDR_CUM_A + BitVec.ofNat 64 (16 * (s0 + 1)) := by
    rw [SymState.toState_getReg]; dsimp only [bcaNextSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hs4_10, h10, BitVec.add_assoc, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
    apply congrArg (ADDR_CUM_A + ·); apply congrArg (BitVec.ofNat 64); omega
  have hs5_13 : s5.getReg .x13 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (s0 + 1)) := by
    rw [SymState.toState_getReg]; dsimp only [bcaNextSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hs4_13, h13, BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    apply congrArg (ADDR_DP0_A + ·); apply congrArg (BitVec.ofNat 64); omega
  have hs5_14 : s5.getReg .x14 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (s0 + 1)) - BitVec.ofNat 64 (8 * 41) := by
    rw [SymState.toState_getReg]; dsimp only [bcaNextSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hs4_14, h14, sub_add_eq_add_sub, BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    apply congrArg (· - BitVec.ofNat 64 (8 * 41)); apply congrArg (ADDR_DP0_A + ·); apply congrArg (BitVec.ofNat 64); omega
  have hs5_8 : s5.getReg .x8 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * (s0 + 1)) - BitVec.ofNat 64 (8 * 82) := by
    rw [SymState.toState_getReg]; dsimp only [bcaNextSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hs4_8, h8, sub_add_eq_add_sub, BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    apply congrArg (· - BitVec.ofNat 64 (8 * 82)); apply congrArg (ADDR_DP0_A + ·); apply congrArg (BitVec.ofNat 64); omega
  have hs5_15 : 0 < r' → s5.getReg .x15 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (398 - (s0 + 1))) := by
    intro hr'
    rw [SymState.toState_getReg]; dsimp only [bcaNextSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hs4_15, h15, BitVec.add_assoc, show (0xfffffffffffffff8#64 : Word) = -BitVec.ofNat 64 8 from rfl,
      ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) (by omega)]
    apply congrArg (ADDR_DP0_A + ·); apply congrArg (BitVec.ofNat 64); omega
  have hs5_16 : 0 < r' → s5.getReg .x16 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (398 - (s0 + 1))) - BitVec.ofNat 64 (8 * 41) := by
    intro hr'
    rw [SymState.toState_getReg]; dsimp only [bcaNextSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hs4_16, h16, sub_add_eq_add_sub, BitVec.add_assoc, show (0xfffffffffffffff8#64 : Word) = -BitVec.ofNat 64 8 from rfl,
      ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) (by omega)]
    apply congrArg (· - BitVec.ofNat 64 (8 * 41)); apply congrArg (ADDR_DP0_A + ·); apply congrArg (BitVec.ofNat 64); omega
  have hs5_9 : 0 < r' → s5.getReg .x9 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * (398 - (s0 + 1))) - BitVec.ofNat 64 (8 * 82) := by
    intro hr'
    rw [SymState.toState_getReg]; dsimp only [bcaNextSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hs4_9, h9, sub_add_eq_add_sub, BitVec.add_assoc, show (0xfffffffffffffff8#64 : Word) = -BitVec.ofNat 64 8 from rfl,
      ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) (by omega)]
    apply congrArg (· - BitVec.ofNat 64 (8 * 82)); apply congrArg (ADDR_DP0_A + ·); apply congrArg (BitVec.ofNat 64); omega
  have hs5_17 : s5.getReg .x17 = BitVec.ofNat 64 r' := by
    rw [SymState.toState_getReg]; dsimp only [bcaNextSym.res, RegFile.get, E.eval, BinOp.eval]; exact h17_next
  have hs5_get :
      s5.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (s0 + 1))) = BitVec.ofNat 64 (cumAVal (s0 + 1)) ∧
      s5.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (s0 + 1) + 8)) = BitVec.ofNat 64 (cumAVal (s0 + 1) / 2 ^ 64) := by
    constructor
    · rw [SymState.toState_getMem]; dsimp only [bcaNextSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs4_10]; intro heq
                                have h := congrArg BitVec.toNat heq; rw [ha10_24, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)] at h
                                simp [ADDR_CUM_A] at h; omega),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]
                                conv_rhs => rw [hs4_10, h10, BitVec.add_assoc, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
                                apply congrArg (ADDR_CUM_A + ·); apply congrArg (BitVec.ofNat 64); omega)]
      dsimp only [E.eval]; exact hs4_11
    · rw [SymState.toState_getMem]; dsimp only [bcaNextSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]
                                conv_rhs => rw [hs4_10, h10, BitVec.add_assoc, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, bv_ofNat_add]
                                apply congrArg (ADDR_CUM_A + ·); apply congrArg (BitVec.ofNat 64); omega)]
      dsimp only [E.eval]; exact hs4_12
  exact ⟨s5, Steps.of_eq ((((hblkP.trans hblk0).trans hblk1).trans hblk2).trans hblkN) rfl rfl,
    hs5_pc, (hpr_s_s4.sgWeaken (by decide)).sgComp (hs5_pr4.sgWeaken (by decide)),
    (sgMemEq_nil_weaken (hm_s_s3.trans hs4_m)).trans hs5_m4,
    hs5_10, (hs5_pr4 .x11 (by decide)).trans hs4_11, (hs5_pr4 .x12 (by decide)).trans hs4_12,
    hs5_13, hs5_14, hs5_8, hs5_15, hs5_16, hs5_9, hs5_17,
    ((hs5_pr4 .x18 (by decide)).trans (hpr_s_s4 .x18 (by decide))).trans h18,
    ((hs5_pr4 .x19 (by decide)).trans (hpr_s_s4 .x19 (by decide))).trans h19,
    hs5_get.1, hs5_get.2⟩

/-- Inner loop `bcuma2_loop` (`25..65`) writing `CUM_A[s0 + 1 .. 399]`. -/
private theorem bcuma_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_SG_build_cum_a_c2) :
    ∀ (rem s0 : Nat), s0 + rem = 399 → 0 < rem →
    ∀ (s : MachineState),
      s.pc = base + 0x64#64 →
      Dp0TableAt s ADDR_DP0_A 11 43 398 →
      s.getReg .x10 = ADDR_CUM_A + BitVec.ofNat 64 (16 * s0) →
      s.getReg .x11 = BitVec.ofNat 64 (cumAVal s0) →
      s.getReg .x12 = BitVec.ofNat 64 (cumAVal s0 / 2 ^ 64) →
      s.getReg .x13 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * s0) →
      s.getReg .x14 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 41) →
      s.getReg .x8  = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 82) →
      s.getReg .x15 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (398 - s0)) →
      s.getReg .x16 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (398 - s0)) - BitVec.ofNat 64 (8 * 41) →
      s.getReg .x9  = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * (398 - s0)) - BitVec.ofNat 64 (8 * 82) →
      s.getReg .x17 = BitVec.ofNat 64 rem →
      s.getReg .x18 = 11#64 →
      s.getReg .x19 = 55#64 →
      ∃ t : MachineState,
        Steps image s (41 * rem) (71 * rem) t ∧
        t.pc = base + 0x108#64 ∧
        RegsPreserved bcaLoopClob s t ∧
        MemEqOutside [(0x40000 + 16 * s0 + 16, 0x41900)] s t ∧
        ∀ idx, s0 + 1 ≤ idx → idx ≤ 399 →
          t.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * idx)) = BitVec.ofNat 64 (cumAVal idx) ∧
          t.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * idx + 8)) = BitVec.ofNat 64 (cumAVal idx / 2 ^ 64) := by
  intro rem; induction rem with
  | zero => intro _ _ h; omega
  | succ r' ih =>
    intro s0 hs0r _ s hpc hdp h10 h11 h12 h13 h14 h8 h15 h16 h9 h17 h18 h19
    obtain ⟨s5, hsteps_iter, hs5_pc, hs5_pres, hs5_mem_iter, hs5_10, hs5_11, hs5_12, hs5_13, hs5_14, hs5_8,
      hs5_15, hs5_16, hs5_9, hs5_17, hs5_18, hs5_19, hs5_get0, hs5_get8⟩ :=
      bcuma_step hcode r' s0 hs0r s hpc hdp h10 h11 h12 h13 h14 h8 h15 h16 h9 h17 h18 h19
    cases r' with
    | zero =>
      simp only [↓reduceIte] at hs5_pc
      refine ⟨s5, hsteps_iter, hs5_pc, hs5_pres, ?_, ?_⟩
      · exact hs5_mem_iter.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                                        exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)
      · intro idx hlo hhi
        have hidx : idx = s0 + 1 := by omega
        subst hidx; exact ⟨hs5_get0, hs5_get8⟩
    | succ r'' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hs5_pc
      have hs5_dp : Dp0TableAt s5 ADDR_DP0_A 11 43 398 :=
        hdp.of_memEqOutside hs5_mem_iter le_rfl (by decide) (by decide)
          (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_DP0_A]; omega)
      obtain ⟨t, hstepsR, htpc, htpres, htmem, htget⟩ :=
        ih (s0 + 1) (by omega) (by omega) s5 hs5_pc hs5_dp hs5_10 hs5_11 hs5_12 hs5_13 hs5_14 hs5_8
          (hs5_15 (by omega)) (hs5_16 (by omega)) (hs5_9 (by omega)) hs5_17 hs5_18 hs5_19
      have hmem_all : MemEqOutside [(0x40000 + 16 * s0 + 16, 0x41900)] s t := by
        have hm1 : MemEqOutside [(0x40000 + 16 * s0 + 16, 0x41900)] s s5 :=
          hs5_mem_iter.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                                    exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)
        have hm2 : MemEqOutside [(0x40000 + 16 * s0 + 16, 0x41900)] s5 t :=
          htmem.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                             exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩)
        exact hm1.trans hm2
      refine ⟨t, Steps.of_eq (hsteps_iter.trans hstepsR) (by omega) (by omega),
        htpc, hs5_pres.sgComp htpres, hmem_all, ?_⟩
      intro idx hlo hhi
      by_cases hidx : idx = s0 + 1
      · subst hidx
        have hnat0 : (ADDR_CUM_A + BitVec.ofNat 64 (16 * (s0 + 1))).toNat = 0x40000 + 16 * s0 + 16 := by
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_CUM_A]; omega
        have hnat8 : (ADDR_CUM_A + BitVec.ofNat 64 (16 * (s0 + 1) + 8)).toNat = 0x40000 + 16 * s0 + 24 := by
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_CUM_A]; omega
        have hpres0 := htmem _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [hnat0]; omega)
        have hpres8 := htmem _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [hnat8]; omega)
        exact ⟨hpres0.trans hs5_get0, hpres8.trans hs5_get8⟩
      · exact htget idx (by omega) hhi

/-- Full specification of `CODE_SG_build_cum_a_c2` (72 insns at any `base`). -/
theorem buildCumA_c2_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_SG_build_cum_a_c2)
    (s : MachineState) (hpc : s.pc = base)
    (hdp : Dp0TableAt s ADDR_DP0_A 11 43 398)
    (hspLo : 0x100000 ≤ (s.getReg .x2).toNat)
    (hspHi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0) :
    ∃ st cyc t, Steps image s st cyc t ∧
      cyc ≤ 28400 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved buildCumAClob s t ∧
      MemEqOutside [((s.getReg .x2).toNat - 32, (s.getReg .x2).toNat), cumARange] s t ∧
      CumATableAt t := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hro : RODATA_LO = 0xfff700 := rfl
  set sp := s.getReg .x2
  have hspLo' : 0x100000 ≤ sp.toNat := hspLo
  have hspHi' : sp.toNat ≤ RODATA_LO := hspHi
  have hsp8' : sp.toNat % 8 = 0 := hsp8
  have hsp16M : sp.toNat ≤ 0x1000000 := by omega
  have hsp_sub_eq : ∀ (c : Word) (off : Nat), 0 < off → off ≤ 32 → c = BitVec.ofNat 64 (2 ^ 64 - off) →
      sp + c = BitVec.ofNat 64 (sp.toNat - off) := by
    intro c off hpos hoff hc; subst hc
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    have : sp.toNat + (2 ^ 64 - off) = 2 ^ 64 + (sp.toNat - off) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hsp_valid : ∀ (c : Word) (off : Nat), 8 ≤ off → off ≤ 32 → off % 8 = 0 →
      c = BitVec.ofNat 64 (2 ^ 64 - off) → accessValid (sp + c) 8 = true := by
    intro c off h8lo hoff h8 hc
    rw [hsp_sub_eq c off (by omega) hoff hc]
    exact accessValid_of_align8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hsp8_w  : sp + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (sp.toNat - 8)  := hsp_sub_eq _ 8  (by decide) (by decide) rfl
  have hsp16_w : sp + 0xfffffffffffffff0#64 = BitVec.ofNat 64 (sp.toNat - 16) := hsp_sub_eq _ 16 (by decide) (by decide) rfl
  have hsp24_w : sp + 0xffffffffffffffe8#64 = BitVec.ofNat 64 (sp.toNat - 24) := hsp_sub_eq _ 24 (by decide) (by decide) rfl
  have hsp32_w : sp + 0xffffffffffffffe0#64 = BitVec.ofNat 64 (sp.toNat - 32) := hsp_sub_eq _ 32 (by decide) (by decide) rfl
  have hsp_eq : s.getReg .x2 = sp := rfl
  -- 1. Prologue (`0..4`): save s0..s3 at [sp-32, sp)
  have hblkPro := symRun_reloc bcaProSym bcaIndepPro (CodeAt.sub hcode 0 5 (by decide)) s (by rw [hpc]; simp)
    (by dsimp only [Result.obligs, Oblig.all, bcaProSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [hsp_eq]
        exact ⟨hsp_valid _ 8  (by decide) (by decide) (by decide) rfl,
               hsp_valid _ 16 (by decide) (by decide) (by decide) rfl,
               hsp_valid _ 24 (by decide) (by decide) (by decide) rfl,
               hsp_valid _ 32 (by decide) (by decide) (by decide) rfl⟩)
  set s0a := bcaProSym.res.st.toState s (bcaProSym.res.pc.eval s + ((base + 0#64) - 0x1000#64))
  have hs0a_pc : s0a.pc = base + 0x14#64 := by
    rw [SymState.toState_pc]; dsimp only [bcaProSym.res, E.eval]
    rw [BitVec.add_zero]; exact bv_reloc_pc0 base 0x14#64
  have hs0a_pr : RegsPreserved [.x2] s s0a := regsPreserved_of_sym bcaPresPro s _
  have hs0a_sp : s0a.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 32) := by
    rw [SymState.toState_getReg]; dsimp only [bcaProSym.res, RegFile.get, E.eval, BinOp.eval]; exact hsp32_w
  have hs0a_m : MemEqOutside [(sp.toNat - 32, sp.toNat)] s s0a := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [bcaProSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval, BinOp.eval]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (
        rw [hsp_eq] at h
        first | rw [hsp8_w] at h | rw [hsp16_w] at h | rw [hsp24_w] at h | rw [hsp32_w] at h
        rw [bv_ofNat_toNat_of_lt (by omega)] at h; omega))
  have hsp_ne : ∀ a b : Nat, a ≤ 32 → b ≤ 32 → a ≠ b →
      BitVec.ofNat 64 (sp.toNat - a) ≠ BitVec.ofNat 64 (sp.toNat - b) := by
    intro a b ha hb hne heq
    have := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
  have hs0a_slot8 : s0a.getMem (BitVec.ofNat 64 (sp.toNat - 32)) = s.getReg .x8 := by
    rw [SymState.toState_getMem]; dsimp only [bcaProSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp_eq, hsp8_w]; exact hsp_ne 32 8 (by decide) (by decide) (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp_eq, hsp16_w]; exact hsp_ne 32 16 (by decide) (by decide) (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp_eq, hsp24_w]; exact hsp_ne 32 24 (by decide) (by decide) (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp_eq, hsp32_w])]
    rfl
  have hs0a_slot9 : s0a.getMem (BitVec.ofNat 64 (sp.toNat - 24)) = s.getReg .x9 := by
    rw [SymState.toState_getMem]; dsimp only [bcaProSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp_eq, hsp8_w]; exact hsp_ne 24 8 (by decide) (by decide) (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp_eq, hsp16_w]; exact hsp_ne 24 16 (by decide) (by decide) (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp_eq, hsp24_w])]
    rfl
  have hs0a_slot18 : s0a.getMem (BitVec.ofNat 64 (sp.toNat - 16)) = s.getReg .x18 := by
    rw [SymState.toState_getMem]; dsimp only [bcaProSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp_eq, hsp8_w]; exact hsp_ne 16 8 (by decide) (by decide) (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp_eq, hsp16_w])]
    rfl
  have hs0a_slot19 : s0a.getMem (BitVec.ofNat 64 (sp.toNat - 8)) = s.getReg .x19 := by
    rw [SymState.toState_getMem]; dsimp only [bcaProSym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hsp_eq, hsp8_w])]
    rfl
  -- 2. Init (`5..24`)
  have hblk0 := symRun_reloc bcaInitSym bcaIndepInit (CodeAt.sub hcode 5 20 (by decide)) s0a hs0a_pc
    (by simp [Result.obligs, Oblig.all, bcaInitSym.res, Oblig.holds, Addr.eval, E.eval])
  set s1 := bcaInitSym.res.st.toState s0a (bcaInitSym.res.pc.eval s0a + ((base + 0x14#64) - 0x1000#64))
  have hs1_pc : s1.pc = base + 0x64#64 := by
    rw [SymState.toState_pc]; dsimp only [bcaInitSym.res, E.eval]
    exact bv_reloc_off base 0x14#64 0x1050#64 0x64#64 (by decide)
  have hs1_m0 : MemEqOutside [(0x40000, 0x40010)] s0a s1 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [bcaInitSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> (intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> simp [Addr.eval] at h)
  have hs1_pr : RegsPreserved bcaLoopClob s0a s1 := regsPreserved_of_sym bcaPresInit s0a _
  have hs1_dp : Dp0TableAt s1 ADDR_DP0_A 11 43 398 :=
    (hdp.of_memEqOutside hs0a_m le_rfl (by decide) (by decide)
      (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; simp [ADDR_DP0_A]; omega)).of_memEqOutside
      hs1_m0 le_rfl (by decide) (by decide)
      (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; decide)
  have hs1_get0 :
      s1.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * 0)) = BitVec.ofNat 64 (cumAVal 0) ∧
      s1.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * 0 + 8)) = BitVec.ofNat 64 (cumAVal 0 / 2 ^ 64) := by
    constructor
    · rw [SymState.toState_getMem]; dsimp only [bcaInitSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide), sgMemEval_cons_eq (by dsimp only [Addr.eval]; decide)]; rfl
    · rw [SymState.toState_getMem]; dsimp only [bcaInitSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval]; decide)]; rfl
  -- 3. Loop (`25..65`, 399 iterations)
  obtain ⟨s2, hstepsL, hs2_pc, hs2_pr, hs2_m, hs2_get⟩ :=
    bcuma_loop hcode 399 0 (by decide) (by decide) s1 hs1_pc hs1_dp
      (by rw [SymState.toState_getReg]; dsimp only [bcaInitSym.res, RegFile.get, E.eval]; decide)
      rfl rfl
      (by rw [SymState.toState_getReg]; dsimp only [bcaInitSym.res, RegFile.get, E.eval]; decide)
      (by rw [SymState.toState_getReg]; dsimp only [bcaInitSym.res, RegFile.get, E.eval]; decide)
      (by rw [SymState.toState_getReg]; dsimp only [bcaInitSym.res, RegFile.get, E.eval]; decide)
      (by rw [SymState.toState_getReg]; dsimp only [bcaInitSym.res, RegFile.get, E.eval]; decide)
      (by rw [SymState.toState_getReg]; dsimp only [bcaInitSym.res, RegFile.get, E.eval]; decide)
      (by rw [SymState.toState_getReg]; dsimp only [bcaInitSym.res, RegFile.get, E.eval]; decide)
      (by rw [SymState.toState_getReg]; rfl)
      (by rw [SymState.toState_getReg]; rfl)
      (by rw [SymState.toState_getReg]; rfl)
  have hm_0a_2 : MemEqOutside [cumARange] s0a s2 := by
    have hm1 : MemEqOutside [cumARange] s0a s1 :=
      hs1_m0.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                          exact ⟨_, List.mem_cons_self .., by decide, by decide⟩)
    have hm2 : MemEqOutside [cumARange] s1 s2 :=
      hs2_m.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                         exact ⟨_, List.mem_cons_self .., by decide, by decide⟩)
    exact hm1.trans hm2
  have hs2_sp : s2.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 32) :=
    (hs2_pr .x2 (by decide)).trans ((hs1_pr .x2 (by decide)).trans hs0a_sp)
  -- 4. Epilogue (`66..70`) + ret (`71`)
  have hsp_ep_eq : ∀ (off : Nat), off ≤ 24 →
      BitVec.ofNat 64 (sp.toNat - 32) + BitVec.ofNat 64 off = BitVec.ofNat 64 (sp.toNat - (32 - off)) := by
    intro off hoff; rw [bv_ofNat_add]; apply congrArg (BitVec.ofNat 64); omega
  have hsp_ep_valid : ∀ (off : Nat), off ≤ 24 → off % 8 = 0 →
      accessValid (BitVec.ofNat 64 (sp.toNat - 32) + BitVec.ofNat 64 off) 8 = true := by
    intro off hoff h8; rw [hsp_ep_eq off hoff]
    exact accessValid_of_align8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hblkEp := symRun_reloc bcaEpSym bcaIndepEp (CodeAt.sub hcode 66 5 (by decide)) s2 hs2_pc
    (by dsimp only [Result.obligs, Oblig.all, bcaEpSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs2_sp]
        exact ⟨hsp_ep_valid 24 (by decide) (by decide),
               hsp_ep_valid 16 (by decide) (by decide),
               hsp_ep_valid 8  (by decide) (by decide),
               by rw [BitVec.add_zero]; exact accessValid_of_align8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
                    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)⟩)
  set s3 := bcaEpSym.res.st.toState s2 (bcaEpSym.res.pc.eval s2 + ((base + 0x108#64) - 0x1000#64))
  have hs3_pc : s3.pc = base + 0x11c#64 := by
    rw [SymState.toState_pc]; dsimp only [bcaEpSym.res, E.eval]
    exact bv_reloc_off base 0x108#64 0x1014#64 0x11c#64 (by decide)
  have hs3_m : MemEqOutside [] s2 s3 := memEqOutside_of_sym_empty bcaMemEp s2 _
  have hs3_pr : RegsPreserved bcaEpClob s2 s3 := regsPreserved_of_sym bcaPresEp s2 _
  have hret := Steps.of_ret hcode 71 rfl s3 hs3_pc
  set t := s3.setPC (s3.getReg .x1 &&& ~~~1#64)
  have hs2_slot_pres : ∀ k ≤ 32, s2.getMem (BitVec.ofNat 64 (sp.toNat - k)) = s0a.getMem (BitVec.ofNat 64 (sp.toNat - k)) :=
    fun k hk => hm_0a_2 _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                              right; rw [bv_ofNat_toNat_of_lt (by omega)]; simp [cumARange]; omega)
  have hs3_sp : s3.getReg .x2 = sp := by
    rw [SymState.toState_getReg]; dsimp only [bcaEpSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hs2_sp, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hs3_x8 : s3.getReg .x8 = s.getReg .x8 := by
    rw [SymState.toState_getReg]; dsimp only [bcaEpSym.res, RegFile.get, E.eval, Addr.eval]
    rw [hs2_sp, hs2_slot_pres 32 le_rfl]; exact hs0a_slot8
  have hs3_x9 : s3.getReg .x9 = s.getReg .x9 := by
    rw [SymState.toState_getReg]; dsimp only [bcaEpSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [hs2_sp, hsp_ep_eq 8 (by decide), hs2_slot_pres 24 (by decide)]; exact hs0a_slot9
  have hs3_x18 : s3.getReg .x18 = s.getReg .x18 := by
    rw [SymState.toState_getReg]; dsimp only [bcaEpSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [hs2_sp, hsp_ep_eq 16 (by decide), hs2_slot_pres 16 (by decide)]; exact hs0a_slot18
  have hs3_x19 : s3.getReg .x19 = s.getReg .x19 := by
    rw [SymState.toState_getReg]; dsimp only [bcaEpSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [hs2_sp, hsp_ep_eq 24 (by decide), hs2_slot_pres 8 (by decide)]; exact hs0a_slot19
  have hpres_all : RegsPreserved buildCumAClob s t := by
    intro r hr
    change s3.getReg r = s.getReg r
    have hother : r ∉ bcaEpClob → r ∉ bcaLoopClob → r ≠ .x2 → s3.getReg r = s.getReg r :=
      fun hE hL h2 => (hs3_pr r hE).trans ((hs2_pr r hL).trans ((hs1_pr r hL).trans (hs0a_pr r (by simp [h2]))))
    cases r with
    | x2 => exact hs3_sp
    | x8 => exact hs3_x8
    | x9 => exact hs3_x9
    | x18 => exact hs3_x18
    | x19 => exact hs3_x19
    | _ =>
      first
      | exact absurd (by decide) hr
      | exact hother (by decide) (by decide) (by decide)
  have hm_all : MemEqOutside [(sp.toNat - 32, sp.toNat), cumARange] s t := by
    have h1 : MemEqOutside [(sp.toNat - 32, sp.toNat), cumARange] s s0a :=
      hs0a_m.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                          exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩)
    have h2 : MemEqOutside [(sp.toNat - 32, sp.toNat), cumARange] s0a s2 :=
      hm_0a_2.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                           exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩)
    exact ((h1.trans h2).trans (sgMemEq_nil_weaken hs3_m)).trans (fun _ _ => rfl)
  have ht_cum : CumATableAt t := by
    intro idx hidx
    change s3.getMem _ = _ ∧ s3.getMem _ = _
    rw [hs3_m _ (by simp), hs3_m _ (by simp)]
    cases idx with
    | zero =>
      have h0 : (ADDR_CUM_A + BitVec.ofNat 64 (16 * 0)).toNat = 0x40000 := by decide
      have h8 : (ADDR_CUM_A + BitVec.ofNat 64 (16 * 0 + 8)).toNat = 0x40008 := by decide
      exact ⟨(hs2_m _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [h0]; omega)).trans hs1_get0.1,
             (hs2_m _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [h8]; omega)).trans hs1_get0.2⟩
    | succ k => exact hs2_get (k + 1) (by omega) hidx
  have hs3_x1 : s3.getReg .x1 = s.getReg .x1 := hpres_all .x1 (by decide)
  refine ⟨_, _, t, (((hblkPro.trans hblk0).trans hstepsL).trans hblkEp).trans hret,
    by dsimp only [bcaProSym.res, bcaInitSym.res, bcaEpSym.res]; omega,
    by change s3.getReg .x1 &&& ~~~1#64 = _; rw [hs3_x1],
    hpres_all, hm_all, ht_cum⟩

/-- Full specification of `build_cum_a` (`SG_PC_build_cum_a = 0x1df0`, jumping to `SG_PC_build_cum_a_c2 = 0x36c8`). -/
theorem buildCumA_spec {image : Image}
    (hc : SgCumACode image)
    (s : MachineState) (hpc : s.pc = SG_PC_build_cum_a)
    (hdp : Dp0TableAt s ADDR_DP0_A 11 43 398)
    (hspLo : 0x100000 ≤ (s.getReg .x2).toNat)
    (hspHi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0) :
    ∃ st cyc t, Steps image s st cyc t ∧
      cyc ≤ 29000 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved buildCumAClob s t ∧
      MemEqOutside [((s.getReg .x2).toNat - 32, (s.getReg .x2).toNat), cumARange] s t ∧
      CumATableAt t := by
  have hf : fetch image s = some (.base (.JAL .x0 0x0018d8#21)) := by
    rw [CodeAt.fetch_at hc.stub 0 0x0d90106f#32 rfl s (by rw [hpc]; decide)]; rfl
  have hs0 : ordinaryStep s (.base (.JAL .x0 0x0018d8#21)) = some (s.setPC (s.pc + signExtend21 0x0018d8#21)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]
  have hstJ : Steps image s 1 1 (s.setPC (s.pc + signExtend21 0x0018d8#21)) :=
    Steps.step hf hs0 (Steps.refl _)
  set s1 := s.setPC (s.pc + signExtend21 0x0018d8#21)
  have hs1_pc : s1.pc = SG_PC_build_cum_a_c2 := by
    change s.pc + signExtend21 0x0018d8#21 = SG_PC_build_cum_a_c2; rw [hpc]; decide
  have hs1_dp : Dp0TableAt s1 ADDR_DP0_A 11 43 398 :=
    hdp.of_memEqOutside (ranges := []) (fun _ _ => MachineState.getMem_setPC) le_rfl (by decide) (by decide) (by simp)
  have hs1_sp : s1.getReg .x2 = s.getReg .x2 := MachineState.getReg_setPC
  obtain ⟨st, cyc, t, hst, hcyc, htpc, htpr, htm, htcum⟩ :=
    buildCumA_c2_spec hc.c2 s1 hs1_pc hs1_dp (by rw [hs1_sp]; exact hspLo) (by rw [hs1_sp]; exact hspHi) (by rw [hs1_sp]; exact hsp8)
  refine ⟨_, _, t, hstJ.trans hst, by omega, ?_, fun r hr => (htpr r hr).trans MachineState.getReg_setPC, ?_, htcum⟩
  · rw [htpc, MachineState.getReg_setPC]
  · rw [hs1_sp] at htm; exact fun a ha => (htm a ha).trans MachineState.getMem_setPC

end ShrincsGolfCandidate.M167_2832.Machine.SgWotsCumAProof
