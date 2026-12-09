import ShrincsGolfCandidate.M167_2832.Machine.VfWotsMath

/-!
# `M167_2832` Shape-A Cumulative Split Table Proof (`VfCumAProof.lean`)

Proves `buildCumA_spec` (`CODE_build_cum_a[0]` jump to `CODE_VF_build_cum_a_c2`, 72 insns,
`16,391` steps / `28,361` cycles, writes only `[(0x40000, 0x41900), (sp - 32, sp)]`):
establishes `CumAInMem t` (`400` 128-bit entries for `C = 2, V = 398`) from
`Dp0InMem s ADDR_DP0_A 11 43 398`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfCumAProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfWotsMath

set_option maxRecDepth 40000
set_option linter.unusedSimpArgs false

private abbrev sliceCode (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len

private def bcumaSave  : List (BitVec 32) := sliceCode CODE_VF_build_cum_a_c2 0 5
private def bcumaSetup : List (BitVec 32) := sliceCode CODE_VF_build_cum_a_c2 5 20
private def bcumaR     : List (BitVec 32) := sliceCode CODE_VF_build_cum_a_c2 25 7
private def bcumaT0    : List (BitVec 32) := sliceCode CODE_VF_build_cum_a_c2 32 7
private def bcumaT1    : List (BitVec 32) := sliceCode CODE_VF_build_cum_a_c2 39 8
private def bcumaT2    : List (BitVec 32) := sliceCode CODE_VF_build_cum_a_c2 47 19
private def bcumaEpil  : List (BitVec 32) := sliceCode CODE_VF_build_cum_a_c2 66 5

shrincs_block bcumaSymSave  := symRun {} bcumaSave  0x1000#64 8
shrincs_block bcumaSymSetup := symRun {} bcumaSetup 0x1000#64 24
shrincs_block bcumaSymR     := symRun {} bcumaR     0x1000#64 12
shrincs_block bcumaSymT0    := symRun {} bcumaT0    0x1000#64 12
shrincs_block bcumaSymT1    := symRun {} bcumaT1    0x1000#64 12
shrincs_block bcumaSymT2    := symRun {} bcumaT2    0x1000#64 24
shrincs_block bcumaSymEpil  := symRun {} bcumaEpil  0x1000#64 10

private theorem bcumaIndepSave  : allPcIndep bcumaSave  = true := rfl
private theorem bcumaIndepSetup : allPcIndep bcumaSetup = true := rfl
private theorem bcumaIndepR     : allPcIndep bcumaR     = true := rfl
private theorem bcumaIndepT0    : allPcIndep bcumaT0    = true := rfl
private theorem bcumaIndepT1    : allPcIndep bcumaT1    = true := rfl
private theorem bcumaIndepT2    : allPcIndep bcumaT2    = true := rfl
private theorem bcumaIndepEpil  : allPcIndep bcumaEpil  = true := rfl

private theorem bcumaMemR    : bcumaSymR.res.st.mem    = [] := rfl
private theorem bcumaMemT0   : bcumaSymT0.res.st.mem   = [] := rfl
private theorem bcumaMemT1   : bcumaSymT1.res.st.mem   = [] := rfl
private theorem bcumaMemEpil : bcumaSymEpil.res.st.mem = [] := rfl

private theorem bcuma_jmp_insn : CODE_build_cum_a[0]? = some (0x3a00106f#32) := by decide
private theorem decode_bcuma_jmp : decodeInstruction (0x3a00106f#32) = some (.base (.JAL .x0 0x13a0#21)) := rfl
private theorem bcuma_ret_insn : CODE_VF_build_cum_a_c2[71]? = some (0x00008067#32) := by decide

private theorem steps_of_jal_x0 {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x0 off))) :
    Steps image s 1 1 (s.setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]
  exact Steps.step hf hs (Steps.refl _)

private def bcumaLoopClob : List Reg := wotsDpClob ++ [.x8, .x9, .x18, .x19]

theorem cumAVal_lt_2p128 (idx : Nat) (hidx : idx ≤ 399) : cumAVal idx < 2 ^ 128 := by
  have htot : mitmPref 43 41 11 11 2 398 399 = N_HTX 0 := mitmPref_total 0
  have hmono : ∀ a b, a ≤ b → mitmPref 43 41 11 11 2 398 a ≤ mitmPref 43 41 11 11 2 398 b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (by change _ ≤ mitmPref 43 41 11 11 2 398 _ + _; exact Nat.le_add_right _ _)
  have h128 : N_HTX 0 < 2 ^ 128 := by decide
  have hle : cumAVal idx ≤ mitmPref 43 41 11 11 2 398 399 := hmono idx 399 hidx
  omega

private theorem cumAVal_succ (s0 : Nat) :
    cumAVal (s0 + 1) = cumAVal s0 + mitmCnt 43 41 11 11 2 398 s0 := rfl

/-- Single iteration of `bcuma2_loop` (`[25..65]`, 41 steps / 71 cycles). -/
private theorem bcuma_iter_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_VF_build_cum_a_c2)
    (s0 rem : Nat) (hs0 : s0 + (rem + 1) = 399)
    (s : MachineState) (hdp : Dp0InMem s ADDR_DP0_A 11 43 398)
    (hpc  : s.pc = base + BitVec.ofNat 64 (4 * 25))
    (hx10 : s.getReg .x10 = ADDR_CUM_A + BitVec.ofNat 64 (16 * s0))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (cumAVal s0 % 2 ^ 64))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (cumAVal s0 / 2 ^ 64))
    (hx13 : s.getReg .x13 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * s0))
    (hx14 : s.getReg .x14 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 41))
    (hx8  : s.getReg .x8  = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 82))
    (hx15 : s.getReg .x15 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (398 - s0)))
    (hx16 : s.getReg .x16 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (398 - s0)) - BitVec.ofNat 64 (8 * 41))
    (hx9  : s.getReg .x9  = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * (398 - s0)) - BitVec.ofNat 64 (8 * 82))
    (hx18 : s.getReg .x18 = 11#64)
    (hx19 : s.getReg .x19 = 55#64)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 (rem + 1)) :
    ∃ t : MachineState,
      Steps image s 41 71 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if rem = 0 then 66 else 25)) ∧
      t.getReg .x10 = ADDR_CUM_A + BitVec.ofNat 64 (16 * (s0 + 1)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (cumAVal (s0 + 1) % 2 ^ 64) ∧
      t.getReg .x12 = BitVec.ofNat 64 (cumAVal (s0 + 1) / 2 ^ 64) ∧
      t.getReg .x13 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (s0 + 1)) ∧
      t.getReg .x14 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (s0 + 1)) - BitVec.ofNat 64 (8 * 41) ∧
      t.getReg .x8  = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * (s0 + 1)) - BitVec.ofNat 64 (8 * 82) ∧
      (0 < rem →
        t.getReg .x15 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (398 - (s0 + 1))) ∧
        t.getReg .x16 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (398 - (s0 + 1))) - BitVec.ofNat 64 (8 * 41) ∧
        t.getReg .x9  = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * (398 - (s0 + 1))) - BitVec.ofNat 64 (8 * 82)) ∧
      t.getReg .x18 = 11#64 ∧
      t.getReg .x19 = 55#64 ∧
      t.getReg .x17 = BitVec.ofNat 64 rem ∧
      t.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (s0 + 1))) = BitVec.ofNat 64 (cumAVal (s0 + 1) % 2 ^ 64) ∧
      t.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * (s0 + 1) + 8)) = BitVec.ofNat 64 (cumAVal (s0 + 1) / 2 ^ 64) ∧
      RegsPreserved bcumaLoopClob s t ∧
      MemEqOutside [(0x40000 + 16 * s0 + 16, 0x40000 + 16 * s0 + 32)] s t := by
  have hdp_r0 : s.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (398 - s0))) =
      BitVec.ofNat 64 (dpCnt 43 41 11 0 (398 - s0)) := by
    simpa only [show 43 - 2 = 41 from rfl] using (hdp 11 le_rfl).2.1 (398 - s0) (by omega)
  have hdp_r1 : s.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (398 - s0)) - BitVec.ofNat 64 (8 * 41)) =
      if 41 ≤ 398 - s0 then BitVec.ofNat 64 (dpCnt 43 41 10 0 (398 - s0 - 41)) else 0#64 := by
    simpa only [show 43 - 2 = 41 from rfl] using
      Dp0InMem.getMem_sub hdp (k := 10) (sv := 398 - s0) (d := 41) (by decide) (by decide) (by omega)
  have hdp_r2 : s.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * (398 - s0)) - BitVec.ofNat 64 (8 * 82)) =
      if 82 ≤ 398 - s0 then BitVec.ofNat 64 (dpCnt 43 41 9 0 (398 - s0 - 82)) else 0#64 := by
    simpa only [show 43 - 2 = 41 from rfl] using
      Dp0InMem.getMem_sub2 hdp (by decide) (k := 9) (sv := 398 - s0) (d := 82) (by decide) (by decide) (by decide) (by omega)
  have hdp_l0 : s.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * s0)) =
      BitVec.ofNat 64 (dpCnt 43 41 11 0 s0) := by
    simpa only [show 43 - 2 = 41 from rfl] using (hdp 11 le_rfl).2.1 s0 (by omega)
  have hdp_l1 : s.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 41)) =
      if 41 ≤ s0 then BitVec.ofNat 64 (dpCnt 43 41 10 0 (s0 - 41)) else 0#64 := by
    simpa only [show 43 - 2 = 41 from rfl] using
      Dp0InMem.getMem_sub hdp (k := 10) (sv := s0) (d := 41) (by decide) (by decide) (by omega)
  have hdp_l2 : s.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 82)) =
      if 82 ≤ s0 then BitVec.ofNat 64 (dpCnt 43 41 9 0 (s0 - 82)) else 0#64 := by
    simpa only [show 43 - 2 = 41 from rfl] using
      Dp0InMem.getMem_sub2 hdp (by decide) (k := 9) (sv := s0) (d := 82) (by decide) (by decide) (by decide) (by omega)
  have hr1_mul : (if 41 ≤ 398 - s0 then BitVec.ofNat 64 (dpCnt 43 41 10 0 (398 - s0 - 41)) else 0#64) * 11#64 =
      BitVec.ofNat 64 (dpCnt 43 41 11 1 (398 - s0)) := by
    rw [dpCnt_one_eq_mul_zero 43 41 (by decide) 11 (398 - s0) (by decide), show (11 - 1 : Nat) = 10 from rfl]
    split_ifs with h
    · rw [show (11#64 : Word) = BitVec.ofNat 64 11 from rfl, bv_ofNat_mul, Nat.mul_comm]
    · rfl
  have hr2_mul : (if 82 ≤ 398 - s0 then BitVec.ofNat 64 (dpCnt 43 41 9 0 (398 - s0 - 82)) else 0#64) * 55#64 =
      BitVec.ofNat 64 (dpCnt 43 41 11 2 (398 - s0)) := by
    rw [dpCnt_two_eq_mul_zero 43 41 (by decide) 11 (398 - s0),
      show 2 * 41 = 82 from rfl, show 11 * (11 - 1) / 2 = 55 from rfl, show (11 - 2 : Nat) = 9 from rfl]
    split_ifs with h
    · rw [show (55#64 : Word) = BitVec.ofNat 64 55 from rfl, bv_ofNat_mul, Nat.mul_comm]
    · rfl
  have hl1_mul : (if 41 ≤ s0 then BitVec.ofNat 64 (dpCnt 43 41 10 0 (s0 - 41)) else 0#64) * 11#64 =
      BitVec.ofNat 64 (dpCnt 43 41 11 1 s0) := by
    rw [dpCnt_one_eq_mul_zero 43 41 (by decide) 11 s0 (by decide), show (11 - 1 : Nat) = 10 from rfl]
    split_ifs with h
    · rw [show (11#64 : Word) = BitVec.ofNat 64 11 from rfl, bv_ofNat_mul, Nat.mul_comm]
    · rfl
  have hl2_mul : (if 82 ≤ s0 then BitVec.ofNat 64 (dpCnt 43 41 9 0 (s0 - 82)) else 0#64) * 55#64 =
      BitVec.ofNat 64 (dpCnt 43 41 11 2 s0) := by
    rw [dpCnt_two_eq_mul_zero 43 41 (by decide) 11 s0,
      show 2 * 41 = 82 from rfl, show 11 * (11 - 1) / 2 = 55 from rfl, show (11 - 2 : Nat) = 9 from rfl]
    split_ifs with h
    · rw [show (55#64 : Word) = BitVec.ofNat 64 55 from rfl, bv_ofNat_mul, Nat.mul_comm]
    · rfl
  have hrAtMost1 : BitVec.ofNat 64 (dpCnt 43 41 11 0 (398 - s0)) + BitVec.ofNat 64 (dpCnt 43 41 11 1 (398 - s0)) =
      BitVec.ofNat 64 (dpAtMost 43 41 11 1 (398 - s0)) := by
    rw [bv_ofNat_add]; unfold dpAtMost; rfl
  have hrAtMost2 : BitVec.ofNat 64 (dpAtMost 43 41 11 1 (398 - s0)) + BitVec.ofNat 64 (dpCnt 43 41 11 2 (398 - s0)) =
      BitVec.ofNat 64 (dpAtMost 43 41 11 2 (398 - s0)) := by
    rw [bv_ofNat_add]; unfold dpAtMost; rfl
  have hcum_toNat : ∀ off < 0x2000, (ADDR_CUM_A + BitVec.ofNat 64 off).toNat = 0x40000 + off := fun off hoff => by
    rw [BitVec.toNat_add, show ADDR_CUM_A.toNat = 0x40000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  have hdp_toNat : ∀ k' sv' d', 1 ≤ k' → k' ≤ 11 → sv' ≤ 398 → d' ≤ 82 →
      (ADDR_DP0_A + BitVec.ofNat 64 (8192 * k' + 512 + 8 * sv') - BitVec.ofNat 64 (8 * d')).toNat =
        0x10000 + (8192 * k' + 512 + 8 * sv' - 8 * d') := fun k' sv' d' hk1 hk' hsv' hd' => by
    rw [add_sub_assoc, bv_ofNat_sub (by omega) (by omega), BitVec.toNat_add,
      show ADDR_DP0_A.toNat = 0x10000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  have hdp_valid : ∀ k' sv' d', 1 ≤ k' → k' ≤ 11 → sv' ≤ 398 → d' ≤ 82 →
      accessValid (ADDR_DP0_A + BitVec.ofNat 64 (8192 * k' + 512 + 8 * sv') - BitVec.ofNat 64 (8 * d')) 8 = true :=
    fun k' sv' d' hk1 hk' hsv' hd' =>
      accessValid_of_nat _ 8 (by rw [hdp_toNat k' sv' d' hk1 hk' hsv' hd']; unfold MEMORY_BYTES; omega)
        (by rw [hdp_toNat k' sv' d' hk1 hk' hsv' hd']; omega)
  have hdp_valid0 : ∀ k' sv', 1 ≤ k' → k' ≤ 11 → sv' ≤ 398 →
      accessValid (ADDR_DP0_A + BitVec.ofNat 64 (8192 * k' + 512 + 8 * sv')) 8 = true := fun k' sv' hk1 hk' hsv' => by
    have h := hdp_valid k' sv' 0 hk1 hk' hsv' (by decide)
    simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] using h
  -- Intermediate cumulative sums
  set m0 := mitmCnt0 43 41 11 11 2 398 s0
  set m1 := mitmCnt1 43 41 11 11 2 398 s0
  set m2 := mitmCnt2 43 41 11 11 2 398 s0
  have hnext_eq : cumAVal s0 + m0 + m1 + m2 = cumAVal (s0 + 1) := by
    rw [cumAVal_succ]; unfold mitmCnt; omega
  have hlt_next : cumAVal (s0 + 1) < 2 ^ 128 := cumAVal_lt_2p128 (s0 + 1) (by omega)
  -- Block 1: `[25..31]` `bcumaR`
  have hsubR : CodeAt image (base + BitVec.ofNat 64 (4 * 25)) bcumaR := by
    simpa [bcumaR] using CodeAt.sub hcode 25 7 (by decide)
  have hoblR : bcumaSymR.res.obligs s := by
    simp only [Result.obligs, bcumaSymR.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hx9, hx15, hx16, BitVec.add_zero, and_true]
    exact ⟨hdp_valid 9 (398 - s0) 82 (by decide) (by decide) (by omega) le_rfl,
      hdp_valid 10 (398 - s0) 41 (by decide) (by decide) (by omega) (by decide),
      hdp_valid0 11 (398 - s0) (by decide) le_rfl (by omega)⟩
  have hstR := symRun_reloc bcumaSymR bcumaIndepR hsubR s hpc hoblR
  set u1 := bcumaSymR.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 32) := by
    simp only [hu1, SymState.toState_pc, bcumaSymR.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregR : RegsPreserved [.x6, .x7, .x28, .x29] s u1 := SymState.regsPreserved (by decide) s _
  have hmemR : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil bcumaMemR s _
  have hu1_6 : u1.getReg .x6 = BitVec.ofNat 64 (dpCnt 43 41 11 0 (398 - s0)) := by
    simp only [hu1, SymState.toState_getReg, bcumaSymR.res, RegFile.get, E.eval, BinOp.eval,
      hx15, BitVec.add_zero, hdp_r0]
  have hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 (dpAtMost 43 41 11 1 (398 - s0)) := by
    simp only [hu1, SymState.toState_getReg, bcumaSymR.res, RegFile.get, E.eval, BinOp.eval,
      hx15, hx16, hx18, BitVec.add_zero, hdp_r0, hdp_r1, hr1_mul, hrAtMost1]
  have hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 (dpAtMost 43 41 11 2 (398 - s0)) := by
    simp only [hu1, SymState.toState_getReg, bcumaSymR.res, RegFile.get, E.eval, BinOp.eval,
      hx9, hx15, hx16, hx18, hx19, BitVec.add_zero, hdp_r0, hdp_r1, hdp_r2, hr1_mul, hr2_mul, hrAtMost1, hrAtMost2]
  -- Block 2: `[32..38]` `bcumaT0`
  have hsubT0 : CodeAt image (base + BitVec.ofNat 64 (4 * 32)) bcumaT0 := by
    simpa [bcumaT0] using CodeAt.sub hcode 32 7 (by decide)
  have hoblT0 : bcumaSymT0.res.obligs u1 := by
    simp only [Result.obligs, bcumaSymT0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hregR .x13 (by decide), hx13, BitVec.add_zero, and_true]
    exact hdp_valid0 11 s0 (by decide) le_rfl (by omega)
  have hstT0 := symRun_reloc bcumaSymT0 bcumaIndepT0 hsubT0 u1 hu1pc hoblT0
  set u2 := bcumaSymT0.res.st.toState u1 _ with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 39) := by
    simp only [hu2, SymState.toState_pc, bcumaSymT0.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregT0 : RegsPreserved [.x5, .x11, .x12, .x30, .x31] u1 u2 := SymState.regsPreserved (by decide) u1 _
  have hmemT0 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil bcumaMemT0, hmemR]
  have hmac0 := u128_mac_eq (acc := cumAVal s0) (x := dpCnt 43 41 11 0 s0)
    (y := dpAtMost 43 41 11 2 (398 - s0))
    (lt_trans (dpCnt_zero_lt_2p63 43 11 s0 (by decide) (by decide) le_rfl) (by decide))
    (lt_trans (dpAtMost_lt_2p63 43 11 2 (398 - s0) (by decide) (by decide) le_rfl) (by decide))
    (by change cumAVal s0 + m0 < 2 ^ 128; omega)
  have hu2_11 : u2.getReg .x11 = BitVec.ofNat 64 ((cumAVal s0 + m0) % 2 ^ 64) := by
    simp only [hu2, SymState.toState_getReg, bcumaSymT0.res, RegFile.get, E.eval, BinOp.eval,
      hregR .x11 (by decide), hregR .x13 (by decide), hx11, hx13, hu1_29, BitVec.add_zero, hmemR, hdp_l0]
    exact hmac0.1
  have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 ((cumAVal s0 + m0) / 2 ^ 64) := by
    simp only [hu2, SymState.toState_getReg, bcumaSymT0.res, RegFile.get, E.eval, BinOp.eval,
      hregR .x11 (by decide), hregR .x12 (by decide), hregR .x13 (by decide), hx11, hx12, hx13,
      hu1_29, BitVec.add_zero, hmemR, hdp_l0]
    exact hmac0.2
  -- Block 3: `[39..46]` `bcumaT1`
  have hsubT1 : CodeAt image (base + BitVec.ofNat 64 (4 * 39)) bcumaT1 := by
    simpa [bcumaT1] using CodeAt.sub hcode 39 8 (by decide)
  have hoblT1 : bcumaSymT1.res.obligs u2 := by
    simp only [Result.obligs, bcumaSymT1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hregT0 .x14 (by decide), hregR .x14 (by decide), hx14, BitVec.add_zero, and_true]
    exact hdp_valid 10 s0 41 (by decide) (by decide) (by omega) (by decide)
  have hstT1 := symRun_reloc bcumaSymT1 bcumaIndepT1 hsubT1 u2 hu2pc hoblT1
  set u3 := bcumaSymT1.res.st.toState u2 _ with hu3
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 47) := by
    simp only [hu3, SymState.toState_pc, bcumaSymT1.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregT1 : RegsPreserved [.x5, .x11, .x12, .x30, .x31] u2 u3 := SymState.regsPreserved (by decide) u2 _
  have hmemT1 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil bcumaMemT1, hmemT0]
  have hm1_eq : dpCnt 43 41 11 1 s0 * dpAtMost 43 41 11 1 (398 - s0) = m1 := by
    unfold m1 mitmCnt1; rfl
  have hmac1 := u128_mac_eq (acc := cumAVal s0 + m0) (x := dpCnt 43 41 11 1 s0)
    (y := dpAtMost 43 41 11 1 (398 - s0))
    (lt_trans (dpCnt_one_lt_2p63 43 11 s0 (by decide) (by decide) le_rfl) (by decide))
    (lt_trans (dpAtMost_lt_2p63 43 11 1 (398 - s0) (by decide) (by decide) le_rfl) (by decide))
    (by rw [hm1_eq]; omega)
  rw [hm1_eq] at hmac1
  have hu3_11 : u3.getReg .x11 = BitVec.ofNat 64 ((cumAVal s0 + m0 + m1) % 2 ^ 64) := by
    simp only [hu3, SymState.toState_getReg, bcumaSymT1.res, RegFile.get, E.eval, BinOp.eval,
      hu2_11, hregT0 .x14 (by decide), hregR .x14 (by decide), hx14,
      hregT0 .x18 (by decide), hregR .x18 (by decide), hx18,
      hregT0 .x28 (by decide), hu1_28, BitVec.add_zero, hmemT0, hdp_l1, hl1_mul]
    exact hmac1.1
  have hu3_12 : u3.getReg .x12 = BitVec.ofNat 64 ((cumAVal s0 + m0 + m1) / 2 ^ 64) := by
    simp only [hu3, SymState.toState_getReg, bcumaSymT1.res, RegFile.get, E.eval, BinOp.eval,
      hu2_11, hu2_12, hregT0 .x14 (by decide), hregR .x14 (by decide), hx14,
      hregT0 .x18 (by decide), hregR .x18 (by decide), hx18,
      hregT0 .x28 (by decide), hu1_28, BitVec.add_zero, hmemT0, hdp_l1, hl1_mul]
    exact hmac1.2
  -- Block 4: `[47..65]` `bcumaT2`
  have hu3_6  : u3.getReg .x6  = BitVec.ofNat 64 (dpCnt 43 41 11 0 (398 - s0)) := by
    rw [hregT1 .x6 (by decide), hregT0 .x6 (by decide), hu1_6]
  have hu3_8  : u3.getReg .x8  = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 82) := by
    rw [hregT1 .x8 (by decide), hregT0 .x8 (by decide), hregR .x8 (by decide), hx8]
  have hu3_9  : u3.getReg .x9  = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * (398 - s0)) - BitVec.ofNat 64 (8 * 82) := by
    rw [hregT1 .x9 (by decide), hregT0 .x9 (by decide), hregR .x9 (by decide), hx9]
  have hu3_10 : u3.getReg .x10 = ADDR_CUM_A + BitVec.ofNat 64 (16 * s0) := by
    rw [hregT1 .x10 (by decide), hregT0 .x10 (by decide), hregR .x10 (by decide), hx10]
  have hu3_13 : u3.getReg .x13 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * s0) := by
    rw [hregT1 .x13 (by decide), hregT0 .x13 (by decide), hregR .x13 (by decide), hx13]
  have hu3_14 : u3.getReg .x14 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 41) := by
    rw [hregT1 .x14 (by decide), hregT0 .x14 (by decide), hregR .x14 (by decide), hx14]
  have hu3_15 : u3.getReg .x15 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (398 - s0)) := by
    rw [hregT1 .x15 (by decide), hregT0 .x15 (by decide), hregR .x15 (by decide), hx15]
  have hu3_16 : u3.getReg .x16 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (398 - s0)) - BitVec.ofNat 64 (8 * 41) := by
    rw [hregT1 .x16 (by decide), hregT0 .x16 (by decide), hregR .x16 (by decide), hx16]
  have hu3_17 : u3.getReg .x17 = BitVec.ofNat 64 (rem + 1) := by
    rw [hregT1 .x17 (by decide), hregT0 .x17 (by decide), hregR .x17 (by decide), hx17]
  have hu3_18 : u3.getReg .x18 = 11#64 := by
    rw [hregT1 .x18 (by decide), hregT0 .x18 (by decide), hregR .x18 (by decide), hx18]
  have hu3_19 : u3.getReg .x19 = 55#64 := by
    rw [hregT1 .x19 (by decide), hregT0 .x19 (by decide), hregR .x19 (by decide), hx19]
  have hdst0 : ADDR_CUM_A + BitVec.ofNat 64 (16 * s0) + 16#64 = ADDR_CUM_A + BitVec.ofNat 64 (16 * (s0 + 1)) := by
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc, bv_ofNat_add,
      show 16 * s0 + 16 = 16 * (s0 + 1) by omega]
  have hdst1 : ADDR_CUM_A + BitVec.ofNat 64 (16 * s0) + 24#64 = ADDR_CUM_A + BitVec.ofNat 64 (16 * (s0 + 1) + 8) := by
    rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, BitVec.add_assoc, bv_ofNat_add,
      show 16 * s0 + 24 = 16 * (s0 + 1) + 8 by omega]
  have hsubT2 : CodeAt image (base + BitVec.ofNat 64 (4 * 47)) bcumaT2 := by
    simpa [bcumaT2] using CodeAt.sub hcode 47 19 (by decide)
  have hoblT2 : bcumaSymT2.res.obligs u3 := by
    simp only [Result.obligs, bcumaSymT2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu3_8, hu3_10, BitVec.add_zero, hdst0, hdst1, and_true]
    exact ⟨accessValid_of_nat _ 8 (by rw [hcum_toNat _ (by omega)]; unfold MEMORY_BYTES; omega) (by rw [hcum_toNat _ (by omega)]; omega),
      accessValid_of_nat _ 8 (by rw [hcum_toNat _ (by omega)]; unfold MEMORY_BYTES; omega) (by rw [hcum_toNat _ (by omega)]; omega),
      hdp_valid 9 s0 82 (by decide) (by decide) (by omega) le_rfl⟩
  have hstT2 := symRun_reloc bcumaSymT2 bcumaIndepT2 hsubT2 u3 hu3pc hoblT2
  set t := bcumaSymT2.res.st.toState u3 _ with ht
  have hregT2 : RegsPreserved [.x5, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x30, .x31] u3 t :=
    SymState.regsPreserved (by decide) u3 _
  have hmemT2 : MemEqOutside [(0x40000 + 16 * s0 + 16, 0x40000 + 16 * s0 + 32)] u3 t := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [ht, SymState.toState_getMem, memEval_eq_of_ne u3 _ a (by
      intro kv hkv; simp only [bcumaSymT2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;> (
        intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hu3_10, hdst0, hdst1] at h1
        rw [hcum_toNat _ (by omega)] at h1; omega))]
  have hm2_eq : dpCnt 43 41 11 2 s0 * dpCnt 43 41 11 0 (398 - s0) = m2 := by
    unfold m2 mitmCnt2 dpAtMost; rfl
  have hmac2 := u128_mac_eq (acc := cumAVal s0 + m0 + m1) (x := dpCnt 43 41 11 2 s0)
    (y := dpCnt 43 41 11 0 (398 - s0))
    (lt_trans (dpCnt_two_lt_2p63 43 11 s0 (by decide) (by decide) le_rfl) (by decide))
    (lt_trans (dpCnt_zero_lt_2p63 43 11 (398 - s0) (by decide) (by decide) le_rfl) (by decide))
    (by rw [hm2_eq, hnext_eq]; exact hlt_next)
  rw [hm2_eq, hnext_eq] at hmac2
  have hcnt_sub : BitVec.ofNat 64 (rem + 1) + (18446744073709551615#64 : Word) = BitVec.ofNat 64 rem := by
    rw [show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
      bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega),
      Nat.add_sub_cancel]
  have hsub8 : ∀ n, 8 ≤ n → n < 2 ^ 64 →
      BitVec.ofNat 64 n + (18446744073709551608#64 : Word) = BitVec.ofNat 64 (n - 8) := fun n h1 h2 => by
    rw [show (18446744073709551608#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 8) from rfl,
      bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt h2]; omega), bv_ofNat_toNat_of_lt h2]
  have htpc : t.pc = base + BitVec.ofNat 64 (4 * (if rem = 0 then 66 else 25)) := by
    simp only [ht, SymState.toState_pc, bcumaSymT2.res, E.eval, BinOp.eval, CmpOp.eval, hu3_17, hcnt_sub]
    by_cases hr0 : rem = 0
    · subst hr0; simp only [show (BitVec.ofNat 64 0 != 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    · have hneT : (BitVec.ofNat 64 rem != 0#64) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro h; have h1 := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at h1; simp at h1; omega
      simp only [hr0, hneT, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
  have hreg_s3 : RegsPreserved bcumaLoopClob s u3 :=
    ((hregR.mono (by decide)).trans (hregT0.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregT1.mono (by decide)) (fun _ h => h) (fun _ h => h)
  refine ⟨t,
    Steps.of_eq (hstR.trans (hstT0.trans (hstT1.trans hstT2)))
      (by simp [bcumaSymR.res, bcumaSymT0.res, bcumaSymT1.res, bcumaSymT2.res])
      (by simp [bcumaSymR.res, bcumaSymT0.res, bcumaSymT1.res, bcumaSymT2.res]),
    htpc,
    by simp only [ht, SymState.toState_getReg, bcumaSymT2.res, RegFile.get, E.eval, BinOp.eval, hu3_10, hdst0],
    by simp only [ht, SymState.toState_getReg, bcumaSymT2.res, RegFile.get, E.eval, BinOp.eval,
         hu3_6, hu3_8, hu3_11, hu3_19, BitVec.add_zero, hmemT1, hdp_l2, hl2_mul]; exact hmac2.1,
    by simp only [ht, SymState.toState_getReg, bcumaSymT2.res, RegFile.get, E.eval, BinOp.eval,
         hu3_6, hu3_8, hu3_11, hu3_12, hu3_19, BitVec.add_zero, hmemT1, hdp_l2, hl2_mul]; exact hmac2.2,
    by simp only [ht, SymState.toState_getReg, bcumaSymT2.res, RegFile.get, E.eval, BinOp.eval, hu3_13]
       rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add,
         show 8192 * 11 + 512 + 8 * s0 + 8 = 8192 * 11 + 512 + 8 * (s0 + 1) by omega],
    by simp only [ht, SymState.toState_getReg, bcumaSymT2.res, RegFile.get, E.eval, BinOp.eval, hu3_14]
       rw [BitVec.sub_add_comm, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add,
         show 8192 * 10 + 512 + 8 * s0 + 8 = 8192 * 10 + 512 + 8 * (s0 + 1) by omega],
    by simp only [ht, SymState.toState_getReg, bcumaSymT2.res, RegFile.get, E.eval, BinOp.eval, hu3_8]
       rw [BitVec.sub_add_comm, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add,
         show 8192 * 9 + 512 + 8 * s0 + 8 = 8192 * 9 + 512 + 8 * (s0 + 1) by omega],
    fun hrem => ⟨
      by simp only [ht, SymState.toState_getReg, bcumaSymT2.res, RegFile.get, E.eval, BinOp.eval, hu3_15]
         rw [BitVec.add_assoc, hsub8 _ (by omega) (by omega),
           show 8192 * 11 + 512 + 8 * (398 - s0) - 8 = 8192 * 11 + 512 + 8 * (398 - (s0 + 1)) by omega],
      by simp only [ht, SymState.toState_getReg, bcumaSymT2.res, RegFile.get, E.eval, BinOp.eval, hu3_16]
         rw [BitVec.sub_add_comm, BitVec.add_assoc, hsub8 _ (by omega) (by omega),
           show 8192 * 10 + 512 + 8 * (398 - s0) - 8 = 8192 * 10 + 512 + 8 * (398 - (s0 + 1)) by omega],
      by simp only [ht, SymState.toState_getReg, bcumaSymT2.res, RegFile.get, E.eval, BinOp.eval, hu3_9]
         rw [BitVec.sub_add_comm, BitVec.add_assoc, hsub8 _ (by omega) (by omega),
           show 8192 * 9 + 512 + 8 * (398 - s0) - 8 = 8192 * 9 + 512 + 8 * (398 - (s0 + 1)) by omega]⟩,
    by rw [hregT2 .x18 (by decide), hu3_18],
    by rw [hregT2 .x19 (by decide), hu3_19],
    by simp only [ht, SymState.toState_getReg, bcumaSymT2.res, RegFile.get, E.eval, BinOp.eval, hu3_17, hcnt_sub],
    by simp only [ht, SymState.toState_getMem, bcumaSymT2.res, memEval, Addr.eval, E.eval, BinOp.eval,
         hu3_6, hu3_8, hu3_10, hu3_11, hu3_19, BitVec.add_zero, hdst0, hdst1,
         show ADDR_CUM_A + BitVec.ofNat 64 (16 * (s0 + 1)) ≠ ADDR_CUM_A + BitVec.ofNat 64 (16 * (s0 + 1) + 8) by
           intro h; have h1 := congrArg BitVec.toNat h; rw [hcum_toNat _ (by omega), hcum_toNat _ (by omega)] at h1; omega,
         ↓reduceIte, hmemT1, hdp_l2, hl2_mul]; exact hmac2.1,
    by simp only [ht, SymState.toState_getMem, bcumaSymT2.res, memEval, Addr.eval, E.eval, BinOp.eval,
         hu3_6, hu3_8, hu3_10, hu3_11, hu3_12, hu3_19, BitVec.add_zero, hdst1, ↓reduceIte,
         hmemT1, hdp_l2, hl2_mul]; exact hmac2.2,
    hreg_s3.trans (hregT2.mono (by decide)) (fun _ h => h) (fun _ h => h),
    fun a ha => by rw [hmemT2 a ha, hmemT1 a]⟩

private theorem bcuma_loop_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_VF_build_cum_a_c2) :
    ∀ (rem s0 : Nat) (_hs0 : s0 + (rem + 1) = 399) (s : MachineState),
      Dp0InMem s ADDR_DP0_A 11 43 398 →
      s.pc = base + BitVec.ofNat 64 (4 * 25) →
      s.getReg .x10 = ADDR_CUM_A + BitVec.ofNat 64 (16 * s0) →
      s.getReg .x11 = BitVec.ofNat 64 (cumAVal s0 % 2 ^ 64) →
      s.getReg .x12 = BitVec.ofNat 64 (cumAVal s0 / 2 ^ 64) →
      s.getReg .x13 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * s0) →
      s.getReg .x14 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 41) →
      s.getReg .x8  = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 82) →
      s.getReg .x15 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (398 - s0)) →
      s.getReg .x16 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (398 - s0)) - BitVec.ofNat 64 (8 * 41) →
      s.getReg .x9  = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * (398 - s0)) - BitVec.ofNat 64 (8 * 82) →
      s.getReg .x18 = 11#64 →
      s.getReg .x19 = 55#64 →
      s.getReg .x17 = BitVec.ofNat 64 (rem + 1) →
      ∃ t : MachineState,
        Steps image s (41 * (rem + 1)) (71 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 66) ∧
        (∀ idx, s0 + 1 ≤ idx → idx ≤ 399 →
          t.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * idx)) = BitVec.ofNat 64 (cumAVal idx % 2 ^ 64) ∧
          t.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * idx + 8)) = BitVec.ofNat 64 (cumAVal idx / 2 ^ 64)) ∧
        RegsPreserved bcumaLoopClob s t ∧
        MemEqOutside [(0x40000 + 16 * s0 + 16, 0x41900)] s t := by
  intro rem
  induction rem with
  | zero =>
    intro s0 hs0 s hdp hpc hx10 hx11 hx12 hx13 hx14 hx8 hx15 hx16 hx9 hx18 hx19 hx17
    obtain ⟨t, hst, htpc, _, _, _, _, _, _, _, _, _, _, hM0, hM1, hreg, hmem⟩ :=
      bcuma_iter_spec hcode s0 0 hs0 s hdp hpc hx10 hx11 hx12 hx13 hx14 hx8 hx15 hx16 hx9 hx18 hx19 hx17
    refine ⟨t, Steps.of_eq hst (by omega) (by omega), by simpa using htpc, ?_, hreg,
      fun a ha => hmem a (by intro r hr; simp at hr; subst hr; have := ha _ List.mem_cons_self; omega)⟩
    intro idx h1 h2
    have hEq : idx = s0 + 1 := by omega
    subst hEq; exact ⟨hM0, hM1⟩
  | succ rem ih =>
    intro s0 hs0 s hdp hpc hx10 hx11 hx12 hx13 hx14 hx8 hx15 hx16 hx9 hx18 hx19 hx17
    obtain ⟨u1, hst1, hu1pc, hu1_10, hu1_11, hu1_12, hu1_13, hu1_14, hu1_8, hu1_r,
            hu1_18, hu1_19, hu1_17, hM0, hM1, hreg1, hmem1⟩ :=
      bcuma_iter_spec hcode s0 (rem + 1) hs0 s hdp hpc hx10 hx11 hx12 hx13 hx14 hx8 hx15 hx16 hx9 hx18 hx19 hx17
    rw [if_neg (by omega)] at hu1pc
    obtain ⟨hu1_15, hu1_16, hu1_9⟩ := hu1_r (by omega)
    have hdp1 : Dp0InMem u1 ADDR_DP0_A 11 43 398 :=
      hdp.of_memEqOutside hmem1 (by decide) (by decide) (by decide)
        (by intro r hr; simp at hr; subst hr; right; change 0x10000 + 12 * 8192 ≤ _; omega)
    obtain ⟨t, hstT, htpc, htMem, hregT, hmemT⟩ :=
      ih (s0 + 1) (by omega) u1 hdp1 hu1pc hu1_10 hu1_11 hu1_12 hu1_13 hu1_14 hu1_8 hu1_15 hu1_16 hu1_9 hu1_18 hu1_19 hu1_17
    have hcum_toNat : ∀ off < 0x2000, (ADDR_CUM_A + BitVec.ofNat 64 off).toNat = 0x40000 + off := fun off hoff => by
      rw [BitVec.toNat_add, show ADDR_CUM_A.toNat = 0x40000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    refine ⟨t, Steps.of_eq (hst1.trans hstT) (by omega) (by omega), htpc, ?_,
      hreg1.trans hregT (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [hmemT a (by intro r hr; simp at hr; subst hr; omega),
          hmem1 a (by intro r hr; simp at hr; subst hr; omega)]⟩
    intro idx h1 h2
    by_cases hlt : idx < s0 + 2
    · have hEq : idx = s0 + 1 := by omega
      subst hEq
      exact ⟨by rw [hmemT _ (by intro r hr; simp at hr; subst hr; left; rw [hcum_toNat _ (by omega)]; omega)]; exact hM0,
             by rw [hmemT _ (by intro r hr; simp at hr; subst hr; left; rw [hcum_toNat _ (by omega)]; omega)]; exact hM1⟩
    · exact htMem idx (by omega) h2

/-- Prologue part 1: `CODE_build_cum_a[0]` jump → `CODE_VF_build_cum_a_c2[0..4]` stack save (6 steps / 6 cycles). -/
private theorem bcuma_save_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_build_cum_a)
    (hcodeC2 : CodeAt image (base + 0x13a0#64) CODE_VF_build_cum_a_c2)
    (s : MachineState) (hpc : s.pc = base)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (hspLo : 0x50000 ≤ (s.getReg .x2).toNat)
    (hspHi : (s.getReg .x2).toNat ≤ RODATA_LO) :
    let sp := s.getReg .x2
    let base2 := base + 0x13a0#64
    ∃ u0 : MachineState,
      Steps image s 6 6 u0 ∧
      u0.pc = base2 + BitVec.ofNat 64 (4 * 5) ∧
      u0.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 32) ∧
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 32 + 8 * 0)) = s.getReg .x8 ∧
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 32 + 8 * 1)) = s.getReg .x9 ∧
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 32 + 8 * 2)) = s.getReg .x18 ∧
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 32 + 8 * 3)) = s.getReg .x19 ∧
      RegsPreserved [.x2] s u0 ∧
      MemEqOutside [(sp.toNat - 32, sp.toNat)] s u0 := by
  intro sp base2
  have hsp_eq : s.getReg .x2 = sp := rfl
  have hsp8' : sp.toNat % 8 = 0 := hsp8
  have hspLo' : 0x50000 ≤ sp.toNat := hspLo
  have hspHi' : sp.toNat ≤ RODATA_LO := hspHi
  have hf_jmp : fetch image s = some (.base (.JAL .x0 0x13a0#21)) := by
    rw [CodeAt.fetch_at hcode 0 _ bcuma_jmp_insn s (by simpa using hpc), decode_bcuma_jmp]
  have hstJmp := steps_of_jal_x0 hf_jmp
  set s0st := s.setPC (s.pc + signExtend21 0x13a0#21) with hs0st
  have hs0pc : s0st.pc = base2 := by
    change s.pc + signExtend21 0x13a0#21 = base + 0x13a0#64
    rw [hpc]; rfl
  have hs0_reg : ∀ r, s0st.getReg r = s.getReg r := fun _ => rfl
  have hs0_mem : ∀ a, s0st.getMem a = s.getMem a := fun _ => rfl
  have hsp_neg : ∀ k < 4, s.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - (32 - 8 * k)) =
      BitVec.ofNat 64 (sp.toNat - 32 + 8 * k) := fun k hk => by
    rw [hsp_eq, bv_add_neg_imm (by omega), show sp.toNat - (32 - 8 * k) = sp.toNat - 32 + 8 * k by omega]
  have hsp_toNat : ∀ k < 4, (BitVec.ofNat 64 (sp.toNat - 32 + 8 * k)).toNat = sp.toNat - 32 + 8 * k := fun k hk =>
    bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspHi'; omega)
  have hsp_valid : ∀ k < 4, accessValid (BitVec.ofNat 64 (sp.toNat - 32 + 8 * k)) 8 = true := fun k hk =>
    accessValid_of_nat _ 8 (by rw [hsp_toNat k hk]; unfold MEMORY_BYTES RODATA_LO at *; omega)
      (by rw [hsp_toNat k hk]; omega)
  have hsp_ne : ∀ j k, j < 4 → k < 4 → j ≠ k →
      BitVec.ofNat 64 (sp.toNat - 32 + 8 * j) ≠ BitVec.ofNat 64 (sp.toNat - 32 + 8 * k) := fun j k hj hk hne heq => by
    have h1 := congrArg BitVec.toNat heq; rw [hsp_toNat j hj, hsp_toNat k hk] at h1; omega
  have hneg0 : s.getReg .x2 + (18446744073709551584#64 : Word) = BitVec.ofNat 64 (sp.toNat - 32 + 8 * 0) := hsp_neg 0 (by decide)
  have hneg1 : s.getReg .x2 + (18446744073709551592#64 : Word) = BitVec.ofNat 64 (sp.toNat - 32 + 8 * 1) := hsp_neg 1 (by decide)
  have hneg2 : s.getReg .x2 + (18446744073709551600#64 : Word) = BitVec.ofNat 64 (sp.toNat - 32 + 8 * 2) := hsp_neg 2 (by decide)
  have hneg3 : s.getReg .x2 + (18446744073709551608#64 : Word) = BitVec.ofNat 64 (sp.toNat - 32 + 8 * 3) := hsp_neg 3 (by decide)
  have hsubSave : CodeAt image base2 bcumaSave := by simpa [bcumaSave, sliceCode] using CodeAt.sub hcodeC2 0 5 (by decide)
  have hoblSave : bcumaSymSave.res.obligs s0st := by
    simp only [Result.obligs, bcumaSymSave.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs0_reg, hneg0, hneg1, hneg2, hneg3, and_true]
    exact ⟨hsp_valid 3 (by decide), hsp_valid 2 (by decide),
      hsp_valid 1 (by decide), hsp_valid 0 (by decide)⟩
  have hstSave := symRun_reloc bcumaSymSave bcumaIndepSave hsubSave s0st hs0pc hoblSave
  set u0 := bcumaSymSave.res.st.toState s0st _ with hu0
  have hregSave : RegsPreserved [.x2] s0st u0 := SymState.regsPreserved (by decide) s0st _
  have hu0_saved :
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 32 + 8 * 0)) = s.getReg .x8 ∧
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 32 + 8 * 1)) = s.getReg .x9 ∧
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 32 + 8 * 2)) = s.getReg .x18 ∧
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 32 + 8 * 3)) = s.getReg .x19 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (
      simp only [hu0, SymState.toState_getMem, bcumaSymSave.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs0_reg, hneg0, hneg1, hneg2, hneg3]
      repeat first
        | rw [if_pos rfl]
        | rw [if_pos trivial]
        | rw [if_neg (hsp_ne _ _ (by decide) (by decide) (by decide))])
  refine ⟨u0,
    Steps.of_eq (hstJmp.trans hstSave) (by rw [show bcumaSymSave.res.steps = 5 from rfl])
      (by rw [show bcumaSymSave.res.cycles = 5 from rfl]),
    by simp only [hu0, SymState.toState_pc, bcumaSymSave.res, E.eval]; exact bv_reloc_eq base2 _ _ rfl,
    by simp only [hu0, SymState.toState_getReg, bcumaSymSave.res, RegFile.get, E.eval, BinOp.eval,
         hs0_reg, hneg0, Nat.mul_zero, Nat.add_zero],
    hu0_saved.1, hu0_saved.2.1, hu0_saved.2.2.1, hu0_saved.2.2.2,
    fun r hr => (hregSave r hr).trans (hs0_reg r),
    fun a ha => by
      have h0 := ha _ List.mem_cons_self
      rw [hu0, SymState.toState_getMem, memEval_eq_of_ne s0st _ a (by
        intro kv hkv; simp only [bcumaSymSave.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl <;> (
          intro heq; have h2 := congrArg BitVec.toNat heq
          simp only [Addr.eval, E.eval, BinOp.eval, hs0_reg, hneg0, hneg1, hneg2, hneg3] at h2
          rw [hsp_toNat _ (by decide)] at h2; omega)), hs0_mem]⟩

/-- Prologue part 2: `CODE_VF_build_cum_a_c2[5..24]` pointer/zero setup (20 steps / 20 cycles). -/
private theorem bcuma_setup_spec {image : Image} {base2 : Word}
    (hcodeC2 : CodeAt image base2 CODE_VF_build_cum_a_c2)
    (u0 : MachineState) (hu0pc : u0.pc = base2 + BitVec.ofNat 64 (4 * 5)) :
    ∃ u1 : MachineState,
      Steps image u0 20 20 u1 ∧
      u1.pc = base2 + BitVec.ofNat 64 (4 * 25) ∧
      u1.getReg .x10 = ADDR_CUM_A ∧
      u1.getReg .x11 = 0#64 ∧
      u1.getReg .x12 = 0#64 ∧
      u1.getReg .x13 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512) ∧
      u1.getReg .x14 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512) - BitVec.ofNat 64 (8 * 41) ∧
      u1.getReg .x8  = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9  + 512) - BitVec.ofNat 64 (8 * 82) ∧
      u1.getReg .x15 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * 398) ∧
      u1.getReg .x16 = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * 398) - BitVec.ofNat 64 (8 * 41) ∧
      u1.getReg .x9  = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * 398) - BitVec.ofNat 64 (8 * 82) ∧
      u1.getReg .x18 = 11#64 ∧
      u1.getReg .x19 = 55#64 ∧
      u1.getReg .x17 = BitVec.ofNat 64 399 ∧
      u1.getMem ADDR_CUM_A = 0#64 ∧
      u1.getMem (ADDR_CUM_A + 8#64) = 0#64 ∧
      RegsPreserved bcumaLoopClob u0 u1 ∧
      MemEqOutside [(0x40000, 0x40010)] u0 u1 := by
  have hsubSetup : CodeAt image (base2 + BitVec.ofNat 64 (4 * 5)) bcumaSetup := by
    simpa [bcumaSetup, sliceCode] using CodeAt.sub hcodeC2 5 20 (by decide)
  have hstSetup := symRun_reloc bcumaSymSetup bcumaIndepSetup hsubSetup u0 hu0pc
    (by simp [Result.obligs, bcumaSymSetup.res, Oblig.all])
  set u1 := bcumaSymSetup.res.st.toState u0 _ with hu1
  have hregSetup : RegsPreserved bcumaLoopClob u0 u1 := SymState.regsPreserved (by decide) u0 _
  refine ⟨u1,
    Steps.of_eq hstSetup (by rw [show bcumaSymSetup.res.steps = 20 from rfl])
      (by rw [show bcumaSymSetup.res.cycles = 20 from rfl]),
    by simp only [hu1, SymState.toState_pc, bcumaSymSetup.res, E.eval]; exact bv_reloc_off base2 _ _ _ rfl,
    by simp only [hu1, SymState.toState_getReg, bcumaSymSetup.res, RegFile.get, E.eval, BinOp.eval],
    by simp only [hu1, SymState.toState_getReg, bcumaSymSetup.res, RegFile.get, E.eval, BinOp.eval],
    by simp only [hu1, SymState.toState_getReg, bcumaSymSetup.res, RegFile.get, E.eval, BinOp.eval],
    by simp only [hu1, SymState.toState_getReg, bcumaSymSetup.res, RegFile.get, E.eval, BinOp.eval]; rfl,
    by simp only [hu1, SymState.toState_getReg, bcumaSymSetup.res, RegFile.get, E.eval, BinOp.eval]; rfl,
    by simp only [hu1, SymState.toState_getReg, bcumaSymSetup.res, RegFile.get, E.eval, BinOp.eval]; rfl,
    by simp only [hu1, SymState.toState_getReg, bcumaSymSetup.res, RegFile.get, E.eval, BinOp.eval]; rfl,
    by simp only [hu1, SymState.toState_getReg, bcumaSymSetup.res, RegFile.get, E.eval, BinOp.eval]; rfl,
    by simp only [hu1, SymState.toState_getReg, bcumaSymSetup.res, RegFile.get, E.eval, BinOp.eval]; rfl,
    by simp only [hu1, SymState.toState_getReg, bcumaSymSetup.res, RegFile.get, E.eval, BinOp.eval],
    by simp only [hu1, SymState.toState_getReg, bcumaSymSetup.res, RegFile.get, E.eval, BinOp.eval],
    by simp only [hu1, SymState.toState_getReg, bcumaSymSetup.res, RegFile.get, E.eval, BinOp.eval],
    by simp only [hu1, SymState.toState_getMem, bcumaSymSetup.res, memEval, Addr.eval, E.eval, BinOp.eval,
         show ADDR_CUM_A ≠ 262152#64 by decide, show ADDR_CUM_A = 262144#64 from rfl, ↓reduceIte],
    by simp only [hu1, SymState.toState_getMem, bcumaSymSetup.res, memEval, Addr.eval, E.eval, BinOp.eval,
         show ADDR_CUM_A + 8#64 = 262152#64 from rfl, ↓reduceIte],
    hregSetup,
    fun a ha => by
      have h0 := ha _ List.mem_cons_self
      rw [hu1, SymState.toState_getMem, memEval_eq_of_ne u0 _ a (by
        intro kv hkv; simp only [bcumaSymSetup.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl <;> (
          intro heq; have h2 := congrArg BitVec.toNat heq
          simp only [Addr.eval, E.eval, BinOp.eval] at h2
          first | (change a.toNat = 0x40000 at h2; omega) | (change a.toNat = 0x40008 at h2; omega)))]⟩

/-- Epilogue of `CODE_VF_build_cum_a_c2` (`[66..71]`, 6 steps / 6 cycles). -/
private theorem bcuma_epilogue_spec {image : Image} {base2 sp : Word}
    (hcodeC2 : CodeAt image base2 CODE_VF_build_cum_a_c2)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s u2 : MachineState) (hsp_eq : s.getReg .x2 = sp)
    (hu2pc : u2.pc = base2 + BitVec.ofNat 64 (4 * 66))
    (hu2_sp : u2.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 32))
    (hsaved :
      u2.getMem (BitVec.ofNat 64 (sp.toNat - 32 + 8 * 0)) = s.getReg .x8 ∧
      u2.getMem (BitVec.ofNat 64 (sp.toNat - 32 + 8 * 1)) = s.getReg .x9 ∧
      u2.getMem (BitVec.ofNat 64 (sp.toNat - 32 + 8 * 2)) = s.getReg .x18 ∧
      u2.getMem (BitVec.ofNat 64 (sp.toNat - 32 + 8 * 3)) = s.getReg .x19)
    (hregPre : RegsPreserved (.x2 :: bcumaLoopClob) s u2) :
    ∃ t : MachineState,
      Steps image u2 6 6 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved wotsDpClob s t ∧
      (∀ a, t.getMem a = u2.getMem a) := by
  have hsp_toNat : ∀ k < 4, (BitVec.ofNat 64 (sp.toNat - 32 + 8 * k)).toNat = sp.toNat - 32 + 8 * k := fun k hk =>
    bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspHi; omega)
  have hsp_valid : ∀ k < 4, accessValid (BitVec.ofNat 64 (sp.toNat - 32 + 8 * k)) 8 = true := fun k hk =>
    accessValid_of_nat _ 8 (by rw [hsp_toNat k hk]; unfold MEMORY_BYTES RODATA_LO at *; omega)
      (by rw [hsp_toNat k hk]; omega)
  have hpos : ∀ (k : Nat) (off : Word), off = BitVec.ofNat 64 (8 * k) →
      BitVec.ofNat 64 (sp.toNat - 32) + off = BitVec.ofNat 64 (sp.toNat - 32 + 8 * k) :=
    fun k off ho => by rw [ho]; exact bv_ofNat_add _ _
  have hsubEpil : CodeAt image (base2 + BitVec.ofNat 64 (4 * 66)) bcumaEpil := by
    simpa [bcumaEpil] using CodeAt.sub hcodeC2 66 5 (by decide)
  have hoblEpil : bcumaSymEpil.res.obligs u2 := by
    simp only [Result.obligs, bcumaSymEpil.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu2_sp, BitVec.add_zero, hpos 1 8#64 rfl, hpos 2 16#64 rfl, hpos 3 24#64 rfl, and_true]
    exact ⟨hsp_valid 3 (by decide), hsp_valid 2 (by decide), hsp_valid 1 (by decide),
      by simpa only [Nat.mul_zero, Nat.add_zero] using hsp_valid 0 (by decide)⟩
  have hstEpil := symRun_reloc bcumaSymEpil bcumaIndepEpil hsubEpil u2 hu2pc hoblEpil
  set u3 := bcumaSymEpil.res.st.toState u2 _ with hu3
  have hu3pc : u3.pc = base2 + BitVec.ofNat 64 (4 * 71) := by
    simp only [hu3, SymState.toState_pc, bcumaSymEpil.res, E.eval]; exact bv_reloc_off base2 _ _ _ rfl
  have hregEpil : RegsPreserved [.x2, .x8, .x9, .x18, .x19] u2 u3 := SymState.regsPreserved (by decide) u2 _
  have hmemEpil : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil bcumaMemEpil u2 _
  have hret := Steps.of_ret hcodeC2 71 bcuma_ret_insn u3 hu3pc
  set t := u3.setPC (u3.getReg .x1 &&& ~~~1#64) with ht
  have hsp_back : BitVec.ofNat 64 (sp.toNat - 32) + 32#64 = sp := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspHi; omega),
      show (32#64 : Word).toNat = 32 from rfl, Nat.mod_eq_of_lt (by unfold RODATA_LO at hspHi; omega)]; omega
  have hregAll : RegsPreserved wotsDpClob s u3 := fun r hr => by
    by_cases hr2 : r = .x2
    · subst hr2
      simp only [hu3, SymState.toState_getReg, bcumaSymEpil.res, RegFile.get, E.eval, BinOp.eval, hu2_sp, hsp_back, hsp_eq]
    · by_cases hr8 : r = .x8
      · subst hr8
        simp only [hu3, SymState.toState_getReg, bcumaSymEpil.res, RegFile.get, E.eval, BinOp.eval, hu2_sp, BitVec.add_zero]
        simpa only [Nat.mul_zero, Nat.add_zero] using hsaved.1
      · by_cases hr9 : r = .x9
        · subst hr9
          simp only [hu3, SymState.toState_getReg, bcumaSymEpil.res, RegFile.get, E.eval, BinOp.eval, hu2_sp, hpos 1 8#64 rfl]
          exact hsaved.2.1
        · by_cases hr18 : r = .x18
          · subst hr18
            simp only [hu3, SymState.toState_getReg, bcumaSymEpil.res, RegFile.get, E.eval, BinOp.eval, hu2_sp, hpos 2 16#64 rfl]
            exact hsaved.2.2.1
          · by_cases hr19 : r = .x19
            · subst hr19
              simp only [hu3, SymState.toState_getReg, bcumaSymEpil.res, RegFile.get, E.eval, BinOp.eval, hu2_sp, hpos 3 24#64 rfl]
              exact hsaved.2.2.2
            · have hrE : r ∉ ([.x2, .x8, .x9, .x18, .x19] : List Reg) := by simp [hr2, hr8, hr9, hr18, hr19]
              have hrI : r ∉ (.x2 :: bcumaLoopClob) := by
                intro h; simp only [bcumaLoopClob, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
                rcases h with h | h | h | h | h | h
                · exact hr2 h
                · exact hr h
                · exact hr8 h
                · exact hr9 h
                · exact hr18 h
                · exact hr19 h
              rw [hregEpil r hrE, hregPre r hrI]
  exact ⟨t,
    Steps.of_eq (hstEpil.trans hret)
      (by rw [show bcumaSymEpil.res.steps = 5 from rfl])
      (by rw [show bcumaSymEpil.res.cycles = 5 from rfl]),
    by change u3.getReg .x1 &&& ~~~1#64 = _; rw [hregAll .x1 (by decide)],
    fun r hr => by rw [ht, MachineState.getReg_setPC]; exact hregAll r hr,
    fun a => by rw [ht, MachineState.getMem_setPC, hmemEpil]⟩

/-- Complete specification of `CODE_build_cum_a` (`0x1734` jump → `CODE_VF_build_cum_a_c2` at `0x2ad4`,
    `16,391` steps / `28,361` cycles). -/
theorem buildCumA_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_build_cum_a)
    (hcodeC2 : CodeAt image (base + 0x13a0#64) CODE_VF_build_cum_a_c2)
    (s : MachineState) (hpc : s.pc = base)
    (hdp : Dp0InMem s ADDR_DP0_A 11 43 398)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (hspLo : 0x50000 ≤ (s.getReg .x2).toNat)
    (hspHi : (s.getReg .x2).toNat ≤ RODATA_LO) :
    let sp := s.getReg .x2
    ∃ t : MachineState,
      Steps image s 16391 28361 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      CumAInMem t ∧
      RegsPreserved wotsDpClob s t ∧
      MemEqOutside [(0x40000, 0x41900), (sp.toNat - 32, sp.toNat)] s t := by
  intro sp
  have hsp8' : sp.toNat % 8 = 0 := hsp8
  have hspLo' : 0x50000 ≤ sp.toNat := hspLo
  have hspHi' : sp.toNat ≤ RODATA_LO := hspHi
  have hsp_toNat : ∀ k < 4, (BitVec.ofNat 64 (sp.toNat - 32 + 8 * k)).toNat = sp.toNat - 32 + 8 * k := fun k hk =>
    bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspHi'; omega)
  obtain ⟨u0, hstSave, hu0pc, hu0_sp, hu0_s0, hu0_s1, hu0_s2, hu0_s3, hregSave, hmemSave⟩ :=
    bcuma_save_spec hcode hcodeC2 s hpc hsp8 hspLo hspHi
  obtain ⟨u1, hstSetup, hu1pc, hu1_10, hu1_11, hu1_12, hu1_13, hu1_14, hu1_8,
          hu1_15, hu1_16, hu1_9, hu1_18, hu1_19, hu1_17, hu1_c00, hu1_c01, hregSetup, hmemSetup⟩ :=
    bcuma_setup_spec hcodeC2 u0 hu0pc
  have hmemP : MemEqOutside [(0x40000, 0x40010), (sp.toNat - 32, sp.toNat)] s u1 := fun a ha => by
    have h0 := ha _ List.mem_cons_self
    have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hmemSetup a (by intro r hr; simp at hr; subst hr; exact h0),
      hmemSave a (by intro r hr; simp at hr; subst hr; exact h1)]
  have hdp1 : Dp0InMem u1 ADDR_DP0_A 11 43 398 :=
    hdp.of_memEqOutside hmemP (by decide) (by decide) (by decide)
      (by intro r hr; simp at hr; rcases hr with rfl | rfl
          · right; decide
          · right; change 0x10000 + 12 * 8192 ≤ _; omega)
  obtain ⟨u2, hstL, hu2pc, hu2Mem, hregL, hmemL⟩ :=
    bcuma_loop_spec hcodeC2 398 0 (by decide) u1 hdp1 hu1pc
      (by simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hu1_10)
      hu1_11 hu1_12
      (by simpa only [Nat.mul_zero, Nat.add_zero] using hu1_13)
      (by simpa only [Nat.mul_zero, Nat.add_zero] using hu1_14)
      (by simpa only [Nat.mul_zero, Nat.add_zero] using hu1_8)
      hu1_15 hu1_16 hu1_9 hu1_18 hu1_19 hu1_17
  have hsp_unch : ∀ k < 4, u2.getMem (BitVec.ofNat 64 (sp.toNat - 32 + 8 * k)) =
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 32 + 8 * k)) := fun k hk => by
    rw [hmemL _ (by intro r hr; simp at hr; subst hr; right; rw [hsp_toNat k hk]; omega),
      hmemSetup _ (by intro r hr; simp at hr; subst hr; right; rw [hsp_toNat k hk]; omega)]
  have hregP : RegsPreserved (.x2 :: bcumaLoopClob) s u1 :=
    (hregSave.mono (by decide)).trans (hregSetup.mono (by decide)) (fun _ h => h) (fun _ h => h)
  obtain ⟨t, hstE, htpc, hregFinal, hmemE⟩ :=
    bcuma_epilogue_spec hcodeC2 hsp8' hspLo' hspHi' s u2 rfl hu2pc
      (by rw [hregL .x2 (by decide), hregSetup .x2 (by decide), hu0_sp])
      ⟨(hsp_unch 0 (by decide)).trans hu0_s0, (hsp_unch 1 (by decide)).trans hu0_s1,
       (hsp_unch 2 (by decide)).trans hu0_s2, (hsp_unch 3 (by decide)).trans hu0_s3⟩
      (hregP.trans (hregL.mono (by decide)) (fun _ h => h) (fun _ h => h))
  refine ⟨t, Steps.of_eq (hstSave.trans (hstSetup.trans (hstL.trans hstE))) (by omega) (by omega), htpc, ?_, hregFinal,
    fun a ha => by
      have h0 := ha _ List.mem_cons_self
      have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hmemE, hmemL a (by intro r hr; simp at hr; subst hr; omega),
        hmemP a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]⟩
  intro idx hidx
  cases idx with
  | zero =>
    rw [hmemE, hmemE, Nat.mul_zero, Nat.zero_add, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      hmemL _ (by intro r hr; simp at hr; subst hr; left; decide),
      hmemL _ (by intro r hr; simp at hr; subst hr; left; decide),
      hu1_c00, hu1_c01]
    exact ⟨rfl, rfl⟩
  | succ idx' =>
    rw [hmemE, hmemE]
    exact hu2Mem (idx' + 1) (by omega) hidx

end ShrincsGolfCandidate.M167_2832.Machine.VfCumAProof
