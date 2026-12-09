import ShrincsGolfCandidate.M167_2832.Machine.VfWotsMath
import ShrincsGolfCandidate.M167_2832.Machine.MemPreds

/-!
# `M167_2832` WOTS+C MitM Unranking: Left Half Loop (`VfUnrankWotsLeft.lean`)

Proves `uwm_L_loop_spec` (`CODE_VF_uwm_L_c2` at `base + 0x1548#64`, 67 insns):
unranks `WotsCode.unrankExact w (w - 2) l0 c0 s0 rkL` for `c0 ∈ {0, 1, 2}` and `w ≤ 66`
into `ADDR_WOTS_DIGS[0..l0-1]`, returning to `base + 4 * 170` with sharp cycle bounds:
- `c0 = 0`: `≤ 7 * s0 + 18 * l0 + 1`
- `c0 = 1`: `≤ 13 * s0 + 31 * l0 + 1`
- `c0 = 2`: `≤ 13 * s0 + 38 * l0 + 1`
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsLeft

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfWotsMath

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private abbrev sliceCode (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len

def uwmLClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x25, .x28, .x29, .x30, .x31]

private theorem steps_of_jal_x0 {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x0 off))) :
    Steps image s 1 1 (s.setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]
  exact Steps.step hf hs (Steps.refl _)

/-! ### Shared Arithmetic Helpers -/

private theorem bv_sub8_ofNat {n : Nat} (h1 : 8 ≤ n) (h2 : n < 2 ^ 64) :
    BitVec.ofNat 64 n + (18446744073709551608#64 : Word) = BitVec.ofNat 64 (n - 8) := by
  rw [show (18446744073709551608#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 8) from rfl,
    bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt h2]; omega), bv_ofNat_toNat_of_lt h2]

private theorem dp0_addr_toNat {tblBase : Word} (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {k sv d : Nat} (hk : k ≤ 11) (hsv : sv ≤ 560) (hd : d ≤ 128) (hlo : 8 * d ≤ 8192 * k + 512 + 8 * sv) :
    (tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * d)).toNat =
      tblBase.toNat + (8192 * k + 512 + 8 * sv - 8 * d) := by
  rw [add_sub_assoc, bv_ofNat_sub hlo (by omega), BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
  exact Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at htblHi; omega)

private theorem dp0_valid {tblBase : Word} (htbl8 : tblBase.toNat % 8 = 0)
    (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {k sv d : Nat} (hk : k ≤ 11) (hsv : sv ≤ 560) (hd : d ≤ 128) (hlo : 8 * d ≤ 8192 * k + 512 + 8 * sv) :
    accessValid (tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * d)) 8 = true := by
  have h := dp0_addr_toNat htblHi hk hsv hd hlo
  exact accessValid_of_nat _ 8 (by rw [h]; unfold MEMORY_BYTES at *; omega) (by rw [h]; omega)

private theorem dp0_valid0 {tblBase : Word} (htbl8 : tblBase.toNat % 8 = 0)
    (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {k sv : Nat} (hk : k ≤ 11) (hsv : sv ≤ 560) :
    accessValid (tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv)) 8 = true := by
  have h := dp0_valid htbl8 htblHi hk hsv (d := 0) (by decide) (by omega)
  simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] using h

private theorem dp0_getMem_sub2_any {s : MachineState} {tblBase : Word} {nh w V : Nat}
    (hdp : Dp0InMem s tblBase nh w V) (hV : V ≤ 560) {k sv d : Nat}
    (hk : k ≤ nh) (hd : d ≤ 128) (hsv : sv < ((V + 4) / 4) * 4 + d)
    (hlo : k = 0 → d ≤ sv + 64) :
    s.getMem (tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * d)) =
      if d ≤ sv then BitVec.ofNat 64 (dpCnt w (w - 2) k 0 (sv - d)) else 0#64 := by
  cases k with
  | zero =>
    have hdlo := hlo rfl
    have hbase_eq : tblBase + BitVec.ofNat 64 (8192 * 0 + 512 + 8 * sv) - BitVec.ofNat 64 (8 * d) =
        tblBase + BitVec.ofNat 64 (8192 * 0 + 512 + 8 * sv - 8 * d) := by
      rw [add_sub_assoc]
      congr 1
      exact (eq_sub_of_add_eq (by
        rw [bv_ofNat_add, show 8192 * 0 + 512 + 8 * sv - 8 * d + 8 * d = 8192 * 0 + 512 + 8 * sv by omega])).symm
    rw [hbase_eq]
    by_cases hds : d ≤ sv
    · rw [if_pos hds, show 8192 * 0 + 512 + 8 * sv - 8 * d = 8192 * 0 + 512 + 8 * (sv - d) by omega]
      exact (hdp 0 hk).2.1 (sv - d) (by omega)
    · rw [if_neg hds, show 8192 * 0 + 512 + 8 * sv - 8 * d = 8192 * 0 + 8 * (64 + sv - d) by omega]
      exact (hdp 0 hk).1 (64 + sv - d) (by omega)
  | succ k' =>
    exact Dp0InMem.getMem_sub2 hdp hV (by omega) hk hd hsv

private theorem dpExactSeg_full' (w b k c s : Nat) :
    dpExactSeg w b k c s 0 w = dpCnt w b (k + 1) c s := by
  unfold dpExactSeg; rw [Nat.Ico_zero_eq_range, dpCnt]

private theorem dpExactSeg_succ' (w b k c s lo hi : Nat) (h : lo < hi) :
    dpExactSeg w b k c s lo hi =
      (if lo ≤ s then
        if lo = b then if c = 0 then 0 else dpCnt w b k (c - 1) (s - lo)
        else dpCnt w b k c (s - lo)
       else 0) + dpExactSeg w b k c s (lo + 1) hi := by
  unfold dpExactSeg; rw [Finset.sum_eq_sum_Ico_succ_bot h]

private theorem dpExactSeg_zero_above' (w b k c s lo hi : Nat) (h : s < lo) :
    dpExactSeg w b k c s lo hi = 0 := by
  unfold dpExactSeg; apply Finset.sum_eq_zero; intro d hd
  have := (Finset.mem_Ico.mp hd).1; simp [show ¬ d ≤ s by omega]

private theorem dpExactSeg_c2_k2_lo {w b s d : Nat} (hb : b < w) (hb64 : b ≤ 64)
    (hpos : 0 < dpExactSeg w b 2 2 s d w) : 2 * b ≤ s - d + 64 := by
  unfold dpExactSeg at hpos
  obtain ⟨d', hd', hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
  have hd'lo : d ≤ d' := (Finset.mem_Ico.mp hd').1
  by_cases hds' : d' ≤ s
  · rw [if_pos hds'] at hnz
    by_cases hdb' : d' = b
    · rw [if_pos hdb'] at hnz
      simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte, show (2 : Nat) - 1 = 1 by decide] at hnz
      rw [dpCnt_one_eq_mul_zero w b hb 2 (s - d') (by decide)] at hnz
      have hbd : b ≤ s - d' := by by_contra h; rw [if_neg h] at hnz; exact hnz rfl
      omega
    · rw [if_neg hdb', dpCnt_two_eq_mul_zero w b hb 2 (s - d')] at hnz
      have h2bd : 2 * b ≤ s - d' := by by_contra h; rw [if_neg h] at hnz; exact hnz rfl
      omega
  · rw [if_neg hds'] at hnz; exact absurd rfl hnz

/-! ### Symbolic Blocks of `CODE_VF_uwm_L_c2` (67 insns) -/

private def uwmLInit     : List (BitVec 32) := sliceCode CODE_VF_uwm_L_c2 0  9
private def uwmL0D0      : List (BitVec 32) := sliceCode CODE_VF_uwm_L_c2 9  1
private def uwmL0Ld      : List (BitVec 32) := sliceCode CODE_VF_uwm_L_c2 10 2
private def uwmL0Sub     : List (BitVec 32) := sliceCode CODE_VF_uwm_L_c2 12 4
private def uwmL0Next    : List (BitVec 32) := sliceCode CODE_VF_uwm_L_c2 13 3
private def uwmLCpos     : List (BitVec 32) := sliceCode CODE_VF_uwm_L_c2 16 6
private def uwmLC1Init   : List (BitVec 32) := sliceCode CODE_VF_uwm_L_c2 22 2
private def uwmL1D0      : List (BitVec 32) := sliceCode CODE_VF_uwm_L_c2 24 1
private def uwmL1Chk     : List (BitVec 32) := sliceCode CODE_VF_uwm_L_c2 25 1
private def uwmL1Ld      : List (BitVec 32) := sliceCode CODE_VF_uwm_L_c2 26 3
private def uwmL1Sub     : List (BitVec 32) := sliceCode CODE_VF_uwm_L_c2 29 5
private def uwmL1Next    : List (BitVec 32) := sliceCode CODE_VF_uwm_L_c2 30 4
private def uwmL1Isb     : List (BitVec 32) := sliceCode CODE_VF_uwm_L_c2 34 2
private def uwmL1IsbSub  : List (BitVec 32) := sliceCode CODE_VF_uwm_L_c2 36 2
private def uwmLC2Init   : List (BitVec 32) := sliceCode CODE_VF_uwm_L_c2 38 5
private def uwmL2D0      : List (BitVec 32) := sliceCode CODE_VF_uwm_L_c2 43 1
private def uwmL2Chk     : List (BitVec 32) := sliceCode CODE_VF_uwm_L_c2 44 1
private def uwmL2Ld      : List (BitVec 32) := sliceCode CODE_VF_uwm_L_c2 45 3
private def uwmL2Sub     : List (BitVec 32) := sliceCode CODE_VF_uwm_L_c2 48 5
private def uwmL2Next    : List (BitVec 32) := sliceCode CODE_VF_uwm_L_c2 49 4
private def uwmL2IsbChk  : List (BitVec 32) := sliceCode CODE_VF_uwm_L_c2 53 1
private def uwmL2IsbLd   : List (BitVec 32) := sliceCode CODE_VF_uwm_L_c2 54 3
private def uwmL2IsbSub  : List (BitVec 32) := sliceCode CODE_VF_uwm_L_c2 57 2
private def uwmLPickDec  : List (BitVec 32) := sliceCode CODE_VF_uwm_L_c2 59 1
private def uwmLPickKeep : List (BitVec 32) := sliceCode CODE_VF_uwm_L_c2 60 6

shrincs_block uwmSymLInit     := symRun {} uwmLInit     0x1000#64 12
shrincs_block uwmSymL0D0      := symRun {} uwmL0D0      0x1000#64 4
shrincs_block uwmSymL0Ld      := symRun {} uwmL0Ld      0x1000#64 4
shrincs_block uwmSymL0Sub     := symRun {} uwmL0Sub     0x1000#64 6
shrincs_block uwmSymL0Next    := symRun {} uwmL0Next    0x1000#64 6
shrincs_block uwmSymLCpos     := symRun {} uwmLCpos     0x1000#64 10
shrincs_block uwmSymLC1Init   := symRun {} uwmLC1Init   0x1000#64 4
shrincs_block uwmSymL1D0      := symRun {} uwmL1D0      0x1000#64 4
shrincs_block uwmSymL1Chk     := symRun {} uwmL1Chk     0x1000#64 4
shrincs_block uwmSymL1Ld      := symRun {} uwmL1Ld      0x1000#64 6
shrincs_block uwmSymL1Sub     := symRun {} uwmL1Sub     0x1000#64 8
shrincs_block uwmSymL1Next    := symRun {} uwmL1Next    0x1000#64 6
shrincs_block uwmSymL1Isb     := symRun {} uwmL1Isb     0x1000#64 4
shrincs_block uwmSymL1IsbSub  := symRun {} uwmL1IsbSub  0x1000#64 4
shrincs_block uwmSymLC2Init   := symRun {} uwmLC2Init   0x1000#64 8
shrincs_block uwmSymL2D0      := symRun {} uwmL2D0      0x1000#64 4
shrincs_block uwmSymL2Chk     := symRun {} uwmL2Chk     0x1000#64 4
shrincs_block uwmSymL2Ld      := symRun {} uwmL2Ld      0x1000#64 6
shrincs_block uwmSymL2Sub     := symRun {} uwmL2Sub     0x1000#64 8
shrincs_block uwmSymL2Next    := symRun {} uwmL2Next    0x1000#64 6
shrincs_block uwmSymL2IsbChk  := symRun {} uwmL2IsbChk  0x1000#64 4
shrincs_block uwmSymL2IsbLd   := symRun {} uwmL2IsbLd   0x1000#64 6
shrincs_block uwmSymL2IsbSub  := symRun {} uwmL2IsbSub  0x1000#64 4
shrincs_block uwmSymLPickDec  := symRun {} uwmLPickDec  0x1000#64 4
shrincs_block uwmSymLPickKeep := symRun {} uwmLPickKeep 0x1000#64 10

private theorem uwmIndepLInit     : allPcIndep uwmLInit     = true := rfl
private theorem uwmIndepL0D0      : allPcIndep uwmL0D0      = true := rfl
private theorem uwmIndepL0Ld      : allPcIndep uwmL0Ld      = true := rfl
private theorem uwmIndepL0Sub     : allPcIndep uwmL0Sub     = true := rfl
private theorem uwmIndepL0Next    : allPcIndep uwmL0Next    = true := rfl
private theorem uwmIndepLCpos     : allPcIndep uwmLCpos     = true := rfl
private theorem uwmIndepLC1Init   : allPcIndep uwmLC1Init   = true := rfl
private theorem uwmIndepL1D0      : allPcIndep uwmL1D0      = true := rfl
private theorem uwmIndepL1Chk     : allPcIndep uwmL1Chk     = true := rfl
private theorem uwmIndepL1Ld      : allPcIndep uwmL1Ld      = true := rfl
private theorem uwmIndepL1Sub     : allPcIndep uwmL1Sub     = true := rfl
private theorem uwmIndepL1Next    : allPcIndep uwmL1Next    = true := rfl
private theorem uwmIndepL1Isb     : allPcIndep uwmL1Isb     = true := rfl
private theorem uwmIndepL1IsbSub  : allPcIndep uwmL1IsbSub  = true := rfl
private theorem uwmIndepLC2Init   : allPcIndep uwmLC2Init   = true := rfl
private theorem uwmIndepL2D0      : allPcIndep uwmL2D0      = true := rfl
private theorem uwmIndepL2Chk     : allPcIndep uwmL2Chk     = true := rfl
private theorem uwmIndepL2Ld      : allPcIndep uwmL2Ld      = true := rfl
private theorem uwmIndepL2Sub     : allPcIndep uwmL2Sub     = true := rfl
private theorem uwmIndepL2Next    : allPcIndep uwmL2Next    = true := rfl
private theorem uwmIndepL2IsbChk  : allPcIndep uwmL2IsbChk  = true := rfl
private theorem uwmIndepL2IsbLd   : allPcIndep uwmL2IsbLd   = true := rfl
private theorem uwmIndepL2IsbSub  : allPcIndep uwmL2IsbSub  = true := rfl
private theorem uwmIndepLPickDec  : allPcIndep uwmLPickDec  = true := rfl
private theorem uwmIndepLPickKeep : allPcIndep uwmLPickKeep = true := rfl

private theorem uwmMemLInit     : uwmSymLInit.res.st.mem    = [] := rfl
private theorem uwmMemL0D0      : uwmSymL0D0.res.st.mem     = [] := rfl
private theorem uwmMemL0Ld      : uwmSymL0Ld.res.st.mem     = [] := rfl
private theorem uwmMemL0Sub     : uwmSymL0Sub.res.st.mem    = [] := rfl
private theorem uwmMemL0Next    : uwmSymL0Next.res.st.mem   = [] := rfl
private theorem uwmMemLCpos     : uwmSymLCpos.res.st.mem    = [] := rfl
private theorem uwmMemLC1Init   : uwmSymLC1Init.res.st.mem  = [] := rfl
private theorem uwmMemL1D0      : uwmSymL1D0.res.st.mem     = [] := rfl
private theorem uwmMemL1Chk     : uwmSymL1Chk.res.st.mem    = [] := rfl
private theorem uwmMemL1Ld      : uwmSymL1Ld.res.st.mem     = [] := rfl
private theorem uwmMemL1Sub     : uwmSymL1Sub.res.st.mem    = [] := rfl
private theorem uwmMemL1Next    : uwmSymL1Next.res.st.mem   = [] := rfl
private theorem uwmMemL1Isb     : uwmSymL1Isb.res.st.mem    = [] := rfl
private theorem uwmMemL1IsbSub  : uwmSymL1IsbSub.res.st.mem = [] := rfl
private theorem uwmMemLC2Init   : uwmSymLC2Init.res.st.mem  = [] := rfl
private theorem uwmMemL2D0      : uwmSymL2D0.res.st.mem     = [] := rfl
private theorem uwmMemL2Chk     : uwmSymL2Chk.res.st.mem    = [] := rfl
private theorem uwmMemL2Ld      : uwmSymL2Ld.res.st.mem     = [] := rfl
private theorem uwmMemL2Sub     : uwmSymL2Sub.res.st.mem    = [] := rfl
private theorem uwmMemL2Next    : uwmSymL2Next.res.st.mem   = [] := rfl
private theorem uwmMemL2IsbChk  : uwmSymL2IsbChk.res.st.mem = [] := rfl
private theorem uwmMemL2IsbLd   : uwmSymL2IsbLd.res.st.mem  = [] := rfl
private theorem uwmMemL2IsbSub  : uwmSymL2IsbSub.res.st.mem = [] := rfl
private theorem uwmMemLPickDec  : uwmSymLPickDec.res.st.mem = [] := rfl

private theorem uwmL_exit_insn : CODE_VF_uwm_L_c2[66]? = some (0xc59fe06f#32) := by decide
private theorem decode_uwmL_exit : decodeInstruction (0xc59fe06f#32) = some (.base (.JAL .x0 0x1fec58#21)) := rfl

/-! ### Path `c = 0`: `uwm2_L0_d` (`[9..15]`) -/

private theorem uwm_L0_d_step {image : Image} {baseL tblBase : Word}
    (hcode : CodeAt image baseL CODE_VF_uwm_L_c2)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {nh w V remK sCur rkL d : Nat}
    (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 66) (hV : V ≤ 560)
    (hremK : remK + 1 ≤ nh) (hsV : sCur ≤ V) (hdw : d < w) (hds : d ≤ sCur)
    (hrk64 : rkL < 2 ^ 64) (s : MachineState) (hdp : Dp0InMem s tblBase nh w V)
    (hpc  : s.pc = baseL + BitVec.ofNat 64 (4 * 9))
    (hx5  : s.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d)))
    (hx11 : s.getReg .x11 = 0#64)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 d)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (w - 2))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 rkL) :
    let b := w - 2
    let cnt := if d = b then 0 else dpCnt w b remK 0 (sCur - d)
    ∃ t : MachineState, ∃ st cyc : Nat,
      (if rkL < cnt then st ≤ 3 ∧ cyc ≤ 3 else st ≤ 7 ∧ cyc ≤ 7) ∧
      Steps image s st cyc t ∧
      t.pc = baseL + BitVec.ofNat 64 (4 * (if rkL < cnt then 60 else 9)) ∧
      t.getReg .x11 = 0#64 ∧
      t.getReg .x14 = BitVec.ofNat 64 (if rkL < cnt then d else d + 1) ∧
      t.getReg .x25 = BitVec.ofNat 64 (if rkL < cnt then rkL else rkL - cnt) ∧
      (¬ rkL < cnt → d + 1 ≤ sCur →
        t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - (d + 1)))) ∧
      RegsPreserved [.x5, .x14, .x25, .x28] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro b cnt
  have hsub0 : CodeAt image (baseL + BitVec.ofNat 64 (4 * 9)) uwmL0D0 := by
    simpa [uwmL0D0] using CodeAt.sub hcode 9 1 (by decide)
  have hst0 := symRun_reloc uwmSymL0D0 uwmIndepL0D0 hsub0 s hpc
    (by simp [Result.obligs, uwmSymL0D0.res, Oblig.all])
  set u0 := uwmSymL0D0.res.st.toState s _ with hu0
  have hu0_regs : ∀ r, u0.getReg r = s.getReg r := fun r =>
    SymState.regsPreserved (clob := []) (by decide) s _ r (by simp)
  have hu0_mem : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemL0D0 s _
  by_cases hdb : d = b
  · have hcnt0 : cnt = 0 := by simp [cnt, hdb]
    have hnotLt : ¬ rkL < cnt := by omega
    have hu0pc : u0.pc = baseL + BitVec.ofNat 64 (4 * 13) := by
      simp only [hu0, SymState.toState_pc, uwmSymL0D0.res, E.eval, CmpOp.eval, hx14, hx22, b, hdb,
        beq_self_eq_true, ↓reduceIte]
      exact bv_reloc_off baseL _ _ _ rfl
    have hsubN : CodeAt image (baseL + BitVec.ofNat 64 (4 * 13)) uwmL0Next := by
      simpa [uwmL0Next] using CodeAt.sub hcode 13 3 (by decide)
    have hstN := symRun_reloc uwmSymL0Next uwmIndepL0Next hsubN u0 hu0pc
      (by simp [Result.obligs, uwmSymL0Next.res, Oblig.all])
    set t := uwmSymL0Next.res.st.toState u0 _ with ht
    have hregN : RegsPreserved [.x5, .x14] u0 t := SymState.regsPreserved (by decide) u0 _
    refine ⟨t, 4, 4, by simp only [hnotLt, ↓reduceIte]; omega,
      Steps.of_eq (hst0.trans hstN) (by simp [uwmSymL0D0.res, uwmSymL0Next.res])
        (by simp [uwmSymL0D0.res, uwmSymL0Next.res]),
      by simp only [hnotLt, ↓reduceIte, ht, SymState.toState_pc, uwmSymL0Next.res, E.eval]; exact bv_reloc_off baseL _ _ _ rfl,
      by rw [hregN .x11 (by decide), hu0_regs, hx11],
      by simp only [hnotLt, ↓reduceIte, ht, SymState.toState_getReg, uwmSymL0Next.res, RegFile.get, E.eval, BinOp.eval,
           hu0_regs, hx14, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
      by rw [if_neg hnotLt, hcnt0, Nat.sub_zero, hregN .x25 (by decide), hu0_regs, hx25],
      fun _ hd1 => by
        simp only [ht, SymState.toState_getReg, uwmSymL0Next.res, RegFile.get, E.eval, BinOp.eval, hu0_regs, hx5]
        rw [BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
          show 8192 * remK + 512 + 8 * (sCur - d) - 8 = 8192 * remK + 512 + 8 * (sCur - (d + 1)) by omega],
      fun r hr => (hregN.mono (by decide) r hr).trans (hu0_regs r),
      fun a => by rw [SymState.memEq_of_nil uwmMemL0Next, hu0_mem]⟩
  · have hne_bv : (BitVec.ofNat 64 d == BitVec.ofNat 64 (w - 2)) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h; have h1 := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1; exact hdb h1
    have hu0pc : u0.pc = baseL + BitVec.ofNat 64 (4 * 10) := by
      simp only [hu0, SymState.toState_pc, uwmSymL0D0.res, E.eval, CmpOp.eval, hx14, hx22, hne_bv,
        Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off baseL _ _ _ rfl
    have hcntEq : cnt = dpCnt w b remK 0 (sCur - d) := by simp [cnt, hdb]
    have hcntLt : cnt < 2 ^ 64 := lt_trans (by rw [hcntEq]; exact dpCnt_zero_lt_2p63 w remK (sCur - d) hw2 hw (by omega)) (by decide)
    have hsubLd : CodeAt image (baseL + BitVec.ofNat 64 (4 * 10)) uwmL0Ld := by
      simpa [uwmL0Ld] using CodeAt.sub hcode 10 2 (by decide)
    have hoblLd : uwmSymL0Ld.res.obligs u0 := by
      simp only [Result.obligs, uwmSymL0Ld.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu0_regs, hx5, BitVec.add_zero, and_true]
      exact dp0_valid0 htbl8 htblHi (by omega) (by omega)
    have hstLd := symRun_reloc uwmSymL0Ld uwmIndepL0Ld hsubLd u0 hu0pc hoblLd
    set u1 := uwmSymL0Ld.res.st.toState u0 _ with hu1
    have hregLd : RegsPreserved [.x28] u0 u1 := SymState.regsPreserved (by decide) u0 _
    have hmemLd : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemL0Ld, hu0_mem]
    have hdpVal : s.getMem (tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d))) = BitVec.ofNat 64 cnt := by
      rw [hcntEq]; exact (hdp remK (by omega)).2.1 (sCur - d) (by omega)
    have hult_eq : (BitVec.ofNat 64 rkL).ult (BitVec.ofNat 64 cnt) = decide (rkL < cnt) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt hrk64, bv_ofNat_toNat_of_lt hcntLt]
    by_cases hlt : rkL < cnt
    · refine ⟨u1, 3, 3, by simp only [hlt, ↓reduceIte]; omega,
        Steps.of_eq (hst0.trans hstLd) (by simp [uwmSymL0D0.res, uwmSymL0Ld.res])
          (by simp [uwmSymL0D0.res, uwmSymL0Ld.res]),
        by simp only [hlt, hu1, SymState.toState_pc, uwmSymL0Ld.res, E.eval, BinOp.eval, CmpOp.eval,
             hu0_regs, hx5, hx25, BitVec.add_zero, hu0_mem, hdpVal, hult_eq, decide_eq_true hlt, ↓reduceIte]
           exact bv_reloc_off baseL _ _ _ rfl,
        by rw [hregLd .x11 (by decide), hu0_regs, hx11],
        by simp only [hlt, ↓reduceIte]; rw [hregLd .x14 (by decide), hu0_regs, hx14],
        by simp only [hlt, ↓reduceIte]; rw [hregLd .x25 (by decide), hu0_regs, hx25],
        fun h => absurd hlt h,
        fun r hr => (hregLd.mono (by decide) r hr).trans (hu0_regs r), hmemLd⟩
    · have hu1pc : u1.pc = baseL + BitVec.ofNat 64 (4 * 12) := by
        simp only [hu1, SymState.toState_pc, uwmSymL0Ld.res, E.eval, BinOp.eval, CmpOp.eval,
          hu0_regs, hx5, hx25, BitVec.add_zero, hu0_mem, hdpVal, hult_eq, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off baseL _ _ _ rfl
      have hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 cnt := by
        simp only [hu1, SymState.toState_getReg, uwmSymL0Ld.res, RegFile.get, E.eval, BinOp.eval,
          hu0_regs, hx5, BitVec.add_zero, hu0_mem, hdpVal]
      have hsubS : CodeAt image (baseL + BitVec.ofNat 64 (4 * 12)) uwmL0Sub := by
        simpa [uwmL0Sub] using CodeAt.sub hcode 12 4 (by decide)
      have hstS := symRun_reloc uwmSymL0Sub uwmIndepL0Sub hsubS u1 hu1pc
        (by simp [Result.obligs, uwmSymL0Sub.res, Oblig.all])
      set t := uwmSymL0Sub.res.st.toState u1 _ with ht
      have hregS : RegsPreserved [.x5, .x14, .x25] u1 t := SymState.regsPreserved (by decide) u1 _
      refine ⟨t, 7, 7, by simp only [hlt, ↓reduceIte]; omega,
        Steps.of_eq (hst0.trans (hstLd.trans hstS))
          (by simp [uwmSymL0D0.res, uwmSymL0Ld.res, uwmSymL0Sub.res])
          (by simp [uwmSymL0D0.res, uwmSymL0Ld.res, uwmSymL0Sub.res]),
        by simp only [hlt, ↓reduceIte, ht, SymState.toState_pc, uwmSymL0Sub.res, E.eval]; exact bv_reloc_off baseL _ _ _ rfl,
        by rw [hregS .x11 (by decide), hregLd .x11 (by decide), hu0_regs, hx11],
        by simp only [hlt, ↓reduceIte, ht, SymState.toState_getReg, uwmSymL0Sub.res, RegFile.get, E.eval, BinOp.eval,
             hregLd .x14 (by decide), hu0_regs, hx14, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
        by simp only [hlt, ↓reduceIte, ht, SymState.toState_getReg, uwmSymL0Sub.res, RegFile.get, E.eval, BinOp.eval,
             hregLd .x25 (by decide), hu0_regs, hx25, hu1_28]; exact bv_ofNat_sub (by omega) hrk64,
        fun _ hd1 => by
          simp only [ht, SymState.toState_getReg, uwmSymL0Sub.res, RegFile.get, E.eval, BinOp.eval,
            hregLd .x5 (by decide), hu0_regs, hx5]
          rw [BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
            show 8192 * remK + 512 + 8 * (sCur - d) - 8 = 8192 * remK + 512 + 8 * (sCur - (d + 1)) by omega],
        fun r hr => (hregS.mono (by decide) r hr).trans ((hregLd.mono (by decide) r hr).trans (hu0_regs r)),
        fun a => by rw [SymState.memEq_of_nil uwmMemL0Sub, hmemLd]⟩

private theorem uwm_L0_d_loop {image : Image} {baseL tblBase : Word}
    (hcode : CodeAt image baseL CODE_VF_uwm_L_c2)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {nh w V remK sCur : Nat}
    (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 66) (hV : V ≤ 560)
    (hremK : remK + 1 ≤ nh) (hsV : sCur ≤ V) :
    ∀ (span d rkL : Nat) (_hspan : d + span = w)
      (_hrk : rkL < dpExactSeg w (w - 2) remK 0 sCur d w) (s : MachineState),
      Dp0InMem s tblBase nh w V →
      s.pc = baseL + BitVec.ofNat 64 (4 * 9) →
      s.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d)) →
      s.getReg .x11 = 0#64 →
      s.getReg .x14 = BitVec.ofNat 64 d →
      s.getReg .x22 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x25 = BitVec.ofNat 64 rkL →
      let res := unrankExactFind w (w - 2) remK 0 sCur rkL d
      let nc := if res.1 = w - 2 then 0 else 0
      ∃ t : MachineState, ∃ st cyc : Nat,
        st ≤ 7 * (res.1 - d) + 3 ∧ cyc ≤ 7 * (res.1 - d) + 3 ∧
        Steps image s st cyc t ∧
        t.pc = baseL + BitVec.ofNat 64 (4 * 60) ∧
        d ≤ res.1 ∧ res.1 < w ∧ res.1 ≤ sCur ∧ res.2 < dpCnt w (w - 2) remK nc (sCur - res.1) ∧
        t.getReg .x11 = BitVec.ofNat 64 nc ∧
        t.getReg .x14 = BitVec.ofNat 64 res.1 ∧
        t.getReg .x25 = BitVec.ofNat 64 res.2 ∧
        RegsPreserved [.x5, .x14, .x25, .x28] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro span
  induction span with
  | zero =>
    intro d rkL hspan hrk _ _ _ _ _ _ _ _
    have hdw : d = w := by omega
    subst hdw; unfold dpExactSeg at hrk; simp at hrk
  | succ span ih =>
    intro d rkL hspan hrk s hdp hpc hx5 hx11 hx14 hx22 hx25
    have hdw : d < w := by omega
    have hseg := dpExactSeg_succ' w (w - 2) remK 0 sCur d w hdw
    have hds : d ≤ sCur := by
      by_contra h
      rw [hseg, if_neg h, Nat.zero_add, dpExactSeg_zero_above' _ _ _ _ _ _ _ (by omega)] at hrk; omega
    have hrk64 : rkL < 2 ^ 64 := by
      have h1 : dpExactSeg w (w - 2) remK 0 sCur d w ≤ dpCnt w (w - 2) (remK + 1) 0 sCur := by
        rw [← dpExactSeg_full']; unfold dpExactSeg
        exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico (Nat.zero_le d) le_rfl)
      have h2 := dpCnt_zero_lt_2p63 w (remK + 1) sCur hw2 hw (by omega)
      omega
    obtain ⟨u, st1, cyc1, hbd1, hst1, hupc, hu11, hu14, hu25, huPtr, hreg1, hmem1⟩ :=
      uwm_L0_d_step hcode htbl8 htblHi hnh hw2 hw hV hremK hsV hdw hds hrk64 s hdp hpc hx5 hx11 hx14 hx22 hx25
    set cnt := if d = w - 2 then 0 else dpCnt w (w - 2) remK 0 (sCur - d)
    have hfind_unfold : unrankExactFind w (w - 2) remK 0 sCur rkL d =
        if rkL < cnt then (d, rkL) else unrankExactFind w (w - 2) remK 0 sCur (rkL - cnt) (d + 1) := by
      rw [unrankExactFind, if_pos hdw, if_pos hds]; simp [cnt]
    by_cases hlt : rkL < cnt
    · rw [if_pos hlt] at hbd1 hupc hu14 hu25 hfind_unfold
      have hr2 : rkL < dpCnt w (w - 2) remK 0 (sCur - d) := by
        by_cases hdb : d = w - 2
        · simp [cnt, hdb] at hlt
        · simpa [cnt, hdb] using hlt
      refine ⟨u, st1, cyc1, by simp only [hfind_unfold]; omega, by simp only [hfind_unfold]; omega,
        hst1, hupc, by simp only [hfind_unfold]; omega, by simp only [hfind_unfold]; exact hdw,
        by simp only [hfind_unfold]; exact hds, by simpa only [hfind_unfold, ite_self] using hr2,
        by simp only [ite_self]; exact hu11, by simpa only [hfind_unfold] using hu14,
        by simpa only [hfind_unfold] using hu25, hreg1, hmem1⟩
    · rw [if_neg hlt] at hbd1 hupc hu14 hu25 hfind_unfold
      have hrk' : rkL - cnt < dpExactSeg w (w - 2) remK 0 sCur (d + 1) w := by
        rw [hseg, if_pos hds] at hrk; simp only [↓reduceIte] at hrk; omega
      have hd1s : d + 1 ≤ sCur := by
        by_contra h
        rw [dpExactSeg_zero_above' _ _ _ _ _ _ _ (by omega)] at hrk'; omega
      have hu5 := huPtr hlt hd1s
      have hdpU : Dp0InMem u tblBase nh w V := fun k hk =>
        ⟨fun j hj => by rw [hmem1]; exact (hdp k hk).1 j hj,
         fun sv hsv => by rw [hmem1]; exact (hdp k hk).2.1 sv hsv,
         fun sv hlo hhi => by rw [hmem1]; exact (hdp k hk).2.2 sv hlo hhi⟩
      obtain ⟨t, stT, cycT, hstT_le, hcycT_le, hstT, htpc, hres1_ge, hres1_lt, hres1_le, hres2,
              ht11, ht14, ht25, hregT, hmemT⟩ :=
        ih (d + 1) (rkL - cnt) (by omega) hrk' u hdpU hupc hu5 hu11 hu14 (by rw [hreg1 .x22 (by decide), hx22]) hu25
      refine ⟨t, st1 + stT, cyc1 + cycT,
        by simp only [hfind_unfold]; omega, by simp only [hfind_unfold]; omega,
        hst1.trans hstT, htpc,
        by simp only [hfind_unfold]; omega, by simpa only [hfind_unfold] using hres1_lt,
        by simpa only [hfind_unfold] using hres1_le, by simpa only [hfind_unfold] using hres2,
        by simpa only [hfind_unfold] using ht11, by simpa only [hfind_unfold] using ht14,
        by simpa only [hfind_unfold] using ht25,
        hreg1.trans hregT (fun _ h => h) (fun _ h => h),
        fun a => by rw [hmemT, hmem1]⟩

/-! ### Path `c = 1`: `uwm2_L1_d` (`[24..37]` + `[59]`) -/

private theorem uwm_L1_d_step {image : Image} {baseL tblBase : Word}
    (hcode : CodeAt image baseL CODE_VF_uwm_L_c2)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {nh w V remK sCur rkL d : Nat}
    (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 66) (hV : V ≤ 560)
    (hremK : remK + 1 ≤ nh) (hsV : sCur ≤ V) (hdw : d < w) (hds : d ≤ sCur)
    (hrk64 : rkL < 2 ^ 64) (s : MachineState) (hdp : Dp0InMem s tblBase nh w V)
    (hpc  : s.pc = baseL + BitVec.ofNat 64 (4 * 24))
    (hx5  : s.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d)))
    (hx6  : 1 ≤ remK → s.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (w - 2)))
    (hx11 : s.getReg .x11 = 1#64)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 remK)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 d)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 remK)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (w - 2))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 rkL) :
    let b := w - 2
    let cnt := if d = b then dpCnt w b remK 0 (sCur - d) else dpCnt w b remK 1 (sCur - d)
    ∃ t : MachineState, ∃ st cyc : Nat,
      (if rkL < cnt then st ≤ 5 ∧ cyc ≤ 8 else st ≤ 10 ∧ cyc ≤ 13) ∧
      Steps image s st cyc t ∧
      t.pc = baseL + BitVec.ofNat 64 (4 * (if rkL < cnt then 60 else 24)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (if rkL < cnt then (if d = b then 0 else 1) else 1) ∧
      t.getReg .x14 = BitVec.ofNat 64 (if rkL < cnt then d else d + 1) ∧
      t.getReg .x25 = BitVec.ofNat 64 (if rkL < cnt then rkL else rkL - cnt) ∧
      (¬ rkL < cnt → d + 1 ≤ sCur →
        t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - (d + 1))) ∧
        (1 ≤ remK → t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * b))) ∧
      RegsPreserved [.x5, .x6, .x11, .x14, .x25, .x28] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro b cnt
  have doNext : ∀ (u : MachineState) (rkNext : Nat),
      u.pc = baseL + BitVec.ofNat 64 (4 * 30) →
      u.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d)) →
      (1 ≤ remK → u.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * b)) →
      u.getReg .x11 = 1#64 →
      u.getReg .x14 = BitVec.ofNat 64 d →
      u.getReg .x25 = BitVec.ofNat 64 rkNext →
      RegsPreserved [.x5, .x6, .x11, .x14, .x25, .x28] s u →
      (∀ a, u.getMem a = s.getMem a) →
      ∃ t : MachineState, Steps image u 4 4 t ∧
        t.pc = baseL + BitVec.ofNat 64 (4 * 24) ∧
        t.getReg .x11 = 1#64 ∧
        t.getReg .x14 = BitVec.ofNat 64 (d + 1) ∧
        t.getReg .x25 = BitVec.ofNat 64 rkNext ∧
        (d + 1 ≤ sCur →
          t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - (d + 1))) ∧
          (1 ≤ remK → t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * b))) ∧
        RegsPreserved [.x5, .x6, .x11, .x14, .x25, .x28] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
    intro u rkNext hupc hu5 hu6 hu11 hu14 hu25 hregU hmemU
    have hsubN : CodeAt image (baseL + BitVec.ofNat 64 (4 * 30)) uwmL1Next := by
      simpa [uwmL1Next] using CodeAt.sub hcode 30 4 (by decide)
    have hstN := symRun_reloc uwmSymL1Next uwmIndepL1Next hsubN u hupc
      (by simp [Result.obligs, uwmSymL1Next.res, Oblig.all])
    set t := uwmSymL1Next.res.st.toState u _ with ht
    have hregN : RegsPreserved [.x5, .x6, .x14] u t := SymState.regsPreserved (by decide) u _
    refine ⟨t, Steps.of_eq hstN (by simp [uwmSymL1Next.res]) (by simp [uwmSymL1Next.res]),
      by simp only [ht, SymState.toState_pc, uwmSymL1Next.res, E.eval]; exact bv_reloc_off baseL _ _ _ rfl,
      by rw [hregN .x11 (by decide), hu11],
      by simp only [ht, SymState.toState_getReg, uwmSymL1Next.res, RegFile.get, E.eval, BinOp.eval, hu14,
           show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
      by rw [hregN .x25 (by decide), hu25],
      fun hd1 => ⟨
        by simp only [ht, SymState.toState_getReg, uwmSymL1Next.res, RegFile.get, E.eval, BinOp.eval, hu5]
           rw [BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
             show 8192 * remK + 512 + 8 * (sCur - d) - 8 = 8192 * remK + 512 + 8 * (sCur - (d + 1)) by omega],
        fun hr1 => by
           simp only [ht, SymState.toState_getReg, uwmSymL1Next.res, RegFile.get, E.eval, BinOp.eval, hu6 hr1]
           rw [BitVec.sub_add_comm, BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
             show 8192 * (remK - 1) + 512 + 8 * (sCur - d) - 8 = 8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1)) by omega]⟩,
      hregU.trans (hregN.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [SymState.memEq_of_nil uwmMemL1Next, hmemU]⟩
  have hsub0 : CodeAt image (baseL + BitVec.ofNat 64 (4 * 24)) uwmL1D0 := by
    simpa [uwmL1D0] using CodeAt.sub hcode 24 1 (by decide)
  have hst0 := symRun_reloc uwmSymL1D0 uwmIndepL1D0 hsub0 s hpc
    (by simp [Result.obligs, uwmSymL1D0.res, Oblig.all])
  set u0 := uwmSymL1D0.res.st.toState s _ with hu0
  have hu0_regs : ∀ r, u0.getReg r = s.getReg r := fun r =>
    SymState.regsPreserved (clob := []) (by decide) s _ r (by simp)
  have hu0_mem : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemL1D0 s _
  by_cases hdb : d = b
  · have hcntEq : cnt = dpCnt w b remK 0 (sCur - d) := by simp [cnt, hdb]
    have hcntLt : cnt < 2 ^ 64 := lt_trans (by rw [hcntEq]; exact dpCnt_zero_lt_2p63 w remK (sCur - d) hw2 hw (by omega)) (by decide)
    have hu0pc : u0.pc = baseL + BitVec.ofNat 64 (4 * 34) := by
      simp only [hu0, SymState.toState_pc, uwmSymL1D0.res, E.eval, CmpOp.eval, hx14, hx22, b, hdb,
        beq_self_eq_true, ↓reduceIte]
      exact bv_reloc_off baseL _ _ _ rfl
    have hsubB : CodeAt image (baseL + BitVec.ofNat 64 (4 * 34)) uwmL1Isb := by
      simpa [uwmL1Isb] using CodeAt.sub hcode 34 2 (by decide)
    have hoblB : uwmSymL1Isb.res.obligs u0 := by
      simp only [Result.obligs, uwmSymL1Isb.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu0_regs, hx5, BitVec.add_zero, and_true]
      exact dp0_valid0 htbl8 htblHi (by omega) (by omega)
    have hstB := symRun_reloc uwmSymL1Isb uwmIndepL1Isb hsubB u0 hu0pc hoblB
    set u1 := uwmSymL1Isb.res.st.toState u0 _ with hu1
    have hregB : RegsPreserved [.x28] u0 u1 := SymState.regsPreserved (by decide) u0 _
    have hmemB : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemL1Isb, hu0_mem]
    have hdpVal : s.getMem (tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d))) = BitVec.ofNat 64 cnt := by
      rw [hcntEq]; exact (hdp remK (by omega)).2.1 (sCur - d) (by omega)
    have hult_eq : (BitVec.ofNat 64 rkL).ult (BitVec.ofNat 64 cnt) = decide (rkL < cnt) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt hrk64, bv_ofNat_toNat_of_lt hcntLt]
    by_cases hlt : rkL < cnt
    · have hu1pc : u1.pc = baseL + BitVec.ofNat 64 (4 * 59) := by
        simp only [hu1, SymState.toState_pc, uwmSymL1Isb.res, E.eval, BinOp.eval, CmpOp.eval,
          hu0_regs, hx5, hx25, BitVec.add_zero, hu0_mem, hdpVal, hult_eq, decide_eq_true hlt, ↓reduceIte]
        exact bv_reloc_off baseL _ _ _ rfl
      have hsubD : CodeAt image (baseL + BitVec.ofNat 64 (4 * 59)) uwmLPickDec := by
        simpa [uwmLPickDec] using CodeAt.sub hcode 59 1 (by decide)
      have hstD := symRun_reloc uwmSymLPickDec uwmIndepLPickDec hsubD u1 hu1pc
        (by simp [Result.obligs, uwmSymLPickDec.res, Oblig.all])
      set t := uwmSymLPickDec.res.st.toState u1 _ with ht
      have hregD : RegsPreserved [.x11] u1 t := SymState.regsPreserved (by decide) u1 _
      refine ⟨t, 4, 4, by simp only [hlt, ↓reduceIte]; omega,
        Steps.of_eq (hst0.trans (hstB.trans hstD))
          (by simp [uwmSymL1D0.res, uwmSymL1Isb.res, uwmSymLPickDec.res])
          (by simp [uwmSymL1D0.res, uwmSymL1Isb.res, uwmSymLPickDec.res]),
        by simp only [hlt, ↓reduceIte, ht, SymState.toState_pc, uwmSymLPickDec.res, E.eval]; exact bv_reloc_off baseL _ _ _ rfl,
        by simp only [hlt, hdb, ↓reduceIte, ht, SymState.toState_getReg, uwmSymLPickDec.res, RegFile.get, E.eval, BinOp.eval,
             hregB .x11 (by decide), hu0_regs, hx11]; rfl,
        by simp only [hlt, ↓reduceIte]; rw [hregD .x14 (by decide), hregB .x14 (by decide), hu0_regs, hx14],
        by simp only [hlt, ↓reduceIte]; rw [hregD .x25 (by decide), hregB .x25 (by decide), hu0_regs, hx25],
        fun h => absurd hlt h,
        fun r hr => (hregD.mono (by decide) r hr).trans ((hregB.mono (by decide) r hr).trans (hu0_regs r)),
        fun a => by rw [SymState.memEq_of_nil uwmMemLPickDec, hmemB]⟩
    · have hu1pc : u1.pc = baseL + BitVec.ofNat 64 (4 * 36) := by
        simp only [hu1, SymState.toState_pc, uwmSymL1Isb.res, E.eval, BinOp.eval, CmpOp.eval,
          hu0_regs, hx5, hx25, BitVec.add_zero, hu0_mem, hdpVal, hult_eq, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off baseL _ _ _ rfl
      have hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 cnt := by
        simp only [hu1, SymState.toState_getReg, uwmSymL1Isb.res, RegFile.get, E.eval, BinOp.eval,
          hu0_regs, hx5, BitVec.add_zero, hu0_mem, hdpVal]
      have hsubS : CodeAt image (baseL + BitVec.ofNat 64 (4 * 36)) uwmL1IsbSub := by
        simpa [uwmL1IsbSub] using CodeAt.sub hcode 36 2 (by decide)
      have hstS := symRun_reloc uwmSymL1IsbSub uwmIndepL1IsbSub hsubS u1 hu1pc
        (by simp [Result.obligs, uwmSymL1IsbSub.res, Oblig.all])
      set u2 := uwmSymL1IsbSub.res.st.toState u1 _ with hu2
      have hregS : RegsPreserved [.x25] u1 u2 := SymState.regsPreserved (by decide) u1 _
      have hmemS : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemL1IsbSub, hmemB]
      obtain ⟨t, hstN, htpc, ht11, ht14, ht25, htPtr, hregT, hmemT⟩ :=
        doNext u2 (rkL - cnt)
          (by simp only [hu2, SymState.toState_pc, uwmSymL1IsbSub.res, E.eval]; exact bv_reloc_off baseL _ _ _ rfl)
          (by rw [hregS .x5 (by decide), hregB .x5 (by decide), hu0_regs, hx5])
          (fun h => by rw [hregS .x6 (by decide), hregB .x6 (by decide), hu0_regs, hx6 h])
          (by rw [hregS .x11 (by decide), hregB .x11 (by decide), hu0_regs, hx11])
          (by rw [hregS .x14 (by decide), hregB .x14 (by decide), hu0_regs, hx14])
          (by simp only [hu2, SymState.toState_getReg, uwmSymL1IsbSub.res, RegFile.get, E.eval, BinOp.eval,
                hregB .x25 (by decide), hu0_regs, hx25, hu1_28]; exact bv_ofNat_sub (by omega) hrk64)
          (fun r hr => (hregS.mono (by decide) r hr).trans ((hregB.mono (by decide) r hr).trans (hu0_regs r))) hmemS
      refine ⟨t, 9, 9, by simp only [hlt, ↓reduceIte]; omega,
        Steps.of_eq (hst0.trans (hstB.trans (hstS.trans hstN)))
          (by simp [uwmSymL1D0.res, uwmSymL1Isb.res, uwmSymL1IsbSub.res])
          (by simp [uwmSymL1D0.res, uwmSymL1Isb.res, uwmSymL1IsbSub.res]),
        by simpa only [hlt, ↓reduceIte] using htpc,
        by simpa only [hlt, ↓reduceIte] using ht11,
        by simpa only [hlt, ↓reduceIte] using ht14,
        by simpa only [hlt, ↓reduceIte] using ht25,
        fun _ hd1 => htPtr hd1, hregT, hmemT⟩
  · have hne_bv : (BitVec.ofNat 64 d == BitVec.ofNat 64 (w - 2)) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h; have h1 := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1; exact hdb h1
    have hu0pc : u0.pc = baseL + BitVec.ofNat 64 (4 * 25) := by
      simp only [hu0, SymState.toState_pc, uwmSymL1D0.res, E.eval, CmpOp.eval, hx14, hx22, hne_bv,
        Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off baseL _ _ _ rfl
    have hcntEq : cnt = dpCnt w b remK 1 (sCur - d) := by simp [cnt, hdb]
    have hsubChk : CodeAt image (baseL + BitVec.ofNat 64 (4 * 25)) uwmL1Chk := by
      simpa [uwmL1Chk] using CodeAt.sub hcode 25 1 (by decide)
    have hstChk := symRun_reloc uwmSymL1Chk uwmIndepL1Chk hsubChk u0 hu0pc
      (by simp [Result.obligs, uwmSymL1Chk.res, Oblig.all])
    set u1 := uwmSymL1Chk.res.st.toState u0 _ with hu1
    have hu1_regs : ∀ r, u1.getReg r = s.getReg r := fun r =>
      (SymState.regsPreserved (clob := []) (by decide) u0 _ r (by simp)).trans (hu0_regs r)
    have hu1_mem : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemL1Chk, hu0_mem]
    cases remK with
    | zero =>
      have hcnt0 : cnt = 0 := by rw [hcntEq]; unfold dpCnt; simp
      have hnotLt : ¬ rkL < cnt := by omega
      have hu1pc : u1.pc = baseL + BitVec.ofNat 64 (4 * 30) := by
        simp only [hu1, SymState.toState_pc, uwmSymL1Chk.res, E.eval, CmpOp.eval, hu0_regs, hx13,
          show BitVec.ofNat 64 0 = 0#64 from rfl, beq_self_eq_true, ↓reduceIte]
        exact bv_reloc_off baseL _ _ _ rfl
      obtain ⟨t, hstN, htpc, ht11, ht14, ht25, htPtr, hregT, hmemT⟩ :=
        doNext u1 rkL hu1pc (by rw [hu1_regs, hx5]) (fun h => by omega)
          (by rw [hu1_regs, hx11]) (by rw [hu1_regs, hx14]) (by rw [hu1_regs, hx25])
          (fun r _ => hu1_regs r) hu1_mem
      refine ⟨t, 6, 6, by simp only [hnotLt, ↓reduceIte]; omega,
        Steps.of_eq (hst0.trans (hstChk.trans hstN))
          (by simp [uwmSymL1D0.res, uwmSymL1Chk.res]) (by simp [uwmSymL1D0.res, uwmSymL1Chk.res]),
        by simpa only [hnotLt, ↓reduceIte] using htpc,
        by simpa only [hnotLt, ↓reduceIte] using ht11,
        by simpa only [hnotLt, ↓reduceIte] using ht14,
        by simp only [hnotLt, ↓reduceIte, hcnt0, Nat.sub_zero]; exact ht25,
        fun _ hd1 => htPtr hd1, hregT, hmemT⟩
    | succ remK' =>
      have hne0 : (BitVec.ofNat 64 (remK' + 1) == 0#64) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h; have h1 := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at h1; simp at h1
      have hu1pc : u1.pc = baseL + BitVec.ofNat 64 (4 * 26) := by
        simp only [hu1, SymState.toState_pc, uwmSymL1Chk.res, E.eval, CmpOp.eval, hu0_regs, hx13,
          hne0, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off baseL _ _ _ rfl
      have hcntLt : cnt < 2 ^ 64 := lt_trans (by rw [hcntEq]; exact dpCnt_one_lt_2p63 w (remK' + 1) (sCur - d) hw2 hw (by omega)) (by decide)
      have hsubLd : CodeAt image (baseL + BitVec.ofNat 64 (4 * 26)) uwmL1Ld := by
        simpa [uwmL1Ld] using CodeAt.sub hcode 26 3 (by decide)
      have hoblLd : uwmSymL1Ld.res.obligs u1 := by
        simp only [Result.obligs, uwmSymL1Ld.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu1_regs, hx6 (by omega), BitVec.add_zero, and_true]
        exact dp0_valid htbl8 htblHi (by omega) (by omega) (by omega) (by omega)
      have hstLd := symRun_reloc uwmSymL1Ld uwmIndepL1Ld hsubLd u1 hu1pc hoblLd
      set u2 := uwmSymL1Ld.res.st.toState u1 _ with hu2
      have hregLd : RegsPreserved [.x28] u1 u2 := SymState.regsPreserved (by decide) u1 _
      have hmemLd : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemL1Ld, hu1_mem]
      have hdpSub := Dp0InMem.getMem_sub hdp (k := remK') (sv := sCur - d) (d := b) (by omega) (by omega) (by omega)
      have hmulEq : (if b ≤ sCur - d then BitVec.ofNat 64 (dpCnt w b remK' 0 (sCur - d - b)) else 0#64) *
          BitVec.ofNat 64 (remK' + 1) = BitVec.ofNat 64 cnt := by
        rw [hcntEq, dpCnt_one_eq_mul_zero w b (by omega) (remK' + 1) (sCur - d) (by omega), Nat.add_sub_cancel]
        split_ifs
        · rw [bv_ofNat_mul, Nat.mul_comm]
        · simp
      have hult_eq : (BitVec.ofNat 64 rkL).ult (BitVec.ofNat 64 cnt) = decide (rkL < cnt) := by
        rw [bv_ult_eq, bv_ofNat_toNat_of_lt hrk64, bv_ofNat_toNat_of_lt hcntLt]
      by_cases hlt : rkL < cnt
      · refine ⟨u2, 5, 8, by simp only [hlt, ↓reduceIte]; omega,
          Steps.of_eq (hst0.trans (hstChk.trans hstLd))
            (by simp [uwmSymL1D0.res, uwmSymL1Chk.res, uwmSymL1Ld.res])
            (by simp [uwmSymL1D0.res, uwmSymL1Chk.res, uwmSymL1Ld.res]),
          by simp only [hlt, hu2, SymState.toState_pc, uwmSymL1Ld.res, E.eval, BinOp.eval, CmpOp.eval,
               hu1_regs, hx6 (by omega), hx15, hx25, BitVec.add_zero, hu1_mem, Nat.add_sub_cancel,
               b, hdpSub, hmulEq, hult_eq, decide_eq_true hlt, ↓reduceIte]
             exact bv_reloc_off baseL _ _ _ rfl,
          by simp only [hlt, hdb, ↓reduceIte]; rw [hregLd .x11 (by decide), hu1_regs, hx11],
          by simp only [hlt, ↓reduceIte]; rw [hregLd .x14 (by decide), hu1_regs, hx14],
          by simp only [hlt, ↓reduceIte]; rw [hregLd .x25 (by decide), hu1_regs, hx25],
          fun h => absurd hlt h,
          fun r hr => (hregLd.mono (by decide) r hr).trans (hu1_regs r), hmemLd⟩
      · have hu2pc : u2.pc = baseL + BitVec.ofNat 64 (4 * 29) := by
          simp only [hu2, SymState.toState_pc, uwmSymL1Ld.res, E.eval, BinOp.eval, CmpOp.eval,
            hu1_regs, hx6 (by omega), hx15, hx25, BitVec.add_zero, hu1_mem, Nat.add_sub_cancel,
            b, hdpSub, hmulEq, hult_eq, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off baseL _ _ _ rfl
        have hu2_28 : u2.getReg .x28 = BitVec.ofNat 64 cnt := by
          simp only [hu2, SymState.toState_getReg, uwmSymL1Ld.res, RegFile.get, E.eval, BinOp.eval,
            hu1_regs, hx6 (by omega), hx15, BitVec.add_zero, hu1_mem, Nat.add_sub_cancel, b, hdpSub, hmulEq]
        have hsubS : CodeAt image (baseL + BitVec.ofNat 64 (4 * 29)) uwmL1Sub := by
          simpa [uwmL1Sub] using CodeAt.sub hcode 29 5 (by decide)
        have hstS := symRun_reloc uwmSymL1Sub uwmIndepL1Sub hsubS u2 hu2pc
          (by simp [Result.obligs, uwmSymL1Sub.res, Oblig.all])
        set t := uwmSymL1Sub.res.st.toState u2 _ with ht
        have hregS : RegsPreserved [.x5, .x6, .x14, .x25] u2 t := SymState.regsPreserved (by decide) u2 _
        refine ⟨t, 10, 13, by simp only [hlt, ↓reduceIte]; omega,
          Steps.of_eq (hst0.trans (hstChk.trans (hstLd.trans hstS)))
            (by simp [uwmSymL1D0.res, uwmSymL1Chk.res, uwmSymL1Ld.res, uwmSymL1Sub.res])
            (by simp [uwmSymL1D0.res, uwmSymL1Chk.res, uwmSymL1Ld.res, uwmSymL1Sub.res]),
          by simp only [hlt, ↓reduceIte, ht, SymState.toState_pc, uwmSymL1Sub.res, E.eval]; exact bv_reloc_off baseL _ _ _ rfl,
          by simp only [hlt, ↓reduceIte]; rw [hregS .x11 (by decide), hregLd .x11 (by decide), hu1_regs, hx11],
          by simp only [hlt, ↓reduceIte, ht, SymState.toState_getReg, uwmSymL1Sub.res, RegFile.get, E.eval, BinOp.eval,
               hregLd .x14 (by decide), hu1_regs, hx14, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
          by simp only [hlt, ↓reduceIte, ht, SymState.toState_getReg, uwmSymL1Sub.res, RegFile.get, E.eval, BinOp.eval,
               hregLd .x25 (by decide), hu1_regs, hx25, hu2_28]; exact bv_ofNat_sub (by omega) hrk64,
          fun _ hd1 => ⟨
            by simp only [ht, SymState.toState_getReg, uwmSymL1Sub.res, RegFile.get, E.eval, BinOp.eval,
                 hregLd .x5 (by decide), hu1_regs, hx5]
               rw [BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
                 show 8192 * (remK' + 1) + 512 + 8 * (sCur - d) - 8 = 8192 * (remK' + 1) + 512 + 8 * (sCur - (d + 1)) by omega],
            fun _ => by
               simp only [ht, SymState.toState_getReg, uwmSymL1Sub.res, RegFile.get, E.eval, BinOp.eval,
                 hregLd .x6 (by decide), hu1_regs, hx6 (by omega)]
               rw [BitVec.sub_add_comm, BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
                 show 8192 * (remK' + 1 - 1) + 512 + 8 * (sCur - d) - 8 = 8192 * (remK' + 1 - 1) + 512 + 8 * (sCur - (d + 1)) by omega]⟩,
          fun r hr => (hregS.mono (by decide) r hr).trans ((hregLd.mono (by decide) r hr).trans (hu1_regs r)),
          fun a => by rw [SymState.memEq_of_nil uwmMemL1Sub, hmemLd]⟩

private theorem uwm_L1_d_loop {image : Image} {baseL tblBase : Word}
    (hcode : CodeAt image baseL CODE_VF_uwm_L_c2)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {nh w V remK sCur : Nat}
    (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 66) (hV : V ≤ 560)
    (hremK : remK + 1 ≤ nh) (hsV : sCur ≤ V) :
    ∀ (span d rkL : Nat) (_hspan : d + span = w)
      (_hrk : rkL < dpExactSeg w (w - 2) remK 1 sCur d w) (s : MachineState),
      Dp0InMem s tblBase nh w V →
      s.pc = baseL + BitVec.ofNat 64 (4 * 24) →
      s.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d)) →
      (1 ≤ remK → s.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (w - 2))) →
      s.getReg .x11 = 1#64 →
      s.getReg .x13 = BitVec.ofNat 64 remK →
      s.getReg .x14 = BitVec.ofNat 64 d →
      s.getReg .x15 = BitVec.ofNat 64 remK →
      s.getReg .x22 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x25 = BitVec.ofNat 64 rkL →
      let res := unrankExactFind w (w - 2) remK 1 sCur rkL d
      let nc := if res.1 = w - 2 then 0 else 1
      ∃ t : MachineState, ∃ st cyc : Nat,
        st ≤ 10 * (res.1 - d) + 5 ∧ cyc ≤ 13 * (res.1 - d) + 8 ∧
        Steps image s st cyc t ∧
        t.pc = baseL + BitVec.ofNat 64 (4 * 60) ∧
        d ≤ res.1 ∧ res.1 < w ∧ res.1 ≤ sCur ∧ res.2 < dpCnt w (w - 2) remK nc (sCur - res.1) ∧
        t.getReg .x11 = BitVec.ofNat 64 nc ∧
        t.getReg .x14 = BitVec.ofNat 64 res.1 ∧
        t.getReg .x25 = BitVec.ofNat 64 res.2 ∧
        RegsPreserved [.x5, .x6, .x11, .x14, .x25, .x28] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro span
  induction span with
  | zero =>
    intro d rkL hspan hrk _ _ _ _ _ _ _ _ _ _ _
    have hdw : d = w := by omega
    subst hdw; unfold dpExactSeg at hrk; simp at hrk
  | succ span ih =>
    intro d rkL hspan hrk s hdp hpc hx5 hx6 hx11 hx13 hx14 hx15 hx22 hx25
    have hdw : d < w := by omega
    have hseg := dpExactSeg_succ' w (w - 2) remK 1 sCur d w hdw
    have hds : d ≤ sCur := by
      by_contra h
      rw [hseg, if_neg h, Nat.zero_add, dpExactSeg_zero_above' _ _ _ _ _ _ _ (by omega)] at hrk; omega
    have hrk64 : rkL < 2 ^ 64 := by
      have h1 : dpExactSeg w (w - 2) remK 1 sCur d w ≤ dpCnt w (w - 2) (remK + 1) 1 sCur := by
        rw [← dpExactSeg_full']; unfold dpExactSeg
        exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico (Nat.zero_le d) le_rfl)
      have h2 := dpCnt_one_lt_2p63 w (remK + 1) sCur hw2 hw (by omega)
      omega
    obtain ⟨u, st1, cyc1, hbd1, hst1, hupc, hu11, hu14, hu25, huPtr, hreg1, hmem1⟩ :=
      uwm_L1_d_step hcode htbl8 htblHi hnh hw2 hw hV hremK hsV hdw hds hrk64 s hdp hpc hx5 hx6 hx11 hx13 hx14 hx15 hx22 hx25
    set cnt := if d = w - 2 then dpCnt w (w - 2) remK 0 (sCur - d) else dpCnt w (w - 2) remK 1 (sCur - d)
    have hfind_unfold : unrankExactFind w (w - 2) remK 1 sCur rkL d =
        if rkL < cnt then (d, rkL) else unrankExactFind w (w - 2) remK 1 sCur (rkL - cnt) (d + 1) := by
      rw [unrankExactFind, if_pos hdw, if_pos hds]; simp [cnt]
    by_cases hlt : rkL < cnt
    · rw [if_pos hlt] at hbd1 hupc hu11 hu14 hu25 hfind_unfold
      have hr2 : rkL < dpCnt w (w - 2) remK (if d = w - 2 then 0 else 1) (sCur - d) := by
        by_cases hdb : d = w - 2 <;> simpa [cnt, hdb] using hlt
      refine ⟨u, st1, cyc1, by simp only [hfind_unfold]; omega, by simp only [hfind_unfold]; omega,
        hst1, hupc, by simp only [hfind_unfold]; omega, by simp only [hfind_unfold]; exact hdw,
        by simp only [hfind_unfold]; exact hds, by simpa only [hfind_unfold] using hr2,
        by simpa only [hfind_unfold] using hu11, by simpa only [hfind_unfold] using hu14,
        by simpa only [hfind_unfold] using hu25, hreg1, hmem1⟩
    · rw [if_neg hlt] at hbd1 hupc hu11 hu14 hu25 hfind_unfold
      have hrk' : rkL - cnt < dpExactSeg w (w - 2) remK 1 sCur (d + 1) w := by
        rw [hseg, if_pos hds] at hrk; simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self] at hrk; omega
      have hd1s : d + 1 ≤ sCur := by
        by_contra h
        rw [dpExactSeg_zero_above' _ _ _ _ _ _ _ (by omega)] at hrk'; omega
      obtain ⟨hu5, hu6⟩ := huPtr hlt hd1s
      have hdpU : Dp0InMem u tblBase nh w V := fun k hk =>
        ⟨fun j hj => by rw [hmem1]; exact (hdp k hk).1 j hj,
         fun sv hsv => by rw [hmem1]; exact (hdp k hk).2.1 sv hsv,
         fun sv hlo hhi => by rw [hmem1]; exact (hdp k hk).2.2 sv hlo hhi⟩
      obtain ⟨t, stT, cycT, hstT_le, hcycT_le, hstT, htpc, hres1_ge, hres1_lt, hres1_le, hres2,
              ht11, ht14, ht25, hregT, hmemT⟩ :=
        ih (d + 1) (rkL - cnt) (by omega) hrk' u hdpU hupc hu5 hu6 hu11
          (by rw [hreg1 .x13 (by decide), hx13]) hu14 (by rw [hreg1 .x15 (by decide), hx15])
          (by rw [hreg1 .x22 (by decide), hx22]) hu25
      refine ⟨t, st1 + stT, cyc1 + cycT,
        by simp only [hfind_unfold]; omega, by simp only [hfind_unfold]; omega,
        hst1.trans hstT, htpc,
        by simp only [hfind_unfold]; omega, by simpa only [hfind_unfold] using hres1_lt,
        by simpa only [hfind_unfold] using hres1_le, by simpa only [hfind_unfold] using hres2,
        by simpa only [hfind_unfold] using ht11, by simpa only [hfind_unfold] using ht14,
        by simpa only [hfind_unfold] using ht25,
        hreg1.trans hregT (fun _ h => h) (fun _ h => h),
        fun a => by rw [hmemT, hmem1]⟩

/-! ### Path `c = 2`: `uwm2_L2_d` (`[43..58]` + `[59]`) -/

private theorem uwm_L2_d_step {image : Image} {baseL tblBase : Word}
    (hcode : CodeAt image baseL CODE_VF_uwm_L_c2)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {nh w V remK sCur rkL d : Nat}
    (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 66) (hV : V ≤ 560)
    (hremK : remK + 1 ≤ nh) (hsV : sCur ≤ V) (hdw : d < w) (hds : d ≤ sCur)
    (hrk64 : rkL < 2 ^ 64)
    (hk2_lo : remK = 2 → 2 * (w - 2) ≤ sCur - d + 64)
    (s : MachineState) (hdp : Dp0InMem s tblBase nh w V)
    (hpc  : s.pc = baseL + BitVec.ofNat 64 (4 * 43))
    (hx6  : 1 ≤ remK → s.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (w - 2)))
    (hx7  : 2 ≤ remK → s.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * (w - 2))))
    (hx11 : s.getReg .x11 = 2#64)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 remK)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 d)
    (hx15 : 2 ≤ remK → s.getReg .x15 = BitVec.ofNat 64 (remK * (remK - 1) / 2))
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (w - 2))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 rkL)
    (hx31 : s.getReg .x31 = 2#64) :
    let b := w - 2
    let cnt := if d = b then dpCnt w b remK 1 (sCur - d) else dpCnt w b remK 2 (sCur - d)
    ∃ t : MachineState, ∃ st cyc : Nat,
      (if rkL < cnt then
         if d = b then st ≤ 6 ∧ cyc ≤ 9 else st ≤ 5 ∧ cyc ≤ 8
       else
         if d = b then st ≤ 11 ∧ cyc ≤ 14 else st ≤ 10 ∧ cyc ≤ 13) ∧
      Steps image s st cyc t ∧
      t.pc = baseL + BitVec.ofNat 64 (4 * (if rkL < cnt then 60 else 43)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (if rkL < cnt then (if d = b then 1 else 2) else 2) ∧
      t.getReg .x14 = BitVec.ofNat 64 (if rkL < cnt then d else d + 1) ∧
      t.getReg .x25 = BitVec.ofNat 64 (if rkL < cnt then rkL else rkL - cnt) ∧
      (¬ rkL < cnt → d + 1 ≤ sCur →
        (1 ≤ remK → t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * b)) ∧
        (2 ≤ remK → t.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * (2 * b)))) ∧
      RegsPreserved [.x6, .x7, .x11, .x14, .x25, .x28] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro b cnt
  have doNext : ∀ (u : MachineState) (rkNext : Nat),
      u.pc = baseL + BitVec.ofNat 64 (4 * 49) →
      (1 ≤ remK → u.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * b)) →
      (2 ≤ remK → u.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * b))) →
      u.getReg .x11 = 2#64 →
      u.getReg .x14 = BitVec.ofNat 64 d →
      u.getReg .x25 = BitVec.ofNat 64 rkNext →
      RegsPreserved [.x6, .x7, .x11, .x14, .x25, .x28] s u →
      (∀ a, u.getMem a = s.getMem a) →
      ∃ t : MachineState, Steps image u 4 4 t ∧
        t.pc = baseL + BitVec.ofNat 64 (4 * 43) ∧
        t.getReg .x11 = 2#64 ∧
        t.getReg .x14 = BitVec.ofNat 64 (d + 1) ∧
        t.getReg .x25 = BitVec.ofNat 64 rkNext ∧
        (d + 1 ≤ sCur →
          (1 ≤ remK → t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * b)) ∧
          (2 ≤ remK → t.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * (2 * b)))) ∧
        RegsPreserved [.x6, .x7, .x11, .x14, .x25, .x28] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
    intro u rkNext hupc hu6 hu7 hu11 hu14 hu25 hregU hmemU
    have hsubN : CodeAt image (baseL + BitVec.ofNat 64 (4 * 49)) uwmL2Next := by
      simpa [uwmL2Next] using CodeAt.sub hcode 49 4 (by decide)
    have hstN := symRun_reloc uwmSymL2Next uwmIndepL2Next hsubN u hupc
      (by simp [Result.obligs, uwmSymL2Next.res, Oblig.all])
    set t := uwmSymL2Next.res.st.toState u _ with ht
    have hregN : RegsPreserved [.x6, .x7, .x14] u t := SymState.regsPreserved (by decide) u _
    refine ⟨t, Steps.of_eq hstN (by simp [uwmSymL2Next.res]) (by simp [uwmSymL2Next.res]),
      by simp only [ht, SymState.toState_pc, uwmSymL2Next.res, E.eval]; exact bv_reloc_off baseL _ _ _ rfl,
      by rw [hregN .x11 (by decide), hu11],
      by simp only [ht, SymState.toState_getReg, uwmSymL2Next.res, RegFile.get, E.eval, BinOp.eval, hu14,
           show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
      by rw [hregN .x25 (by decide), hu25],
      fun hd1 => ⟨
        fun hr1 => by
          simp only [ht, SymState.toState_getReg, uwmSymL2Next.res, RegFile.get, E.eval, BinOp.eval, hu6 hr1]
          rw [BitVec.sub_add_comm, BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
            show 8192 * (remK - 1) + 512 + 8 * (sCur - d) - 8 = 8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1)) by omega],
        fun hr2 => by
          simp only [ht, SymState.toState_getReg, uwmSymL2Next.res, RegFile.get, E.eval, BinOp.eval, hu7 hr2]
          rw [BitVec.sub_add_comm, BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
            show 8192 * (remK - 2) + 512 + 8 * (sCur - d) - 8 = 8192 * (remK - 2) + 512 + 8 * (sCur - (d + 1)) by omega]⟩,
      hregU.trans (hregN.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [SymState.memEq_of_nil uwmMemL2Next, hmemU]⟩
  have hsub0 : CodeAt image (baseL + BitVec.ofNat 64 (4 * 43)) uwmL2D0 := by
    simpa [uwmL2D0] using CodeAt.sub hcode 43 1 (by decide)
  have hst0 := symRun_reloc uwmSymL2D0 uwmIndepL2D0 hsub0 s hpc
    (by simp [Result.obligs, uwmSymL2D0.res, Oblig.all])
  set u0 := uwmSymL2D0.res.st.toState s _ with hu0
  have hu0_regs : ∀ r, u0.getReg r = s.getReg r := fun r =>
    SymState.regsPreserved (clob := []) (by decide) s _ r (by simp)
  have hu0_mem : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemL2D0 s _
  by_cases hdb : d = b
  · have hcntEq : cnt = dpCnt w b remK 1 (sCur - d) := by simp [cnt, hdb]
    have hu0pc : u0.pc = baseL + BitVec.ofNat 64 (4 * 53) := by
      simp only [hu0, SymState.toState_pc, uwmSymL2D0.res, E.eval, CmpOp.eval, hx14, hx22, b, hdb,
        beq_self_eq_true, ↓reduceIte]
      exact bv_reloc_off baseL _ _ _ rfl
    have hsubChk : CodeAt image (baseL + BitVec.ofNat 64 (4 * 53)) uwmL2IsbChk := by
      simpa [uwmL2IsbChk] using CodeAt.sub hcode 53 1 (by decide)
    have hstChk := symRun_reloc uwmSymL2IsbChk uwmIndepL2IsbChk hsubChk u0 hu0pc
      (by simp [Result.obligs, uwmSymL2IsbChk.res, Oblig.all])
    set u1 := uwmSymL2IsbChk.res.st.toState u0 _ with hu1
    have hu1_regs : ∀ r, u1.getReg r = s.getReg r := fun r =>
      (SymState.regsPreserved (clob := []) (by decide) u0 _ r (by simp)).trans (hu0_regs r)
    have hu1_mem : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemL2IsbChk, hu0_mem]
    cases remK with
    | zero =>
      have hcnt0 : cnt = 0 := by rw [hcntEq]; unfold dpCnt; simp
      have hnotLt : ¬ rkL < cnt := by omega
      have hu1pc : u1.pc = baseL + BitVec.ofNat 64 (4 * 49) := by
        simp only [hu1, SymState.toState_pc, uwmSymL2IsbChk.res, E.eval, CmpOp.eval, hu0_regs, hx13,
          show BitVec.ofNat 64 0 = 0#64 from rfl, beq_self_eq_true, ↓reduceIte]
        exact bv_reloc_off baseL _ _ _ rfl
      obtain ⟨t, hstN, htpc, ht11, ht14, ht25, htPtr, hregT, hmemT⟩ :=
        doNext u1 rkL hu1pc (fun h => by omega) (fun h => by omega)
          (by rw [hu1_regs, hx11]) (by rw [hu1_regs, hx14]) (by rw [hu1_regs, hx25])
          (fun r _ => hu1_regs r) hu1_mem
      refine ⟨t, 6, 6, by simp only [hnotLt, hdb, ↓reduceIte]; omega,
        Steps.of_eq (hst0.trans (hstChk.trans hstN))
          (by simp [uwmSymL2D0.res, uwmSymL2IsbChk.res]) (by simp [uwmSymL2D0.res, uwmSymL2IsbChk.res]),
        by simpa only [hnotLt, ↓reduceIte] using htpc,
        by simpa only [hnotLt, ↓reduceIte] using ht11,
        by simpa only [hnotLt, ↓reduceIte] using ht14,
        by simp only [hnotLt, ↓reduceIte, hcnt0, Nat.sub_zero]; exact ht25,
        fun _ hd1 => htPtr hd1, hregT, hmemT⟩
    | succ remK' =>
      have hne0 : (BitVec.ofNat 64 (remK' + 1) == 0#64) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h; have h1 := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at h1; simp at h1
      have hu1pc : u1.pc = baseL + BitVec.ofNat 64 (4 * 54) := by
        simp only [hu1, SymState.toState_pc, uwmSymL2IsbChk.res, E.eval, CmpOp.eval, hu0_regs, hx13,
          hne0, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off baseL _ _ _ rfl
      have hcntLt : cnt < 2 ^ 64 := lt_trans (by rw [hcntEq]; exact dpCnt_one_lt_2p63 w (remK' + 1) (sCur - d) hw2 hw (by omega)) (by decide)
      have hsubLd : CodeAt image (baseL + BitVec.ofNat 64 (4 * 54)) uwmL2IsbLd := by
        simpa [uwmL2IsbLd] using CodeAt.sub hcode 54 3 (by decide)
      have hoblLd : uwmSymL2IsbLd.res.obligs u1 := by
        simp only [Result.obligs, uwmSymL2IsbLd.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu1_regs, hx6 (by omega), BitVec.add_zero, and_true]
        exact dp0_valid htbl8 htblHi (by omega) (by omega) (by omega) (by omega)
      have hstLd := symRun_reloc uwmSymL2IsbLd uwmIndepL2IsbLd hsubLd u1 hu1pc hoblLd
      set u2 := uwmSymL2IsbLd.res.st.toState u1 _ with hu2
      have hregLd : RegsPreserved [.x28] u1 u2 := SymState.regsPreserved (by decide) u1 _
      have hmemLd : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemL2IsbLd, hu1_mem]
      have hdpSub := Dp0InMem.getMem_sub hdp (k := remK') (sv := sCur - d) (d := b) (by omega) (by omega) (by omega)
      have hmulEq : (if b ≤ sCur - d then BitVec.ofNat 64 (dpCnt w b remK' 0 (sCur - d - b)) else 0#64) *
          BitVec.ofNat 64 (remK' + 1) = BitVec.ofNat 64 cnt := by
        rw [hcntEq, dpCnt_one_eq_mul_zero w b (by omega) (remK' + 1) (sCur - d) (by omega), Nat.add_sub_cancel]
        split_ifs
        · rw [bv_ofNat_mul, Nat.mul_comm]
        · simp
      have hult_eq : (BitVec.ofNat 64 rkL).ult (BitVec.ofNat 64 cnt) = decide (rkL < cnt) := by
        rw [bv_ult_eq, bv_ofNat_toNat_of_lt hrk64, bv_ofNat_toNat_of_lt hcntLt]
      by_cases hlt : rkL < cnt
      · have hu2pc : u2.pc = baseL + BitVec.ofNat 64 (4 * 59) := by
          simp only [hu2, SymState.toState_pc, uwmSymL2IsbLd.res, E.eval, BinOp.eval, CmpOp.eval,
            hu1_regs, hx6 (by omega), hx13, hx25, BitVec.add_zero, hu1_mem, Nat.add_sub_cancel,
            b, hdpSub, hmulEq, hult_eq, decide_eq_true hlt, ↓reduceIte]
          exact bv_reloc_off baseL _ _ _ rfl
        have hsubD : CodeAt image (baseL + BitVec.ofNat 64 (4 * 59)) uwmLPickDec := by
          simpa [uwmLPickDec] using CodeAt.sub hcode 59 1 (by decide)
        have hstD := symRun_reloc uwmSymLPickDec uwmIndepLPickDec hsubD u2 hu2pc
          (by simp [Result.obligs, uwmSymLPickDec.res, Oblig.all])
        set t := uwmSymLPickDec.res.st.toState u2 _ with ht
        have hregD : RegsPreserved [.x11] u2 t := SymState.regsPreserved (by decide) u2 _
        refine ⟨t, 6, 9, by simp only [hlt, hdb, ↓reduceIte]; omega,
          Steps.of_eq (hst0.trans (hstChk.trans (hstLd.trans hstD)))
            (by simp [uwmSymL2D0.res, uwmSymL2IsbChk.res, uwmSymL2IsbLd.res, uwmSymLPickDec.res])
            (by simp [uwmSymL2D0.res, uwmSymL2IsbChk.res, uwmSymL2IsbLd.res, uwmSymLPickDec.res]),
          by simp only [hlt, ↓reduceIte, ht, SymState.toState_pc, uwmSymLPickDec.res, E.eval]; exact bv_reloc_off baseL _ _ _ rfl,
          by simp only [hlt, hdb, ↓reduceIte, ht, SymState.toState_getReg, uwmSymLPickDec.res, RegFile.get, E.eval, BinOp.eval,
               hregLd .x11 (by decide), hu1_regs, hx11]; rfl,
          by simp only [hlt, ↓reduceIte]; rw [hregD .x14 (by decide), hregLd .x14 (by decide), hu1_regs, hx14],
          by simp only [hlt, ↓reduceIte]; rw [hregD .x25 (by decide), hregLd .x25 (by decide), hu1_regs, hx25],
          fun h => absurd hlt h,
          fun r hr => (hregD.mono (by decide) r hr).trans ((hregLd.mono (by decide) r hr).trans (hu1_regs r)),
          fun a => by rw [SymState.memEq_of_nil uwmMemLPickDec, hmemLd]⟩
      · have hu2pc : u2.pc = baseL + BitVec.ofNat 64 (4 * 57) := by
          simp only [hu2, SymState.toState_pc, uwmSymL2IsbLd.res, E.eval, BinOp.eval, CmpOp.eval,
            hu1_regs, hx6 (by omega), hx13, hx25, BitVec.add_zero, hu1_mem, Nat.add_sub_cancel,
            b, hdpSub, hmulEq, hult_eq, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off baseL _ _ _ rfl
        have hu2_28 : u2.getReg .x28 = BitVec.ofNat 64 cnt := by
          simp only [hu2, SymState.toState_getReg, uwmSymL2IsbLd.res, RegFile.get, E.eval, BinOp.eval,
            hu1_regs, hx6 (by omega), hx13, BitVec.add_zero, hu1_mem, Nat.add_sub_cancel, b, hdpSub, hmulEq]
        have hsubS : CodeAt image (baseL + BitVec.ofNat 64 (4 * 57)) uwmL2IsbSub := by
          simpa [uwmL2IsbSub] using CodeAt.sub hcode 57 2 (by decide)
        have hstS := symRun_reloc uwmSymL2IsbSub uwmIndepL2IsbSub hsubS u2 hu2pc
          (by simp [Result.obligs, uwmSymL2IsbSub.res, Oblig.all])
        set u3 := uwmSymL2IsbSub.res.st.toState u2 _ with hu3
        have hregS : RegsPreserved [.x25] u2 u3 := SymState.regsPreserved (by decide) u2 _
        have hmemS : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemL2IsbSub, hmemLd]
        obtain ⟨t, hstN, htpc, ht11, ht14, ht25, htPtr, hregT, hmemT⟩ :=
          doNext u3 (rkL - cnt)
            (by simp only [hu3, SymState.toState_pc, uwmSymL2IsbSub.res, E.eval]; exact bv_reloc_off baseL _ _ _ rfl)
            (fun h => by rw [hregS .x6 (by decide), hregLd .x6 (by decide), hu1_regs, hx6 h])
            (fun h => by rw [hregS .x7 (by decide), hregLd .x7 (by decide), hu1_regs, hx7 h])
            (by rw [hregS .x11 (by decide), hregLd .x11 (by decide), hu1_regs, hx11])
            (by rw [hregS .x14 (by decide), hregLd .x14 (by decide), hu1_regs, hx14])
            (by simp only [hu3, SymState.toState_getReg, uwmSymL2IsbSub.res, RegFile.get, E.eval, BinOp.eval,
                  hregLd .x25 (by decide), hu1_regs, hx25, hu2_28]; exact bv_ofNat_sub (by omega) hrk64)
            (fun r hr => (hregS.mono (by decide) r hr).trans ((hregLd.mono (by decide) r hr).trans (hu1_regs r))) hmemS
        refine ⟨t, 11, 14, by simp only [hlt, hdb, ↓reduceIte]; omega,
          Steps.of_eq (hst0.trans (hstChk.trans (hstLd.trans (hstS.trans hstN))))
            (by simp [uwmSymL2D0.res, uwmSymL2IsbChk.res, uwmSymL2IsbLd.res, uwmSymL2IsbSub.res])
            (by simp [uwmSymL2D0.res, uwmSymL2IsbChk.res, uwmSymL2IsbLd.res, uwmSymL2IsbSub.res]),
          by simpa only [hlt, ↓reduceIte] using htpc,
          by simpa only [hlt, ↓reduceIte] using ht11,
          by simpa only [hlt, ↓reduceIte] using ht14,
          by simpa only [hlt, ↓reduceIte] using ht25,
          fun _ hd1 => htPtr hd1, hregT, hmemT⟩
  · have hne_bv : (BitVec.ofNat 64 d == BitVec.ofNat 64 (w - 2)) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h; have h1 := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1; exact hdb h1
    have hu0pc : u0.pc = baseL + BitVec.ofNat 64 (4 * 44) := by
      simp only [hu0, SymState.toState_pc, uwmSymL2D0.res, E.eval, CmpOp.eval, hx14, hx22, hne_bv,
        Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off baseL _ _ _ rfl
    have hcntEq : cnt = dpCnt w b remK 2 (sCur - d) := by simp [cnt, hdb]
    have hsubChk : CodeAt image (baseL + BitVec.ofNat 64 (4 * 44)) uwmL2Chk := by
      simpa [uwmL2Chk] using CodeAt.sub hcode 44 1 (by decide)
    have hstChk := symRun_reloc uwmSymL2Chk uwmIndepL2Chk hsubChk u0 hu0pc
      (by simp [Result.obligs, uwmSymL2Chk.res, Oblig.all])
    set u1 := uwmSymL2Chk.res.st.toState u0 _ with hu1
    have hu1_regs : ∀ r, u1.getReg r = s.getReg r := fun r =>
      (SymState.regsPreserved (clob := []) (by decide) u0 _ r (by simp)).trans (hu0_regs r)
    have hu1_mem : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemL2Chk, hu0_mem]
    by_cases hlt2 : remK < 2
    · have hcnt0 : cnt = 0 := by
        rw [hcntEq, dpCnt_two_eq_mul_zero w b (by omega) remK (sCur - d)]
        have hkm : remK * (remK - 1) / 2 = 0 := by rcases (show remK = 0 ∨ remK = 1 by omega) with rfl | rfl <;> rfl
        rw [hkm, Nat.zero_mul, ite_self]
      have hnotLt : ¬ rkL < cnt := by omega
      have hultT : (BitVec.ofNat 64 remK).ult 2#64 = true := by
        rw [show (2#64 : Word) = BitVec.ofNat 64 2 from rfl, bv_ult_eq,
          bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide), decide_eq_true hlt2]
      have hu1pc : u1.pc = baseL + BitVec.ofNat 64 (4 * 49) := by
        simp only [hu1, SymState.toState_pc, uwmSymL2Chk.res, E.eval, CmpOp.eval, hu0_regs, hx13, hx31,
          hultT, ↓reduceIte]
        exact bv_reloc_off baseL _ _ _ rfl
      obtain ⟨t, hstN, htpc, ht11, ht14, ht25, htPtr, hregT, hmemT⟩ :=
        doNext u1 rkL hu1pc (fun h => by rw [hu1_regs, hx6 h]) (fun h => by omega)
          (by rw [hu1_regs, hx11]) (by rw [hu1_regs, hx14]) (by rw [hu1_regs, hx25])
          (fun r _ => hu1_regs r) hu1_mem
      refine ⟨t, 6, 6, by simp only [hnotLt, hdb, ↓reduceIte]; omega,
        Steps.of_eq (hst0.trans (hstChk.trans hstN))
          (by simp [uwmSymL2D0.res, uwmSymL2Chk.res]) (by simp [uwmSymL2D0.res, uwmSymL2Chk.res]),
        by simpa only [hnotLt, ↓reduceIte] using htpc,
        by simpa only [hnotLt, ↓reduceIte] using ht11,
        by simpa only [hnotLt, ↓reduceIte] using ht14,
        by simp only [hnotLt, ↓reduceIte, hcnt0, Nat.sub_zero]; exact ht25,
        fun _ hd1 => htPtr hd1, hregT, hmemT⟩
    · have hge2 : 2 ≤ remK := by omega
      have hultF : (BitVec.ofNat 64 remK).ult 2#64 = false := by
        rw [show (2#64 : Word) = BitVec.ofNat 64 2 from rfl, bv_ult_eq,
          bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide), decide_eq_false hlt2]
      have hu1pc : u1.pc = baseL + BitVec.ofNat 64 (4 * 45) := by
        simp only [hu1, SymState.toState_pc, uwmSymL2Chk.res, E.eval, CmpOp.eval, hu0_regs, hx13, hx31,
          hultF, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off baseL _ _ _ rfl
      have hcntLt : cnt < 2 ^ 64 := lt_trans (by rw [hcntEq]; exact dpCnt_two_lt_2p63 w remK (sCur - d) hw2 hw (by omega)) (by decide)
      have hlo_valid : 8 * (2 * b) ≤ 8192 * (remK - 2) + 512 + 8 * (sCur - d) := by
        by_cases h2 : remK = 2
        · have := hk2_lo h2; omega
        · omega
      have hsubLd : CodeAt image (baseL + BitVec.ofNat 64 (4 * 45)) uwmL2Ld := by
        simpa [uwmL2Ld] using CodeAt.sub hcode 45 3 (by decide)
      have hoblLd : uwmSymL2Ld.res.obligs u1 := by
        simp only [Result.obligs, uwmSymL2Ld.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu1_regs, hx7 hge2, BitVec.add_zero, and_true]
        exact dp0_valid htbl8 htblHi (by omega) (by omega) (by omega) hlo_valid
      have hstLd := symRun_reloc uwmSymL2Ld uwmIndepL2Ld hsubLd u1 hu1pc hoblLd
      set u2 := uwmSymL2Ld.res.st.toState u1 _ with hu2
      have hregLd : RegsPreserved [.x28] u1 u2 := SymState.regsPreserved (by decide) u1 _
      have hmemLd : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemL2Ld, hu1_mem]
      have hdpSub := dp0_getMem_sub2_any hdp hV (k := remK - 2) (sv := sCur - d) (d := 2 * b)
        (by omega) (by omega) (by omega) (fun h0 => hk2_lo (by omega))
      have hmulEq : (if 2 * b ≤ sCur - d then BitVec.ofNat 64 (dpCnt w b (remK - 2) 0 (sCur - d - 2 * b)) else 0#64) *
          BitVec.ofNat 64 (remK * (remK - 1) / 2) = BitVec.ofNat 64 cnt := by
        rw [hcntEq, dpCnt_two_eq_mul_zero w b (by omega) remK (sCur - d)]
        split_ifs
        · rw [bv_ofNat_mul, Nat.mul_comm]
        · simp
      have hult_eq : (BitVec.ofNat 64 rkL).ult (BitVec.ofNat 64 cnt) = decide (rkL < cnt) := by
        rw [bv_ult_eq, bv_ofNat_toNat_of_lt hrk64, bv_ofNat_toNat_of_lt hcntLt]
      by_cases hlt : rkL < cnt
      · refine ⟨u2, 5, 8, by simp only [hlt, hdb, ↓reduceIte]; omega,
          Steps.of_eq (hst0.trans (hstChk.trans hstLd))
            (by simp [uwmSymL2D0.res, uwmSymL2Chk.res, uwmSymL2Ld.res])
            (by simp [uwmSymL2D0.res, uwmSymL2Chk.res, uwmSymL2Ld.res]),
          by simp only [hlt, hu2, SymState.toState_pc, uwmSymL2Ld.res, E.eval, BinOp.eval, CmpOp.eval,
               hu1_regs, hx7 hge2, hx15 hge2, hx25, BitVec.add_zero, hu1_mem,
               b, hdpSub, hmulEq, hult_eq, decide_eq_true hlt, ↓reduceIte]
             exact bv_reloc_off baseL _ _ _ rfl,
          by simp only [hlt, hdb, ↓reduceIte]; rw [hregLd .x11 (by decide), hu1_regs, hx11],
          by simp only [hlt, ↓reduceIte]; rw [hregLd .x14 (by decide), hu1_regs, hx14],
          by simp only [hlt, ↓reduceIte]; rw [hregLd .x25 (by decide), hu1_regs, hx25],
          fun h => absurd hlt h,
          fun r hr => (hregLd.mono (by decide) r hr).trans (hu1_regs r), hmemLd⟩
      · have hu2pc : u2.pc = baseL + BitVec.ofNat 64 (4 * 48) := by
          simp only [hu2, SymState.toState_pc, uwmSymL2Ld.res, E.eval, BinOp.eval, CmpOp.eval,
            hu1_regs, hx7 hge2, hx15 hge2, hx25, BitVec.add_zero, hu1_mem,
            b, hdpSub, hmulEq, hult_eq, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off baseL _ _ _ rfl
        have hu2_28 : u2.getReg .x28 = BitVec.ofNat 64 cnt := by
          simp only [hu2, SymState.toState_getReg, uwmSymL2Ld.res, RegFile.get, E.eval, BinOp.eval,
            hu1_regs, hx7 hge2, hx15 hge2, BitVec.add_zero, hu1_mem, b, hdpSub, hmulEq]
        have hsubS : CodeAt image (baseL + BitVec.ofNat 64 (4 * 48)) uwmL2Sub := by
          simpa [uwmL2Sub] using CodeAt.sub hcode 48 5 (by decide)
        have hstS := symRun_reloc uwmSymL2Sub uwmIndepL2Sub hsubS u2 hu2pc
          (by simp [Result.obligs, uwmSymL2Sub.res, Oblig.all])
        set t := uwmSymL2Sub.res.st.toState u2 _ with ht
        have hregS : RegsPreserved [.x6, .x7, .x14, .x25] u2 t := SymState.regsPreserved (by decide) u2 _
        refine ⟨t, 10, 13, by simp only [hlt, hdb, ↓reduceIte]; omega,
          Steps.of_eq (hst0.trans (hstChk.trans (hstLd.trans hstS)))
            (by simp [uwmSymL2D0.res, uwmSymL2Chk.res, uwmSymL2Ld.res, uwmSymL2Sub.res])
            (by simp [uwmSymL2D0.res, uwmSymL2Chk.res, uwmSymL2Ld.res, uwmSymL2Sub.res]),
          by simp only [hlt, ↓reduceIte, ht, SymState.toState_pc, uwmSymL2Sub.res, E.eval]; exact bv_reloc_off baseL _ _ _ rfl,
          by simp only [hlt, ↓reduceIte]; rw [hregS .x11 (by decide), hregLd .x11 (by decide), hu1_regs, hx11],
          by simp only [hlt, ↓reduceIte, ht, SymState.toState_getReg, uwmSymL2Sub.res, RegFile.get, E.eval, BinOp.eval,
               hregLd .x14 (by decide), hu1_regs, hx14, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
          by simp only [hlt, ↓reduceIte, ht, SymState.toState_getReg, uwmSymL2Sub.res, RegFile.get, E.eval, BinOp.eval,
               hregLd .x25 (by decide), hu1_regs, hx25, hu2_28]; exact bv_ofNat_sub (by omega) hrk64,
          fun _ hd1 => ⟨
            fun _ => by
              simp only [ht, SymState.toState_getReg, uwmSymL2Sub.res, RegFile.get, E.eval, BinOp.eval,
                hregLd .x6 (by decide), hu1_regs, hx6 (by omega)]
              rw [BitVec.sub_add_comm, BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
                show 8192 * (remK - 1) + 512 + 8 * (sCur - d) - 8 = 8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1)) by omega],
            fun _ => by
              simp only [ht, SymState.toState_getReg, uwmSymL2Sub.res, RegFile.get, E.eval, BinOp.eval,
                hregLd .x7 (by decide), hu1_regs, hx7 hge2]
              rw [BitVec.sub_add_comm, BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
                show 8192 * (remK - 2) + 512 + 8 * (sCur - d) - 8 = 8192 * (remK - 2) + 512 + 8 * (sCur - (d + 1)) by omega]⟩,
          fun r hr => (hregS.mono (by decide) r hr).trans ((hregLd.mono (by decide) r hr).trans (hu1_regs r)),
          fun a => by rw [SymState.memEq_of_nil uwmMemL2Sub, hmemLd]⟩

private theorem uwm_L2_d_loop {image : Image} {baseL tblBase : Word}
    (hcode : CodeAt image baseL CODE_VF_uwm_L_c2)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {nh w V remK sCur : Nat}
    (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 66) (hV : V ≤ 560)
    (hremK : remK + 1 ≤ nh) (hsV : sCur ≤ V) :
    ∀ (span d rkL : Nat) (_hspan : d + span = w)
      (_hrk : rkL < dpExactSeg w (w - 2) remK 2 sCur d w) (s : MachineState),
      Dp0InMem s tblBase nh w V →
      s.pc = baseL + BitVec.ofNat 64 (4 * 43) →
      (1 ≤ remK → s.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (w - 2))) →
      (2 ≤ remK → s.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * (w - 2)))) →
      s.getReg .x11 = 2#64 →
      s.getReg .x13 = BitVec.ofNat 64 remK →
      s.getReg .x14 = BitVec.ofNat 64 d →
      (2 ≤ remK → s.getReg .x15 = BitVec.ofNat 64 (remK * (remK - 1) / 2)) →
      s.getReg .x22 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x25 = BitVec.ofNat 64 rkL →
      s.getReg .x31 = 2#64 →
      let res := unrankExactFind w (w - 2) remK 2 sCur rkL d
      let nc := if res.1 = w - 2 then 1 else 2
      ∃ t : MachineState, ∃ st cyc : Nat,
        st ≤ 10 * (res.1 - d) + (if d ≤ w - 2 then 1 else 0) + 5 ∧
        cyc ≤ 13 * (res.1 - d) + (if d ≤ w - 2 then 1 else 0) + 8 ∧
        Steps image s st cyc t ∧
        t.pc = baseL + BitVec.ofNat 64 (4 * 60) ∧
        d ≤ res.1 ∧ res.1 < w ∧ res.1 ≤ sCur ∧ res.2 < dpCnt w (w - 2) remK nc (sCur - res.1) ∧
        t.getReg .x11 = BitVec.ofNat 64 nc ∧
        t.getReg .x14 = BitVec.ofNat 64 res.1 ∧
        t.getReg .x25 = BitVec.ofNat 64 res.2 ∧
        RegsPreserved [.x6, .x7, .x11, .x14, .x25, .x28] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro span
  induction span with
  | zero =>
    intro d rkL hspan hrk _ _ _ _ _ _ _ _ _ _ _ _
    have hdw : d = w := by omega
    subst hdw; unfold dpExactSeg at hrk; simp at hrk
  | succ span ih =>
    intro d rkL hspan hrk s hdp hpc hx6 hx7 hx11 hx13 hx14 hx15 hx22 hx25 hx31
    have hdw : d < w := by omega
    have hseg := dpExactSeg_succ' w (w - 2) remK 2 sCur d w hdw
    have hds : d ≤ sCur := by
      by_contra h
      rw [hseg, if_neg h, Nat.zero_add, dpExactSeg_zero_above' _ _ _ _ _ _ _ (by omega)] at hrk; omega
    have hrk64 : rkL < 2 ^ 64 := by
      have h1 : dpExactSeg w (w - 2) remK 2 sCur d w ≤ dpCnt w (w - 2) (remK + 1) 2 sCur := by
        rw [← dpExactSeg_full']; unfold dpExactSeg
        exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico (Nat.zero_le d) le_rfl)
      have h2 := dpCnt_two_lt_2p63 w (remK + 1) sCur hw2 hw (by omega)
      omega
    have hk2_lo : remK = 2 → 2 * (w - 2) ≤ sCur - d + 64 := fun h2 => by
      subst h2; exact dpExactSeg_c2_k2_lo (w := w) (b := w - 2) (by omega) (by omega) (by omega)
    obtain ⟨u, st1, cyc1, hbd1, hst1, hupc, hu11, hu14, hu25, huPtr, hreg1, hmem1⟩ :=
      uwm_L2_d_step hcode htbl8 htblHi hnh hw2 hw hV hremK hsV hdw hds hrk64 hk2_lo s hdp
        hpc hx6 hx7 hx11 hx13 hx14 hx15 hx22 hx25 hx31
    set cnt := if d = w - 2 then dpCnt w (w - 2) remK 1 (sCur - d) else dpCnt w (w - 2) remK 2 (sCur - d)
    have hfind_unfold : unrankExactFind w (w - 2) remK 2 sCur rkL d =
        if rkL < cnt then (d, rkL) else unrankExactFind w (w - 2) remK 2 sCur (rkL - cnt) (d + 1) := by
      rw [unrankExactFind, if_pos hdw, if_pos hds]; simp [cnt]
    by_cases hlt : rkL < cnt
    · rw [if_pos hlt] at hbd1 hupc hu11 hu14 hu25 hfind_unfold
      have hr2 : rkL < dpCnt w (w - 2) remK (if d = w - 2 then 1 else 2) (sCur - d) := by
        by_cases hdb : d = w - 2 <;> simpa [cnt, hdb] using hlt
      refine ⟨u, st1, cyc1,
        by simp only [hfind_unfold]; split_ifs at hbd1 ⊢ <;> omega,
        by simp only [hfind_unfold]; split_ifs at hbd1 ⊢ <;> omega,
        hst1, hupc, by simp only [hfind_unfold]; omega, by simp only [hfind_unfold]; exact hdw,
        by simp only [hfind_unfold]; exact hds, by simpa only [hfind_unfold] using hr2,
        by simpa only [hfind_unfold] using hu11, by simpa only [hfind_unfold] using hu14,
        by simpa only [hfind_unfold] using hu25, hreg1, hmem1⟩
    · rw [if_neg hlt] at hbd1 hupc hu11 hu14 hu25 hfind_unfold
      have hrk' : rkL - cnt < dpExactSeg w (w - 2) remK 2 sCur (d + 1) w := by
        rw [hseg, if_pos hds] at hrk
        simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte, show (2 : Nat) - 1 = 1 by decide] at hrk; omega
      have hd1s : d + 1 ≤ sCur := by
        by_contra h
        rw [dpExactSeg_zero_above' _ _ _ _ _ _ _ (by omega)] at hrk'; omega
      obtain ⟨hu6, hu7⟩ := huPtr hlt hd1s
      have hdpU : Dp0InMem u tblBase nh w V := fun k hk =>
        ⟨fun j hj => by rw [hmem1]; exact (hdp k hk).1 j hj,
         fun sv hsv => by rw [hmem1]; exact (hdp k hk).2.1 sv hsv,
         fun sv hlo hhi => by rw [hmem1]; exact (hdp k hk).2.2 sv hlo hhi⟩
      obtain ⟨t, stT, cycT, hstT_le, hcycT_le, hstT, htpc, hres1_ge, hres1_lt, hres1_le, hres2,
              ht11, ht14, ht25, hregT, hmemT⟩ :=
        ih (d + 1) (rkL - cnt) (by omega) hrk' u hdpU hupc hu6 hu7 hu11
          (by rw [hreg1 .x13 (by decide), hx13]) hu14 (fun h => by rw [hreg1 .x15 (by decide), hx15 h])
          (by rw [hreg1 .x22 (by decide), hx22]) hu25 (by rw [hreg1 .x31 (by decide), hx31])
      refine ⟨t, st1 + stT, cyc1 + cycT,
        by simp only [hfind_unfold]; split_ifs at hbd1 hstT_le ⊢ <;> omega,
        by simp only [hfind_unfold]; split_ifs at hbd1 hcycT_le ⊢ <;> omega,
        hst1.trans hstT, htpc,
        by simp only [hfind_unfold]; omega, by simpa only [hfind_unfold] using hres1_lt,
        by simpa only [hfind_unfold] using hres1_le, by simpa only [hfind_unfold] using hres2,
        by simpa only [hfind_unfold] using ht11, by simpa only [hfind_unfold] using ht14,
        by simpa only [hfind_unfold] using ht25,
        hreg1.trans hregT (fun _ h => h) (fun _ h => h),
        fun a => by rw [hmemT, hmem1]⟩

/-! ### Single Outer Digit Dispatch (`[0..59]` → `[60]`) -/

private def uwmLDigitClob : List Reg :=
  [.x5, .x6, .x7, .x11, .x13, .x14, .x15, .x25, .x28, .x29, .x30, .x31]

private theorem uwm_L_digit_spec {image : Image} {baseL tblBase : Word}
    (hcode : CodeAt image baseL CODE_VF_uwm_L_c2)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {nh w V l0 rem i cCur sCur rkL : Nat}
    (hnh : nh ≤ 11) (hl0 : l0 ≤ nh) (hw2 : 2 ≤ w) (hw : w ≤ 66) (hV : V ≤ 560)
    (hi : i + rem + 1 = l0) (hc : cCur ≤ 2) (hsV : sCur ≤ V)
    (hrk : rkL < dpCnt w (w - 2) (rem + 1) cCur sCur)
    (s : MachineState) (hdp : Dp0InMem s tblBase nh w V)
    (hpc  : s.pc = baseL)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 sCur)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 cCur)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 i)
    (hx19 : s.getReg .x19 = tblBase)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 l0)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (w - 2))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 rkL) :
    let res := unrankExactFind w (w - 2) rem cCur sCur rkL 0
    let nc := if res.1 = w - 2 then cCur - 1 else cCur
    ∃ t : MachineState, ∃ st cyc : Nat,
      st  ≤ (if cCur = 0 then 7 * res.1 + 12 else if cCur = 1 then 10 * res.1 + 22 else 10 * res.1 + 26) ∧
      cyc ≤ (if cCur = 0 then 7 * res.1 + 12 else if cCur = 1 then 13 * res.1 + 25 else 13 * res.1 + 32) ∧
      Steps image s st cyc t ∧
      t.pc = baseL + BitVec.ofNat 64 (4 * 60) ∧
      res.1 < w ∧ res.1 ≤ sCur ∧ res.2 < dpCnt w (w - 2) rem nc (sCur - res.1) ∧
      t.getReg .x11 = BitVec.ofNat 64 nc ∧
      t.getReg .x14 = BitVec.ofNat 64 res.1 ∧
      t.getReg .x25 = BitVec.ofNat 64 res.2 ∧
      RegsPreserved uwmLDigitClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsubI : CodeAt image baseL uwmLInit := by simpa [uwmLInit, sliceCode] using CodeAt.sub hcode 0 9 (by decide)
  have hstI := symRun_reloc uwmSymLInit uwmIndepLInit hsubI s hpc
    (by simp [Result.obligs, uwmSymLInit.res, Oblig.all])
  set u1 := uwmSymLInit.res.st.toState s _ with hu1
  have hregI : RegsPreserved [.x5, .x6, .x13, .x14] s u1 := SymState.regsPreserved (by decide) s _
  have hmemI : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemLInit s _
  have hremEq : BitVec.ofNat 64 l0 - BitVec.ofNat 64 i + (18446744073709551615#64 : Word) = BitVec.ofNat 64 rem := by
    rw [bv_ofNat_sub (by omega) (by omega), show l0 - i = rem + 1 by omega,
      show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
      bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)]
    rfl
  have hsh13 : BitVec.ofNat 64 rem <<< 13 = BitVec.ofNat 64 (8192 * rem) := by
    rw [bv_shl_ofNat_eq rem 13 (by decide) (by omega), show rem * 2 ^ 13 = 8192 * rem by omega]
  have hsh3s : BitVec.ofNat 64 sCur <<< 3 = BitVec.ofNat 64 (8 * sCur) := by
    rw [bv_shl_ofNat_eq sCur 3 (by decide) (by omega), show sCur * 2 ^ 3 = 8 * sCur by omega]
  have hu1_13 : u1.getReg .x13 = BitVec.ofNat 64 rem := by
    simp only [hu1, SymState.toState_getReg, uwmSymLInit.res, RegFile.get, E.eval, BinOp.eval, hx12, hx20, hremEq]
  have hu1_5 : u1.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * rem + 512 + 8 * (sCur - 0)) := by
    simp only [hu1, SymState.toState_getReg, uwmSymLInit.res, RegFile.get, E.eval, BinOp.eval,
      hx10, hx12, hx19, hx20, hremEq, show (13#64 : Word).toNat % 64 = 13 from rfl,
      show (3#64 : Word).toNat % 64 = 3 from rfl, hsh13, hsh3s, Nat.sub_zero]
    rw [show (512#64 : Word) = BitVec.ofNat 64 512 from rfl, BitVec.add_assoc tblBase, bv_ofNat_add,
      BitVec.add_assoc tblBase, bv_ofNat_add]
  have hu1_14 : u1.getReg .x14 = 0#64 := by simp [hu1, uwmSymLInit.res, RegFile.get, E.eval]
  have hdp1 : Dp0InMem u1 tblBase nh w V := fun k hk =>
    ⟨fun j hj => by rw [hmemI]; exact (hdp k hk).1 j hj,
     fun sv hsv => by rw [hmemI]; exact (hdp k hk).2.1 sv hsv,
     fun sv hlo hhi => by rw [hmemI]; exact (hdp k hk).2.2 sv hlo hhi⟩
  have hrkSeg : rkL < dpExactSeg w (w - 2) rem cCur sCur 0 w := by rw [dpExactSeg_full']; exact hrk
  rcases (show cCur = 0 ∨ cCur = 1 ∨ cCur = 2 by omega) with rfl | rfl | rfl
  · -- `cCur = 0`
    have hu1pc : u1.pc = baseL + BitVec.ofNat 64 (4 * 9) := by
      simp only [hu1, SymState.toState_pc, uwmSymLInit.res, E.eval, CmpOp.eval, hx11,
        show BitVec.ofNat 64 0 = 0#64 from rfl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_eq baseL _ _ rfl
    obtain ⟨t, stD, cycD, hstD, hcycD, hstL, htpc, _, hdLt, hdLe, hres2, ht11, ht14, ht25, hregD, hmemD⟩ :=
      uwm_L0_d_loop hcode htbl8 htblHi hnh hw2 hw hV (by omega) hsV w 0 rkL (by omega) hrkSeg u1 hdp1
        hu1pc hu1_5 (by rw [hregI .x11 (by decide), hx11]) hu1_14
        (by rw [hregI .x22 (by decide), hx22]) (by rw [hregI .x25 (by decide), hx25])
    exact ⟨t, 9 + stD, 9 + cycD,
      by simp only [↓reduceIte, Nat.sub_zero] at hstD ⊢; omega,
      by simp only [↓reduceIte, Nat.sub_zero] at hcycD ⊢; omega,
      Steps.of_eq (hstI.trans hstL) (by simp [uwmSymLInit.res]) (by simp [uwmSymLInit.res]),
      htpc, hdLt, hdLe, by simpa only [Nat.zero_sub, ite_self] using hres2,
      by simpa only [Nat.zero_sub, ite_self] using ht11, ht14, ht25,
      (hregI.mono (by decide)).trans (hregD.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [hmemD, hmemI]⟩
  · -- `cCur = 1`
    have hu1pc : u1.pc = baseL + BitVec.ofNat 64 (4 * 16) := by
      simp only [hu1, SymState.toState_pc, uwmSymLInit.res, E.eval, CmpOp.eval, hx11,
        show (BitVec.ofNat 64 1 != 0#64) = true from rfl, ↓reduceIte]
      exact bv_reloc_eq baseL _ _ rfl
    have hsubCp : CodeAt image (baseL + BitVec.ofNat 64 (4 * 16)) uwmLCpos := by
      simpa [uwmLCpos] using CodeAt.sub hcode 16 6 (by decide)
    have hstCp := symRun_reloc uwmSymLCpos uwmIndepLCpos hsubCp u1 hu1pc
      (by simp [Result.obligs, uwmSymLCpos.res, Oblig.all])
    set u2 := uwmSymLCpos.res.st.toState u1 _ with hu2
    have hregCp : RegsPreserved [.x6, .x30, .x31] u1 u2 := SymState.regsPreserved (by decide) u1 _
    have hmemCp : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemLCpos, hmemI]
    have hsh3b : BitVec.ofNat 64 (w - 2) <<< 3 = BitVec.ofNat 64 (8 * (w - 2)) := by
      rw [bv_shl_ofNat_eq (w - 2) 3 (by decide) (by omega), show (w - 2) * 2 ^ 3 = 8 * (w - 2) by omega]
    have hu2_6 : 1 ≤ rem → u2.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (rem - 1) + 512 + 8 * (sCur - 0)) - BitVec.ofNat 64 (8 * (w - 2)) := fun hr1 => by
      simp only [hu2, SymState.toState_getReg, uwmSymLCpos.res, RegFile.get, E.eval, BinOp.eval,
        hu1_5, hregI .x22 (by decide), hx22, show (3#64 : Word).toNat % 64 = 3 from rfl, hsh3b, Nat.sub_zero]
      rw [show (8192#64 : Word) = BitVec.ofNat 64 8192 from rfl, bv_ofNat_add,
        add_sub_assoc, bv_ofNat_sub (by omega) (by omega),
        show 8192 * rem + 512 + 8 * sCur - (8 * (w - 2) + 8192) = 8192 * (rem - 1) + 512 + 8 * sCur - 8 * (w - 2) by omega,
        ← bv_ofNat_sub (by omega) (by omega), ← add_sub_assoc]
    have hu2pc : u2.pc = baseL + BitVec.ofNat 64 (4 * 22) := by
      simp only [hu2, SymState.toState_pc, uwmSymLCpos.res, E.eval, CmpOp.eval, hregI .x11 (by decide), hx11,
        show (BitVec.ofNat 64 1 != 1#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off baseL _ _ _ rfl
    have hsubC1 : CodeAt image (baseL + BitVec.ofNat 64 (4 * 22)) uwmLC1Init := by
      simpa [uwmLC1Init] using CodeAt.sub hcode 22 2 (by decide)
    have hstC1 := symRun_reloc uwmSymLC1Init uwmIndepLC1Init hsubC1 u2 hu2pc
      (by simp [Result.obligs, uwmSymLC1Init.res, Oblig.all])
    set u3 := uwmSymLC1Init.res.st.toState u2 _ with hu3
    have hregC1 : RegsPreserved [.x15] u2 u3 := SymState.regsPreserved (by decide) u2 _
    have hmemC1 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemLC1Init, hmemCp]
    have hu3pc : u3.pc = baseL + BitVec.ofNat 64 (4 * 24) := by
      simp only [hu3, SymState.toState_pc, uwmSymLC1Init.res, E.eval, CmpOp.eval]
      by_cases hc : ((u2.getReg .x13 != 0#64) = true) <;>
        simp only [hc, ↓reduceIte] <;> exact bv_reloc_off baseL _ _ _ (by decide)
    have hdp3 : Dp0InMem u3 tblBase nh w V := fun k hk =>
      ⟨fun j hj => by rw [hmemC1]; exact (hdp k hk).1 j hj,
       fun sv hsv => by rw [hmemC1]; exact (hdp k hk).2.1 sv hsv,
       fun sv hlo hhi => by rw [hmemC1]; exact (hdp k hk).2.2 sv hlo hhi⟩
    obtain ⟨t, stD, cycD, hstD, hcycD, hstL, htpc, _, hdLt, hdLe, hres2, ht11, ht14, ht25, hregD, hmemD⟩ :=
      uwm_L1_d_loop hcode htbl8 htblHi hnh hw2 hw hV (by omega) hsV w 0 rkL (by omega) hrkSeg u3 hdp3
        hu3pc (by rw [hregC1 .x5 (by decide), hregCp .x5 (by decide), hu1_5])
        (fun h => by rw [hregC1 .x6 (by decide), hu2_6 h])
        (by rw [hregC1 .x11 (by decide), hregCp .x11 (by decide), hregI .x11 (by decide), hx11])
        (by rw [hregC1 .x13 (by decide), hregCp .x13 (by decide), hu1_13])
        (by rw [hregC1 .x14 (by decide), hregCp .x14 (by decide), hu1_14])
        (by simp only [hu3, SymState.toState_getReg, uwmSymLC1Init.res, RegFile.get, E.eval, BinOp.eval,
              hregCp .x13 (by decide), hu1_13, BitVec.add_zero])
        (by rw [hregC1 .x22 (by decide), hregCp .x22 (by decide), hregI .x22 (by decide), hx22])
        (by rw [hregC1 .x25 (by decide), hregCp .x25 (by decide), hregI .x25 (by decide), hx25])
    exact ⟨t, 9 + 6 + 2 + stD, 9 + 6 + 2 + cycD,
      by simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_zero] at hstD ⊢; omega,
      by simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_zero] at hcycD ⊢; omega,
      Steps.of_eq (hstI.trans (hstCp.trans (hstC1.trans hstL)))
        (by simp [uwmSymLInit.res, uwmSymLCpos.res, uwmSymLC1Init.res]; omega)
        (by simp [uwmSymLInit.res, uwmSymLCpos.res, uwmSymLC1Init.res]; omega),
      htpc, hdLt, hdLe, by simpa only [Nat.sub_self] using hres2,
      by simpa only [Nat.sub_self] using ht11, ht14, ht25,
      (((hregI.mono (by decide)).trans (hregCp.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregC1.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans (hregD.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [hmemD, hmemC1]⟩
  · -- `cCur = 2`
    have hu1pc : u1.pc = baseL + BitVec.ofNat 64 (4 * 16) := by
      simp only [hu1, SymState.toState_pc, uwmSymLInit.res, E.eval, CmpOp.eval, hx11,
        show (BitVec.ofNat 64 2 != 0#64) = true from rfl, ↓reduceIte]
      exact bv_reloc_eq baseL _ _ rfl
    have hsubCp : CodeAt image (baseL + BitVec.ofNat 64 (4 * 16)) uwmLCpos := by
      simpa [uwmLCpos] using CodeAt.sub hcode 16 6 (by decide)
    have hstCp := symRun_reloc uwmSymLCpos uwmIndepLCpos hsubCp u1 hu1pc
      (by simp [Result.obligs, uwmSymLCpos.res, Oblig.all])
    set u2 := uwmSymLCpos.res.st.toState u1 _ with hu2
    have hregCp : RegsPreserved [.x6, .x30, .x31] u1 u2 := SymState.regsPreserved (by decide) u1 _
    have hmemCp : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemLCpos, hmemI]
    have hsh3b : BitVec.ofNat 64 (w - 2) <<< 3 = BitVec.ofNat 64 (8 * (w - 2)) := by
      rw [bv_shl_ofNat_eq (w - 2) 3 (by decide) (by omega), show (w - 2) * 2 ^ 3 = 8 * (w - 2) by omega]
    have hu2_30 : u2.getReg .x30 = BitVec.ofNat 64 (8192 + 8 * (w - 2)) := by
      simp only [hu2, SymState.toState_getReg, uwmSymLCpos.res, RegFile.get, E.eval, BinOp.eval,
        hregI .x22 (by decide), hx22, show (3#64 : Word).toNat % 64 = 3 from rfl, hsh3b]
      rw [show (8192#64 : Word) = BitVec.ofNat 64 8192 from rfl, bv_ofNat_add, Nat.add_comm]
    have hu2_6 : 1 ≤ rem → u2.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (rem - 1) + 512 + 8 * (sCur - 0)) - BitVec.ofNat 64 (8 * (w - 2)) := fun hr1 => by
      simp only [hu2, SymState.toState_getReg, uwmSymLCpos.res, RegFile.get, E.eval, BinOp.eval,
        hu1_5, hregI .x22 (by decide), hx22, show (3#64 : Word).toNat % 64 = 3 from rfl, hsh3b, Nat.sub_zero]
      rw [show (8192#64 : Word) = BitVec.ofNat 64 8192 from rfl, bv_ofNat_add,
        add_sub_assoc, bv_ofNat_sub (by omega) (by omega),
        show 8192 * rem + 512 + 8 * sCur - (8 * (w - 2) + 8192) = 8192 * (rem - 1) + 512 + 8 * sCur - 8 * (w - 2) by omega,
        ← bv_ofNat_sub (by omega) (by omega), ← add_sub_assoc]
    have hu2pc : u2.pc = baseL + BitVec.ofNat 64 (4 * 38) := by
      simp only [hu2, SymState.toState_pc, uwmSymLCpos.res, E.eval, CmpOp.eval, hregI .x11 (by decide), hx11,
        show (BitVec.ofNat 64 2 != 1#64) = true from rfl, ↓reduceIte]
      exact bv_reloc_off baseL _ _ _ rfl
    have hsubC2 : CodeAt image (baseL + BitVec.ofNat 64 (4 * 38)) uwmLC2Init := by
      simpa [uwmLC2Init] using CodeAt.sub hcode 38 5 (by decide)
    have hstC2 := symRun_reloc uwmSymLC2Init uwmIndepLC2Init hsubC2 u2 hu2pc
      (by simp [Result.obligs, uwmSymLC2Init.res, Oblig.all])
    set u3 := uwmSymLC2Init.res.st.toState u2 _ with hu3
    have hregC2 : RegsPreserved [.x7, .x15, .x31] u2 u3 := SymState.regsPreserved (by decide) u2 _
    have hmemC2 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemLC2Init, hmemCp]
    have hu3_7 : 2 ≤ rem → u3.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (rem - 2) + 512 + 8 * (sCur - 0)) - BitVec.ofNat 64 (8 * (2 * (w - 2))) := fun hr2 => by
      simp only [hu3, SymState.toState_getReg, uwmSymLC2Init.res, RegFile.get, E.eval, BinOp.eval,
        hu2_6 (by omega), hu2_30, Nat.sub_zero]
      rw [sub_sub, bv_ofNat_add, add_sub_assoc, add_sub_assoc,
        show 8 * (w - 2) + (8192 + 8 * (w - 2)) = 8192 + 8 * (2 * (w - 2)) by omega]
      have hsub1 : BitVec.ofNat 64 (8192 * (rem - 1) + 512 + 8 * sCur) - BitVec.ofNat 64 (8192 + 8 * (2 * (w - 2))) =
          BitVec.ofNat 64 (8192 * (rem - 2) + 512 + 8 * sCur) - BitVec.ofNat 64 (8 * (2 * (w - 2))) := by
        rw [show BitVec.ofNat 64 (8192 + 8 * (2 * (w - 2))) = BitVec.ofNat 64 8192 + BitVec.ofNat 64 (8 * (2 * (w - 2))) by rw [bv_ofNat_add],
          ← sub_sub, bv_ofNat_sub (by omega) (by omega),
          show 8192 * (rem - 1) + 512 + 8 * sCur - 8192 = 8192 * (rem - 2) + 512 + 8 * sCur by omega]
      rw [hsub1]
    have hu3_15 : 2 ≤ rem → u3.getReg .x15 = BitVec.ofNat 64 (rem * (rem - 1) / 2) := fun hr2 => by
      simp only [hu3, SymState.toState_getReg, uwmSymLC2Init.res, RegFile.get, E.eval, BinOp.eval,
        hregCp .x13 (by decide), hu1_13, show (1#64 : Word).toNat % 64 = 1 from rfl]
      rw [show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
        bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
        bv_ofNat_toNat_of_lt (by omega), bv_ofNat_mul, Nat.mul_comm (rem - 1) rem,
        bv_shr_ofNat_eq _ 1 (by have : rem * (rem - 1) ≤ 11 * 10 := Nat.mul_le_mul (by omega) (by omega); omega)]
      rfl
    have hdp3 : Dp0InMem u3 tblBase nh w V := fun k hk =>
      ⟨fun j hj => by rw [hmemC2]; exact (hdp k hk).1 j hj,
       fun sv hsv => by rw [hmemC2]; exact (hdp k hk).2.1 sv hsv,
       fun sv hlo hhi => by rw [hmemC2]; exact (hdp k hk).2.2 sv hlo hhi⟩
    obtain ⟨t, stD, cycD, hstD, hcycD, hstL, htpc, _, hdLt, hdLe, hres2, ht11, ht14, ht25, hregD, hmemD⟩ :=
      uwm_L2_d_loop hcode htbl8 htblHi hnh hw2 hw hV (by omega) hsV w 0 rkL (by omega) hrkSeg u3 hdp3
        (by simp only [hu3, SymState.toState_pc, uwmSymLC2Init.res, E.eval]; exact bv_reloc_off baseL _ _ _ rfl)
        (fun h => by rw [hregC2 .x6 (by decide), hu2_6 h])
        hu3_7
        (by rw [hregC2 .x11 (by decide), hregCp .x11 (by decide), hregI .x11 (by decide), hx11])
        (by rw [hregC2 .x13 (by decide), hregCp .x13 (by decide), hu1_13])
        (by rw [hregC2 .x14 (by decide), hregCp .x14 (by decide), hu1_14])
        hu3_15
        (by rw [hregC2 .x22 (by decide), hregCp .x22 (by decide), hregI .x22 (by decide), hx22])
        (by rw [hregC2 .x25 (by decide), hregCp .x25 (by decide), hregI .x25 (by decide), hx25])
        (by simp [hu3, uwmSymLC2Init.res, RegFile.get, E.eval])
    exact ⟨t, 9 + 6 + 5 + stD, 9 + 6 + 8 + cycD,
      by simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte, Nat.sub_zero] at hstD ⊢; split_ifs at hstD <;> omega,
      by simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte, Nat.sub_zero] at hcycD ⊢; split_ifs at hcycD <;> omega,
      Steps.of_eq (hstI.trans (hstCp.trans (hstC2.trans hstL)))
        (by simp [uwmSymLInit.res, uwmSymLCpos.res, uwmSymLC2Init.res]; omega)
        (by simp [uwmSymLInit.res, uwmSymLCpos.res, uwmSymLC2Init.res]; omega),
      htpc, hdLt, hdLe, by simpa only [show (2 : Nat) - 1 = 1 by decide] using hres2,
      by simpa only [show (2 : Nat) - 1 = 1 by decide] using ht11, ht14, ht25,
      (((hregI.mono (by decide)).trans (hregCp.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregC2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans (hregD.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [hmemD, hmemC2]⟩

/-! ### Left Half Outer Loop (`CODE_VF_uwm_L_c2`, `[0..66]`) -/

/-- Left half outer loop `uwm_L_c2` (`base + 0x1548#64`, 67 insns):
    stores `unrankExact` into `ADDR_WOTS_DIGS[i..l0-1]` and jumps back to `base + 4 * 170`. -/
theorem uwm_L_loop_spec {image : Image} {base tblBase : Word}
    (hcodeL : CodeAt image (base + 0x1548#64) CODE_VF_uwm_L_c2)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    (htblLo : 0x1320 ≤ tblBase.toNat)
    {nh w V l0 : Nat} (hnh : nh ≤ 11) (hl0 : l0 ≤ nh) (hw2 : 2 ≤ w) (hw : w ≤ 66) (hV : V ≤ 560) :
    ∀ (rem i cCur sCur rkL : Nat) (_hi : i + rem + 1 = l0) (_hc : cCur ≤ 2) (_hsV : sCur ≤ V)
      (_hrk : rkL < dpCnt w (w - 2) (rem + 1) cCur sCur) (s : MachineState),
      Dp0InMem s tblBase nh w V →
      s.pc = base + 0x1548#64 →
      s.getReg .x10 = BitVec.ofNat 64 sCur →
      s.getReg .x11 = BitVec.ofNat 64 cCur →
      s.getReg .x12 = BitVec.ofNat 64 i →
      s.getReg .x19 = tblBase →
      s.getReg .x20 = BitVec.ofNat 64 l0 →
      s.getReg .x22 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x25 = BitVec.ofNat 64 rkL →
      s.getReg .x27 = ADDR_WOTS_DIGS →
      let out := unrankExact w (w - 2) (rem + 1) cCur sCur rkL
      ∃ t : MachineState, ∃ st cyc : Nat,
        st  ≤ (if cCur = 0 then 7 * sCur + 18 * (rem + 1) + 1
               else if cCur = 1 then 10 * sCur + 28 * (rem + 1) + 1
               else 10 * sCur + 32 * (rem + 1) + 1) ∧
        cyc ≤ (if cCur = 0 then 7 * sCur + 18 * (rem + 1) + 1
               else if cCur = 1 then 13 * sCur + 31 * (rem + 1) + 1
               else 13 * sCur + 38 * (rem + 1) + 1) ∧
        Steps image s st cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 170) ∧
        (∀ j < rem + 1, t.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (i + j))) =
          BitVec.ofNat 64 (out.getD j 0)) ∧
        RegsPreserved uwmLClob s t ∧
        MemEqOutside [(0x1260 + 8 * i, 0x1260 + 8 * l0)] s t := by
  set baseL := base + 0x1548#64
  intro rem
  induction rem with
  | zero =>
    intro i cCur sCur rkL hi hc hsV hrk s hdp hpc hx10 hx11 hx12 hx19 hx20 hx22 hx25 hx27
    obtain ⟨u2, stD, cycD, hstD, hcycD, hstD_s, hu2pc, hdLt, hdLe, hres2, hu2_11, hu2_14, hu2_25, hregD, hmemD⟩ :=
      uwm_L_digit_spec (rem := 0) (i := i) hcodeL htbl8 htblHi hnh hl0 hw2 hw hV hi hc hsV hrk s hdp hpc
        hx10 hx11 hx12 hx19 hx20 hx22 hx25
    set res := unrankExactFind w (w - 2) 0 cCur sCur rkL 0
    have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 i := by rw [hregD .x12 (by decide), hx12]
    have hu2_20 : u2.getReg .x20 = BitVec.ofNat 64 l0 := by rw [hregD .x20 (by decide), hx20]
    have hu2_27 : u2.getReg .x27 = ADDR_WOTS_DIGS := by rw [hregD .x27 (by decide), hx27]
    have hi8 : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
      rw [bv_shl_ofNat_eq i 3 (by decide) (by omega), show i * 2 ^ 3 = 8 * i by omega]
    have haddr_toNat : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1260 + 8 * i := by
      rw [BitVec.toNat_add, show ADDR_WOTS_DIGS.toNat = 0x1260 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsubP : CodeAt image (baseL + BitVec.ofNat 64 (4 * 60)) uwmLPickKeep := by
      simpa [uwmLPickKeep] using CodeAt.sub hcodeL 60 6 (by decide)
    have hoblP : uwmSymLPickKeep.res.obligs u2 := by
      simp only [Result.obligs, uwmSymLPickKeep.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu2_12, hu2_27, show (3#64 : Word).toNat % 64 = 3 from rfl, hi8, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [haddr_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddr_toNat]; omega)
    have hstP := symRun_reloc uwmSymLPickKeep uwmIndepLPickKeep hsubP u2 hu2pc hoblP
    set u3 := uwmSymLPickKeep.res.st.toState u2 _ with hu3
    have hregP : RegsPreserved [.x10, .x12, .x29] u2 u3 := SymState.regsPreserved (by decide) u2 _
    have hultF : (BitVec.ofNat 64 i + 1#64).ult (BitVec.ofNat 64 l0) = false := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, show i + 1 = l0 by omega, BitVec.ult]; simp
    have hu3pc : u3.pc = baseL + BitVec.ofNat 64 (4 * 66) := by
      simp only [hu3, SymState.toState_pc, uwmSymLPickKeep.res, E.eval, BinOp.eval, CmpOp.eval,
        hu2_12, hu2_20, hultF, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off baseL _ _ _ rfl
    have hf_exit : fetch image u3 = some (.base (.JAL .x0 0x1fec58#21)) := by
      rw [CodeAt.fetch_at hcodeL 66 _ uwmL_exit_insn u3 hu3pc, decode_uwmL_exit]
    have hstE := steps_of_jal_x0 hf_exit
    set t := u3.setPC (u3.pc + signExtend21 0x1fec58#21) with ht
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * 170) := by
      change u3.pc + signExtend21 0x1fec58#21 = base + BitVec.ofNat 64 (4 * 170)
      rw [hu3pc]; dsimp only [baseL]
      rw [BitVec.add_assoc, BitVec.add_assoc,
        show (0x1548#64 : Word) + (BitVec.ofNat 64 (4 * 66) + signExtend21 0x1fec58#21) = BitVec.ofNat 64 (4 * 170) by decide]
    refine ⟨t, stD + 6 + 1, cycD + 6 + 1,
      by split_ifs at hstD ⊢ <;> omega,
      by split_ifs at hcycD ⊢ <;> omega,
      Steps.of_eq (hstD_s.trans (hstP.trans hstE))
        (by rw [show uwmSymLPickKeep.res.steps = 6 from rfl])
        (by rw [show uwmSymLPickKeep.res.cycles = 6 from rfl]),
      htpc,
      fun j hj => by
        have hj0 : j = 0 := by omega
        subst hj0; rw [Nat.add_zero]
        simp only [ht, MachineState.getMem_setPC, hu3, SymState.toState_getMem, uwmSymLPickKeep.res,
          memEval, Addr.eval, E.eval, BinOp.eval, hu2_12, hu2_14, hu2_27,
          show (3#64 : Word).toNat % 64 = 3 from rfl, hi8, BitVec.add_zero, ↓reduceIte]
        rfl,
      fun r hr => by rw [ht, MachineState.getReg_setPC]; exact (hregP.mono (by decide) r hr).trans (hregD.mono (by decide) r hr),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [ht, MachineState.getMem_setPC, hu3, SymState.toState_getMem, memEval_eq_of_ne u2 _ a (by
          intro kv hkv; simp only [uwmSymLPickKeep.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
          simp only [Addr.eval, E.eval, BinOp.eval, hu2_12, hu2_27, show (3#64 : Word).toNat % 64 = 3 from rfl,
            hi8, BitVec.add_zero, haddr_toNat] at h1; omega), hmemD]⟩
  | succ rem ih =>
    intro i cCur sCur rkL hi hc hsV hrk s hdp hpc hx10 hx11 hx12 hx19 hx20 hx22 hx25 hx27
    obtain ⟨u2, stD, cycD, hstD, hcycD, hstD_s, hu2pc, hdLt, hdLe, hres2, hu2_11, hu2_14, hu2_25, hregD, hmemD⟩ :=
      uwm_L_digit_spec (rem := rem + 1) (i := i) hcodeL htbl8 htblHi hnh hl0 hw2 hw hV hi hc hsV hrk s hdp hpc
        hx10 hx11 hx12 hx19 hx20 hx22 hx25
    set res := unrankExactFind w (w - 2) (rem + 1) cCur sCur rkL 0
    set nc := if res.1 = w - 2 then cCur - 1 else cCur
    have hu2_10 : u2.getReg .x10 = BitVec.ofNat 64 sCur := by rw [hregD .x10 (by decide), hx10]
    have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 i := by rw [hregD .x12 (by decide), hx12]
    have hu2_19 : u2.getReg .x19 = tblBase := by rw [hregD .x19 (by decide), hx19]
    have hu2_20 : u2.getReg .x20 = BitVec.ofNat 64 l0 := by rw [hregD .x20 (by decide), hx20]
    have hu2_22 : u2.getReg .x22 = BitVec.ofNat 64 (w - 2) := by rw [hregD .x22 (by decide), hx22]
    have hu2_27 : u2.getReg .x27 = ADDR_WOTS_DIGS := by rw [hregD .x27 (by decide), hx27]
    have hi8 : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
      rw [bv_shl_ofNat_eq i 3 (by decide) (by omega), show i * 2 ^ 3 = 8 * i by omega]
    have haddr_toNat : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1260 + 8 * i := by
      rw [BitVec.toNat_add, show ADDR_WOTS_DIGS.toNat = 0x1260 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsubP : CodeAt image (baseL + BitVec.ofNat 64 (4 * 60)) uwmLPickKeep := by
      simpa [uwmLPickKeep] using CodeAt.sub hcodeL 60 6 (by decide)
    have hoblP : uwmSymLPickKeep.res.obligs u2 := by
      simp only [Result.obligs, uwmSymLPickKeep.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu2_12, hu2_27, show (3#64 : Word).toNat % 64 = 3 from rfl, hi8, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [haddr_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddr_toNat]; omega)
    have hstP := symRun_reloc uwmSymLPickKeep uwmIndepLPickKeep hsubP u2 hu2pc hoblP
    set u3 := uwmSymLPickKeep.res.st.toState u2 _ with hu3
    have hregP : RegsPreserved [.x10, .x12, .x29] u2 u3 := SymState.regsPreserved (by decide) u2 _
    have hmemP : MemEqOutside [(0x1260 + 8 * i, 0x1260 + 8 * (i + 1))] s u3 := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu3, SymState.toState_getMem, memEval_eq_of_ne u2 _ a (by
        intro kv hkv; simp only [uwmSymLPickKeep.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hu2_12, hu2_27, show (3#64 : Word).toNat % 64 = 3 from rfl,
          hi8, BitVec.add_zero, haddr_toNat] at h1; omega), hmemD]
    have hdp3 : Dp0InMem u3 tblBase nh w V :=
      hdp.of_memEqOutside hmemP hV hnh htblHi (by intro r hr; simp at hr; subst hr; left; omega)
    have hultT : (BitVec.ofNat 64 i + 1#64).ult (BitVec.ofNat 64 l0) = true := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ult_eq,
        bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), decide_eq_true (by omega)]
    have hu3_slot : u3.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 res.1 := by
      simp only [hu3, SymState.toState_getMem, uwmSymLPickKeep.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hu2_12, hu2_14, hu2_27, show (3#64 : Word).toNat % 64 = 3 from rfl, hi8, BitVec.add_zero, ↓reduceIte]
    have hu3pc : u3.pc = base + 0x1548#64 := by
      simp only [hu3, SymState.toState_pc, uwmSymLPickKeep.res, E.eval, BinOp.eval, CmpOp.eval,
        hu2_12, hu2_20, hultT, ↓reduceIte]
      change _ = baseL
      conv_rhs => rw [← BitVec.add_zero baseL]
      exact bv_reloc_off baseL _ _ _ (by decide)
    have hnc_le : nc ≤ cCur := by dsimp only [nc]; split_ifs <;> omega
    obtain ⟨t, stT, cycT, hstT_le, hcycT_le, hstT, htpc, htMem, hregT, hmemT⟩ :=
      ih (i + 1) nc (sCur - res.1) res.2 (by omega) (by omega) (by omega) hres2 u3 hdp3 hu3pc
        (by simp only [hu3, SymState.toState_getReg, uwmSymLPickKeep.res, RegFile.get, E.eval, BinOp.eval,
              hu2_10, hu2_14]; exact bv_ofNat_sub hdLe (by omega))
        (by rw [hregP .x11 (by decide), hu2_11])
        (by simp only [hu3, SymState.toState_getReg, uwmSymLPickKeep.res, RegFile.get, E.eval, BinOp.eval,
              hu2_12, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add])
        (by rw [hregP .x19 (by decide), hu2_19]) (by rw [hregP .x20 (by decide), hu2_20])
        (by rw [hregP .x22 (by decide), hu2_22]) (by rw [hregP .x25 (by decide), hu2_25])
        (by rw [hregP .x27 (by decide), hu2_27])
    refine ⟨t, stD + 6 + stT, cycD + 6 + cycT,
      by split_ifs at hstD hstT_le ⊢ <;> omega,
      by split_ifs at hcycD hcycT_le ⊢ <;> omega,
      Steps.of_eq (hstD_s.trans (hstP.trans hstT))
        (by rw [show uwmSymLPickKeep.res.steps = 6 from rfl]; omega)
        (by rw [show uwmSymLPickKeep.res.cycles = 6 from rfl]; omega),
      htpc,
      fun j hj => by
        cases j with
        | zero =>
          rw [Nat.add_zero, hmemT _ (by intro r hr; simp at hr; subst hr; left; rw [haddr_toNat]; omega), hu3_slot]
          rfl
        | succ j' =>
          have h := htMem j' (by omega)
          rw [show i + (j' + 1) = i + 1 + j' by omega, h]; rfl,
      ((hregD.mono (by decide)).trans (hregP.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans hregT (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [hmemT a (by intro r hr; simp at hr; subst hr; omega),
          hmemP a (by intro r hr; simp at hr; subst hr; omega)]⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsLeft
