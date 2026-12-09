import ShrincsGolfCandidate.M167_2832.Machine.VfWotsMath
import ShrincsGolfCandidate.M167_2832.Machine.MemPreds

/-!
# `M167_2832` WOTS+C MitM Unranking: Right Half Loop (`VfUnrankWotsRight.lean`)

Proves `uwm_R_init_spec` (`[0..5]`) and `uwm_R_loop_spec` (`[6..78]`) of `CODE_VF_uwm_R_c2`
at `base + 0x1654#64` (79 insns): unranks `WotsCode.unrankAtMost w (w - 2) l1 maxC s1 rkR`
for `maxC ∈ {0, 1, 2}` and `w ≤ 66` into `ADDR_WOTS_DIGS[l0..l0+l1-1]`, returning to
`base + 4 * 213` with sharp cycle bounds:
- `maxC = 0`: `≤ 7 * s1 + 19 * l1 + 1`
- `maxC = 1`: `≤ 15 * s1 + 32 * l1 + 1`
- `maxC = 2`: `≤ 24 * s1 + 48 * l1 + 1`
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsRight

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

def uwmRClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x26, .x28, .x29, .x30, .x31]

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

private theorem t2_ult_tblBase_true {tblBase : Word} (htblLo : 0x10000 ≤ tblBase.toNat)
    {b sv : Nat} (hb64 : b ≤ 64) (hlt : 512 + 8 * sv < 8 * (2 * b)) :
    (tblBase + BitVec.ofNat 64 (8192 * 0 + 512 + 8 * sv) - BitVec.ofNat 64 (8 * (2 * b))).ult tblBase = true := by
  have h1 : tblBase + BitVec.ofNat 64 (8192 * 0 + 512 + 8 * sv) - BitVec.ofNat 64 (8 * (2 * b)) =
      tblBase - BitVec.ofNat 64 (8 * (2 * b) - (512 + 8 * sv)) := by
    rw [add_sub_assoc]
    have hsub : BitVec.ofNat 64 (8192 * 0 + 512 + 8 * sv) - BitVec.ofNat 64 (8 * (2 * b)) =
        -(BitVec.ofNat 64 (8 * (2 * b) - (512 + 8 * sv))) := by
      rw [eq_neg_iff_add_eq_zero, sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg,
        bv_ofNat_add, show 8192 * 0 + 512 + 8 * sv + (8 * (2 * b) - (512 + 8 * sv)) = 8 * (2 * b) by omega,
        sub_self]
    rw [hsub, ← sub_eq_add_neg]
  have hsubNat : tblBase - BitVec.ofNat 64 (8 * (2 * b) - (512 + 8 * sv)) =
      BitVec.ofNat 64 (tblBase.toNat - (8 * (2 * b) - (512 + 8 * sv))) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by have := tblBase.isLt; omega)]
    have := tblBase.isLt; omega
  rw [h1, hsubNat, bv_ult_eq, bv_ofNat_toNat_of_lt (by have := tblBase.isLt; omega), decide_eq_true (by omega)]

private theorem t2_ult_tblBase_false {tblBase : Word} (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {k sv b : Nat} (hk : k ≤ 11) (hsv : sv ≤ 560) (hb64 : b ≤ 64)
    (hle : 8 * (2 * b) ≤ 8192 * k + 512 + 8 * sv) :
    (tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * (2 * b))).ult tblBase = false := by
  rw [bv_ult_eq, dp0_addr_toNat htblHi hk hsv (by omega) hle, decide_eq_false (by omega)]

private theorem dpAtMostSeg_full' (w b k maxC s : Nat) (hmax : maxC ≤ 2) :
    dpAtMostSeg w b k maxC s 0 w = dpAtMost w b (k + 1) maxC s := by
  unfold dpAtMostSeg; rw [Nat.Ico_zero_eq_range, dpAtMost_succ w b k maxC s hmax]

private theorem dpAtMostSeg_succ' (w b k maxC s lo hi : Nat) (h : lo < hi) :
    dpAtMostSeg w b k maxC s lo hi =
      (if lo ≤ s then
        if lo = b then if maxC = 0 then 0 else dpAtMost w b k (maxC - 1) (s - lo)
        else dpAtMost w b k maxC (s - lo)
       else 0) + dpAtMostSeg w b k maxC s (lo + 1) hi := by
  unfold dpAtMostSeg; rw [Finset.sum_eq_sum_Ico_succ_bot h]

private theorem dpAtMostSeg_zero_above' (w b k maxC s lo hi : Nat) (h : s < lo) :
    dpAtMostSeg w b k maxC s lo hi = 0 := by
  unfold dpAtMostSeg; apply Finset.sum_eq_zero; intro d hd
  have := (Finset.mem_Ico.mp hd).1; simp [show ¬ d ≤ s by omega]

/-! ### Symbolic Blocks of `CODE_VF_uwm_R_c2` (79 insns) -/

private def uwmRMaxC0    : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 0  3
private def uwmRMaxC1    : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 3  3
private def uwmRMaxC2    : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 4  2
private def uwmRInit     : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 6  9
private def uwmR0D0      : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 15 1
private def uwmR0Ld      : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 16 2
private def uwmR0Sub     : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 18 4
private def uwmR0Next    : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 19 3
private def uwmRCpos     : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 22 6
private def uwmR1D0      : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 28 2
private def uwmR1Chk     : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 30 1
private def uwmR1Add     : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 31 3
private def uwmR1Cmp     : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 34 1
private def uwmR1Sub     : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 35 5
private def uwmR1Next    : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 36 4
private def uwmR1Isb     : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 40 1
private def uwmR1IsbSub  : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 41 2
private def uwmRC2Init   : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 43 5
private def uwmR2D0      : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 48 2
private def uwmR2C1      : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 50 4
private def uwmR2ChkK    : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 54 1
private def uwmR2ChkB    : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 55 1
private def uwmR2C2      : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 56 3
private def uwmR2Cmp     : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 59 1
private def uwmR2Sub     : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 60 6
private def uwmR2Next    : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 61 5
private def uwmR2K0      : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 66 1
private def uwmR2Isb     : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 67 1
private def uwmR2IsbSub  : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 68 2
private def uwmRPickDec  : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 70 1
private def uwmRPickKeep : List (BitVec 32) := sliceCode CODE_VF_uwm_R_c2 71 7

shrincs_block uwmSymRMaxC0    := symRun {} uwmRMaxC0    0x1000#64 6
shrincs_block uwmSymRMaxC1    := symRun {} uwmRMaxC1    0x1000#64 6
shrincs_block uwmSymRMaxC2    := symRun {} uwmRMaxC2    0x1000#64 4
shrincs_block uwmSymRInit     := symRun {} uwmRInit     0x1000#64 12
shrincs_block uwmSymR0D0      := symRun {} uwmR0D0      0x1000#64 4
shrincs_block uwmSymR0Ld      := symRun {} uwmR0Ld      0x1000#64 4
shrincs_block uwmSymR0Sub     := symRun {} uwmR0Sub     0x1000#64 6
shrincs_block uwmSymR0Next    := symRun {} uwmR0Next    0x1000#64 6
shrincs_block uwmSymRCpos     := symRun {} uwmRCpos     0x1000#64 10
shrincs_block uwmSymR1D0      := symRun {} uwmR1D0      0x1000#64 4
shrincs_block uwmSymR1Chk     := symRun {} uwmR1Chk     0x1000#64 4
shrincs_block uwmSymR1Add     := symRun {} uwmR1Add     0x1000#64 6
shrincs_block uwmSymR1Cmp     := symRun {} uwmR1Cmp     0x1000#64 4
shrincs_block uwmSymR1Sub     := symRun {} uwmR1Sub     0x1000#64 8
shrincs_block uwmSymR1Next    := symRun {} uwmR1Next    0x1000#64 6
shrincs_block uwmSymR1Isb     := symRun {} uwmR1Isb     0x1000#64 4
shrincs_block uwmSymR1IsbSub  := symRun {} uwmR1IsbSub  0x1000#64 4
shrincs_block uwmSymRC2Init   := symRun {} uwmRC2Init   0x1000#64 8
shrincs_block uwmSymR2D0      := symRun {} uwmR2D0      0x1000#64 4
shrincs_block uwmSymR2C1      := symRun {} uwmR2C1      0x1000#64 8
shrincs_block uwmSymR2ChkK    := symRun {} uwmR2ChkK    0x1000#64 4
shrincs_block uwmSymR2ChkB    := symRun {} uwmR2ChkB    0x1000#64 4
shrincs_block uwmSymR2C2      := symRun {} uwmR2C2      0x1000#64 6
shrincs_block uwmSymR2Cmp     := symRun {} uwmR2Cmp     0x1000#64 4
shrincs_block uwmSymR2Sub     := symRun {} uwmR2Sub     0x1000#64 8
shrincs_block uwmSymR2Next    := symRun {} uwmR2Next    0x1000#64 8
shrincs_block uwmSymR2K0      := symRun {} uwmR2K0      0x1000#64 4
shrincs_block uwmSymR2Isb     := symRun {} uwmR2Isb     0x1000#64 4
shrincs_block uwmSymR2IsbSub  := symRun {} uwmR2IsbSub  0x1000#64 4
shrincs_block uwmSymRPickDec  := symRun {} uwmRPickDec  0x1000#64 4
shrincs_block uwmSymRPickKeep := symRun {} uwmRPickKeep 0x1000#64 10

private theorem uwmIndepRMaxC0    : allPcIndep uwmRMaxC0    = true := rfl
private theorem uwmIndepRMaxC1    : allPcIndep uwmRMaxC1    = true := rfl
private theorem uwmIndepRMaxC2    : allPcIndep uwmRMaxC2    = true := rfl
private theorem uwmIndepRInit     : allPcIndep uwmRInit     = true := rfl
private theorem uwmIndepR0D0      : allPcIndep uwmR0D0      = true := rfl
private theorem uwmIndepR0Ld      : allPcIndep uwmR0Ld      = true := rfl
private theorem uwmIndepR0Sub     : allPcIndep uwmR0Sub     = true := rfl
private theorem uwmIndepR0Next    : allPcIndep uwmR0Next    = true := rfl
private theorem uwmIndepRCpos     : allPcIndep uwmRCpos     = true := rfl
private theorem uwmIndepR1D0      : allPcIndep uwmR1D0      = true := rfl
private theorem uwmIndepR1Chk     : allPcIndep uwmR1Chk     = true := rfl
private theorem uwmIndepR1Add     : allPcIndep uwmR1Add     = true := rfl
private theorem uwmIndepR1Cmp     : allPcIndep uwmR1Cmp     = true := rfl
private theorem uwmIndepR1Sub     : allPcIndep uwmR1Sub     = true := rfl
private theorem uwmIndepR1Next    : allPcIndep uwmR1Next    = true := rfl
private theorem uwmIndepR1Isb     : allPcIndep uwmR1Isb     = true := rfl
private theorem uwmIndepR1IsbSub  : allPcIndep uwmR1IsbSub  = true := rfl
private theorem uwmIndepRC2Init   : allPcIndep uwmRC2Init   = true := rfl
private theorem uwmIndepR2D0      : allPcIndep uwmR2D0      = true := rfl
private theorem uwmIndepR2C1      : allPcIndep uwmR2C1      = true := rfl
private theorem uwmIndepR2ChkK    : allPcIndep uwmR2ChkK    = true := rfl
private theorem uwmIndepR2ChkB    : allPcIndep uwmR2ChkB    = true := rfl
private theorem uwmIndepR2C2      : allPcIndep uwmR2C2      = true := rfl
private theorem uwmIndepR2Cmp     : allPcIndep uwmR2Cmp     = true := rfl
private theorem uwmIndepR2Sub     : allPcIndep uwmR2Sub     = true := rfl
private theorem uwmIndepR2Next    : allPcIndep uwmR2Next    = true := rfl
private theorem uwmIndepR2K0      : allPcIndep uwmR2K0      = true := rfl
private theorem uwmIndepR2Isb     : allPcIndep uwmR2Isb     = true := rfl
private theorem uwmIndepR2IsbSub  : allPcIndep uwmR2IsbSub  = true := rfl
private theorem uwmIndepRPickDec  : allPcIndep uwmRPickDec  = true := rfl
private theorem uwmIndepRPickKeep : allPcIndep uwmRPickKeep = true := rfl

private theorem uwmMemRMaxC0    : uwmSymRMaxC0.res.st.mem    = [] := rfl
private theorem uwmMemRMaxC1    : uwmSymRMaxC1.res.st.mem    = [] := rfl
private theorem uwmMemRMaxC2    : uwmSymRMaxC2.res.st.mem    = [] := rfl
private theorem uwmMemRInit     : uwmSymRInit.res.st.mem     = [] := rfl
private theorem uwmMemR0D0      : uwmSymR0D0.res.st.mem      = [] := rfl
private theorem uwmMemR0Ld      : uwmSymR0Ld.res.st.mem      = [] := rfl
private theorem uwmMemR0Sub     : uwmSymR0Sub.res.st.mem     = [] := rfl
private theorem uwmMemR0Next    : uwmSymR0Next.res.st.mem    = [] := rfl
private theorem uwmMemRCpos     : uwmSymRCpos.res.st.mem     = [] := rfl
private theorem uwmMemR1D0      : uwmSymR1D0.res.st.mem      = [] := rfl
private theorem uwmMemR1Chk     : uwmSymR1Chk.res.st.mem     = [] := rfl
private theorem uwmMemR1Add     : uwmSymR1Add.res.st.mem     = [] := rfl
private theorem uwmMemR1Cmp     : uwmSymR1Cmp.res.st.mem     = [] := rfl
private theorem uwmMemR1Sub     : uwmSymR1Sub.res.st.mem     = [] := rfl
private theorem uwmMemR1Next    : uwmSymR1Next.res.st.mem    = [] := rfl
private theorem uwmMemR1Isb     : uwmSymR1Isb.res.st.mem     = [] := rfl
private theorem uwmMemR1IsbSub  : uwmSymR1IsbSub.res.st.mem  = [] := rfl
private theorem uwmMemRC2Init   : uwmSymRC2Init.res.st.mem   = [] := rfl
private theorem uwmMemR2D0      : uwmSymR2D0.res.st.mem      = [] := rfl
private theorem uwmMemR2C1      : uwmSymR2C1.res.st.mem      = [] := rfl
private theorem uwmMemR2ChkK    : uwmSymR2ChkK.res.st.mem    = [] := rfl
private theorem uwmMemR2ChkB    : uwmSymR2ChkB.res.st.mem    = [] := rfl
private theorem uwmMemR2C2      : uwmSymR2C2.res.st.mem      = [] := rfl
private theorem uwmMemR2Cmp     : uwmSymR2Cmp.res.st.mem     = [] := rfl
private theorem uwmMemR2Sub     : uwmSymR2Sub.res.st.mem     = [] := rfl
private theorem uwmMemR2Next    : uwmSymR2Next.res.st.mem    = [] := rfl
private theorem uwmMemR2K0      : uwmSymR2K0.res.st.mem      = [] := rfl
private theorem uwmMemR2Isb     : uwmSymR2Isb.res.st.mem     = [] := rfl
private theorem uwmMemR2IsbSub  : uwmSymR2IsbSub.res.st.mem  = [] := rfl
private theorem uwmMemRPickDec  : uwmSymRPickDec.res.st.mem  = [] := rfl

private theorem uwmR_exit_insn : CODE_VF_uwm_R_c2[78]? = some (0xbc9fe06f#32) := by decide
private theorem decode_uwmR_exit : decodeInstruction (0xbc9fe06f#32) = some (.base (.JAL .x0 0x1febc8#21)) := rfl

/-! ### Right-Half Entry Init (`[0..5]`): sets `a1 = htC ly - c0`, `a2 = 0` -/

theorem uwm_R_init_spec {image : Image} {base : Word}
    (hcodeR : CodeAt image (base + 0x1654#64) CODE_VF_uwm_R_c2)
    (ly c0 : Nat) (hly : ly < 4) (hc0 : c0 ≤ htC ly)
    (s : MachineState)
    (hpc  : s.pc = base + 0x1654#64)
    (hx8  : s.getReg .x8  = BitVec.ofNat 64 (htL ly))
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 c0) :
    ∃ t : MachineState, ∃ st : Nat,
      st ≤ 6 ∧ Steps image s st st t ∧
      t.pc = base + 0x1654#64 + BitVec.ofNat 64 (4 * 6) ∧
      t.getReg .x11 = BitVec.ofNat 64 (htC ly - c0) ∧
      t.getReg .x12 = 0#64 ∧
      RegsPreserved [.x5, .x6, .x11, .x12] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  set baseR := base + 0x1654#64
  have hsub0 : CodeAt image baseR uwmRMaxC0 := by simpa [uwmRMaxC0, sliceCode] using CodeAt.sub hcodeR 0 3 (by decide)
  have hst0 := symRun_reloc uwmSymRMaxC0 uwmIndepRMaxC0 hsub0 s hpc
    (by simp [Result.obligs, uwmSymRMaxC0.res, Oblig.all])
  set u0 := uwmSymRMaxC0.res.st.toState s _ with hu0
  have hreg0 : RegsPreserved [.x5, .x6] s u0 := SymState.regsPreserved (by decide) s _
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemRMaxC0 s _
  by_cases hly2 : ly = 2
  · subst hly2
    have hL20 : htL 2 = 20 := rfl
    have hC1  : htC 2 = 1  := rfl
    have hu0pc : u0.pc = baseR + BitVec.ofNat 64 (4 * 4) := by
      simp only [hu0, SymState.toState_pc, uwmSymRMaxC0.res, E.eval, CmpOp.eval, hx8, hL20,
        show (BitVec.ofNat 64 20 != 22#64) = true from rfl, ↓reduceIte]
      exact bv_reloc_eq baseR _ _ rfl
    have hsub2 : CodeAt image (baseR + BitVec.ofNat 64 (4 * 4)) uwmRMaxC2 := by
      simpa [uwmRMaxC2] using CodeAt.sub hcodeR 4 2 (by decide)
    have hst2 := symRun_reloc uwmSymRMaxC2 uwmIndepRMaxC2 hsub2 u0 hu0pc
      (by simp [Result.obligs, uwmSymRMaxC2.res, Oblig.all])
    set t := uwmSymRMaxC2.res.st.toState u0 _ with ht
    have hreg2 : RegsPreserved [.x11, .x12] u0 t := SymState.regsPreserved (by decide) u0 _
    refine ⟨t, 5, by omega,
      Steps.of_eq (hst0.trans hst2) (by simp [uwmSymRMaxC0.res, uwmSymRMaxC2.res])
        (by simp [uwmSymRMaxC0.res, uwmSymRMaxC2.res]),
      by simp only [ht, SymState.toState_pc, uwmSymRMaxC2.res, E.eval]; exact bv_reloc_off baseR _ _ _ rfl,
      by simp only [ht, SymState.toState_getReg, uwmSymRMaxC2.res, RegFile.get, E.eval, BinOp.eval,
           hreg0 .x24 (by decide), hx24, show u0.getReg .x5 = 1#64 by simp [hu0, uwmSymRMaxC0.res, RegFile.get, E.eval]]
         rw [hC1, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_sub (by omega) (by decide)],
      by simp [ht, uwmSymRMaxC2.res, RegFile.get, E.eval],
      (hreg0.mono (by decide)).trans (hreg2.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [SymState.memEq_of_nil uwmMemRMaxC2, hmem0]⟩
  · have hL22 : htL ly = 22 := by rcases ly with _ | _ | _ | _ | k <;> simp [htL] at hly hly2 ⊢
    have hC2  : htC ly = 2  := by rcases ly with _ | _ | _ | _ | k <;> simp [htC] at hly hly2 ⊢
    have hu0pc : u0.pc = baseR + BitVec.ofNat 64 (4 * 3) := by
      simp only [hu0, SymState.toState_pc, uwmSymRMaxC0.res, E.eval, CmpOp.eval, hx8, hL22,
        show (BitVec.ofNat 64 22 != 22#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_eq baseR _ _ rfl
    have hsub1 : CodeAt image (baseR + BitVec.ofNat 64 (4 * 3)) uwmRMaxC1 := by
      simpa [uwmRMaxC1] using CodeAt.sub hcodeR 3 3 (by decide)
    have hst1 := symRun_reloc uwmSymRMaxC1 uwmIndepRMaxC1 hsub1 u0 hu0pc
      (by simp [Result.obligs, uwmSymRMaxC1.res, Oblig.all])
    set t := uwmSymRMaxC1.res.st.toState u0 _ with ht
    have hreg1 : RegsPreserved [.x5, .x11, .x12] u0 t := SymState.regsPreserved (by decide) u0 _
    refine ⟨t, 6, le_rfl,
      Steps.of_eq (hst0.trans hst1) (by simp [uwmSymRMaxC0.res, uwmSymRMaxC1.res])
        (by simp [uwmSymRMaxC0.res, uwmSymRMaxC1.res]),
      by simp only [ht, SymState.toState_pc, uwmSymRMaxC1.res, E.eval]; exact bv_reloc_off baseR _ _ _ rfl,
      by simp only [ht, SymState.toState_getReg, uwmSymRMaxC1.res, RegFile.get, E.eval, BinOp.eval,
           hreg0 .x24 (by decide), hx24]
         rw [hC2, show (2#64 : Word) = BitVec.ofNat 64 2 from rfl, bv_ofNat_sub (by omega) (by decide)],
      by simp [ht, uwmSymRMaxC1.res, RegFile.get, E.eval],
      (hreg0.mono (by decide)).trans (hreg1.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [SymState.memEq_of_nil uwmMemRMaxC1, hmem0]⟩

/-! ### Path `maxC = 0`: `uwm2_R0_d` (`[15..21]`) -/

private theorem uwm_R0_d_step {image : Image} {baseR tblBase : Word}
    (hcode : CodeAt image baseR CODE_VF_uwm_R_c2)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {nh w V remK sCur rkR d : Nat}
    (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 66) (hV : V ≤ 560)
    (hremK : remK + 1 ≤ nh) (hsV : sCur ≤ V) (hdw : d < w) (hds : d ≤ sCur)
    (hrk64 : rkR < 2 ^ 64) (s : MachineState) (hdp : Dp0InMem s tblBase nh w V)
    (hpc  : s.pc = baseR + BitVec.ofNat 64 (4 * 15))
    (hx5  : s.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d)))
    (hx11 : s.getReg .x11 = 0#64)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 d)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (w - 2))
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 rkR) :
    let b := w - 2
    let cnt := if d = b then 0 else dpAtMost w b remK 0 (sCur - d)
    ∃ t : MachineState, ∃ st cyc : Nat,
      (if rkR < cnt then st ≤ 3 ∧ cyc ≤ 3 else st ≤ 7 ∧ cyc ≤ 7) ∧
      Steps image s st cyc t ∧
      t.pc = baseR + BitVec.ofNat 64 (4 * (if rkR < cnt then 71 else 15)) ∧
      t.getReg .x11 = 0#64 ∧
      t.getReg .x14 = BitVec.ofNat 64 (if rkR < cnt then d else d + 1) ∧
      t.getReg .x26 = BitVec.ofNat 64 (if rkR < cnt then rkR else rkR - cnt) ∧
      (¬ rkR < cnt → d + 1 ≤ sCur →
        t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - (d + 1)))) ∧
      RegsPreserved [.x5, .x14, .x26, .x28] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro b cnt
  have hsub0 : CodeAt image (baseR + BitVec.ofNat 64 (4 * 15)) uwmR0D0 := by
    simpa [uwmR0D0] using CodeAt.sub hcode 15 1 (by decide)
  have hst0 := symRun_reloc uwmSymR0D0 uwmIndepR0D0 hsub0 s hpc
    (by simp [Result.obligs, uwmSymR0D0.res, Oblig.all])
  set u0 := uwmSymR0D0.res.st.toState s _ with hu0
  have hu0_regs : ∀ r, u0.getReg r = s.getReg r := fun r =>
    SymState.regsPreserved (clob := []) (by decide) s _ r (by simp)
  have hu0_mem : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemR0D0 s _
  by_cases hdb : d = b
  · have hcnt0 : cnt = 0 := by simp [cnt, hdb]
    have hnotLt : ¬ rkR < cnt := by omega
    have hu0pc : u0.pc = baseR + BitVec.ofNat 64 (4 * 19) := by
      simp only [hu0, SymState.toState_pc, uwmSymR0D0.res, E.eval, CmpOp.eval, hx14, hx22, b, hdb,
        beq_self_eq_true, ↓reduceIte]
      exact bv_reloc_off baseR _ _ _ rfl
    have hsubN : CodeAt image (baseR + BitVec.ofNat 64 (4 * 19)) uwmR0Next := by
      simpa [uwmR0Next] using CodeAt.sub hcode 19 3 (by decide)
    have hstN := symRun_reloc uwmSymR0Next uwmIndepR0Next hsubN u0 hu0pc
      (by simp [Result.obligs, uwmSymR0Next.res, Oblig.all])
    set t := uwmSymR0Next.res.st.toState u0 _ with ht
    have hregN : RegsPreserved [.x5, .x14] u0 t := SymState.regsPreserved (by decide) u0 _
    refine ⟨t, 4, 4, by simp only [hnotLt, ↓reduceIte]; omega,
      Steps.of_eq (hst0.trans hstN) (by simp [uwmSymR0D0.res, uwmSymR0Next.res])
        (by simp [uwmSymR0D0.res, uwmSymR0Next.res]),
      by simp only [hnotLt, ↓reduceIte, ht, SymState.toState_pc, uwmSymR0Next.res, E.eval]; exact bv_reloc_off baseR _ _ _ rfl,
      by rw [hregN .x11 (by decide), hu0_regs, hx11],
      by simp only [hnotLt, ↓reduceIte, ht, SymState.toState_getReg, uwmSymR0Next.res, RegFile.get, E.eval, BinOp.eval,
           hu0_regs, hx14, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
      by rw [if_neg hnotLt, hcnt0, Nat.sub_zero, hregN .x26 (by decide), hu0_regs, hx26],
      fun _ hd1 => by
        simp only [ht, SymState.toState_getReg, uwmSymR0Next.res, RegFile.get, E.eval, BinOp.eval, hu0_regs, hx5]
        rw [BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
          show 8192 * remK + 512 + 8 * (sCur - d) - 8 = 8192 * remK + 512 + 8 * (sCur - (d + 1)) by omega],
      fun r hr => (hregN.mono (by decide) r hr).trans (hu0_regs r),
      fun a => by rw [SymState.memEq_of_nil uwmMemR0Next, hu0_mem]⟩
  · have hne_bv : (BitVec.ofNat 64 d == BitVec.ofNat 64 (w - 2)) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h; have h1 := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1; exact hdb h1
    have hu0pc : u0.pc = baseR + BitVec.ofNat 64 (4 * 16) := by
      simp only [hu0, SymState.toState_pc, uwmSymR0D0.res, E.eval, CmpOp.eval, hx14, hx22, hne_bv,
        Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off baseR _ _ _ rfl
    have hcntEq : cnt = dpCnt w b remK 0 (sCur - d) := by simp [cnt, hdb, dpAtMost]
    have hcntLt : cnt < 2 ^ 64 := lt_trans (by rw [hcntEq]; exact dpCnt_zero_lt_2p63 w remK (sCur - d) hw2 hw (by omega)) (by decide)
    have hsubLd : CodeAt image (baseR + BitVec.ofNat 64 (4 * 16)) uwmR0Ld := by
      simpa [uwmR0Ld] using CodeAt.sub hcode 16 2 (by decide)
    have hoblLd : uwmSymR0Ld.res.obligs u0 := by
      simp only [Result.obligs, uwmSymR0Ld.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu0_regs, hx5, BitVec.add_zero, and_true]
      exact dp0_valid0 htbl8 htblHi (by omega) (by omega)
    have hstLd := symRun_reloc uwmSymR0Ld uwmIndepR0Ld hsubLd u0 hu0pc hoblLd
    set u1 := uwmSymR0Ld.res.st.toState u0 _ with hu1
    have hregLd : RegsPreserved [.x28] u0 u1 := SymState.regsPreserved (by decide) u0 _
    have hmemLd : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemR0Ld, hu0_mem]
    have hdpVal : s.getMem (tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d))) = BitVec.ofNat 64 cnt := by
      rw [hcntEq]; exact (hdp remK (by omega)).2.1 (sCur - d) (by omega)
    have hult_eq : (BitVec.ofNat 64 rkR).ult (BitVec.ofNat 64 cnt) = decide (rkR < cnt) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt hrk64, bv_ofNat_toNat_of_lt hcntLt]
    by_cases hlt : rkR < cnt
    · refine ⟨u1, 3, 3, by simp only [hlt, ↓reduceIte]; omega,
        Steps.of_eq (hst0.trans hstLd) (by simp [uwmSymR0D0.res, uwmSymR0Ld.res])
          (by simp [uwmSymR0D0.res, uwmSymR0Ld.res]),
        by simp only [hlt, hu1, SymState.toState_pc, uwmSymR0Ld.res, E.eval, BinOp.eval, CmpOp.eval,
             hu0_regs, hx5, hx26, BitVec.add_zero, hu0_mem, hdpVal, hult_eq, decide_eq_true hlt, ↓reduceIte]
           exact bv_reloc_off baseR _ _ _ rfl,
        by rw [hregLd .x11 (by decide), hu0_regs, hx11],
        by simp only [hlt, ↓reduceIte]; rw [hregLd .x14 (by decide), hu0_regs, hx14],
        by simp only [hlt, ↓reduceIte]; rw [hregLd .x26 (by decide), hu0_regs, hx26],
        fun h => absurd hlt h,
        fun r hr => (hregLd.mono (by decide) r hr).trans (hu0_regs r), hmemLd⟩
    · have hu1pc : u1.pc = baseR + BitVec.ofNat 64 (4 * 18) := by
        simp only [hu1, SymState.toState_pc, uwmSymR0Ld.res, E.eval, BinOp.eval, CmpOp.eval,
          hu0_regs, hx5, hx26, BitVec.add_zero, hu0_mem, hdpVal, hult_eq, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off baseR _ _ _ rfl
      have hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 cnt := by
        simp only [hu1, SymState.toState_getReg, uwmSymR0Ld.res, RegFile.get, E.eval, BinOp.eval,
          hu0_regs, hx5, BitVec.add_zero, hu0_mem, hdpVal]
      have hsubS : CodeAt image (baseR + BitVec.ofNat 64 (4 * 18)) uwmR0Sub := by
        simpa [uwmR0Sub] using CodeAt.sub hcode 18 4 (by decide)
      have hstS := symRun_reloc uwmSymR0Sub uwmIndepR0Sub hsubS u1 hu1pc
        (by simp [Result.obligs, uwmSymR0Sub.res, Oblig.all])
      set t := uwmSymR0Sub.res.st.toState u1 _ with ht
      have hregS : RegsPreserved [.x5, .x14, .x26] u1 t := SymState.regsPreserved (by decide) u1 _
      refine ⟨t, 7, 7, by simp only [hlt, ↓reduceIte]; omega,
        Steps.of_eq (hst0.trans (hstLd.trans hstS))
          (by simp [uwmSymR0D0.res, uwmSymR0Ld.res, uwmSymR0Sub.res])
          (by simp [uwmSymR0D0.res, uwmSymR0Ld.res, uwmSymR0Sub.res]),
        by simp only [hlt, ↓reduceIte, ht, SymState.toState_pc, uwmSymR0Sub.res, E.eval]; exact bv_reloc_off baseR _ _ _ rfl,
        by rw [hregS .x11 (by decide), hregLd .x11 (by decide), hu0_regs, hx11],
        by simp only [hlt, ↓reduceIte, ht, SymState.toState_getReg, uwmSymR0Sub.res, RegFile.get, E.eval, BinOp.eval,
             hregLd .x14 (by decide), hu0_regs, hx14, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
        by simp only [hlt, ↓reduceIte, ht, SymState.toState_getReg, uwmSymR0Sub.res, RegFile.get, E.eval, BinOp.eval,
             hregLd .x26 (by decide), hu0_regs, hx26, hu1_28]; exact bv_ofNat_sub (by omega) hrk64,
        fun _ hd1 => by
          simp only [ht, SymState.toState_getReg, uwmSymR0Sub.res, RegFile.get, E.eval, BinOp.eval,
            hregLd .x5 (by decide), hu0_regs, hx5]
          rw [BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
            show 8192 * remK + 512 + 8 * (sCur - d) - 8 = 8192 * remK + 512 + 8 * (sCur - (d + 1)) by omega],
        fun r hr => (hregS.mono (by decide) r hr).trans ((hregLd.mono (by decide) r hr).trans (hu0_regs r)),
        fun a => by rw [SymState.memEq_of_nil uwmMemR0Sub, hmemLd]⟩

private theorem uwm_R0_d_loop {image : Image} {baseR tblBase : Word}
    (hcode : CodeAt image baseR CODE_VF_uwm_R_c2)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {nh w V remK sCur : Nat}
    (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 66) (hV : V ≤ 560)
    (hremK : remK + 1 ≤ nh) (hsV : sCur ≤ V) :
    ∀ (span d rkR : Nat) (_hspan : d + span = w)
      (_hrk : rkR < dpAtMostSeg w (w - 2) remK 0 sCur d w) (s : MachineState),
      Dp0InMem s tblBase nh w V →
      s.pc = baseR + BitVec.ofNat 64 (4 * 15) →
      s.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d)) →
      s.getReg .x11 = 0#64 →
      s.getReg .x14 = BitVec.ofNat 64 d →
      s.getReg .x22 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x26 = BitVec.ofNat 64 rkR →
      let res := unrankAtMostFind w (w - 2) remK 0 sCur rkR d
      let nc := if res.1 = w - 2 then 0 else 0
      ∃ t : MachineState, ∃ st cyc : Nat,
        st ≤ 7 * (res.1 - d) + 3 ∧ cyc ≤ 7 * (res.1 - d) + 3 ∧
        Steps image s st cyc t ∧
        t.pc = baseR + BitVec.ofNat 64 (4 * 71) ∧
        d ≤ res.1 ∧ res.1 < w ∧ res.1 ≤ sCur ∧ res.2 < dpAtMost w (w - 2) remK nc (sCur - res.1) ∧
        t.getReg .x11 = BitVec.ofNat 64 nc ∧
        t.getReg .x14 = BitVec.ofNat 64 res.1 ∧
        t.getReg .x26 = BitVec.ofNat 64 res.2 ∧
        RegsPreserved [.x5, .x14, .x26, .x28] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro span
  induction span with
  | zero =>
    intro d rkR hspan hrk _ _ _ _ _ _ _ _
    have hdw : d = w := by omega
    subst hdw; unfold dpAtMostSeg at hrk; simp at hrk
  | succ span ih =>
    intro d rkR hspan hrk s hdp hpc hx5 hx11 hx14 hx22 hx26
    have hdw : d < w := by omega
    have hseg := dpAtMostSeg_succ' w (w - 2) remK 0 sCur d w hdw
    have hds : d ≤ sCur := by
      by_contra h
      rw [hseg, if_neg h, Nat.zero_add, dpAtMostSeg_zero_above' _ _ _ _ _ _ _ (by omega)] at hrk; omega
    have hrk64 : rkR < 2 ^ 64 := by
      have h1 : dpAtMostSeg w (w - 2) remK 0 sCur d w ≤ dpAtMost w (w - 2) (remK + 1) 0 sCur := by
        rw [← dpAtMostSeg_full' _ _ _ _ _ (by decide)]; unfold dpAtMostSeg
        exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico (Nat.zero_le d) le_rfl)
      have h2 := dpAtMost_lt_2p63 w (remK + 1) 0 sCur hw2 hw (by omega)
      omega
    obtain ⟨u, st1, cyc1, hbd1, hst1, hupc, hu11, hu14, hu26, huPtr, hreg1, hmem1⟩ :=
      uwm_R0_d_step hcode htbl8 htblHi hnh hw2 hw hV hremK hsV hdw hds hrk64 s hdp hpc hx5 hx11 hx14 hx22 hx26
    set cnt := if d = w - 2 then 0 else dpAtMost w (w - 2) remK 0 (sCur - d)
    have hfind_unfold : unrankAtMostFind w (w - 2) remK 0 sCur rkR d =
        if rkR < cnt then (d, rkR) else unrankAtMostFind w (w - 2) remK 0 sCur (rkR - cnt) (d + 1) := by
      rw [unrankAtMostFind, if_pos hdw, if_pos hds]; simp [cnt]
    by_cases hlt : rkR < cnt
    · rw [if_pos hlt] at hbd1 hupc hu14 hu26 hfind_unfold
      have hr2 : rkR < dpAtMost w (w - 2) remK 0 (sCur - d) := by
        by_cases hdb : d = w - 2
        · simp [cnt, hdb] at hlt
        · simpa [cnt, hdb] using hlt
      refine ⟨u, st1, cyc1, by simp only [hfind_unfold]; omega, by simp only [hfind_unfold]; omega,
        hst1, hupc, by simp only [hfind_unfold]; omega, by simp only [hfind_unfold]; exact hdw,
        by simp only [hfind_unfold]; exact hds, by simpa only [hfind_unfold, ite_self] using hr2,
        by simp only [ite_self]; exact hu11, by simpa only [hfind_unfold] using hu14,
        by simpa only [hfind_unfold] using hu26, hreg1, hmem1⟩
    · rw [if_neg hlt] at hbd1 hupc hu14 hu26 hfind_unfold
      have hrk' : rkR - cnt < dpAtMostSeg w (w - 2) remK 0 sCur (d + 1) w := by
        rw [hseg, if_pos hds] at hrk; simp only [↓reduceIte] at hrk; omega
      have hd1s : d + 1 ≤ sCur := by
        by_contra h
        rw [dpAtMostSeg_zero_above' _ _ _ _ _ _ _ (by omega)] at hrk'; omega
      have hu5 := huPtr hlt hd1s
      have hdpU : Dp0InMem u tblBase nh w V := fun k hk =>
        ⟨fun j hj => by rw [hmem1]; exact (hdp k hk).1 j hj,
         fun sv hsv => by rw [hmem1]; exact (hdp k hk).2.1 sv hsv,
         fun sv hlo hhi => by rw [hmem1]; exact (hdp k hk).2.2 sv hlo hhi⟩
      obtain ⟨t, stT, cycT, hstT_le, hcycT_le, hstT, htpc, hres1_ge, hres1_lt, hres1_le, hres2,
              ht11, ht14, ht26, hregT, hmemT⟩ :=
        ih (d + 1) (rkR - cnt) (by omega) hrk' u hdpU hupc hu5 hu11 hu14 (by rw [hreg1 .x22 (by decide), hx22]) hu26
      refine ⟨t, st1 + stT, cyc1 + cycT,
        by simp only [hfind_unfold]; omega, by simp only [hfind_unfold]; omega,
        hst1.trans hstT, htpc,
        by simp only [hfind_unfold]; omega, by simpa only [hfind_unfold] using hres1_lt,
        by simpa only [hfind_unfold] using hres1_le, by simpa only [hfind_unfold] using hres2,
        by simpa only [hfind_unfold] using ht11, by simpa only [hfind_unfold] using ht14,
        by simpa only [hfind_unfold] using ht26,
        hreg1.trans hregT (fun _ h => h) (fun _ h => h),
        fun a => by rw [hmemT, hmem1]⟩

/-! ### Path `maxC = 1`: `uwm2_R1_d` (`[28..42]` + `[70]`) -/

private theorem uwm_R1_d_step {image : Image} {baseR tblBase : Word}
    (hcode : CodeAt image baseR CODE_VF_uwm_R_c2)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {nh w V remK sCur rkR d : Nat}
    (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 66) (hV : V ≤ 560)
    (hremK : remK + 1 ≤ nh) (hsV : sCur ≤ V) (hdw : d < w) (hds : d ≤ sCur)
    (hrk64 : rkR < 2 ^ 64) (s : MachineState) (hdp : Dp0InMem s tblBase nh w V)
    (hpc  : s.pc = baseR + BitVec.ofNat 64 (4 * 28))
    (hx5  : s.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d)))
    (hx6  : 1 ≤ remK → s.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (w - 2)))
    (hx11 : s.getReg .x11 = 1#64)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 remK)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 d)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (w - 2))
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 rkR) :
    let b := w - 2
    let cnt := if d = b then dpAtMost w b remK 0 (sCur - d) else dpAtMost w b remK 1 (sCur - d)
    ∃ t : MachineState, ∃ st cyc : Nat,
      (if rkR < cnt then st ≤ 7 ∧ cyc ≤ 10 else st ≤ 12 ∧ cyc ≤ 15) ∧
      Steps image s st cyc t ∧
      t.pc = baseR + BitVec.ofNat 64 (4 * (if rkR < cnt then 71 else 28)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (if rkR < cnt then (if d = b then 0 else 1) else 1) ∧
      t.getReg .x14 = BitVec.ofNat 64 (if rkR < cnt then d else d + 1) ∧
      t.getReg .x26 = BitVec.ofNat 64 (if rkR < cnt then rkR else rkR - cnt) ∧
      (¬ rkR < cnt → d + 1 ≤ sCur →
        t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - (d + 1))) ∧
        (1 ≤ remK → t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * b))) ∧
      RegsPreserved [.x5, .x6, .x11, .x14, .x26, .x28, .x29] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro b cnt
  have hsub0 : CodeAt image (baseR + BitVec.ofNat 64 (4 * 28)) uwmR1D0 := by
    simpa [uwmR1D0] using CodeAt.sub hcode 28 2 (by decide)
  have hobl0 : uwmSymR1D0.res.obligs s := by
    simp only [Result.obligs, uwmSymR1D0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hx5, BitVec.add_zero, and_true]
    exact dp0_valid0 htbl8 htblHi (by omega) (by omega)
  have hst0 := symRun_reloc uwmSymR1D0 uwmIndepR1D0 hsub0 s hpc hobl0
  set u0 := uwmSymR1D0.res.st.toState s _ with hu0
  have hreg0 : RegsPreserved [.x28] s u0 := SymState.regsPreserved (by decide) s _
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemR1D0 s _
  have hu0_28 : u0.getReg .x28 = BitVec.ofNat 64 (dpCnt w b remK 0 (sCur - d)) := by
    simp only [hu0, SymState.toState_getReg, uwmSymR1D0.res, RegFile.get, E.eval, BinOp.eval, hx5, BitVec.add_zero]
    exact (hdp remK (by omega)).2.1 (sCur - d) (by omega)
  by_cases hdb : d = b
  · have hcntEq : cnt = dpCnt w b remK 0 (sCur - d) := by simp [cnt, hdb, dpAtMost]
    have hcntLt : cnt < 2 ^ 64 := lt_trans (by rw [hcntEq]; exact dpCnt_zero_lt_2p63 w remK (sCur - d) hw2 hw (by omega)) (by decide)
    have hu0pc : u0.pc = baseR + BitVec.ofNat 64 (4 * 40) := by
      simp only [hu0, SymState.toState_pc, uwmSymR1D0.res, E.eval, CmpOp.eval, hx14, hx22, b, hdb,
        beq_self_eq_true, ↓reduceIte]
      exact bv_reloc_off baseR _ _ _ rfl
    have hsubB : CodeAt image (baseR + BitVec.ofNat 64 (4 * 40)) uwmR1Isb := by
      simpa [uwmR1Isb] using CodeAt.sub hcode 40 1 (by decide)
    have hstB := symRun_reloc uwmSymR1Isb uwmIndepR1Isb hsubB u0 hu0pc
      (by simp [Result.obligs, uwmSymR1Isb.res, Oblig.all])
    set u1 := uwmSymR1Isb.res.st.toState u0 _ with hu1
    have hu1_regs : ∀ r, u1.getReg r = u0.getReg r := fun r =>
      SymState.regsPreserved (clob := []) (by decide) u0 _ r (by simp)
    have hmem1 : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemR1Isb, hmem0]
    have hult_eq : (BitVec.ofNat 64 rkR).ult (BitVec.ofNat 64 cnt) = decide (rkR < cnt) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt hrk64, bv_ofNat_toNat_of_lt hcntLt]
    by_cases hlt : rkR < cnt
    · have hu1pc : u1.pc = baseR + BitVec.ofNat 64 (4 * 70) := by
        simp only [hu1, SymState.toState_pc, uwmSymR1Isb.res, E.eval, CmpOp.eval,
          hreg0 .x26 (by decide), hx26, hu0_28, ← hcntEq, hult_eq, decide_eq_true hlt, ↓reduceIte]
        exact bv_reloc_off baseR _ _ _ rfl
      have hsubD : CodeAt image (baseR + BitVec.ofNat 64 (4 * 70)) uwmRPickDec := by
        simpa [uwmRPickDec] using CodeAt.sub hcode 70 1 (by decide)
      have hstD := symRun_reloc uwmSymRPickDec uwmIndepRPickDec hsubD u1 hu1pc
        (by simp [Result.obligs, uwmSymRPickDec.res, Oblig.all])
      set t := uwmSymRPickDec.res.st.toState u1 _ with ht
      have hregD : RegsPreserved [.x11] u1 t := SymState.regsPreserved (by decide) u1 _
      refine ⟨t, 4, 4, by simp only [hlt, ↓reduceIte]; omega,
        Steps.of_eq (hst0.trans (hstB.trans hstD))
          (by simp [uwmSymR1D0.res, uwmSymR1Isb.res, uwmSymRPickDec.res])
          (by simp [uwmSymR1D0.res, uwmSymR1Isb.res, uwmSymRPickDec.res]),
        by simp only [hlt, ↓reduceIte, ht, SymState.toState_pc, uwmSymRPickDec.res, E.eval]; exact bv_reloc_off baseR _ _ _ rfl,
        by simp only [hlt, hdb, ↓reduceIte, ht, SymState.toState_getReg, uwmSymRPickDec.res, RegFile.get, E.eval, BinOp.eval,
             hu1_regs, hreg0 .x11 (by decide), hx11]; rfl,
        by simp only [hlt, ↓reduceIte]; rw [hregD .x14 (by decide), hu1_regs, hreg0 .x14 (by decide), hx14],
        by simp only [hlt, ↓reduceIte]; rw [hregD .x26 (by decide), hu1_regs, hreg0 .x26 (by decide), hx26],
        fun h => absurd hlt h,
        fun r hr => (hregD.mono (by decide) r hr).trans ((hu1_regs r).trans (hreg0.mono (by decide) r hr)),
        fun a => by rw [SymState.memEq_of_nil uwmMemRPickDec, hmem1]⟩
    · have hu1pc : u1.pc = baseR + BitVec.ofNat 64 (4 * 41) := by
        simp only [hu1, SymState.toState_pc, uwmSymR1Isb.res, E.eval, CmpOp.eval,
          hreg0 .x26 (by decide), hx26, hu0_28, ← hcntEq, hult_eq, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off baseR _ _ _ rfl
      have hsubS : CodeAt image (baseR + BitVec.ofNat 64 (4 * 41)) uwmR1IsbSub := by
        simpa [uwmR1IsbSub] using CodeAt.sub hcode 41 2 (by decide)
      have hstS := symRun_reloc uwmSymR1IsbSub uwmIndepR1IsbSub hsubS u1 hu1pc
        (by simp [Result.obligs, uwmSymR1IsbSub.res, Oblig.all])
      set u2 := uwmSymR1IsbSub.res.st.toState u1 _ with hu2
      have hregS : RegsPreserved [.x26] u1 u2 := SymState.regsPreserved (by decide) u1 _
      have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemR1IsbSub, hmem1]
      have hu2pc : u2.pc = baseR + BitVec.ofNat 64 (4 * 36) := by
        simp only [hu2, SymState.toState_pc, uwmSymR1IsbSub.res, E.eval]; exact bv_reloc_off baseR _ _ _ rfl
      have hsubN : CodeAt image (baseR + BitVec.ofNat 64 (4 * 36)) uwmR1Next := by
        simpa [uwmR1Next] using CodeAt.sub hcode 36 4 (by decide)
      have hstN := symRun_reloc uwmSymR1Next uwmIndepR1Next hsubN u2 hu2pc
        (by simp [Result.obligs, uwmSymR1Next.res, Oblig.all])
      set t := uwmSymR1Next.res.st.toState u2 _ with ht
      have hregN : RegsPreserved [.x5, .x6, .x14] u2 t := SymState.regsPreserved (by decide) u2 _
      refine ⟨t, 9, 9, by simp only [hlt, ↓reduceIte]; omega,
        Steps.of_eq (hst0.trans (hstB.trans (hstS.trans hstN)))
          (by simp [uwmSymR1D0.res, uwmSymR1Isb.res, uwmSymR1IsbSub.res, uwmSymR1Next.res])
          (by simp [uwmSymR1D0.res, uwmSymR1Isb.res, uwmSymR1IsbSub.res, uwmSymR1Next.res]),
        by simp only [hlt, ↓reduceIte, ht, SymState.toState_pc, uwmSymR1Next.res, E.eval]; exact bv_reloc_off baseR _ _ _ rfl,
        by simp only [hlt, ↓reduceIte]; rw [hregN .x11 (by decide), hregS .x11 (by decide), hu1_regs, hreg0 .x11 (by decide), hx11],
        by simp only [hlt, ↓reduceIte, ht, SymState.toState_getReg, uwmSymR1Next.res, RegFile.get, E.eval, BinOp.eval,
             hregS .x14 (by decide), hu1_regs, hreg0 .x14 (by decide), hx14, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
        by simp only [hlt, ↓reduceIte]; rw [hregN .x26 (by decide)]
           simp only [hu2, SymState.toState_getReg, uwmSymR1IsbSub.res, RegFile.get, E.eval, BinOp.eval,
             hu1_regs, hreg0 .x26 (by decide), hx26, hu0_28, ← hcntEq]; exact bv_ofNat_sub (by omega) hrk64,
        fun _ hd1 => ⟨
          by simp only [ht, SymState.toState_getReg, uwmSymR1Next.res, RegFile.get, E.eval, BinOp.eval,
               hregS .x5 (by decide), hu1_regs, hreg0 .x5 (by decide), hx5]
             rw [BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
               show 8192 * remK + 512 + 8 * (sCur - d) - 8 = 8192 * remK + 512 + 8 * (sCur - (d + 1)) by omega],
          fun hr1 => by
             simp only [ht, SymState.toState_getReg, uwmSymR1Next.res, RegFile.get, E.eval, BinOp.eval,
               hregS .x6 (by decide), hu1_regs, hreg0 .x6 (by decide), hx6 hr1]
             rw [BitVec.sub_add_comm, BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
               show 8192 * (remK - 1) + 512 + 8 * (sCur - d) - 8 = 8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1)) by omega]⟩,
        fun r hr => (hregN.mono (by decide) r hr).trans ((hregS.mono (by decide) r hr).trans ((hu1_regs r).trans (hreg0.mono (by decide) r hr))),
        fun a => by rw [SymState.memEq_of_nil uwmMemR1Next, hmem2]⟩
  · have hne_bv : (BitVec.ofNat 64 d == BitVec.ofNat 64 (w - 2)) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h; have h1 := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1; exact hdb h1
    have hu0pc : u0.pc = baseR + BitVec.ofNat 64 (4 * 30) := by
      simp only [hu0, SymState.toState_pc, uwmSymR1D0.res, E.eval, CmpOp.eval, hx14, hx22, hne_bv,
        Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off baseR _ _ _ rfl
    have hcntEq : cnt = dpAtMost w b remK 1 (sCur - d) := by simp [cnt, hdb]
    have hcntLt : cnt < 2 ^ 64 := lt_trans (by rw [hcntEq]; exact dpAtMost_lt_2p63 w remK 1 (sCur - d) hw2 hw (by omega)) (by decide)
    have doCmp : ∀ (u : MachineState) (stP cycP : Nat),
        stP ≤ 6 → cycP ≤ 9 → Steps image s stP cycP u →
        u.pc = baseR + BitVec.ofNat 64 (4 * 34) →
        u.getReg .x28 = BitVec.ofNat 64 cnt →
        u.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d)) →
        (1 ≤ remK → u.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * b)) →
        u.getReg .x11 = 1#64 → u.getReg .x14 = BitVec.ofNat 64 d → u.getReg .x26 = BitVec.ofNat 64 rkR →
        RegsPreserved [.x5, .x6, .x11, .x14, .x26, .x28, .x29] s u → (∀ a, u.getMem a = s.getMem a) →
        ∃ t : MachineState, ∃ st cyc : Nat,
          (if rkR < cnt then st ≤ 7 ∧ cyc ≤ 10 else st ≤ 12 ∧ cyc ≤ 15) ∧
          Steps image s st cyc t ∧
          t.pc = baseR + BitVec.ofNat 64 (4 * (if rkR < cnt then 71 else 28)) ∧
          t.getReg .x11 = BitVec.ofNat 64 (if rkR < cnt then (if d = b then 0 else 1) else 1) ∧
          t.getReg .x14 = BitVec.ofNat 64 (if rkR < cnt then d else d + 1) ∧
          t.getReg .x26 = BitVec.ofNat 64 (if rkR < cnt then rkR else rkR - cnt) ∧
          (¬ rkR < cnt → d + 1 ≤ sCur →
            t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - (d + 1))) ∧
            (1 ≤ remK → t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * b))) ∧
          RegsPreserved [.x5, .x6, .x11, .x14, .x26, .x28, .x29] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
      intro u stP cycP hstP hcycP hstepsP hupc hu28 hu5 hu6 hu11 hu14 hu26 hregU hmemU
      have hsubC : CodeAt image (baseR + BitVec.ofNat 64 (4 * 34)) uwmR1Cmp := by
        simpa [uwmR1Cmp] using CodeAt.sub hcode 34 1 (by decide)
      have hstC := symRun_reloc uwmSymR1Cmp uwmIndepR1Cmp hsubC u hupc
        (by simp [Result.obligs, uwmSymR1Cmp.res, Oblig.all])
      set v := uwmSymR1Cmp.res.st.toState u _ with hv
      have hv_regs : ∀ r, v.getReg r = u.getReg r := fun r =>
        SymState.regsPreserved (clob := []) (by decide) u _ r (by simp)
      have hv_mem : ∀ a, v.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemR1Cmp, hmemU]
      have hregV : RegsPreserved [.x5, .x6, .x11, .x14, .x26, .x28, .x29] s v := fun r hr => (hv_regs r).trans (hregU r hr)
      have hult_eq : (BitVec.ofNat 64 rkR).ult (BitVec.ofNat 64 cnt) = decide (rkR < cnt) := by
        rw [bv_ult_eq, bv_ofNat_toNat_of_lt hrk64, bv_ofNat_toNat_of_lt hcntLt]
      by_cases hlt : rkR < cnt
      · refine ⟨v, stP + 1, cycP + 1, by simp only [hlt, ↓reduceIte]; omega,
          Steps.of_eq (hstepsP.trans hstC) (by simp [uwmSymR1Cmp.res]) (by simp [uwmSymR1Cmp.res]),
          by simp only [hlt, hv, SymState.toState_pc, uwmSymR1Cmp.res, E.eval, CmpOp.eval,
               hu26, hu28, hult_eq, decide_eq_true hlt, ↓reduceIte]; exact bv_reloc_off baseR _ _ _ rfl,
          by simp only [hlt, hdb, ↓reduceIte]; rw [hv_regs, hu11],
          by simp only [hlt, ↓reduceIte]; rw [hv_regs, hu14],
          by simp only [hlt, ↓reduceIte]; rw [hv_regs, hu26],
          fun h => absurd hlt h, hregV, hv_mem⟩
      · have hvpc : v.pc = baseR + BitVec.ofNat 64 (4 * 35) := by
          simp only [hv, SymState.toState_pc, uwmSymR1Cmp.res, E.eval, CmpOp.eval,
            hu26, hu28, hult_eq, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off baseR _ _ _ rfl
        have hsubS : CodeAt image (baseR + BitVec.ofNat 64 (4 * 35)) uwmR1Sub := by
          simpa [uwmR1Sub] using CodeAt.sub hcode 35 5 (by decide)
        have hstS := symRun_reloc uwmSymR1Sub uwmIndepR1Sub hsubS v hvpc
          (by simp [Result.obligs, uwmSymR1Sub.res, Oblig.all])
        set t := uwmSymR1Sub.res.st.toState v _ with ht
        have hregS : RegsPreserved [.x5, .x6, .x14, .x26] v t := SymState.regsPreserved (by decide) v _
        refine ⟨t, stP + 6, cycP + 6, by simp only [hlt, ↓reduceIte]; omega,
          Steps.of_eq (hstepsP.trans (hstC.trans hstS))
            (by simp [uwmSymR1Cmp.res, uwmSymR1Sub.res]) (by simp [uwmSymR1Cmp.res, uwmSymR1Sub.res]),
          by simp only [hlt, ↓reduceIte, ht, SymState.toState_pc, uwmSymR1Sub.res, E.eval]; exact bv_reloc_off baseR _ _ _ rfl,
          by simp only [hlt, ↓reduceIte]; rw [hregS .x11 (by decide), hv_regs, hu11],
          by simp only [hlt, ↓reduceIte, ht, SymState.toState_getReg, uwmSymR1Sub.res, RegFile.get, E.eval, BinOp.eval,
               hv_regs, hu14, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
          by simp only [hlt, ↓reduceIte, ht, SymState.toState_getReg, uwmSymR1Sub.res, RegFile.get, E.eval, BinOp.eval,
               hv_regs, hu26, hu28]; exact bv_ofNat_sub (by omega) hrk64,
          fun _ hd1 => ⟨
            by simp only [ht, SymState.toState_getReg, uwmSymR1Sub.res, RegFile.get, E.eval, BinOp.eval, hv_regs, hu5]
               rw [BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
                 show 8192 * remK + 512 + 8 * (sCur - d) - 8 = 8192 * remK + 512 + 8 * (sCur - (d + 1)) by omega],
            fun hr1 => by
               simp only [ht, SymState.toState_getReg, uwmSymR1Sub.res, RegFile.get, E.eval, BinOp.eval, hv_regs, hu6 hr1]
               rw [BitVec.sub_add_comm, BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
                 show 8192 * (remK - 1) + 512 + 8 * (sCur - d) - 8 = 8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1)) by omega]⟩,
          hregV.trans (hregS.mono (by decide)) (fun _ h => h) (fun _ h => h),
          fun a => by rw [SymState.memEq_of_nil uwmMemR1Sub, hv_mem]⟩
    have hsubChk : CodeAt image (baseR + BitVec.ofNat 64 (4 * 30)) uwmR1Chk := by
      simpa [uwmR1Chk] using CodeAt.sub hcode 30 1 (by decide)
    have hstChk := symRun_reloc uwmSymR1Chk uwmIndepR1Chk hsubChk u0 hu0pc
      (by simp [Result.obligs, uwmSymR1Chk.res, Oblig.all])
    set u1 := uwmSymR1Chk.res.st.toState u0 _ with hu1
    have hu1_regs : ∀ r, u1.getReg r = u0.getReg r := fun r =>
      SymState.regsPreserved (clob := []) (by decide) u0 _ r (by simp)
    have hmem1 : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemR1Chk, hmem0]
    have hreg_s1 : RegsPreserved [.x5, .x6, .x11, .x14, .x26, .x28, .x29] s u1 :=
      fun r hr => (hu1_regs r).trans (hreg0.mono (by decide) r hr)
    cases remK with
    | zero =>
      have hcnt0 : cnt = dpCnt w b 0 0 (sCur - d) := by
        rw [hcntEq]; unfold dpAtMost; simp only [Nat.one_ne_zero, ↓reduceIte]
        have h1 : dpCnt w b 0 1 (sCur - d) = 0 := by unfold dpCnt; simp
        rw [h1, Nat.add_zero]
      exact doCmp u1 3 3 (by omega) (by omega)
        (Steps.of_eq (hst0.trans hstChk) (by simp [uwmSymR1D0.res, uwmSymR1Chk.res]) (by simp [uwmSymR1D0.res, uwmSymR1Chk.res]))
        (by simp only [hu1, SymState.toState_pc, uwmSymR1Chk.res, E.eval, CmpOp.eval,
              hreg0 .x13 (by decide), hx13, show BitVec.ofNat 64 0 = 0#64 from rfl, beq_self_eq_true, ↓reduceIte]
            exact bv_reloc_off baseR _ _ _ rfl)
        (by rw [hu1_regs, hu0_28, hcnt0])
        (by rw [hu1_regs, hreg0 .x5 (by decide), hx5]) (fun h => by omega)
        (by rw [hu1_regs, hreg0 .x11 (by decide), hx11]) (by rw [hu1_regs, hreg0 .x14 (by decide), hx14])
        (by rw [hu1_regs, hreg0 .x26 (by decide), hx26]) hreg_s1 hmem1
    | succ remK' =>
      have hne0 : (BitVec.ofNat 64 (remK' + 1) == 0#64) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h; have h1 := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at h1; simp at h1
      have hu1pc : u1.pc = baseR + BitVec.ofNat 64 (4 * 31) := by
        simp only [hu1, SymState.toState_pc, uwmSymR1Chk.res, E.eval, CmpOp.eval,
          hreg0 .x13 (by decide), hx13, hne0, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off baseR _ _ _ rfl
      have hsubAdd : CodeAt image (baseR + BitVec.ofNat 64 (4 * 31)) uwmR1Add := by
        simpa [uwmR1Add] using CodeAt.sub hcode 31 3 (by decide)
      have hoblAdd : uwmSymR1Add.res.obligs u1 := by
        simp only [Result.obligs, uwmSymR1Add.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu1_regs, hreg0 .x6 (by decide), hx6 (by omega), BitVec.add_zero, and_true]
        exact dp0_valid htbl8 htblHi (by omega) (by omega) (by omega) (by omega)
      have hstAdd := symRun_reloc uwmSymR1Add uwmIndepR1Add hsubAdd u1 hu1pc hoblAdd
      set u2 := uwmSymR1Add.res.st.toState u1 _ with hu2
      have hregAdd : RegsPreserved [.x28, .x29] u1 u2 := SymState.regsPreserved (by decide) u1 _
      have hdpSub := Dp0InMem.getMem_sub hdp (k := remK') (sv := sCur - d) (d := b) (by omega) (by omega) (by omega)
      have hterm1 : (if b ≤ sCur - d then BitVec.ofNat 64 (dpCnt w b remK' 0 (sCur - d - b)) else 0#64) *
          BitVec.ofNat 64 (remK' + 1) = BitVec.ofNat 64 (dpCnt w b (remK' + 1) 1 (sCur - d)) := by
        rw [dpCnt_one_eq_mul_zero w b (by omega) (remK' + 1) (sCur - d) (by omega), Nat.add_sub_cancel]
        split_ifs
        · rw [bv_ofNat_mul, Nat.mul_comm]
        · simp
      have hu2_28 : u2.getReg .x28 = BitVec.ofNat 64 cnt := by
        simp only [hu2, SymState.toState_getReg, uwmSymR1Add.res, RegFile.get, E.eval, BinOp.eval,
          hu1_regs, hreg0 .x6 (by decide), hreg0 .x13 (by decide), hx6 (by omega), hx13,
          hu0_28, BitVec.add_zero, hmem1, Nat.add_sub_cancel, b, hdpSub, hterm1]
        rw [bv_ofNat_add, hcntEq]; unfold dpAtMost; simp only [Nat.one_ne_zero, ↓reduceIte]; rfl
      exact doCmp u2 6 9 le_rfl le_rfl
        (Steps.of_eq (hst0.trans (hstChk.trans hstAdd))
          (by simp [uwmSymR1D0.res, uwmSymR1Chk.res, uwmSymR1Add.res])
          (by simp [uwmSymR1D0.res, uwmSymR1Chk.res, uwmSymR1Add.res]))
        (by simp only [hu2, SymState.toState_pc, uwmSymR1Add.res, E.eval]; exact bv_reloc_off baseR _ _ _ rfl)
        hu2_28
        (by rw [hregAdd .x5 (by decide), hu1_regs, hreg0 .x5 (by decide), hx5])
        (fun h => by rw [hregAdd .x6 (by decide), hu1_regs, hreg0 .x6 (by decide), hx6 h])
        (by rw [hregAdd .x11 (by decide), hu1_regs, hreg0 .x11 (by decide), hx11])
        (by rw [hregAdd .x14 (by decide), hu1_regs, hreg0 .x14 (by decide), hx14])
        (by rw [hregAdd .x26 (by decide), hu1_regs, hreg0 .x26 (by decide), hx26])
        (hreg_s1.trans (hregAdd.mono (by decide)) (fun _ h => h) (fun _ h => h))
        (fun a => by rw [SymState.memEq_of_nil uwmMemR1Add, hmem1])

private theorem uwm_R1_d_loop {image : Image} {baseR tblBase : Word}
    (hcode : CodeAt image baseR CODE_VF_uwm_R_c2)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {nh w V remK sCur : Nat}
    (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 66) (hV : V ≤ 560)
    (hremK : remK + 1 ≤ nh) (hsV : sCur ≤ V) :
    ∀ (span d rkR : Nat) (_hspan : d + span = w)
      (_hrk : rkR < dpAtMostSeg w (w - 2) remK 1 sCur d w) (s : MachineState),
      Dp0InMem s tblBase nh w V →
      s.pc = baseR + BitVec.ofNat 64 (4 * 28) →
      s.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d)) →
      (1 ≤ remK → s.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (w - 2))) →
      s.getReg .x11 = 1#64 →
      s.getReg .x13 = BitVec.ofNat 64 remK →
      s.getReg .x14 = BitVec.ofNat 64 d →
      s.getReg .x22 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x26 = BitVec.ofNat 64 rkR →
      let res := unrankAtMostFind w (w - 2) remK 1 sCur rkR d
      let nc := if res.1 = w - 2 then 0 else 1
      ∃ t : MachineState, ∃ st cyc : Nat,
        st ≤ 12 * (res.1 - d) + 7 ∧ cyc ≤ 15 * (res.1 - d) + 10 ∧
        Steps image s st cyc t ∧
        t.pc = baseR + BitVec.ofNat 64 (4 * 71) ∧
        d ≤ res.1 ∧ res.1 < w ∧ res.1 ≤ sCur ∧ res.2 < dpAtMost w (w - 2) remK nc (sCur - res.1) ∧
        t.getReg .x11 = BitVec.ofNat 64 nc ∧
        t.getReg .x14 = BitVec.ofNat 64 res.1 ∧
        t.getReg .x26 = BitVec.ofNat 64 res.2 ∧
        RegsPreserved [.x5, .x6, .x11, .x14, .x26, .x28, .x29] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro span
  induction span with
  | zero =>
    intro d rkR hspan hrk _ _ _ _ _ _ _ _ _ _
    have hdw : d = w := by omega
    subst hdw; unfold dpAtMostSeg at hrk; simp at hrk
  | succ span ih =>
    intro d rkR hspan hrk s hdp hpc hx5 hx6 hx11 hx13 hx14 hx22 hx26
    have hdw : d < w := by omega
    have hseg := dpAtMostSeg_succ' w (w - 2) remK 1 sCur d w hdw
    have hds : d ≤ sCur := by
      by_contra h
      rw [hseg, if_neg h, Nat.zero_add, dpAtMostSeg_zero_above' _ _ _ _ _ _ _ (by omega)] at hrk; omega
    have hrk64 : rkR < 2 ^ 64 := by
      have h1 : dpAtMostSeg w (w - 2) remK 1 sCur d w ≤ dpAtMost w (w - 2) (remK + 1) 1 sCur := by
        rw [← dpAtMostSeg_full' _ _ _ _ _ (by decide)]; unfold dpAtMostSeg
        exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico (Nat.zero_le d) le_rfl)
      have h2 := dpAtMost_lt_2p63 w (remK + 1) 1 sCur hw2 hw (by omega)
      omega
    obtain ⟨u, st1, cyc1, hbd1, hst1, hupc, hu11, hu14, hu26, huPtr, hreg1, hmem1⟩ :=
      uwm_R1_d_step hcode htbl8 htblHi hnh hw2 hw hV hremK hsV hdw hds hrk64 s hdp
        hpc hx5 hx6 hx11 hx13 hx14 hx22 hx26
    set cnt := if d = w - 2 then dpAtMost w (w - 2) remK 0 (sCur - d) else dpAtMost w (w - 2) remK 1 (sCur - d)
    have hfind_unfold : unrankAtMostFind w (w - 2) remK 1 sCur rkR d =
        if rkR < cnt then (d, rkR) else unrankAtMostFind w (w - 2) remK 1 sCur (rkR - cnt) (d + 1) := by
      rw [unrankAtMostFind, if_pos hdw, if_pos hds]; simp [cnt]
    by_cases hlt : rkR < cnt
    · rw [if_pos hlt] at hbd1 hupc hu11 hu14 hu26 hfind_unfold
      have hr2 : rkR < dpAtMost w (w - 2) remK (if d = w - 2 then 0 else 1) (sCur - d) := by
        by_cases hdb : d = w - 2 <;> simpa [cnt, hdb] using hlt
      refine ⟨u, st1, cyc1, by simp only [hfind_unfold]; omega, by simp only [hfind_unfold]; omega,
        hst1, hupc, by simp only [hfind_unfold]; omega, by simp only [hfind_unfold]; exact hdw,
        by simp only [hfind_unfold]; exact hds, by simpa only [hfind_unfold] using hr2,
        by simpa only [hfind_unfold] using hu11, by simpa only [hfind_unfold] using hu14,
        by simpa only [hfind_unfold] using hu26, hreg1, hmem1⟩
    · rw [if_neg hlt] at hbd1 hupc hu11 hu14 hu26 hfind_unfold
      have hrk' : rkR - cnt < dpAtMostSeg w (w - 2) remK 1 sCur (d + 1) w := by
        rw [hseg, if_pos hds] at hrk; simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self] at hrk; omega
      have hd1s : d + 1 ≤ sCur := by
        by_contra h
        rw [dpAtMostSeg_zero_above' _ _ _ _ _ _ _ (by omega)] at hrk'; omega
      obtain ⟨hu5, hu6⟩ := huPtr hlt hd1s
      have hdpU : Dp0InMem u tblBase nh w V := fun k hk =>
        ⟨fun j hj => by rw [hmem1]; exact (hdp k hk).1 j hj,
         fun sv hsv => by rw [hmem1]; exact (hdp k hk).2.1 sv hsv,
         fun sv hlo hhi => by rw [hmem1]; exact (hdp k hk).2.2 sv hlo hhi⟩
      obtain ⟨t, stT, cycT, hstT_le, hcycT_le, hstT, htpc, hres1_ge, hres1_lt, hres1_le, hres2,
              ht11, ht14, ht26, hregT, hmemT⟩ :=
        ih (d + 1) (rkR - cnt) (by omega) hrk' u hdpU hupc hu5 hu6 hu11
          (by rw [hreg1 .x13 (by decide), hx13]) hu14 (by rw [hreg1 .x22 (by decide), hx22]) hu26
      refine ⟨t, st1 + stT, cyc1 + cycT,
        by simp only [hfind_unfold]; omega, by simp only [hfind_unfold]; omega,
        hst1.trans hstT, htpc,
        by simp only [hfind_unfold]; omega, by simpa only [hfind_unfold] using hres1_lt,
        by simpa only [hfind_unfold] using hres1_le, by simpa only [hfind_unfold] using hres2,
        by simpa only [hfind_unfold] using ht11, by simpa only [hfind_unfold] using ht14,
        by simpa only [hfind_unfold] using ht26,
        hreg1.trans hregT (fun _ h => h) (fun _ h => h),
        fun a => by rw [hmemT, hmem1]⟩

/-! ### Path `maxC = 2`: `uwm2_R2_d` (`[48..69]` + `[70]`) -/

private theorem uwm_R2_d_step {image : Image} {baseR tblBase : Word}
    (hcode : CodeAt image baseR CODE_VF_uwm_R_c2)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    (htblLo : 0x10000 ≤ tblBase.toNat)
    {nh w V remK sCur rkR d : Nat}
    (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 66) (hV : V ≤ 560)
    (hremK : remK + 1 ≤ nh) (hsV : sCur ≤ V) (hdw : d < w) (hds : d ≤ sCur)
    (hrk64 : rkR < 2 ^ 64) (s : MachineState) (hdp : Dp0InMem s tblBase nh w V)
    (hpc  : s.pc = baseR + BitVec.ofNat 64 (4 * 48))
    (hx5  : s.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d)))
    (hx6  : 1 ≤ remK → s.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (w - 2)))
    (hx7  : 2 ≤ remK → s.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * (w - 2))))
    (hx11 : s.getReg .x11 = 2#64)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 remK)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 d)
    (hx15 : 2 ≤ remK → s.getReg .x15 = BitVec.ofNat 64 (remK * (remK - 1) / 2))
    (hx19 : s.getReg .x19 = tblBase)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (w - 2))
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 rkR)
    (hx31 : s.getReg .x31 = 2#64) :
    let b := w - 2
    let cnt := if d = b then dpAtMost w b remK 1 (sCur - d) else dpAtMost w b remK 2 (sCur - d)
    ∃ t : MachineState, ∃ st cyc : Nat,
      (if rkR < cnt then st ≤ 12 ∧ cyc ≤ 18 else st ≤ 18 ∧ cyc ≤ 24) ∧
      Steps image s st cyc t ∧
      t.pc = baseR + BitVec.ofNat 64 (4 * (if rkR < cnt then 71 else 48)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (if rkR < cnt then (if d = b then 1 else 2) else 2) ∧
      t.getReg .x14 = BitVec.ofNat 64 (if rkR < cnt then d else d + 1) ∧
      t.getReg .x26 = BitVec.ofNat 64 (if rkR < cnt then rkR else rkR - cnt) ∧
      (¬ rkR < cnt → d + 1 ≤ sCur →
        t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - (d + 1))) ∧
        (1 ≤ remK → t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * b)) ∧
        (2 ≤ remK → t.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * (2 * b)))) ∧
      RegsPreserved [.x5, .x6, .x7, .x11, .x14, .x26, .x28, .x29] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro b cnt
  have hcntLt : cnt < 2 ^ 64 := by
    dsimp only [cnt]; split_ifs
    · exact lt_trans (dpAtMost_lt_2p63 w remK 1 (sCur - d) hw2 hw (by omega)) (by decide)
    · exact lt_trans (dpAtMost_lt_2p63 w remK 2 (sCur - d) hw2 hw (by omega)) (by decide)
  have hult_eq : (BitVec.ofNat 64 rkR).ult (BitVec.ofNat 64 cnt) = decide (rkR < cnt) := by
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt hrk64, bv_ofNat_toNat_of_lt hcntLt]
  -- Helper for `[67..69]` + `[70]`/`[61..65]` (`d = b`, `u.pc = [67]`)
  have doIsb : ∀ (hdb : d = b) (u : MachineState) (stP cycP : Nat),
      stP ≤ 6 → cycP ≤ 9 → Steps image s stP cycP u →
      u.pc = baseR + BitVec.ofNat 64 (4 * 67) →
      u.getReg .x28 = BitVec.ofNat 64 cnt →
      u.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d)) →
      (1 ≤ remK → u.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * b)) →
      (2 ≤ remK → u.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * b))) →
      u.getReg .x11 = 2#64 → u.getReg .x14 = BitVec.ofNat 64 d → u.getReg .x26 = BitVec.ofNat 64 rkR →
      RegsPreserved [.x5, .x6, .x7, .x11, .x14, .x26, .x28, .x29] s u → (∀ a, u.getMem a = s.getMem a) →
      ∃ t : MachineState, ∃ st cyc : Nat,
        (if rkR < cnt then st ≤ 12 ∧ cyc ≤ 18 else st ≤ 18 ∧ cyc ≤ 24) ∧
        Steps image s st cyc t ∧
        t.pc = baseR + BitVec.ofNat 64 (4 * (if rkR < cnt then 71 else 48)) ∧
        t.getReg .x11 = BitVec.ofNat 64 (if rkR < cnt then (if d = b then 1 else 2) else 2) ∧
        t.getReg .x14 = BitVec.ofNat 64 (if rkR < cnt then d else d + 1) ∧
        t.getReg .x26 = BitVec.ofNat 64 (if rkR < cnt then rkR else rkR - cnt) ∧
        (¬ rkR < cnt → d + 1 ≤ sCur →
          t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - (d + 1))) ∧
          (1 ≤ remK → t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * b)) ∧
          (2 ≤ remK → t.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * (2 * b)))) ∧
        RegsPreserved [.x5, .x6, .x7, .x11, .x14, .x26, .x28, .x29] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
    intro hdb u stP cycP hstP hcycP hstepsP hupc hu28 hu5 hu6 hu7 hu11 hu14 hu26 hregU hmemU
    have hsubB : CodeAt image (baseR + BitVec.ofNat 64 (4 * 67)) uwmR2Isb := by
      simpa [uwmR2Isb] using CodeAt.sub hcode 67 1 (by decide)
    have hstB := symRun_reloc uwmSymR2Isb uwmIndepR2Isb hsubB u hupc
      (by simp [Result.obligs, uwmSymR2Isb.res, Oblig.all])
    set v1 := uwmSymR2Isb.res.st.toState u _ with hv1
    have hv1_regs : ∀ r, v1.getReg r = u.getReg r := fun r =>
      SymState.regsPreserved (clob := []) (by decide) u _ r (by simp)
    have hv1_mem : ∀ a, v1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemR2Isb, hmemU]
    by_cases hlt : rkR < cnt
    · have hv1pc : v1.pc = baseR + BitVec.ofNat 64 (4 * 70) := by
        simp only [hv1, SymState.toState_pc, uwmSymR2Isb.res, E.eval, CmpOp.eval,
          hu26, hu28, hult_eq, decide_eq_true hlt, ↓reduceIte]
        exact bv_reloc_off baseR _ _ _ rfl
      have hsubD : CodeAt image (baseR + BitVec.ofNat 64 (4 * 70)) uwmRPickDec := by
        simpa [uwmRPickDec] using CodeAt.sub hcode 70 1 (by decide)
      have hstD := symRun_reloc uwmSymRPickDec uwmIndepRPickDec hsubD v1 hv1pc
        (by simp [Result.obligs, uwmSymRPickDec.res, Oblig.all])
      set t := uwmSymRPickDec.res.st.toState v1 _ with ht
      have hregD : RegsPreserved [.x11] v1 t := SymState.regsPreserved (by decide) v1 _
      refine ⟨t, stP + 2, cycP + 2, by simp only [hlt, ↓reduceIte]; omega,
        Steps.of_eq (hstepsP.trans (hstB.trans hstD))
          (by simp [uwmSymR2Isb.res, uwmSymRPickDec.res]) (by simp [uwmSymR2Isb.res, uwmSymRPickDec.res]),
        by simp only [hlt, ↓reduceIte, ht, SymState.toState_pc, uwmSymRPickDec.res, E.eval]; exact bv_reloc_off baseR _ _ _ rfl,
        by simp only [hlt, hdb, ↓reduceIte, ht, SymState.toState_getReg, uwmSymRPickDec.res, RegFile.get, E.eval, BinOp.eval,
             hv1_regs, hu11]; rfl,
        by simp only [hlt, ↓reduceIte]; rw [hregD .x14 (by decide), hv1_regs, hu14],
        by simp only [hlt, ↓reduceIte]; rw [hregD .x26 (by decide), hv1_regs, hu26],
        fun h => absurd hlt h,
        fun r hr => (hregD.mono (by decide) r hr).trans ((hv1_regs r).trans (hregU r hr)),
        fun a => by rw [SymState.memEq_of_nil uwmMemRPickDec, hv1_mem]⟩
    · have hv1pc : v1.pc = baseR + BitVec.ofNat 64 (4 * 68) := by
        simp only [hv1, SymState.toState_pc, uwmSymR2Isb.res, E.eval, CmpOp.eval,
          hu26, hu28, hult_eq, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off baseR _ _ _ rfl
      have hsubS : CodeAt image (baseR + BitVec.ofNat 64 (4 * 68)) uwmR2IsbSub := by
        simpa [uwmR2IsbSub] using CodeAt.sub hcode 68 2 (by decide)
      have hstS := symRun_reloc uwmSymR2IsbSub uwmIndepR2IsbSub hsubS v1 hv1pc
        (by simp [Result.obligs, uwmSymR2IsbSub.res, Oblig.all])
      set v2 := uwmSymR2IsbSub.res.st.toState v1 _ with hv2
      have hregS : RegsPreserved [.x26] v1 v2 := SymState.regsPreserved (by decide) v1 _
      have hv2_mem : ∀ a, v2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemR2IsbSub, hv1_mem]
      have hv2pc : v2.pc = baseR + BitVec.ofNat 64 (4 * 61) := by
        simp only [hv2, SymState.toState_pc, uwmSymR2IsbSub.res, E.eval]; exact bv_reloc_off baseR _ _ _ rfl
      have hsubN : CodeAt image (baseR + BitVec.ofNat 64 (4 * 61)) uwmR2Next := by
        simpa [uwmR2Next] using CodeAt.sub hcode 61 5 (by decide)
      have hstN := symRun_reloc uwmSymR2Next uwmIndepR2Next hsubN v2 hv2pc
        (by simp [Result.obligs, uwmSymR2Next.res, Oblig.all])
      set t := uwmSymR2Next.res.st.toState v2 _ with ht
      have hregN : RegsPreserved [.x5, .x6, .x7, .x14] v2 t := SymState.regsPreserved (by decide) v2 _
      refine ⟨t, stP + 8, cycP + 8, by simp only [hlt, ↓reduceIte]; omega,
        Steps.of_eq (hstepsP.trans (hstB.trans (hstS.trans hstN)))
          (by simp [uwmSymR2Isb.res, uwmSymR2IsbSub.res, uwmSymR2Next.res])
          (by simp [uwmSymR2Isb.res, uwmSymR2IsbSub.res, uwmSymR2Next.res]),
        by simp only [hlt, ↓reduceIte, ht, SymState.toState_pc, uwmSymR2Next.res, E.eval]; exact bv_reloc_off baseR _ _ _ rfl,
        by simp only [hlt, ↓reduceIte]; rw [hregN .x11 (by decide), hregS .x11 (by decide), hv1_regs, hu11],
        by simp only [hlt, ↓reduceIte, ht, SymState.toState_getReg, uwmSymR2Next.res, RegFile.get, E.eval, BinOp.eval,
             hregS .x14 (by decide), hv1_regs, hu14, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
        by simp only [hlt, ↓reduceIte]; rw [hregN .x26 (by decide)]
           simp only [hv2, SymState.toState_getReg, uwmSymR2IsbSub.res, RegFile.get, E.eval, BinOp.eval,
             hv1_regs, hu26, hu28]; exact bv_ofNat_sub (by omega) hrk64,
        fun _ hd1 => ⟨
          by simp only [ht, SymState.toState_getReg, uwmSymR2Next.res, RegFile.get, E.eval, BinOp.eval,
               hregS .x5 (by decide), hv1_regs, hu5]
             rw [BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
               show 8192 * remK + 512 + 8 * (sCur - d) - 8 = 8192 * remK + 512 + 8 * (sCur - (d + 1)) by omega],
          fun hr1 => by
             simp only [ht, SymState.toState_getReg, uwmSymR2Next.res, RegFile.get, E.eval, BinOp.eval,
               hregS .x6 (by decide), hv1_regs, hu6 hr1]
             rw [BitVec.sub_add_comm, BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
               show 8192 * (remK - 1) + 512 + 8 * (sCur - d) - 8 = 8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1)) by omega],
          fun hr2 => by
             simp only [ht, SymState.toState_getReg, uwmSymR2Next.res, RegFile.get, E.eval, BinOp.eval,
               hregS .x7 (by decide), hv1_regs, hu7 hr2]
             rw [BitVec.sub_add_comm, BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
               show 8192 * (remK - 2) + 512 + 8 * (sCur - d) - 8 = 8192 * (remK - 2) + 512 + 8 * (sCur - (d + 1)) by omega]⟩,
        fun r hr => (hregN.mono (by decide) r hr).trans ((hregS.mono (by decide) r hr).trans ((hv1_regs r).trans (hregU r hr))),
        fun a => by rw [SymState.memEq_of_nil uwmMemR2Next, hv2_mem]⟩
  -- Helper for `[59..65]` (`d ≠ b`, `u.pc = [59]`)
  have doCmp : ∀ (hdb : d ≠ b) (u : MachineState) (stP cycP : Nat),
      stP ≤ 11 → cycP ≤ 17 → Steps image s stP cycP u →
      u.pc = baseR + BitVec.ofNat 64 (4 * 59) →
      u.getReg .x28 = BitVec.ofNat 64 cnt →
      u.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d)) →
      (1 ≤ remK → u.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * b)) →
      (2 ≤ remK → u.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * b))) →
      u.getReg .x11 = 2#64 → u.getReg .x14 = BitVec.ofNat 64 d → u.getReg .x26 = BitVec.ofNat 64 rkR →
      RegsPreserved [.x5, .x6, .x7, .x11, .x14, .x26, .x28, .x29] s u → (∀ a, u.getMem a = s.getMem a) →
      ∃ t : MachineState, ∃ st cyc : Nat,
        (if rkR < cnt then st ≤ 12 ∧ cyc ≤ 18 else st ≤ 18 ∧ cyc ≤ 24) ∧
        Steps image s st cyc t ∧
        t.pc = baseR + BitVec.ofNat 64 (4 * (if rkR < cnt then 71 else 48)) ∧
        t.getReg .x11 = BitVec.ofNat 64 (if rkR < cnt then (if d = b then 1 else 2) else 2) ∧
        t.getReg .x14 = BitVec.ofNat 64 (if rkR < cnt then d else d + 1) ∧
        t.getReg .x26 = BitVec.ofNat 64 (if rkR < cnt then rkR else rkR - cnt) ∧
        (¬ rkR < cnt → d + 1 ≤ sCur →
          t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - (d + 1))) ∧
          (1 ≤ remK → t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * b)) ∧
          (2 ≤ remK → t.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * (2 * b)))) ∧
        RegsPreserved [.x5, .x6, .x7, .x11, .x14, .x26, .x28, .x29] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
    intro hdb u stP cycP hstP hcycP hstepsP hupc hu28 hu5 hu6 hu7 hu11 hu14 hu26 hregU hmemU
    have hsubC : CodeAt image (baseR + BitVec.ofNat 64 (4 * 59)) uwmR2Cmp := by
      simpa [uwmR2Cmp] using CodeAt.sub hcode 59 1 (by decide)
    have hstC := symRun_reloc uwmSymR2Cmp uwmIndepR2Cmp hsubC u hupc
      (by simp [Result.obligs, uwmSymR2Cmp.res, Oblig.all])
    set v := uwmSymR2Cmp.res.st.toState u _ with hv
    have hv_regs : ∀ r, v.getReg r = u.getReg r := fun r =>
      SymState.regsPreserved (clob := []) (by decide) u _ r (by simp)
    have hv_mem : ∀ a, v.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemR2Cmp, hmemU]
    have hregV : RegsPreserved [.x5, .x6, .x7, .x11, .x14, .x26, .x28, .x29] s v := fun r hr => (hv_regs r).trans (hregU r hr)
    by_cases hlt : rkR < cnt
    · refine ⟨v, stP + 1, cycP + 1, by simp only [hlt, ↓reduceIte]; omega,
        Steps.of_eq (hstepsP.trans hstC) (by simp [uwmSymR2Cmp.res]) (by simp [uwmSymR2Cmp.res]),
        by simp only [hlt, hv, SymState.toState_pc, uwmSymR2Cmp.res, E.eval, CmpOp.eval,
             hu26, hu28, hult_eq, decide_eq_true hlt, ↓reduceIte]; exact bv_reloc_off baseR _ _ _ rfl,
        by simp only [hlt, hdb, ↓reduceIte]; rw [hv_regs, hu11],
        by simp only [hlt, ↓reduceIte]; rw [hv_regs, hu14],
        by simp only [hlt, ↓reduceIte]; rw [hv_regs, hu26],
        fun h => absurd hlt h, hregV, hv_mem⟩
    · have hvpc : v.pc = baseR + BitVec.ofNat 64 (4 * 60) := by
        simp only [hv, SymState.toState_pc, uwmSymR2Cmp.res, E.eval, CmpOp.eval,
          hu26, hu28, hult_eq, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off baseR _ _ _ rfl
      have hsubS : CodeAt image (baseR + BitVec.ofNat 64 (4 * 60)) uwmR2Sub := by
        simpa [uwmR2Sub] using CodeAt.sub hcode 60 6 (by decide)
      have hstS := symRun_reloc uwmSymR2Sub uwmIndepR2Sub hsubS v hvpc
        (by simp [Result.obligs, uwmSymR2Sub.res, Oblig.all])
      set t := uwmSymR2Sub.res.st.toState v _ with ht
      have hregS : RegsPreserved [.x5, .x6, .x7, .x14, .x26] v t := SymState.regsPreserved (by decide) v _
      refine ⟨t, stP + 7, cycP + 7, by simp only [hlt, ↓reduceIte]; omega,
        Steps.of_eq (hstepsP.trans (hstC.trans hstS))
          (by simp [uwmSymR2Cmp.res, uwmSymR2Sub.res]) (by simp [uwmSymR2Cmp.res, uwmSymR2Sub.res]),
        by simp only [hlt, ↓reduceIte, ht, SymState.toState_pc, uwmSymR2Sub.res, E.eval]; exact bv_reloc_off baseR _ _ _ rfl,
        by simp only [hlt, ↓reduceIte]; rw [hregS .x11 (by decide), hv_regs, hu11],
        by simp only [hlt, ↓reduceIte, ht, SymState.toState_getReg, uwmSymR2Sub.res, RegFile.get, E.eval, BinOp.eval,
             hv_regs, hu14, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
        by simp only [hlt, ↓reduceIte, ht, SymState.toState_getReg, uwmSymR2Sub.res, RegFile.get, E.eval, BinOp.eval,
             hv_regs, hu26, hu28]; exact bv_ofNat_sub (by omega) hrk64,
        fun _ hd1 => ⟨
          by simp only [ht, SymState.toState_getReg, uwmSymR2Sub.res, RegFile.get, E.eval, BinOp.eval, hv_regs, hu5]
             rw [BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
               show 8192 * remK + 512 + 8 * (sCur - d) - 8 = 8192 * remK + 512 + 8 * (sCur - (d + 1)) by omega],
          fun hr1 => by
             simp only [ht, SymState.toState_getReg, uwmSymR2Sub.res, RegFile.get, E.eval, BinOp.eval, hv_regs, hu6 hr1]
             rw [BitVec.sub_add_comm, BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
               show 8192 * (remK - 1) + 512 + 8 * (sCur - d) - 8 = 8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1)) by omega],
          fun hr2 => by
             simp only [ht, SymState.toState_getReg, uwmSymR2Sub.res, RegFile.get, E.eval, BinOp.eval, hv_regs, hu7 hr2]
             rw [BitVec.sub_add_comm, BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
               show 8192 * (remK - 2) + 512 + 8 * (sCur - d) - 8 = 8192 * (remK - 2) + 512 + 8 * (sCur - (d + 1)) by omega]⟩,
        hregV.trans (hregS.mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil uwmMemR2Sub, hv_mem]⟩
  -- Execute `[48..49]` (`uwmR2D0`)
  have hsub0 : CodeAt image (baseR + BitVec.ofNat 64 (4 * 48)) uwmR2D0 := by
    simpa [uwmR2D0] using CodeAt.sub hcode 48 2 (by decide)
  have hobl0 : uwmSymR2D0.res.obligs s := by
    simp only [Result.obligs, uwmSymR2D0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hx5, BitVec.add_zero, and_true]
    exact dp0_valid0 htbl8 htblHi (by omega) (by omega)
  have hst0 := symRun_reloc uwmSymR2D0 uwmIndepR2D0 hsub0 s hpc hobl0
  set u0 := uwmSymR2D0.res.st.toState s _ with hu0
  have hreg0 : RegsPreserved [.x28] s u0 := SymState.regsPreserved (by decide) s _
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemR2D0 s _
  have hu0_28 : u0.getReg .x28 = BitVec.ofNat 64 (dpCnt w b remK 0 (sCur - d)) := by
    simp only [hu0, SymState.toState_getReg, uwmSymR2D0.res, RegFile.get, E.eval, BinOp.eval, hx5, BitVec.add_zero]
    exact (hdp remK (by omega)).2.1 (sCur - d) (by omega)
  cases remK with
  | zero =>
    have hcnt0 : cnt = dpCnt w b 0 0 (sCur - d) := by
      have h1 : dpCnt w b 0 1 (sCur - d) = 0 := by unfold dpCnt; simp
      have h2 : dpCnt w b 0 2 (sCur - d) = 0 := by unfold dpCnt; simp
      dsimp only [cnt]; split_ifs <;> simp [dpAtMost, h1, h2]
    have hu0pc : u0.pc = baseR + BitVec.ofNat 64 (4 * 66) := by
      simp only [hu0, SymState.toState_pc, uwmSymR2D0.res, E.eval, CmpOp.eval, hx13,
        show BitVec.ofNat 64 0 = 0#64 from rfl, beq_self_eq_true, ↓reduceIte]
      exact bv_reloc_off baseR _ _ _ rfl
    have hsubK0 : CodeAt image (baseR + BitVec.ofNat 64 (4 * 66)) uwmR2K0 := by
      simpa [uwmR2K0] using CodeAt.sub hcode 66 1 (by decide)
    have hstK0 := symRun_reloc uwmSymR2K0 uwmIndepR2K0 hsubK0 u0 hu0pc
      (by simp [Result.obligs, uwmSymR2K0.res, Oblig.all])
    set u1 := uwmSymR2K0.res.st.toState u0 _ with hu1
    have hu1_regs : ∀ r, u1.getReg r = u0.getReg r := fun r =>
      SymState.regsPreserved (clob := []) (by decide) u0 _ r (by simp)
    have hmem1 : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemR2K0, hmem0]
    have hreg_s1 : RegsPreserved [.x5, .x6, .x7, .x11, .x14, .x26, .x28, .x29] s u1 :=
      fun r hr => (hu1_regs r).trans (hreg0.mono (by decide) r hr)
    by_cases hdb : d = b
    · exact doIsb hdb u1 3 3 (by omega) (by omega)
        (Steps.of_eq (hst0.trans hstK0) (by simp [uwmSymR2D0.res, uwmSymR2K0.res]) (by simp [uwmSymR2D0.res, uwmSymR2K0.res]))
        (by simp only [hu1, SymState.toState_pc, uwmSymR2K0.res, E.eval, CmpOp.eval,
              hreg0 .x14 (by decide), hreg0 .x22 (by decide), hx14, hx22, b, hdb, bne_self_eq_false,
              Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off baseR _ _ _ rfl)
        (by rw [hu1_regs, hu0_28, hcnt0])
        (by rw [hu1_regs, hreg0 .x5 (by decide), hx5]) (fun h => by omega) (fun h => by omega)
        (by rw [hu1_regs, hreg0 .x11 (by decide), hx11]) (by rw [hu1_regs, hreg0 .x14 (by decide), hx14])
        (by rw [hu1_regs, hreg0 .x26 (by decide), hx26]) hreg_s1 hmem1
    · have hne_bv : (BitVec.ofNat 64 d != BitVec.ofNat 64 (w - 2)) = true := by
        simp only [bne_iff_ne, ne_eq]; intro h; have h1 := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1; exact hdb h1
      exact doCmp hdb u1 3 3 (by omega) (by omega)
        (Steps.of_eq (hst0.trans hstK0) (by simp [uwmSymR2D0.res, uwmSymR2K0.res]) (by simp [uwmSymR2D0.res, uwmSymR2K0.res]))
        (by simp only [hu1, SymState.toState_pc, uwmSymR2K0.res, E.eval, CmpOp.eval,
              hreg0 .x14 (by decide), hreg0 .x22 (by decide), hx14, hx22, hne_bv, ↓reduceIte]
            exact bv_reloc_off baseR _ _ _ rfl)
        (by rw [hu1_regs, hu0_28, hcnt0])
        (by rw [hu1_regs, hreg0 .x5 (by decide), hx5]) (fun h => by omega) (fun h => by omega)
        (by rw [hu1_regs, hreg0 .x11 (by decide), hx11]) (by rw [hu1_regs, hreg0 .x14 (by decide), hx14])
        (by rw [hu1_regs, hreg0 .x26 (by decide), hx26]) hreg_s1 hmem1
  | succ remK' =>
    have hne0 : (BitVec.ofNat 64 (remK' + 1) == 0#64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h; have h1 := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at h1; simp at h1
    have hu0pc : u0.pc = baseR + BitVec.ofNat 64 (4 * 50) := by
      simp only [hu0, SymState.toState_pc, uwmSymR2D0.res, E.eval, CmpOp.eval, hx13, hne0, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off baseR _ _ _ rfl
    have hsubC1 : CodeAt image (baseR + BitVec.ofNat 64 (4 * 50)) uwmR2C1 := by
      simpa [uwmR2C1] using CodeAt.sub hcode 50 4 (by decide)
    have hoblC1 : uwmSymR2C1.res.obligs u0 := by
      simp only [Result.obligs, uwmSymR2C1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hreg0 .x6 (by decide), hx6 (by omega), BitVec.add_zero, and_true]
      exact dp0_valid htbl8 htblHi (by omega) (by omega) (by omega) (by omega)
    have hstC1 := symRun_reloc uwmSymR2C1 uwmIndepR2C1 hsubC1 u0 hu0pc hoblC1
    set u1 := uwmSymR2C1.res.st.toState u0 _ with hu1
    have hregC1 : RegsPreserved [.x28, .x29] u0 u1 := SymState.regsPreserved (by decide) u0 _
    have hmem1 : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemR2C1, hmem0]
    have hreg_s1 : RegsPreserved [.x5, .x6, .x7, .x11, .x14, .x26, .x28, .x29] s u1 :=
      (hreg0.mono (by decide)).trans (hregC1.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hdpSub1 := Dp0InMem.getMem_sub hdp (k := remK') (sv := sCur - d) (d := b) (by omega) (by omega) (by omega)
    have hterm1 : (if b ≤ sCur - d then BitVec.ofNat 64 (dpCnt w b remK' 0 (sCur - d - b)) else 0#64) *
        BitVec.ofNat 64 (remK' + 1) = BitVec.ofNat 64 (dpCnt w b (remK' + 1) 1 (sCur - d)) := by
      rw [dpCnt_one_eq_mul_zero w b (by omega) (remK' + 1) (sCur - d) (by omega), Nat.add_sub_cancel]
      split_ifs
      · rw [bv_ofNat_mul, Nat.mul_comm]
      · simp
    have hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 (dpAtMost w b (remK' + 1) 1 (sCur - d)) := by
      simp only [hu1, SymState.toState_getReg, uwmSymR2C1.res, RegFile.get, E.eval, BinOp.eval,
        hreg0 .x6 (by decide), hreg0 .x13 (by decide), hx6 (by omega), hx13, hu0_28,
        BitVec.add_zero, hmem0, Nat.add_sub_cancel, b, hdpSub1, hterm1, bv_ofNat_add]
      unfold dpAtMost; simp only [Nat.one_ne_zero, ↓reduceIte]
    by_cases hdb : d = b
    · have hcnt1 : cnt = dpAtMost w b (remK' + 1) 1 (sCur - d) := by simp [cnt, hdb]
      exact doIsb hdb u1 6 9 le_rfl le_rfl
        (Steps.of_eq (hst0.trans hstC1) (by simp [uwmSymR2D0.res, uwmSymR2C1.res]) (by simp [uwmSymR2D0.res, uwmSymR2C1.res]))
        (by simp only [hu1, SymState.toState_pc, uwmSymR2C1.res, E.eval, CmpOp.eval,
              hreg0 .x14 (by decide), hreg0 .x22 (by decide), hx14, hx22, b, hdb, beq_self_eq_true, ↓reduceIte]
            exact bv_reloc_off baseR _ _ _ rfl)
        (by rw [hu1_28, hcnt1])
        (by rw [hregC1 .x5 (by decide), hreg0 .x5 (by decide), hx5])
        (fun h => by rw [hregC1 .x6 (by decide), hreg0 .x6 (by decide), hx6 h])
        (fun h => by rw [hregC1 .x7 (by decide), hreg0 .x7 (by decide), hx7 h])
        (by rw [hregC1 .x11 (by decide), hreg0 .x11 (by decide), hx11])
        (by rw [hregC1 .x14 (by decide), hreg0 .x14 (by decide), hx14])
        (by rw [hregC1 .x26 (by decide), hreg0 .x26 (by decide), hx26]) hreg_s1 hmem1
    · have hne_bv : (BitVec.ofNat 64 d == BitVec.ofNat 64 (w - 2)) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; intro h; have h1 := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1; exact hdb h1
      have hu1pc : u1.pc = baseR + BitVec.ofNat 64 (4 * 54) := by
        simp only [hu1, SymState.toState_pc, uwmSymR2C1.res, E.eval, CmpOp.eval,
          hreg0 .x14 (by decide), hreg0 .x22 (by decide), hx14, hx22, hne_bv, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off baseR _ _ _ rfl
      have hsubCK : CodeAt image (baseR + BitVec.ofNat 64 (4 * 54)) uwmR2ChkK := by
        simpa [uwmR2ChkK] using CodeAt.sub hcode 54 1 (by decide)
      have hstCK := symRun_reloc uwmSymR2ChkK uwmIndepR2ChkK hsubCK u1 hu1pc
        (by simp [Result.obligs, uwmSymR2ChkK.res, Oblig.all])
      set u2 := uwmSymR2ChkK.res.st.toState u1 _ with hu2
      have hu2_regs : ∀ r, u2.getReg r = u1.getReg r := fun r =>
        SymState.regsPreserved (clob := []) (by decide) u1 _ r (by simp)
      have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemR2ChkK, hmem1]
      have hreg_s2 : RegsPreserved [.x5, .x6, .x7, .x11, .x14, .x26, .x28, .x29] s u2 :=
        fun r hr => (hu2_regs r).trans (hreg_s1 r hr)
      cases remK' with
      | zero =>
        have hcnt1 : cnt = dpAtMost w b 1 1 (sCur - d) := by
          have h2 : dpCnt w b 1 2 (sCur - d) = 0 := by rw [dpCnt_two_eq_mul_zero w b (by omega) 1]; simp
          simp only [cnt, if_neg hdb]; unfold dpAtMost; simp [h2]
        exact doCmp hdb u2 7 10 (by omega) (by omega)
          (Steps.of_eq (hst0.trans (hstC1.trans hstCK))
            (by simp [uwmSymR2D0.res, uwmSymR2C1.res, uwmSymR2ChkK.res])
            (by simp [uwmSymR2D0.res, uwmSymR2C1.res, uwmSymR2ChkK.res]))
          (by simp only [hu2, SymState.toState_pc, uwmSymR2ChkK.res, E.eval, CmpOp.eval,
                hregC1 .x13 (by decide), hregC1 .x31 (by decide), hreg0 .x13 (by decide), hreg0 .x31 (by decide),
                hx13, hx31, show (BitVec.ofNat 64 1).ult 2#64 = true from rfl, ↓reduceIte]
              exact bv_reloc_off baseR _ _ _ rfl)
          (by rw [hu2_regs, hu1_28, hcnt1])
          (by rw [hu2_regs, hregC1 .x5 (by decide), hreg0 .x5 (by decide), hx5])
          (fun h => by rw [hu2_regs, hregC1 .x6 (by decide), hreg0 .x6 (by decide), hx6 h])
          (fun h => by omega)
          (by rw [hu2_regs, hregC1 .x11 (by decide), hreg0 .x11 (by decide), hx11])
          (by rw [hu2_regs, hregC1 .x14 (by decide), hreg0 .x14 (by decide), hx14])
          (by rw [hu2_regs, hregC1 .x26 (by decide), hreg0 .x26 (by decide), hx26]) hreg_s2 hmem2
      | succ remK'' =>
        have hge2_ult : (BitVec.ofNat 64 (remK'' + 2)).ult 2#64 = false := by
          rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), show (2#64 : Word).toNat = 2 from rfl, decide_eq_false (by omega)]
        have hu2pc : u2.pc = baseR + BitVec.ofNat 64 (4 * 55) := by
          simp only [hu2, SymState.toState_pc, uwmSymR2ChkK.res, E.eval, CmpOp.eval,
            hregC1 .x13 (by decide), hregC1 .x31 (by decide), hreg0 .x13 (by decide), hreg0 .x31 (by decide),
            hx13, hx31, hge2_ult, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off baseR _ _ _ rfl
        have hsubCB : CodeAt image (baseR + BitVec.ofNat 64 (4 * 55)) uwmR2ChkB := by
          simpa [uwmR2ChkB] using CodeAt.sub hcode 55 1 (by decide)
        have hstCB := symRun_reloc uwmSymR2ChkB uwmIndepR2ChkB hsubCB u2 hu2pc
          (by simp [Result.obligs, uwmSymR2ChkB.res, Oblig.all])
        set u3 := uwmSymR2ChkB.res.st.toState u2 _ with hu3
        have hu3_regs : ∀ r, u3.getReg r = u1.getReg r := fun r =>
          (SymState.regsPreserved (clob := []) (by decide) u2 _ r (by simp)).trans (hu2_regs r)
        have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemR2ChkB, hmem2]
        have hreg_s3 : RegsPreserved [.x5, .x6, .x7, .x11, .x14, .x26, .x28, .x29] s u3 :=
          fun r hr => (hu3_regs r).trans (hreg_s1 r hr)
        have hu2_7 : u2.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * remK'' + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * b)) := by
          rw [hu2_regs, hregC1 .x7 (by decide), hreg0 .x7 (by decide), hx7 (by omega)]; simp [b]
        have hu2_19 : u2.getReg .x19 = tblBase := by
          rw [hu2_regs, hregC1 .x19 (by decide), hreg0 .x19 (by decide), hx19]
        by_cases hlo : 8 * (2 * b) ≤ 8192 * remK'' + 512 + 8 * (sCur - d)
        · have hultF := t2_ult_tblBase_false htblHi (k := remK'') (sv := sCur - d) (b := b) (by omega) (by omega) (by omega) hlo
          have hu3pc : u3.pc = baseR + BitVec.ofNat 64 (4 * 56) := by
            simp only [hu3, SymState.toState_pc, uwmSymR2ChkB.res, E.eval, CmpOp.eval, hu2_7, hu2_19,
              hultF, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_off baseR _ _ _ rfl
          have hsubC2 : CodeAt image (baseR + BitVec.ofNat 64 (4 * 56)) uwmR2C2 := by
            simpa [uwmR2C2] using CodeAt.sub hcode 56 3 (by decide)
          have hoblC2 : uwmSymR2C2.res.obligs u3 := by
            simp only [Result.obligs, uwmSymR2C2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hu3_regs, ← hu2_regs .x7, hu2_7, BitVec.add_zero, and_true]
            exact dp0_valid htbl8 htblHi (by omega) (by omega) (by omega) hlo
          have hstC2 := symRun_reloc uwmSymR2C2 uwmIndepR2C2 hsubC2 u3 hu3pc hoblC2
          set u4 := uwmSymR2C2.res.st.toState u3 _ with hu4
          have hregC2 : RegsPreserved [.x28, .x29] u3 u4 := SymState.regsPreserved (by decide) u3 _
          have hdpSub2 := dp0_getMem_sub2_any hdp hV (k := remK'') (sv := sCur - d) (d := 2 * b)
            (by omega) (by omega) (by omega) (fun hk0 => by rw [hk0] at hlo; omega)
          have hterm2 : (if 2 * b ≤ sCur - d then BitVec.ofNat 64 (dpCnt w b remK'' 0 (sCur - d - 2 * b)) else 0#64) *
              BitVec.ofNat 64 ((remK'' + 2) * (remK'' + 1) / 2) =
              BitVec.ofNat 64 (dpCnt w b (remK'' + 2) 2 (sCur - d)) := by
            rw [dpCnt_two_eq_mul_zero w b (by omega) (remK'' + 2) (sCur - d),
              show remK'' + 2 - 1 = remK'' + 1 by omega, show remK'' + 2 - 2 = remK'' by omega]
            split_ifs
            · rw [bv_ofNat_mul, Nat.mul_comm]
            · simp
          have hu4_28 : u4.getReg .x28 = BitVec.ofNat 64 cnt := by
            simp only [hu4, SymState.toState_getReg, uwmSymR2C2.res, RegFile.get, E.eval, BinOp.eval,
              hu3_regs, ← hu2_regs .x7, hu2_7, hregC1 .x15 (by decide), hreg0 .x15 (by decide), hx15 (by omega),
              hu1_28, BitVec.add_zero, hmem3, show remK'' + 2 - 1 = remK'' + 1 by omega, b, hdpSub2, hterm2, bv_ofNat_add]
            simp only [cnt, if_neg hdb]; unfold dpAtMost
            simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]; rfl
          exact doCmp hdb u4 11 17 le_rfl le_rfl
            (Steps.of_eq (hst0.trans (hstC1.trans (hstCK.trans (hstCB.trans hstC2))))
              (by simp [uwmSymR2D0.res, uwmSymR2C1.res, uwmSymR2ChkK.res, uwmSymR2ChkB.res, uwmSymR2C2.res])
              (by simp [uwmSymR2D0.res, uwmSymR2C1.res, uwmSymR2ChkK.res, uwmSymR2ChkB.res, uwmSymR2C2.res]))
            (by simp only [hu4, SymState.toState_pc, uwmSymR2C2.res, E.eval]; exact bv_reloc_off baseR _ _ _ rfl)
            hu4_28
            (by rw [hregC2 .x5 (by decide), hu3_regs, hregC1 .x5 (by decide), hreg0 .x5 (by decide), hx5])
            (fun h => by rw [hregC2 .x6 (by decide), hu3_regs, hregC1 .x6 (by decide), hreg0 .x6 (by decide), hx6 h])
            (fun h => by rw [hregC2 .x7 (by decide), hu3_regs, hregC1 .x7 (by decide), hreg0 .x7 (by decide), hx7 h])
            (by rw [hregC2 .x11 (by decide), hu3_regs, hregC1 .x11 (by decide), hreg0 .x11 (by decide), hx11])
            (by rw [hregC2 .x14 (by decide), hu3_regs, hregC1 .x14 (by decide), hreg0 .x14 (by decide), hx14])
            (by rw [hregC2 .x26 (by decide), hu3_regs, hregC1 .x26 (by decide), hreg0 .x26 (by decide), hx26])
            (hreg_s3.trans (hregC2.mono (by decide)) (fun _ h => h) (fun _ h => h))
            (fun a => by rw [SymState.memEq_of_nil uwmMemR2C2, hmem3])
        · have hk0 : remK'' = 0 := by omega
          subst hk0
          have hultT := t2_ult_tblBase_true htblLo (b := b) (sv := sCur - d) (by omega) (by omega)
          have hcnt2_zero : dpCnt w b 2 2 (sCur - d) = 0 := by
            rw [dpCnt_two_eq_mul_zero w b (by omega) 2 (sCur - d), if_neg (by omega)]
          have hcntEq : cnt = dpAtMost w b 2 1 (sCur - d) := by
            simp only [cnt, if_neg hdb]; unfold dpAtMost
            simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte, hcnt2_zero, Nat.add_zero]
          exact doCmp hdb u3 8 11 (by omega) (by omega)
            (Steps.of_eq (hst0.trans (hstC1.trans (hstCK.trans hstCB)))
              (by simp [uwmSymR2D0.res, uwmSymR2C1.res, uwmSymR2ChkK.res, uwmSymR2ChkB.res])
              (by simp [uwmSymR2D0.res, uwmSymR2C1.res, uwmSymR2ChkK.res, uwmSymR2ChkB.res]))
            (by simp only [hu3, SymState.toState_pc, uwmSymR2ChkB.res, E.eval, CmpOp.eval, hu2_7, hu2_19,
                  hultT, ↓reduceIte]; exact bv_reloc_off baseR _ _ _ rfl)
            (by rw [hu3_regs, hu1_28, hcntEq])
            (by rw [hu3_regs, hregC1 .x5 (by decide), hreg0 .x5 (by decide), hx5])
            (fun h => by rw [hu3_regs, hregC1 .x6 (by decide), hreg0 .x6 (by decide), hx6 h])
            (fun h => by rw [hu3_regs, hregC1 .x7 (by decide), hreg0 .x7 (by decide), hx7 h])
            (by rw [hu3_regs, hregC1 .x11 (by decide), hreg0 .x11 (by decide), hx11])
            (by rw [hu3_regs, hregC1 .x14 (by decide), hreg0 .x14 (by decide), hx14])
            (by rw [hu3_regs, hregC1 .x26 (by decide), hreg0 .x26 (by decide), hx26]) hreg_s3 hmem3

private theorem uwm_R2_d_loop {image : Image} {baseR tblBase : Word}
    (hcode : CodeAt image baseR CODE_VF_uwm_R_c2)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    (htblLo : 0x10000 ≤ tblBase.toNat)
    {nh w V remK sCur : Nat}
    (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 66) (hV : V ≤ 560)
    (hremK : remK + 1 ≤ nh) (hsV : sCur ≤ V) :
    ∀ (span d rkR : Nat) (_hspan : d + span = w)
      (_hrk : rkR < dpAtMostSeg w (w - 2) remK 2 sCur d w) (s : MachineState),
      Dp0InMem s tblBase nh w V →
      s.pc = baseR + BitVec.ofNat 64 (4 * 48) →
      s.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d)) →
      (1 ≤ remK → s.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (w - 2))) →
      (2 ≤ remK → s.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * (w - 2)))) →
      s.getReg .x11 = 2#64 →
      s.getReg .x13 = BitVec.ofNat 64 remK →
      s.getReg .x14 = BitVec.ofNat 64 d →
      (2 ≤ remK → s.getReg .x15 = BitVec.ofNat 64 (remK * (remK - 1) / 2)) →
      s.getReg .x19 = tblBase →
      s.getReg .x22 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x26 = BitVec.ofNat 64 rkR →
      s.getReg .x31 = 2#64 →
      let res := unrankAtMostFind w (w - 2) remK 2 sCur rkR d
      let nc := if res.1 = w - 2 then 1 else 2
      ∃ t : MachineState, ∃ st cyc : Nat,
        st ≤ 18 * (res.1 - d) + 12 ∧ cyc ≤ 24 * (res.1 - d) + 18 ∧
        Steps image s st cyc t ∧
        t.pc = baseR + BitVec.ofNat 64 (4 * 71) ∧
        d ≤ res.1 ∧ res.1 < w ∧ res.1 ≤ sCur ∧ res.2 < dpAtMost w (w - 2) remK nc (sCur - res.1) ∧
        t.getReg .x11 = BitVec.ofNat 64 nc ∧
        t.getReg .x14 = BitVec.ofNat 64 res.1 ∧
        t.getReg .x26 = BitVec.ofNat 64 res.2 ∧
        RegsPreserved [.x5, .x6, .x7, .x11, .x14, .x26, .x28, .x29] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro span
  induction span with
  | zero =>
    intro d rkR hspan hrk _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have hdw : d = w := by omega
    subst hdw; unfold dpAtMostSeg at hrk; simp at hrk
  | succ span ih =>
    intro d rkR hspan hrk s hdp hpc hx5 hx6 hx7 hx11 hx13 hx14 hx15 hx19 hx22 hx26 hx31
    have hdw : d < w := by omega
    have hseg := dpAtMostSeg_succ' w (w - 2) remK 2 sCur d w hdw
    have hds : d ≤ sCur := by
      by_contra h
      rw [hseg, if_neg h, Nat.zero_add, dpAtMostSeg_zero_above' _ _ _ _ _ _ _ (by omega)] at hrk; omega
    have hrk64 : rkR < 2 ^ 64 := by
      have h1 : dpAtMostSeg w (w - 2) remK 2 sCur d w ≤ dpAtMost w (w - 2) (remK + 1) 2 sCur := by
        rw [← dpAtMostSeg_full' _ _ _ _ _ (by decide)]; unfold dpAtMostSeg
        exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico (Nat.zero_le d) le_rfl)
      have h2 := dpAtMost_lt_2p63 w (remK + 1) 2 sCur hw2 hw (by omega)
      omega
    obtain ⟨u, st1, cyc1, hbd1, hst1, hupc, hu11, hu14, hu26, huPtr, hreg1, hmem1⟩ :=
      uwm_R2_d_step hcode htbl8 htblHi htblLo hnh hw2 hw hV hremK hsV hdw hds hrk64 s hdp
        hpc hx5 hx6 hx7 hx11 hx13 hx14 hx15 hx19 hx22 hx26 hx31
    set cnt := if d = w - 2 then dpAtMost w (w - 2) remK 1 (sCur - d) else dpAtMost w (w - 2) remK 2 (sCur - d)
    have hfind_unfold : unrankAtMostFind w (w - 2) remK 2 sCur rkR d =
        if rkR < cnt then (d, rkR) else unrankAtMostFind w (w - 2) remK 2 sCur (rkR - cnt) (d + 1) := by
      rw [unrankAtMostFind, if_pos hdw, if_pos hds]; simp [cnt]
    by_cases hlt : rkR < cnt
    · rw [if_pos hlt] at hbd1 hupc hu11 hu14 hu26 hfind_unfold
      have hr2 : rkR < dpAtMost w (w - 2) remK (if d = w - 2 then 1 else 2) (sCur - d) := by
        by_cases hdb : d = w - 2 <;> simpa [cnt, hdb] using hlt
      refine ⟨u, st1, cyc1, by simp only [hfind_unfold]; omega, by simp only [hfind_unfold]; omega,
        hst1, hupc, by simp only [hfind_unfold]; omega, by simp only [hfind_unfold]; exact hdw,
        by simp only [hfind_unfold]; exact hds, by simpa only [hfind_unfold] using hr2,
        by simpa only [hfind_unfold] using hu11, by simpa only [hfind_unfold] using hu14,
        by simpa only [hfind_unfold] using hu26, hreg1, hmem1⟩
    · rw [if_neg hlt] at hbd1 hupc hu11 hu14 hu26 hfind_unfold
      have hrk' : rkR - cnt < dpAtMostSeg w (w - 2) remK 2 sCur (d + 1) w := by
        rw [hseg, if_pos hds] at hrk
        simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte, show (2 : Nat) - 1 = 1 by decide] at hrk; omega
      have hd1s : d + 1 ≤ sCur := by
        by_contra h
        rw [dpAtMostSeg_zero_above' _ _ _ _ _ _ _ (by omega)] at hrk'; omega
      obtain ⟨hu5, hu6, hu7⟩ := huPtr hlt hd1s
      have hdpU : Dp0InMem u tblBase nh w V := fun k hk =>
        ⟨fun j hj => by rw [hmem1]; exact (hdp k hk).1 j hj,
         fun sv hsv => by rw [hmem1]; exact (hdp k hk).2.1 sv hsv,
         fun sv hlo hhi => by rw [hmem1]; exact (hdp k hk).2.2 sv hlo hhi⟩
      obtain ⟨t, stT, cycT, hstT_le, hcycT_le, hstT, htpc, hres1_ge, hres1_lt, hres1_le, hres2,
              ht11, ht14, ht26, hregT, hmemT⟩ :=
        ih (d + 1) (rkR - cnt) (by omega) hrk' u hdpU hupc hu5 hu6 hu7 hu11
          (by rw [hreg1 .x13 (by decide), hx13]) hu14 (fun h => by rw [hreg1 .x15 (by decide), hx15 h])
          (by rw [hreg1 .x19 (by decide), hx19]) (by rw [hreg1 .x22 (by decide), hx22]) hu26
          (by rw [hreg1 .x31 (by decide), hx31])
      refine ⟨t, st1 + stT, cyc1 + cycT,
        by simp only [hfind_unfold]; omega, by simp only [hfind_unfold]; omega,
        hst1.trans hstT, htpc,
        by simp only [hfind_unfold]; omega, by simpa only [hfind_unfold] using hres1_lt,
        by simpa only [hfind_unfold] using hres1_le, by simpa only [hfind_unfold] using hres2,
        by simpa only [hfind_unfold] using ht11, by simpa only [hfind_unfold] using ht14,
        by simpa only [hfind_unfold] using ht26,
        hreg1.trans hregT (fun _ h => h) (fun _ h => h),
        fun a => by rw [hmemT, hmem1]⟩

/-! ### Single Outer Digit Dispatch (`[6..70]` → `[71]`) -/

private def uwmRDigitClob : List Reg :=
  [.x5, .x6, .x7, .x11, .x13, .x14, .x15, .x26, .x28, .x29, .x30, .x31]

private theorem uwm_R_digit_spec {image : Image} {baseR tblBase : Word}
    (hcode : CodeAt image baseR CODE_VF_uwm_R_c2)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    (htblLo : 0x10000 ≤ tblBase.toNat)
    {nh w V l1 rem i maxC sCur rkR : Nat}
    (hnh : nh ≤ 11) (hl1 : l1 ≤ nh) (hw2 : 2 ≤ w) (hw : w ≤ 66) (hV : V ≤ 560)
    (hi : i + rem + 1 = l1) (hmax : maxC ≤ 2) (hsV : sCur ≤ V)
    (hrk : rkR < dpAtMost w (w - 2) (rem + 1) maxC sCur)
    (s : MachineState) (hdp : Dp0InMem s tblBase nh w V)
    (hpc  : s.pc = baseR + BitVec.ofNat 64 (4 * 6))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 sCur)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 maxC)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 i)
    (hx19 : s.getReg .x19 = tblBase)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 l1)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (w - 2))
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 rkR) :
    let res := unrankAtMostFind w (w - 2) rem maxC sCur rkR 0
    let nc := if res.1 = w - 2 then maxC - 1 else maxC
    ∃ t : MachineState, ∃ st cyc : Nat,
      st  ≤ (if maxC = 0 then 7 * res.1 + 12 else if maxC = 1 then 12 * res.1 + 22 else 18 * res.1 + 32) ∧
      cyc ≤ (if maxC = 0 then 7 * res.1 + 12 else if maxC = 1 then 15 * res.1 + 25 else 24 * res.1 + 41) ∧
      Steps image s st cyc t ∧
      t.pc = baseR + BitVec.ofNat 64 (4 * 71) ∧
      res.1 < w ∧ res.1 ≤ sCur ∧ res.2 < dpAtMost w (w - 2) rem nc (sCur - res.1) ∧
      t.getReg .x11 = BitVec.ofNat 64 nc ∧
      t.getReg .x14 = BitVec.ofNat 64 res.1 ∧
      t.getReg .x26 = BitVec.ofNat 64 res.2 ∧
      RegsPreserved uwmRDigitClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsubI : CodeAt image (baseR + BitVec.ofNat 64 (4 * 6)) uwmRInit := by
    simpa [uwmRInit] using CodeAt.sub hcode 6 9 (by decide)
  have hstI := symRun_reloc uwmSymRInit uwmIndepRInit hsubI s hpc
    (by simp [Result.obligs, uwmSymRInit.res, Oblig.all])
  set u1 := uwmSymRInit.res.st.toState s _ with hu1
  have hregI : RegsPreserved [.x5, .x6, .x13, .x14] s u1 := SymState.regsPreserved (by decide) s _
  have hmemI : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemRInit s _
  have hremEq : BitVec.ofNat 64 l1 - BitVec.ofNat 64 i + (18446744073709551615#64 : Word) = BitVec.ofNat 64 rem := by
    rw [bv_ofNat_sub (by omega) (by omega), show l1 - i = rem + 1 by omega,
      show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
      bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)]
    rfl
  have hsh13 : BitVec.ofNat 64 rem <<< 13 = BitVec.ofNat 64 (8192 * rem) := by
    rw [bv_shl_ofNat_eq rem 13 (by decide) (by omega), show rem * 2 ^ 13 = 8192 * rem by omega]
  have hsh3s : BitVec.ofNat 64 sCur <<< 3 = BitVec.ofNat 64 (8 * sCur) := by
    rw [bv_shl_ofNat_eq sCur 3 (by decide) (by omega), show sCur * 2 ^ 3 = 8 * sCur by omega]
  have hu1_13 : u1.getReg .x13 = BitVec.ofNat 64 rem := by
    simp only [hu1, SymState.toState_getReg, uwmSymRInit.res, RegFile.get, E.eval, BinOp.eval, hx12, hx21, hremEq]
  have hu1_5 : u1.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * rem + 512 + 8 * (sCur - 0)) := by
    simp only [hu1, SymState.toState_getReg, uwmSymRInit.res, RegFile.get, E.eval, BinOp.eval,
      hx10, hx12, hx19, hx21, hremEq, show (13#64 : Word).toNat % 64 = 13 from rfl,
      show (3#64 : Word).toNat % 64 = 3 from rfl, hsh13, hsh3s, Nat.sub_zero]
    rw [show (512#64 : Word) = BitVec.ofNat 64 512 from rfl, BitVec.add_assoc tblBase, bv_ofNat_add,
      BitVec.add_assoc tblBase, bv_ofNat_add]
  have hu1_14 : u1.getReg .x14 = 0#64 := by simp [hu1, uwmSymRInit.res, RegFile.get, E.eval]
  have hdp1 : Dp0InMem u1 tblBase nh w V := fun k hk =>
    ⟨fun j hj => by rw [hmemI]; exact (hdp k hk).1 j hj,
     fun sv hsv => by rw [hmemI]; exact (hdp k hk).2.1 sv hsv,
     fun sv hlo hhi => by rw [hmemI]; exact (hdp k hk).2.2 sv hlo hhi⟩
  have hrkSeg : rkR < dpAtMostSeg w (w - 2) rem maxC sCur 0 w := by rw [dpAtMostSeg_full' _ _ _ _ _ hmax]; exact hrk
  rcases (show maxC = 0 ∨ maxC = 1 ∨ maxC = 2 by omega) with rfl | rfl | rfl
  · -- `maxC = 0`
    have hu1pc : u1.pc = baseR + BitVec.ofNat 64 (4 * 15) := by
      simp only [hu1, SymState.toState_pc, uwmSymRInit.res, E.eval, CmpOp.eval, hx11,
        show BitVec.ofNat 64 0 = 0#64 from rfl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off baseR _ _ _ rfl
    obtain ⟨t, stD, cycD, hstD, hcycD, hstR, htpc, _, hdLt, hdLe, hres2, ht11, ht14, ht26, hregD, hmemD⟩ :=
      uwm_R0_d_loop hcode htbl8 htblHi hnh hw2 hw hV (by omega) hsV w 0 rkR (by omega) hrkSeg u1 hdp1
        hu1pc hu1_5 (by rw [hregI .x11 (by decide), hx11]) hu1_14
        (by rw [hregI .x22 (by decide), hx22]) (by rw [hregI .x26 (by decide), hx26])
    exact ⟨t, 9 + stD, 9 + cycD,
      by simp only [↓reduceIte, Nat.sub_zero] at hstD ⊢; omega,
      by simp only [↓reduceIte, Nat.sub_zero] at hcycD ⊢; omega,
      Steps.of_eq (hstI.trans hstR) (by simp [uwmSymRInit.res]) (by simp [uwmSymRInit.res]),
      htpc, hdLt, hdLe, by simpa only [Nat.zero_sub, ite_self] using hres2,
      by simpa only [Nat.zero_sub, ite_self] using ht11, ht14, ht26,
      (hregI.mono (by decide)).trans (hregD.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [hmemD, hmemI]⟩
  · -- `maxC = 1`
    have hu1pc : u1.pc = baseR + BitVec.ofNat 64 (4 * 22) := by
      simp only [hu1, SymState.toState_pc, uwmSymRInit.res, E.eval, CmpOp.eval, hx11,
        show (BitVec.ofNat 64 1 != 0#64) = true from rfl, ↓reduceIte]
      exact bv_reloc_off baseR _ _ _ rfl
    have hsubCp : CodeAt image (baseR + BitVec.ofNat 64 (4 * 22)) uwmRCpos := by
      simpa [uwmRCpos] using CodeAt.sub hcode 22 6 (by decide)
    have hstCp := symRun_reloc uwmSymRCpos uwmIndepRCpos hsubCp u1 hu1pc
      (by simp [Result.obligs, uwmSymRCpos.res, Oblig.all])
    set u2 := uwmSymRCpos.res.st.toState u1 _ with hu2
    have hregCp : RegsPreserved [.x6, .x30, .x31] u1 u2 := SymState.regsPreserved (by decide) u1 _
    have hmemCp : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemRCpos, hmemI]
    have hsh3b : BitVec.ofNat 64 (w - 2) <<< 3 = BitVec.ofNat 64 (8 * (w - 2)) := by
      rw [bv_shl_ofNat_eq (w - 2) 3 (by decide) (by omega), show (w - 2) * 2 ^ 3 = 8 * (w - 2) by omega]
    have hu2_6 : 1 ≤ rem → u2.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (rem - 1) + 512 + 8 * (sCur - 0)) - BitVec.ofNat 64 (8 * (w - 2)) := fun hr1 => by
      simp only [hu2, SymState.toState_getReg, uwmSymRCpos.res, RegFile.get, E.eval, BinOp.eval,
        hu1_5, hregI .x22 (by decide), hx22, show (3#64 : Word).toNat % 64 = 3 from rfl, hsh3b, Nat.sub_zero]
      rw [show (8192#64 : Word) = BitVec.ofNat 64 8192 from rfl, bv_ofNat_add,
        add_sub_assoc, bv_ofNat_sub (by omega) (by omega),
        show 8192 * rem + 512 + 8 * sCur - (8 * (w - 2) + 8192) = 8192 * (rem - 1) + 512 + 8 * sCur - 8 * (w - 2) by omega,
        ← bv_ofNat_sub (by omega) (by omega), ← add_sub_assoc]
    have hu2pc : u2.pc = baseR + BitVec.ofNat 64 (4 * 28) := by
      simp only [hu2, SymState.toState_pc, uwmSymRCpos.res, E.eval, CmpOp.eval, hregI .x11 (by decide), hx11,
        show (BitVec.ofNat 64 1 != 1#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off baseR _ _ _ rfl
    have hdp2 : Dp0InMem u2 tblBase nh w V := fun k hk =>
      ⟨fun j hj => by rw [hmemCp]; exact (hdp k hk).1 j hj,
       fun sv hsv => by rw [hmemCp]; exact (hdp k hk).2.1 sv hsv,
       fun sv hlo hhi => by rw [hmemCp]; exact (hdp k hk).2.2 sv hlo hhi⟩
    obtain ⟨t, stD, cycD, hstD, hcycD, hstR, htpc, _, hdLt, hdLe, hres2, ht11, ht14, ht26, hregD, hmemD⟩ :=
      uwm_R1_d_loop hcode htbl8 htblHi hnh hw2 hw hV (by omega) hsV w 0 rkR (by omega) hrkSeg u2 hdp2
        hu2pc (by rw [hregCp .x5 (by decide), hu1_5]) hu2_6
        (by rw [hregCp .x11 (by decide), hregI .x11 (by decide), hx11])
        (by rw [hregCp .x13 (by decide), hu1_13])
        (by rw [hregCp .x14 (by decide), hu1_14])
        (by rw [hregCp .x22 (by decide), hregI .x22 (by decide), hx22])
        (by rw [hregCp .x26 (by decide), hregI .x26 (by decide), hx26])
    exact ⟨t, 9 + 6 + stD, 9 + 6 + cycD,
      by simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_zero] at hstD ⊢; omega,
      by simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_zero] at hcycD ⊢; omega,
      Steps.of_eq (hstI.trans (hstCp.trans hstR))
        (by simp [uwmSymRInit.res, uwmSymRCpos.res]; omega)
        (by simp [uwmSymRInit.res, uwmSymRCpos.res]; omega),
      htpc, hdLt, hdLe, by simpa only [Nat.sub_self] using hres2,
      by simpa only [Nat.sub_self] using ht11, ht14, ht26,
      ((hregI.mono (by decide)).trans (hregCp.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregD.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [hmemD, hmemCp]⟩
  · -- `maxC = 2`
    have hu1pc : u1.pc = baseR + BitVec.ofNat 64 (4 * 22) := by
      simp only [hu1, SymState.toState_pc, uwmSymRInit.res, E.eval, CmpOp.eval, hx11,
        show (BitVec.ofNat 64 2 != 0#64) = true from rfl, ↓reduceIte]
      exact bv_reloc_off baseR _ _ _ rfl
    have hsubCp : CodeAt image (baseR + BitVec.ofNat 64 (4 * 22)) uwmRCpos := by
      simpa [uwmRCpos] using CodeAt.sub hcode 22 6 (by decide)
    have hstCp := symRun_reloc uwmSymRCpos uwmIndepRCpos hsubCp u1 hu1pc
      (by simp [Result.obligs, uwmSymRCpos.res, Oblig.all])
    set u2 := uwmSymRCpos.res.st.toState u1 _ with hu2
    have hregCp : RegsPreserved [.x6, .x30, .x31] u1 u2 := SymState.regsPreserved (by decide) u1 _
    have hmemCp : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemRCpos, hmemI]
    have hsh3b : BitVec.ofNat 64 (w - 2) <<< 3 = BitVec.ofNat 64 (8 * (w - 2)) := by
      rw [bv_shl_ofNat_eq (w - 2) 3 (by decide) (by omega), show (w - 2) * 2 ^ 3 = 8 * (w - 2) by omega]
    have hu2_30 : u2.getReg .x30 = BitVec.ofNat 64 (8192 + 8 * (w - 2)) := by
      simp only [hu2, SymState.toState_getReg, uwmSymRCpos.res, RegFile.get, E.eval, BinOp.eval,
        hregI .x22 (by decide), hx22, show (3#64 : Word).toNat % 64 = 3 from rfl, hsh3b]
      rw [show (8192#64 : Word) = BitVec.ofNat 64 8192 from rfl, bv_ofNat_add, Nat.add_comm]
    have hu2_6 : 1 ≤ rem → u2.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (rem - 1) + 512 + 8 * (sCur - 0)) - BitVec.ofNat 64 (8 * (w - 2)) := fun hr1 => by
      simp only [hu2, SymState.toState_getReg, uwmSymRCpos.res, RegFile.get, E.eval, BinOp.eval,
        hu1_5, hregI .x22 (by decide), hx22, show (3#64 : Word).toNat % 64 = 3 from rfl, hsh3b, Nat.sub_zero]
      rw [show (8192#64 : Word) = BitVec.ofNat 64 8192 from rfl, bv_ofNat_add,
        add_sub_assoc, bv_ofNat_sub (by omega) (by omega),
        show 8192 * rem + 512 + 8 * sCur - (8 * (w - 2) + 8192) = 8192 * (rem - 1) + 512 + 8 * sCur - 8 * (w - 2) by omega,
        ← bv_ofNat_sub (by omega) (by omega), ← add_sub_assoc]
    have hu2pc : u2.pc = baseR + BitVec.ofNat 64 (4 * 43) := by
      simp only [hu2, SymState.toState_pc, uwmSymRCpos.res, E.eval, CmpOp.eval, hregI .x11 (by decide), hx11,
        show (BitVec.ofNat 64 2 != 1#64) = true from rfl, ↓reduceIte]
      exact bv_reloc_off baseR _ _ _ rfl
    have hsubC2 : CodeAt image (baseR + BitVec.ofNat 64 (4 * 43)) uwmRC2Init := by
      simpa [uwmRC2Init] using CodeAt.sub hcode 43 5 (by decide)
    have hstC2 := symRun_reloc uwmSymRC2Init uwmIndepRC2Init hsubC2 u2 hu2pc
      (by simp [Result.obligs, uwmSymRC2Init.res, Oblig.all])
    set u3 := uwmSymRC2Init.res.st.toState u2 _ with hu3
    have hregC2 : RegsPreserved [.x7, .x15, .x31] u2 u3 := SymState.regsPreserved (by decide) u2 _
    have hmemC2 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemRC2Init, hmemCp]
    have hu3_7 : 2 ≤ rem → u3.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (rem - 2) + 512 + 8 * (sCur - 0)) - BitVec.ofNat 64 (8 * (2 * (w - 2))) := fun hr2 => by
      simp only [hu3, SymState.toState_getReg, uwmSymRC2Init.res, RegFile.get, E.eval, BinOp.eval,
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
      simp only [hu3, SymState.toState_getReg, uwmSymRC2Init.res, RegFile.get, E.eval, BinOp.eval,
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
    obtain ⟨t, stD, cycD, hstD, hcycD, hstR, htpc, _, hdLt, hdLe, hres2, ht11, ht14, ht26, hregD, hmemD⟩ :=
      uwm_R2_d_loop hcode htbl8 htblHi htblLo hnh hw2 hw hV (by omega) hsV w 0 rkR (by omega) hrkSeg u3 hdp3
        (by simp only [hu3, SymState.toState_pc, uwmSymRC2Init.res, E.eval]; exact bv_reloc_off baseR _ _ _ rfl)
        (by rw [hregC2 .x5 (by decide), hregCp .x5 (by decide), hu1_5])
        (fun h => by rw [hregC2 .x6 (by decide), hu2_6 h])
        hu3_7
        (by rw [hregC2 .x11 (by decide), hregCp .x11 (by decide), hregI .x11 (by decide), hx11])
        (by rw [hregC2 .x13 (by decide), hregCp .x13 (by decide), hu1_13])
        (by rw [hregC2 .x14 (by decide), hregCp .x14 (by decide), hu1_14])
        hu3_15
        (by rw [hregC2 .x19 (by decide), hregCp .x19 (by decide), hregI .x19 (by decide), hx19])
        (by rw [hregC2 .x22 (by decide), hregCp .x22 (by decide), hregI .x22 (by decide), hx22])
        (by rw [hregC2 .x26 (by decide), hregCp .x26 (by decide), hregI .x26 (by decide), hx26])
        (by simp [hu3, uwmSymRC2Init.res, RegFile.get, E.eval])
    exact ⟨t, 9 + 6 + 5 + stD, 9 + 6 + 8 + cycD,
      by simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte, Nat.sub_zero] at hstD ⊢; omega,
      by simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte, Nat.sub_zero] at hcycD ⊢; omega,
      Steps.of_eq (hstI.trans (hstCp.trans (hstC2.trans hstR)))
        (by simp [uwmSymRInit.res, uwmSymRCpos.res, uwmSymRC2Init.res]; omega)
        (by simp [uwmSymRInit.res, uwmSymRCpos.res, uwmSymRC2Init.res]; omega),
      htpc, hdLt, hdLe, by simpa only [show (2 : Nat) - 1 = 1 by decide] using hres2,
      by simpa only [show (2 : Nat) - 1 = 1 by decide] using ht11, ht14, ht26,
      (((hregI.mono (by decide)).trans (hregCp.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregC2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans (hregD.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [hmemD, hmemC2]⟩

/-! ### Right Half Outer Loop (`CODE_VF_uwm_R_c2`, `[6..78]`) -/

/-- Right half outer loop `uwm_R_c2` (`base + 0x1654#64 + 4 * 6`, `[6..78]`):
    stores `unrankAtMost` into `ADDR_WOTS_DIGS[l0+i..l0+l1-1]` and jumps back to `base + 4 * 213`. -/
theorem uwm_R_loop_spec {image : Image} {base tblBase : Word}
    (hcodeR : CodeAt image (base + 0x1654#64) CODE_VF_uwm_R_c2)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    (htblLo : 0x10000 ≤ tblBase.toNat)
    {nh w V l0 l1 : Nat} (hnh : nh ≤ 11) (hl1 : l1 ≤ nh) (hl01 : l0 + l1 ≤ 22)
    (hw2 : 2 ≤ w) (hw : w ≤ 66) (hV : V ≤ 560) :
    ∀ (rem i maxC sCur rkR : Nat) (_hi : i + rem + 1 = l1) (_hmax : maxC ≤ 2) (_hsV : sCur ≤ V)
      (_hrk : rkR < dpAtMost w (w - 2) (rem + 1) maxC sCur) (s : MachineState),
      Dp0InMem s tblBase nh w V →
      s.pc = base + 0x1654#64 + BitVec.ofNat 64 (4 * 6) →
      s.getReg .x10 = BitVec.ofNat 64 sCur →
      s.getReg .x11 = BitVec.ofNat 64 maxC →
      s.getReg .x12 = BitVec.ofNat 64 i →
      s.getReg .x19 = tblBase →
      s.getReg .x20 = BitVec.ofNat 64 l0 →
      s.getReg .x21 = BitVec.ofNat 64 l1 →
      s.getReg .x22 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x26 = BitVec.ofNat 64 rkR →
      s.getReg .x27 = ADDR_WOTS_DIGS →
      let out := unrankAtMost w (w - 2) (rem + 1) maxC sCur rkR
      ∃ t : MachineState, ∃ st cyc : Nat,
        st  ≤ (if maxC = 0 then 7 * sCur + 19 * (rem + 1) + 1
               else if maxC = 1 then 12 * sCur + 29 * (rem + 1) + 1
               else 18 * sCur + 39 * (rem + 1) + 1) ∧
        cyc ≤ (if maxC = 0 then 7 * sCur + 19 * (rem + 1) + 1
               else if maxC = 1 then 15 * sCur + 32 * (rem + 1) + 1
               else 24 * sCur + 48 * (rem + 1) + 1) ∧
        Steps image s st cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 213) ∧
        (∀ j < rem + 1, t.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (l0 + i + j))) =
          BitVec.ofNat 64 (out.getD j 0)) ∧
        RegsPreserved uwmRClob s t ∧
        MemEqOutside [(0x1260 + 8 * (l0 + i), 0x1260 + 8 * (l0 + l1))] s t := by
  set baseR := base + 0x1654#64
  intro rem
  induction rem with
  | zero =>
    intro i maxC sCur rkR hi hmax hsV hrk s hdp hpc hx10 hx11 hx12 hx19 hx20 hx21 hx22 hx26 hx27
    obtain ⟨u2, stD, cycD, hstD, hcycD, hstD_s, hu2pc, hdLt, hdLe, hres2, hu2_11, hu2_14, hu2_26, hregD, hmemD⟩ :=
      uwm_R_digit_spec (rem := 0) (i := i) hcodeR htbl8 htblHi htblLo hnh hl1 hw2 hw hV hi hmax hsV hrk s hdp hpc
        hx10 hx11 hx12 hx19 hx21 hx22 hx26
    set res := unrankAtMostFind w (w - 2) 0 maxC sCur rkR 0
    have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 i := by rw [hregD .x12 (by decide), hx12]
    have hu2_20 : u2.getReg .x20 = BitVec.ofNat 64 l0 := by rw [hregD .x20 (by decide), hx20]
    have hu2_21 : u2.getReg .x21 = BitVec.ofNat 64 l1 := by rw [hregD .x21 (by decide), hx21]
    have hu2_27 : u2.getReg .x27 = ADDR_WOTS_DIGS := by rw [hregD .x27 (by decide), hx27]
    have hli8 : (BitVec.ofNat 64 l0 + BitVec.ofNat 64 i) <<< 3 = BitVec.ofNat 64 (8 * (l0 + i)) := by
      rw [bv_ofNat_add, bv_shl_ofNat_eq (l0 + i) 3 (by decide) (by omega), show (l0 + i) * 2 ^ 3 = 8 * (l0 + i) by omega]
    have haddr_toNat : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (l0 + i))).toNat = 0x1260 + 8 * (l0 + i) := by
      rw [BitVec.toNat_add, show ADDR_WOTS_DIGS.toNat = 0x1260 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsubP : CodeAt image (baseR + BitVec.ofNat 64 (4 * 71)) uwmRPickKeep := by
      simpa [uwmRPickKeep] using CodeAt.sub hcodeR 71 7 (by decide)
    have hoblP : uwmSymRPickKeep.res.obligs u2 := by
      simp only [Result.obligs, uwmSymRPickKeep.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu2_12, hu2_20, hu2_27, show (3#64 : Word).toNat % 64 = 3 from rfl, hli8, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [haddr_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddr_toNat]; omega)
    have hstP := symRun_reloc uwmSymRPickKeep uwmIndepRPickKeep hsubP u2 hu2pc hoblP
    set u3 := uwmSymRPickKeep.res.st.toState u2 _ with hu3
    have hregP : RegsPreserved [.x10, .x12, .x29] u2 u3 := SymState.regsPreserved (by decide) u2 _
    have hultF : (BitVec.ofNat 64 i + 1#64).ult (BitVec.ofNat 64 l1) = false := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, show i + 1 = l1 by omega, BitVec.ult]; simp
    have hu3pc : u3.pc = baseR + BitVec.ofNat 64 (4 * 78) := by
      simp only [hu3, SymState.toState_pc, uwmSymRPickKeep.res, E.eval, BinOp.eval, CmpOp.eval,
        hu2_12, hu2_21, hultF, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off baseR _ _ _ rfl
    have hf_exit : fetch image u3 = some (.base (.JAL .x0 0x1febc8#21)) := by
      rw [CodeAt.fetch_at hcodeR 78 _ uwmR_exit_insn u3 hu3pc, decode_uwmR_exit]
    have hstE := steps_of_jal_x0 hf_exit
    set t := u3.setPC (u3.pc + signExtend21 0x1febc8#21) with ht
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * 213) := by
      change u3.pc + signExtend21 0x1febc8#21 = base + BitVec.ofNat 64 (4 * 213)
      rw [hu3pc]; dsimp only [baseR]
      rw [BitVec.add_assoc, BitVec.add_assoc,
        show (0x1654#64 : Word) + (BitVec.ofNat 64 (4 * 78) + signExtend21 0x1febc8#21) = BitVec.ofNat 64 (4 * 213) by decide]
    refine ⟨t, stD + 7 + 1, cycD + 7 + 1,
      by split_ifs at hstD ⊢ <;> omega,
      by split_ifs at hcycD ⊢ <;> omega,
      Steps.of_eq (hstD_s.trans (hstP.trans hstE))
        (by rw [show uwmSymRPickKeep.res.steps = 7 from rfl])
        (by rw [show uwmSymRPickKeep.res.cycles = 7 from rfl]),
      htpc,
      fun j hj => by
        have hj0 : j = 0 := by omega
        subst hj0; rw [Nat.add_zero]
        simp only [ht, MachineState.getMem_setPC, hu3, SymState.toState_getMem, uwmSymRPickKeep.res,
          memEval, Addr.eval, E.eval, BinOp.eval, hu2_12, hu2_14, hu2_20, hu2_27,
          show (3#64 : Word).toNat % 64 = 3 from rfl, hli8, BitVec.add_zero, ↓reduceIte]
        rfl,
      fun r hr => by rw [ht, MachineState.getReg_setPC]; exact (hregP.mono (by decide) r hr).trans (hregD.mono (by decide) r hr),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [ht, MachineState.getMem_setPC, hu3, SymState.toState_getMem, memEval_eq_of_ne u2 _ a (by
          intro kv hkv; simp only [uwmSymRPickKeep.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
          simp only [Addr.eval, E.eval, BinOp.eval, hu2_12, hu2_20, hu2_27, show (3#64 : Word).toNat % 64 = 3 from rfl,
            hli8, BitVec.add_zero, haddr_toNat] at h1; omega), hmemD]⟩
  | succ rem ih =>
    intro i maxC sCur rkR hi hmax hsV hrk s hdp hpc hx10 hx11 hx12 hx19 hx20 hx21 hx22 hx26 hx27
    obtain ⟨u2, stD, cycD, hstD, hcycD, hstD_s, hu2pc, hdLt, hdLe, hres2, hu2_11, hu2_14, hu2_26, hregD, hmemD⟩ :=
      uwm_R_digit_spec (rem := rem + 1) (i := i) hcodeR htbl8 htblHi htblLo hnh hl1 hw2 hw hV hi hmax hsV hrk s hdp hpc
        hx10 hx11 hx12 hx19 hx21 hx22 hx26
    set res := unrankAtMostFind w (w - 2) (rem + 1) maxC sCur rkR 0
    set nc := if res.1 = w - 2 then maxC - 1 else maxC
    have hu2_10 : u2.getReg .x10 = BitVec.ofNat 64 sCur := by rw [hregD .x10 (by decide), hx10]
    have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 i := by rw [hregD .x12 (by decide), hx12]
    have hu2_19 : u2.getReg .x19 = tblBase := by rw [hregD .x19 (by decide), hx19]
    have hu2_20 : u2.getReg .x20 = BitVec.ofNat 64 l0 := by rw [hregD .x20 (by decide), hx20]
    have hu2_21 : u2.getReg .x21 = BitVec.ofNat 64 l1 := by rw [hregD .x21 (by decide), hx21]
    have hu2_22 : u2.getReg .x22 = BitVec.ofNat 64 (w - 2) := by rw [hregD .x22 (by decide), hx22]
    have hu2_27 : u2.getReg .x27 = ADDR_WOTS_DIGS := by rw [hregD .x27 (by decide), hx27]
    have hli8 : (BitVec.ofNat 64 l0 + BitVec.ofNat 64 i) <<< 3 = BitVec.ofNat 64 (8 * (l0 + i)) := by
      rw [bv_ofNat_add, bv_shl_ofNat_eq (l0 + i) 3 (by decide) (by omega), show (l0 + i) * 2 ^ 3 = 8 * (l0 + i) by omega]
    have haddr_toNat : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (l0 + i))).toNat = 0x1260 + 8 * (l0 + i) := by
      rw [BitVec.toNat_add, show ADDR_WOTS_DIGS.toNat = 0x1260 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsubP : CodeAt image (baseR + BitVec.ofNat 64 (4 * 71)) uwmRPickKeep := by
      simpa [uwmRPickKeep] using CodeAt.sub hcodeR 71 7 (by decide)
    have hoblP : uwmSymRPickKeep.res.obligs u2 := by
      simp only [Result.obligs, uwmSymRPickKeep.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu2_12, hu2_20, hu2_27, show (3#64 : Word).toNat % 64 = 3 from rfl, hli8, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [haddr_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddr_toNat]; omega)
    have hstP := symRun_reloc uwmSymRPickKeep uwmIndepRPickKeep hsubP u2 hu2pc hoblP
    set u3 := uwmSymRPickKeep.res.st.toState u2 _ with hu3
    have hregP : RegsPreserved [.x10, .x12, .x29] u2 u3 := SymState.regsPreserved (by decide) u2 _
    have hmemP : MemEqOutside [(0x1260 + 8 * (l0 + i), 0x1260 + 8 * (l0 + i + 1))] s u3 := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu3, SymState.toState_getMem, memEval_eq_of_ne u2 _ a (by
        intro kv hkv; simp only [uwmSymRPickKeep.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hu2_12, hu2_20, hu2_27, show (3#64 : Word).toNat % 64 = 3 from rfl,
          hli8, BitVec.add_zero, haddr_toNat] at h1; omega), hmemD]
    have hdp3 : Dp0InMem u3 tblBase nh w V :=
      hdp.of_memEqOutside hmemP hV hnh htblHi (by intro r hr; simp at hr; subst hr; left; omega)
    have hultT : (BitVec.ofNat 64 i + 1#64).ult (BitVec.ofNat 64 l1) = true := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ult_eq,
        bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), decide_eq_true (by omega)]
    have hu3_slot : u3.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (l0 + i))) = BitVec.ofNat 64 res.1 := by
      simp only [hu3, SymState.toState_getMem, uwmSymRPickKeep.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hu2_12, hu2_14, hu2_20, hu2_27, show (3#64 : Word).toNat % 64 = 3 from rfl, hli8, BitVec.add_zero, ↓reduceIte]
    have hu3pc : u3.pc = baseR + BitVec.ofNat 64 (4 * 6) := by
      simp only [hu3, SymState.toState_pc, uwmSymRPickKeep.res, E.eval, BinOp.eval, CmpOp.eval,
        hu2_12, hu2_21, hultT, ↓reduceIte]
      exact bv_reloc_off baseR _ _ _ (by decide)
    have hnc_le : nc ≤ maxC := by dsimp only [nc]; split_ifs <;> omega
    obtain ⟨t, stT, cycT, hstT_le, hcycT_le, hstT, htpc, htMem, hregT, hmemT⟩ :=
      ih (i + 1) nc (sCur - res.1) res.2 (by omega) (by omega) (by omega) hres2 u3 hdp3 hu3pc
        (by simp only [hu3, SymState.toState_getReg, uwmSymRPickKeep.res, RegFile.get, E.eval, BinOp.eval,
              hu2_10, hu2_14]; exact bv_ofNat_sub hdLe (by omega))
        (by rw [hregP .x11 (by decide), hu2_11])
        (by simp only [hu3, SymState.toState_getReg, uwmSymRPickKeep.res, RegFile.get, E.eval, BinOp.eval,
              hu2_12, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add])
        (by rw [hregP .x19 (by decide), hu2_19]) (by rw [hregP .x20 (by decide), hu2_20])
        (by rw [hregP .x21 (by decide), hu2_21]) (by rw [hregP .x22 (by decide), hu2_22])
        (by rw [hregP .x26 (by decide), hu2_26]) (by rw [hregP .x27 (by decide), hu2_27])
    refine ⟨t, stD + 7 + stT, cycD + 7 + cycT,
      by split_ifs at hstD hstT_le ⊢ <;> omega,
      by split_ifs at hcycD hcycT_le ⊢ <;> omega,
      Steps.of_eq (hstD_s.trans (hstP.trans hstT))
        (by rw [show uwmSymRPickKeep.res.steps = 7 from rfl]; omega)
        (by rw [show uwmSymRPickKeep.res.cycles = 7 from rfl]; omega),
      htpc,
      fun j hj => by
        cases j with
        | zero =>
          rw [Nat.add_zero, hmemT _ (by intro r hr; simp at hr; subst hr; left; rw [haddr_toNat]; omega), hu3_slot]
          rfl
        | succ j' =>
          have h := htMem j' (by omega)
          rw [show l0 + i + (j' + 1) = l0 + (i + 1) + j' by omega, h]; rfl,
      ((hregD.mono (by decide)).trans (hregP.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans hregT (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [hmemT a (by intro r hr; simp at hr; subst hr; omega),
          hmemP a (by intro r hr; simp at hr; subst hr; omega)]⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsRight
