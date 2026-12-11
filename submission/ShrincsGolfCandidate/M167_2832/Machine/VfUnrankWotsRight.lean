import ShrincsGolfCandidate.M167_2832.Machine.VfWotsMath
import ShrincsGolfCandidate.M167_2832.Machine.MemPreds

/-!
# `M167_2832` WOTS+C MitM Unranking: Right Half Loop (`VfUnrankWotsRight.lean`)

Proves the lexicographic right-half unranking loop in `CODE_unrank_wots_mitm` (`0x1810`):
- `uwm_R_loop_spec` (`[324..381]`): unranks `WotsCode.unrankAtMost w (w - 2) l1 maxC s1 rkR`
  for `maxC ∈ {0, 1, 2}` into `ADDR_WOTS_DIGS[l0..l0+l1-1]` with sharp cycle bound
  `≤ 28 * s1 + 48 * l1`.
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

def uwmRClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x26, .x28, .x29, .x30]

private abbrev uwmRDClob : List Reg := [.x5, .x6, .x7, .x11, .x14, .x26, .x28, .x29, .x30]

/-! ### Shared Arithmetic Helpers -/

private theorem bv_sub8_ofNat {n : Nat} (h1 : 8 ≤ n) (h2 : n < 2 ^ 64) :
    BitVec.ofNat 64 n + (18446744073709551608#64 : Word) = BitVec.ofNat 64 (n - 8) := by
  rw [show (18446744073709551608#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 8) from rfl,
    bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt h2]; omega), bv_ofNat_toNat_of_lt h2]

private theorem dp0_addr_toNat {tblBase : Word} (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {k sv d : Nat} (hk : k ≤ 11) (hsv : sv ≤ 500) (hd : d ≤ 64) :
    (tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * d)).toNat =
      tblBase.toNat + (8192 * k + 512 + 8 * sv - 8 * d) := by
  rw [add_sub_assoc, bv_ofNat_sub (by omega) (by omega), BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
  exact Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at htblHi; omega)

private theorem dp0_valid {tblBase : Word} (htbl8 : tblBase.toNat % 8 = 0)
    (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {k sv d : Nat} (hk : k ≤ 11) (hsv : sv ≤ 500) (hd : d ≤ 64) :
    accessValid (tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * d)) 8 = true := by
  have h := dp0_addr_toNat htblHi hk hsv hd
  exact accessValid_of_nat _ 8 (by rw [h]; unfold MEMORY_BYTES at *; omega) (by rw [h]; omega)

private theorem dp0_valid0 {tblBase : Word} (htbl8 : tblBase.toNat % 8 = 0)
    (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {k sv : Nat} (hk : k ≤ 11) (hsv : sv ≤ 500) :
    accessValid (tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv)) 8 = true := by
  have h := dp0_valid htbl8 htblHi hk hsv (d := 0) (by decide)
  simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] using h

private theorem dp0_sub2b_eq {tblBase : Word} {k sv b : Nat} (hk : k ≤ 11) (hsv : sv ≤ 500) (hb : 2 * b ≤ sv) :
    tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * (2 * b)) =
      tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (sv - 2 * b)) := by
  rw [add_sub_assoc, bv_ofNat_sub (by omega) (by omega)]
  congr 2; omega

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

/-! ### Right Half (`[324..381]`) — At Most `maxC ∈ {0, 1, 2}` -/

private def uwmRInitA   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 324 8
private def uwmRInitB   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 332 8
private def uwmRD0      : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 340 1
private def uwmRBeq0    : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 341 1
private def uwmRBeq1Ld  : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 342 3
private def uwmRBeq2Chk : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 345 1
private def uwmRBeq2Add : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 346 3
private def uwmRBCmp    : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 349 1
private def uwmRBSub    : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 350 2
private def uwmRPickB   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 352 2
private def uwmRNotB0   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 354 2
private def uwmRC1Chk   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 356 1
private def uwmRC1Add   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 357 5
private def uwmRC2ChkK  : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 362 1
private def uwmRC2ChkS  : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 363 2
private def uwmRC2Add   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 365 3
private def uwmRCmp     : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 368 1
private def uwmRSub     : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 369 1
private def uwmRDNext   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 370 5
private def uwmRPicked  : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 375 7

shrincs_block uwmSymRInitA   := symRun {} uwmRInitA   0x1000#64 12
shrincs_block uwmSymRInitB   := symRun {} uwmRInitB   0x1000#64 12
shrincs_block uwmSymRD0      := symRun {} uwmRD0      0x1000#64 4
shrincs_block uwmSymRBeq0    := symRun {} uwmRBeq0    0x1000#64 4
shrincs_block uwmSymRBeq1Ld  := symRun {} uwmRBeq1Ld  0x1000#64 5
shrincs_block uwmSymRBeq2Chk := symRun {} uwmRBeq2Chk 0x1000#64 4
shrincs_block uwmSymRBeq2Add := symRun {} uwmRBeq2Add 0x1000#64 6
shrincs_block uwmSymRBCmp    := symRun {} uwmRBCmp    0x1000#64 4
shrincs_block uwmSymRBSub    := symRun {} uwmRBSub    0x1000#64 4
shrincs_block uwmSymRPickB   := symRun {} uwmRPickB   0x1000#64 4
shrincs_block uwmSymRNotB0   := symRun {} uwmRNotB0   0x1000#64 4
shrincs_block uwmSymRC1Chk   := symRun {} uwmRC1Chk   0x1000#64 4
shrincs_block uwmSymRC1Add   := symRun {} uwmRC1Add   0x1000#64 8
shrincs_block uwmSymRC2ChkK  := symRun {} uwmRC2ChkK  0x1000#64 4
shrincs_block uwmSymRC2ChkS  := symRun {} uwmRC2ChkS  0x1000#64 4
shrincs_block uwmSymRC2Add   := symRun {} uwmRC2Add   0x1000#64 6
shrincs_block uwmSymRCmp     := symRun {} uwmRCmp     0x1000#64 4
shrincs_block uwmSymRSub     := symRun {} uwmRSub     0x1000#64 4
shrincs_block uwmSymRDNext   := symRun {} uwmRDNext   0x1000#64 8
shrincs_block uwmSymRPicked  := symRun {} uwmRPicked  0x1000#64 10

private theorem uwmIndepRInitA   : allPcIndep uwmRInitA   = true := rfl
private theorem uwmIndepRInitB   : allPcIndep uwmRInitB   = true := rfl
private theorem uwmIndepRD0      : allPcIndep uwmRD0      = true := rfl
private theorem uwmIndepRBeq0    : allPcIndep uwmRBeq0    = true := rfl
private theorem uwmIndepRBeq1Ld  : allPcIndep uwmRBeq1Ld  = true := rfl
private theorem uwmIndepRBeq2Chk : allPcIndep uwmRBeq2Chk = true := rfl
private theorem uwmIndepRBeq2Add : allPcIndep uwmRBeq2Add = true := rfl
private theorem uwmIndepRBCmp    : allPcIndep uwmRBCmp    = true := rfl
private theorem uwmIndepRBSub    : allPcIndep uwmRBSub    = true := rfl
private theorem uwmIndepRPickB   : allPcIndep uwmRPickB   = true := rfl
private theorem uwmIndepRNotB0   : allPcIndep uwmRNotB0   = true := rfl
private theorem uwmIndepRC1Chk   : allPcIndep uwmRC1Chk   = true := rfl
private theorem uwmIndepRC1Add   : allPcIndep uwmRC1Add   = true := rfl
private theorem uwmIndepRC2ChkK  : allPcIndep uwmRC2ChkK  = true := rfl
private theorem uwmIndepRC2ChkS  : allPcIndep uwmRC2ChkS  = true := rfl
private theorem uwmIndepRC2Add   : allPcIndep uwmRC2Add   = true := rfl
private theorem uwmIndepRCmp     : allPcIndep uwmRCmp     = true := rfl
private theorem uwmIndepRSub     : allPcIndep uwmRSub     = true := rfl
private theorem uwmIndepRDNext   : allPcIndep uwmRDNext   = true := rfl
private theorem uwmIndepRPicked  : allPcIndep uwmRPicked  = true := rfl

private theorem uwmMemRInitA   : uwmSymRInitA.res.st.mem   = [] := rfl
private theorem uwmMemRInitB   : uwmSymRInitB.res.st.mem   = [] := rfl
private theorem uwmMemRD0      : uwmSymRD0.res.st.mem      = [] := rfl
private theorem uwmMemRBeq0    : uwmSymRBeq0.res.st.mem    = [] := rfl
private theorem uwmMemRBeq1Ld  : uwmSymRBeq1Ld.res.st.mem  = [] := rfl
private theorem uwmMemRBeq2Chk : uwmSymRBeq2Chk.res.st.mem = [] := rfl
private theorem uwmMemRBeq2Add : uwmSymRBeq2Add.res.st.mem = [] := rfl
private theorem uwmMemRBCmp    : uwmSymRBCmp.res.st.mem    = [] := rfl
private theorem uwmMemRBSub    : uwmSymRBSub.res.st.mem    = [] := rfl
private theorem uwmMemRPickB   : uwmSymRPickB.res.st.mem   = [] := rfl
private theorem uwmMemRNotB0   : uwmSymRNotB0.res.st.mem   = [] := rfl
private theorem uwmMemRC1Chk   : uwmSymRC1Chk.res.st.mem   = [] := rfl
private theorem uwmMemRC1Add   : uwmSymRC1Add.res.st.mem   = [] := rfl
private theorem uwmMemRC2ChkK  : uwmSymRC2ChkK.res.st.mem  = [] := rfl
private theorem uwmMemRC2ChkS  : uwmSymRC2ChkS.res.st.mem  = [] := rfl
private theorem uwmMemRC2Add   : uwmSymRC2Add.res.st.mem   = [] := rfl
private theorem uwmMemRCmp     : uwmSymRCmp.res.st.mem     = [] := rfl
private theorem uwmMemRSub     : uwmSymRSub.res.st.mem     = [] := rfl
private theorem uwmMemRDNext   : uwmSymRDNext.res.st.mem   = [] := rfl

/-- Single `d`-iteration of `uwm_R_d` (`[340..374]`): picks `d` (`→ [375]`) or advances to `d + 1` (`→ [340]`). -/
private theorem uwm_R_d_step {image : Image} {base tblBase : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {nh w V remK maxC sCur rkR d : Nat}
    (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 54) (hV : V ≤ 500)
    (hremK : remK ≤ nh) (hmax : maxC ≤ 2) (hsV : sCur ≤ V) (hdw : d < w) (hds : d ≤ sCur)
    (hrk64 : rkR < 2 ^ 64) (s : MachineState) (hdp : Dp0InMem s tblBase nh w V)
    (hpc  : s.pc = base + BitVec.ofNat 64 (4 * 340))
    (hx5  : s.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d)))
    (hx6  : 1 ≤ remK → s.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (w - 2)))
    (hx7  : 2 ≤ remK → s.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * (w - 2))))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 sCur)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 maxC)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 remK)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 d)
    (hx15 : 2 ≤ remK → s.getReg .x15 = BitVec.ofNat 64 (remK * (remK - 1) / 2))
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 (2 * (w - 2)))
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (w - 2))
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 rkR) :
    let b := w - 2
    let cnt := if d = b then (if maxC = 0 then 0 else dpAtMost w b remK (maxC - 1) (sCur - d))
               else dpAtMost w b remK maxC (sCur - d)
    ∃ t : MachineState, ∃ st cyc : Nat,
      (if rkR < cnt then st ≤ 16 ∧ cyc ≤ 22 else st ≤ 22 ∧ cyc ≤ 28) ∧
      Steps image s st cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if rkR < cnt then 375 else 340)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (if rkR < cnt then (if d = b then maxC - 1 else maxC) else maxC) ∧
      t.getReg .x14 = BitVec.ofNat 64 (if rkR < cnt then d else d + 1) ∧
      t.getReg .x26 = BitVec.ofNat 64 (if rkR < cnt then rkR else rkR - cnt) ∧
      (¬ rkR < cnt → d + 1 ≤ sCur →
        t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - (d + 1))) ∧
        (1 ≤ remK → t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * b)) ∧
        (2 ≤ remK → t.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * (2 * b)))) ∧
      RegsPreserved uwmRDClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro b cnt
  have doNext : ∀ (u : MachineState) (rkNext : Nat),
      u.pc = base + BitVec.ofNat 64 (4 * 370) →
      u.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d)) →
      (1 ≤ remK → u.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * b)) →
      (2 ≤ remK → u.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * b))) →
      u.getReg .x11 = BitVec.ofNat 64 maxC →
      u.getReg .x14 = BitVec.ofNat 64 d →
      u.getReg .x26 = BitVec.ofNat 64 rkNext →
      RegsPreserved uwmRDClob s u →
      (∀ a, u.getMem a = s.getMem a) →
      ∃ t : MachineState, Steps image u 5 5 t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 340) ∧
        t.getReg .x11 = BitVec.ofNat 64 maxC ∧
        t.getReg .x14 = BitVec.ofNat 64 (d + 1) ∧
        t.getReg .x26 = BitVec.ofNat 64 rkNext ∧
        (d + 1 ≤ sCur →
          t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - (d + 1))) ∧
          (1 ≤ remK → t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * b)) ∧
          (2 ≤ remK → t.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * (2 * b)))) ∧
        RegsPreserved uwmRDClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
    intro u rkNext hupc hu5 hu6 hu7 hu11 hu14 hu26 hregU hmemU
    have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 370)) uwmRDNext := by
      simpa [uwmRDNext] using CodeAt.sub hcode 370 5 (by decide)
    have hstN := symRun_reloc uwmSymRDNext uwmIndepRDNext hsubN u hupc
      (by simp [Result.obligs, uwmSymRDNext.res, Oblig.all])
    set t := uwmSymRDNext.res.st.toState u _ with ht
    have hregN : RegsPreserved [.x5, .x6, .x7, .x14] u t := SymState.regsPreserved (by decide) u _
    refine ⟨t, Steps.of_eq hstN (by simp [uwmSymRDNext.res]) (by simp [uwmSymRDNext.res]),
      by simp only [ht, SymState.toState_pc, uwmSymRDNext.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
      by rw [hregN .x11 (by decide), hu11],
      by simp only [ht, SymState.toState_getReg, uwmSymRDNext.res, RegFile.get, E.eval, BinOp.eval, hu14,
           show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
      by rw [hregN .x26 (by decide), hu26],
      fun hd1 => ⟨
        by simp only [ht, SymState.toState_getReg, uwmSymRDNext.res, RegFile.get, E.eval, BinOp.eval, hu5]
           rw [BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
             show 8192 * remK + 512 + 8 * (sCur - d) - 8 = 8192 * remK + 512 + 8 * (sCur - (d + 1)) by omega],
        fun hr1 => by
           simp only [ht, SymState.toState_getReg, uwmSymRDNext.res, RegFile.get, E.eval, BinOp.eval, hu6 hr1]
           rw [BitVec.sub_add_comm, BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
             show 8192 * (remK - 1) + 512 + 8 * (sCur - d) - 8 = 8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1)) by omega],
        fun hr2 => by
           simp only [ht, SymState.toState_getReg, uwmSymRDNext.res, RegFile.get, E.eval, BinOp.eval, hu7 hr2]
           rw [BitVec.sub_add_comm, BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
             show 8192 * (remK - 2) + 512 + 8 * (sCur - d) - 8 = 8192 * (remK - 2) + 512 + 8 * (sCur - (d + 1)) by omega]⟩,
      hregU.trans (hregN.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [SymState.memEq_of_nil uwmMemRDNext, hmemU]⟩
  have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 340)) uwmRD0 := by
    simpa [uwmRD0] using CodeAt.sub hcode 340 1 (by decide)
  have hst0 := symRun_reloc uwmSymRD0 uwmIndepRD0 hsub0 s hpc
    (by simp [Result.obligs, uwmSymRD0.res, Oblig.all])
  set u0 := uwmSymRD0.res.st.toState s _ with hu0
  have hu0_regs : ∀ r, u0.getReg r = s.getReg r := fun r =>
    SymState.regsPreserved (clob := []) (by decide) s _ r (by simp)
  have hu0_mem : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemRD0 s _
  by_cases hdb : d = b
  · -- `d == b` branch (`[341..353]`)
    have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 341) := by
      simp only [hu0, SymState.toState_pc, uwmSymRD0.res, E.eval, CmpOp.eval, hx14, hx22, b, hdb,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hsubB0 : CodeAt image (base + BitVec.ofNat 64 (4 * 341)) uwmRBeq0 := by
      simpa [uwmRBeq0] using CodeAt.sub hcode 341 1 (by decide)
    have hstB0 := symRun_reloc uwmSymRBeq0 uwmIndepRBeq0 hsubB0 u0 hu0pc
      (by simp [Result.obligs, uwmSymRBeq0.res, Oblig.all])
    set u1 := uwmSymRBeq0.res.st.toState u0 _ with hu1
    have hu1_regs : ∀ r, u1.getReg r = s.getReg r := fun r =>
      (SymState.regsPreserved (clob := []) (by decide) u0 _ r (by simp)).trans (hu0_regs r)
    have hu1_mem : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemRBeq0, hu0_mem]
    -- Helper for `[349..353]` (`uwmRBCmp`, `uwmRBSub`, `uwmRPickB`)
    have doBCmp : ∀ (u : MachineState) (stPre cycPre : Nat),
        stPre ≤ 9 → cycPre ≤ 12 → Steps image s stPre cycPre u →
        u.pc = base + BitVec.ofNat 64 (4 * 349) →
        cnt < 2 ^ 64 →
        u.getReg .x28 = BitVec.ofNat 64 cnt →
        u.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d)) →
        (1 ≤ remK → u.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * b)) →
        (2 ≤ remK → u.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * b))) →
        u.getReg .x11 = BitVec.ofNat 64 maxC →
        u.getReg .x14 = BitVec.ofNat 64 d →
        u.getReg .x26 = BitVec.ofNat 64 rkR →
        RegsPreserved uwmRDClob s u →
        (∀ a, u.getMem a = s.getMem a) →
        1 ≤ maxC →
        ∃ t : MachineState, ∃ st cyc : Nat,
          (if rkR < cnt then st ≤ 16 ∧ cyc ≤ 22 else st ≤ 22 ∧ cyc ≤ 28) ∧
          Steps image s st cyc t ∧
          t.pc = base + BitVec.ofNat 64 (4 * (if rkR < cnt then 375 else 340)) ∧
          t.getReg .x11 = BitVec.ofNat 64 (if rkR < cnt then (if d = b then maxC - 1 else maxC) else maxC) ∧
          t.getReg .x14 = BitVec.ofNat 64 (if rkR < cnt then d else d + 1) ∧
          t.getReg .x26 = BitVec.ofNat 64 (if rkR < cnt then rkR else rkR - cnt) ∧
          (¬ rkR < cnt → d + 1 ≤ sCur →
            t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - (d + 1))) ∧
            (1 ≤ remK → t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * b)) ∧
            (2 ≤ remK → t.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * (2 * b)))) ∧
          RegsPreserved uwmRDClob s t ∧
          (∀ a, t.getMem a = s.getMem a) := by
      intro u stPre cycPre hstP hcycP hstepsP hupc hcntLt hu28 hu5 hu6 hu7 hu11 hu14 hu26 hregU hmemU hcPos
      have hsubBC : CodeAt image (base + BitVec.ofNat 64 (4 * 349)) uwmRBCmp := by
        simpa [uwmRBCmp] using CodeAt.sub hcode 349 1 (by decide)
      have hstBC := symRun_reloc uwmSymRBCmp uwmIndepRBCmp hsubBC u hupc
        (by simp [Result.obligs, uwmSymRBCmp.res, Oblig.all])
      set v := uwmSymRBCmp.res.st.toState u _ with hv
      have hv_regs : ∀ r, v.getReg r = u.getReg r := fun r =>
        SymState.regsPreserved (clob := []) (by decide) u _ r (by simp)
      have hv_mem : ∀ a, v.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemRBCmp, hmemU]
      have hregV : RegsPreserved uwmRDClob s v := fun r hr => (hv_regs r).trans (hregU r hr)
      have hult_eq : (BitVec.ofNat 64 rkR).ult (BitVec.ofNat 64 cnt) = decide (rkR < cnt) := by
        rw [bv_ult_eq, bv_ofNat_toNat_of_lt hrk64, bv_ofNat_toNat_of_lt hcntLt]
      by_cases hlt : rkR < cnt
      · have hvpc : v.pc = base + BitVec.ofNat 64 (4 * 352) := by
          simp only [hv, SymState.toState_pc, uwmSymRBCmp.res, E.eval, CmpOp.eval,
            hu26, hu28, hult_eq, decide_eq_true hlt, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubP : CodeAt image (base + BitVec.ofNat 64 (4 * 352)) uwmRPickB := by
          simpa [uwmRPickB] using CodeAt.sub hcode 352 2 (by decide)
        have hstP' := symRun_reloc uwmSymRPickB uwmIndepRPickB hsubP v hvpc
          (by simp [Result.obligs, uwmSymRPickB.res, Oblig.all])
        set t := uwmSymRPickB.res.st.toState v _ with ht
        have hregP : RegsPreserved [.x11] v t := SymState.regsPreserved (by decide) v _
        have hcSub : BitVec.ofNat 64 maxC + (18446744073709551615#64 : Word) = BitVec.ofNat 64 (maxC - 1) := by
          rw [show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
            bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)]
        refine ⟨t, stPre + 3, cycPre + 3, by simp only [hlt, ↓reduceIte]; omega,
          Steps.of_eq (hstepsP.trans (hstBC.trans hstP'))
            (by simp [uwmSymRBCmp.res, uwmSymRPickB.res])
            (by simp [uwmSymRBCmp.res, uwmSymRPickB.res]),
          by simp only [hlt, ↓reduceIte, ht, SymState.toState_pc, uwmSymRPickB.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
          by simp only [hlt, hdb, ↓reduceIte, ht, SymState.toState_getReg, uwmSymRPickB.res, RegFile.get, E.eval, BinOp.eval,
               hv_regs, hu11, hcSub],
          by simp only [hlt, ↓reduceIte]; rw [hregP .x14 (by decide), hv_regs, hu14],
          by simp only [hlt, ↓reduceIte]; rw [hregP .x26 (by decide), hv_regs, hu26],
          fun h => absurd hlt h,
          hregV.trans (hregP.mono (by decide)) (fun _ h => h) (fun _ h => h),
          fun a => by rw [SymState.memEq_of_nil uwmMemRPickB, hv_mem]⟩
      · have hvpc : v.pc = base + BitVec.ofNat 64 (4 * 350) := by
          simp only [hv, SymState.toState_pc, uwmSymRBCmp.res, E.eval, CmpOp.eval,
            hu26, hu28, hult_eq, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubS : CodeAt image (base + BitVec.ofNat 64 (4 * 350)) uwmRBSub := by
          simpa [uwmRBSub] using CodeAt.sub hcode 350 2 (by decide)
        have hstS := symRun_reloc uwmSymRBSub uwmIndepRBSub hsubS v hvpc
          (by simp [Result.obligs, uwmSymRBSub.res, Oblig.all])
        set v2 := uwmSymRBSub.res.st.toState v _ with hv2
        have hregS : RegsPreserved [.x26] v v2 := SymState.regsPreserved (by decide) v _
        have hmemS : ∀ a, v2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemRBSub, hv_mem]
        obtain ⟨t, hstN, htpc, ht11, ht14, ht26, htPtr, hregT, hmemT⟩ :=
          doNext v2 (rkR - cnt)
            (by simp only [hv2, SymState.toState_pc, uwmSymRBSub.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
            (by rw [hregS .x5 (by decide), hv_regs, hu5])
            (fun h => by rw [hregS .x6 (by decide), hv_regs, hu6 h])
            (fun h => by rw [hregS .x7 (by decide), hv_regs, hu7 h])
            (by rw [hregS .x11 (by decide), hv_regs, hu11])
            (by rw [hregS .x14 (by decide), hv_regs, hu14])
            (by simp only [hv2, SymState.toState_getReg, uwmSymRBSub.res, RegFile.get, E.eval, BinOp.eval,
                  hv_regs, hu26, hu28]; exact bv_ofNat_sub (by omega) hrk64)
            (hregV.trans (hregS.mono (by decide)) (fun _ h => h) (fun _ h => h)) hmemS
        refine ⟨t, stPre + 8, cycPre + 8, by simp only [hlt, ↓reduceIte]; omega,
          Steps.of_eq (hstepsP.trans (hstBC.trans (hstS.trans hstN)))
            (by simp [uwmSymRBCmp.res, uwmSymRBSub.res])
            (by simp [uwmSymRBCmp.res, uwmSymRBSub.res]),
          by simpa only [hlt, ↓reduceIte] using htpc,
          by simpa only [hlt, ↓reduceIte] using ht11,
          by simpa only [hlt, ↓reduceIte] using ht14,
          by simpa only [hlt, ↓reduceIte] using ht26,
          fun _ hd1 => htPtr hd1, hregT, hmemT⟩
    rcases (show maxC = 0 ∨ maxC = 1 ∨ maxC = 2 by omega) with rfl | rfl | rfl
    · -- `maxC = 0`
      have hcnt0 : cnt = 0 := by simp [cnt, hdb]
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 370) := by
        simp only [hu1, SymState.toState_pc, uwmSymRBeq0.res, E.eval, CmpOp.eval, hu0_regs, hx11,
          show BitVec.ofNat 64 0 = 0#64 from rfl, beq_self_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      obtain ⟨t, hstN, htpc, ht11, ht14, ht26, htPtr, hregT, hmemT⟩ :=
        doNext u1 rkR hu1pc (by rw [hu1_regs, hx5]) (fun h => by rw [hu1_regs, hx6 h])
          (fun h => by rw [hu1_regs, hx7 h]) (by rw [hu1_regs, hx11]) (by rw [hu1_regs, hx14])
          (by rw [hu1_regs, hx26]) (fun r _ => hu1_regs r) hu1_mem
      have hnotLt : ¬ rkR < cnt := by omega
      refine ⟨t, 7, 7, by simp only [hnotLt, ↓reduceIte]; omega,
        Steps.of_eq (hst0.trans (hstB0.trans hstN))
          (by simp [uwmSymRD0.res, uwmSymRBeq0.res]) (by simp [uwmSymRD0.res, uwmSymRBeq0.res]),
        by simpa only [hnotLt, ↓reduceIte] using htpc,
        by simpa only [hnotLt, ↓reduceIte] using ht11,
        by simpa only [hnotLt, ↓reduceIte] using ht14,
        by simp only [hnotLt, ↓reduceIte, hcnt0, Nat.sub_zero]; exact ht26,
        fun _ hd1 => htPtr hd1, hregT, hmemT⟩
    · -- `maxC = 1`: `342..344` loads `dp0` and branches to `349`
      have hcntEq : cnt = dpCnt w b remK 0 (sCur - d) := by simp [cnt, hdb, dpAtMost]
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 342) := by
        simp only [hu1, SymState.toState_pc, uwmSymRBeq0.res, E.eval, CmpOp.eval, hu0_regs, hx11,
          show (BitVec.ofNat 64 1 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubB1 : CodeAt image (base + BitVec.ofNat 64 (4 * 342)) uwmRBeq1Ld := by
        simpa [uwmRBeq1Ld] using CodeAt.sub hcode 342 3 (by decide)
      have hoblB1 : uwmSymRBeq1Ld.res.obligs u1 := by
        simp only [Result.obligs, uwmSymRBeq1Ld.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu1_regs, hx5, BitVec.add_zero, and_true]
        exact dp0_valid0 htbl8 htblHi (by omega) (by omega)
      have hstB1 := symRun_reloc uwmSymRBeq1Ld uwmIndepRBeq1Ld hsubB1 u1 hu1pc hoblB1
      set u2 := uwmSymRBeq1Ld.res.st.toState u1 _ with hu2
      have hregB1 : RegsPreserved [.x28, .x29] u1 u2 := SymState.regsPreserved (by decide) u1 _
      exact doBCmp u2 5 5 (by omega) (by omega)
        (Steps.of_eq (hst0.trans (hstB0.trans hstB1))
          (by simp [uwmSymRD0.res, uwmSymRBeq0.res, uwmSymRBeq1Ld.res])
          (by simp [uwmSymRD0.res, uwmSymRBeq0.res, uwmSymRBeq1Ld.res]))
        (by simp only [hu2, SymState.toState_pc, uwmSymRBeq1Ld.res, E.eval, CmpOp.eval, hu1_regs, hx11,
              show (BitVec.ofNat 64 1 != 2#64) = true from rfl, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl)
        (lt_trans (by rw [hcntEq]; exact dpCnt_zero_lt_2p63 w remK (sCur - d) hw2 hw (by omega)) (by decide))
        (by simp only [hu2, SymState.toState_getReg, uwmSymRBeq1Ld.res, RegFile.get, E.eval, BinOp.eval,
              hu1_regs, hx5, BitVec.add_zero, hu1_mem, hcntEq]
            exact (hdp remK hremK).2 (sCur - d) (by omega))
        (by rw [hregB1 .x5 (by decide), hu1_regs, hx5])
        (fun h => by rw [hregB1 .x6 (by decide), hu1_regs, hx6 h])
        (fun h => by rw [hregB1 .x7 (by decide), hu1_regs, hx7 h])
        (by rw [hregB1 .x11 (by decide), hu1_regs, hx11])
        (by rw [hregB1 .x14 (by decide), hu1_regs, hx14])
        (by rw [hregB1 .x26 (by decide), hu1_regs, hx26])
        (fun r hr => (hregB1.mono (by decide) r hr).trans (hu1_regs r))
        (fun a => by rw [SymState.memEq_of_nil uwmMemRBeq1Ld, hu1_mem]) (by omega)
    · -- `maxC = 2`: `342..344` loads `dp0` and falls to `345` (`beq a3, zero -> [349]`), then `346..348` adds `dp1`
      have hcntEq : cnt = dpAtMost w b remK 1 (sCur - d) := by simp [cnt, hdb]
      have hcntLt : cnt < 2 ^ 64 := lt_trans (by rw [hcntEq]; exact dpAtMost_lt_2p63 w remK 1 (sCur - d) hw2 hw (by omega)) (by decide)
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 342) := by
        simp only [hu1, SymState.toState_pc, uwmSymRBeq0.res, E.eval, CmpOp.eval, hu0_regs, hx11,
          show (BitVec.ofNat 64 2 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubB1 : CodeAt image (base + BitVec.ofNat 64 (4 * 342)) uwmRBeq1Ld := by
        simpa [uwmRBeq1Ld] using CodeAt.sub hcode 342 3 (by decide)
      have hoblB1 : uwmSymRBeq1Ld.res.obligs u1 := by
        simp only [Result.obligs, uwmSymRBeq1Ld.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu1_regs, hx5, BitVec.add_zero, and_true]
        exact dp0_valid0 htbl8 htblHi (by omega) (by omega)
      have hstB1 := symRun_reloc uwmSymRBeq1Ld uwmIndepRBeq1Ld hsubB1 u1 hu1pc hoblB1
      set u2 := uwmSymRBeq1Ld.res.st.toState u1 _ with hu2
      have hregB1 : RegsPreserved [.x28, .x29] u1 u2 := SymState.regsPreserved (by decide) u1 _
      have hmemB1 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemRBeq1Ld, hu1_mem]
      have hu2_28 : u2.getReg .x28 = BitVec.ofNat 64 (dpCnt w b remK 0 (sCur - d)) := by
        simp only [hu2, SymState.toState_getReg, uwmSymRBeq1Ld.res, RegFile.get, E.eval, BinOp.eval,
          hu1_regs, hx5, BitVec.add_zero, hu1_mem]
        exact (hdp remK hremK).2 (sCur - d) (by omega)
      have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 345) := by
        simp only [hu2, SymState.toState_pc, uwmSymRBeq1Ld.res, E.eval, CmpOp.eval, hu1_regs, hx11,
          show (BitVec.ofNat 64 2 != 2#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubB2C : CodeAt image (base + BitVec.ofNat 64 (4 * 345)) uwmRBeq2Chk := by
        simpa [uwmRBeq2Chk] using CodeAt.sub hcode 345 1 (by decide)
      have hstB2C := symRun_reloc uwmSymRBeq2Chk uwmIndepRBeq2Chk hsubB2C u2 hu2pc
        (by simp [Result.obligs, uwmSymRBeq2Chk.res, Oblig.all])
      set u3 := uwmSymRBeq2Chk.res.st.toState u2 _ with hu3
      have hu3_regs : ∀ r, u3.getReg r = u2.getReg r := fun r =>
        SymState.regsPreserved (clob := []) (by decide) u2 _ r (by simp)
      have hmemB2C : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemRBeq2Chk, hmemB1]
      have hreg_s3 : RegsPreserved uwmRDClob s u3 :=
        fun r hr => (hu3_regs r).trans ((hregB1.mono (by decide) r hr).trans (hu1_regs r))
      cases remK with
      | zero =>
        have hcnt0 : cnt = dpCnt w b 0 0 (sCur - d) := by
          rw [hcntEq]; unfold dpAtMost; simp only [Nat.one_ne_zero, ↓reduceIte]
          have h1 : dpCnt w b 0 1 (sCur - d) = 0 := by unfold dpCnt; simp
          rw [h1, Nat.add_zero]
        exact doBCmp u3 6 6 (by omega) (by omega)
          (Steps.of_eq (hst0.trans (hstB0.trans (hstB1.trans hstB2C)))
            (by simp [uwmSymRD0.res, uwmSymRBeq0.res, uwmSymRBeq1Ld.res, uwmSymRBeq2Chk.res])
            (by simp [uwmSymRD0.res, uwmSymRBeq0.res, uwmSymRBeq1Ld.res, uwmSymRBeq2Chk.res]))
          (by simp only [hu3, SymState.toState_pc, uwmSymRBeq2Chk.res, E.eval, CmpOp.eval,
                hregB1 .x13 (by decide), hu1_regs, hx13,
                show BitVec.ofNat 64 0 = 0#64 from rfl, beq_self_eq_true, ↓reduceIte]
              exact bv_reloc_off base _ _ _ rfl)
          hcntLt (by rw [hu3_regs, hu2_28, hcnt0])
          (by rw [hu3_regs, hregB1 .x5 (by decide), hu1_regs, hx5])
          (fun h => by omega) (fun h => by omega)
          (by rw [hu3_regs, hregB1 .x11 (by decide), hu1_regs, hx11])
          (by rw [hu3_regs, hregB1 .x14 (by decide), hu1_regs, hx14])
          (by rw [hu3_regs, hregB1 .x26 (by decide), hu1_regs, hx26]) hreg_s3 hmemB2C (by omega)
      | succ remK' =>
        have hne0 : (BitVec.ofNat 64 (remK' + 1) == 0#64) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro h; have h1 := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at h1; simp at h1
        have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 346) := by
          simp only [hu3, SymState.toState_pc, uwmSymRBeq2Chk.res, E.eval, CmpOp.eval,
            hregB1 .x13 (by decide), hu1_regs, hx13, hne0, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubAdd : CodeAt image (base + BitVec.ofNat 64 (4 * 346)) uwmRBeq2Add := by
          simpa [uwmRBeq2Add] using CodeAt.sub hcode 346 3 (by decide)
        have hoblAdd : uwmSymRBeq2Add.res.obligs u3 := by
          simp only [Result.obligs, uwmSymRBeq2Add.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hu3_regs, hregB1 .x6 (by decide), hu1_regs, hx6 (by omega), BitVec.add_zero, and_true]
          exact dp0_valid htbl8 htblHi (by omega) (by omega) (by omega)
        have hstAdd := symRun_reloc uwmSymRBeq2Add uwmIndepRBeq2Add hsubAdd u3 hu3pc hoblAdd
        set u4 := uwmSymRBeq2Add.res.st.toState u3 _ with hu4
        have hregAdd : RegsPreserved [.x28, .x29] u3 u4 := SymState.regsPreserved (by decide) u3 _
        have hdpSub := Dp0InMem.getMem_sub hdp (k := remK') (sv := sCur - d) (d := b) (by omega) (by omega) (by omega)
        have hterm1 : (if b ≤ sCur - d then BitVec.ofNat 64 (dpCnt w b remK' 0 (sCur - d - b)) else 0#64) *
            BitVec.ofNat 64 (remK' + 1) = BitVec.ofNat 64 (dpCnt w b (remK' + 1) 1 (sCur - d)) := by
          rw [dpCnt_one_eq_mul_zero w b (by omega) (remK' + 1) (sCur - d) (by omega), Nat.add_sub_cancel]
          split_ifs with h
          · rw [bv_ofNat_mul, Nat.mul_comm]
          · simp
        have hu4_28 : u4.getReg .x28 = BitVec.ofNat 64 cnt := by
          simp only [hu4, SymState.toState_getReg, uwmSymRBeq2Add.res, RegFile.get, E.eval, BinOp.eval,
            hu3_regs, hregB1 .x6 (by decide), hregB1 .x13 (by decide), hu1_regs, hx6 (by omega), hx13,
            hu2_28, BitVec.add_zero, hmemB2C, Nat.add_sub_cancel, b, hdpSub, hterm1]
          rw [bv_ofNat_add, hcntEq]; unfold dpAtMost; simp only [Nat.one_ne_zero, ↓reduceIte]; rfl
        exact doBCmp u4 9 12 le_rfl le_rfl
          (Steps.of_eq (hst0.trans (hstB0.trans (hstB1.trans (hstB2C.trans hstAdd))))
            (by simp [uwmSymRD0.res, uwmSymRBeq0.res, uwmSymRBeq1Ld.res, uwmSymRBeq2Chk.res, uwmSymRBeq2Add.res])
            (by simp [uwmSymRD0.res, uwmSymRBeq0.res, uwmSymRBeq1Ld.res, uwmSymRBeq2Chk.res, uwmSymRBeq2Add.res]))
          (by simp only [hu4, SymState.toState_pc, uwmSymRBeq2Add.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
          hcntLt hu4_28
          (by rw [hregAdd .x5 (by decide), hu3_regs, hregB1 .x5 (by decide), hu1_regs, hx5])
          (fun h => by rw [hregAdd .x6 (by decide), hu3_regs, hregB1 .x6 (by decide), hu1_regs, hx6 h])
          (fun h => by rw [hregAdd .x7 (by decide), hu3_regs, hregB1 .x7 (by decide), hu1_regs, hx7 h])
          (by rw [hregAdd .x11 (by decide), hu3_regs, hregB1 .x11 (by decide), hu1_regs, hx11])
          (by rw [hregAdd .x14 (by decide), hu3_regs, hregB1 .x14 (by decide), hu1_regs, hx14])
          (by rw [hregAdd .x26 (by decide), hu3_regs, hregB1 .x26 (by decide), hu1_regs, hx26])
          (hreg_s3.trans (hregAdd.mono (by decide)) (fun _ h => h) (fun _ h => h))
          (fun a => by rw [SymState.memEq_of_nil uwmMemRBeq2Add, hmemB2C]) (by omega)
  · -- `d ≠ b`: branches to `[354]` (`uwm_R_not_b`)
    have hne_bv : (BitVec.ofNat 64 d != BitVec.ofNat 64 (w - 2)) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h; have h1 := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1; exact hdb h1
    have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 354) := by
      simp only [hu0, SymState.toState_pc, uwmSymRD0.res, E.eval, CmpOp.eval, hx14, hx22, hne_bv, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hsubNB : CodeAt image (base + BitVec.ofNat 64 (4 * 354)) uwmRNotB0 := by
      simpa [uwmRNotB0] using CodeAt.sub hcode 354 2 (by decide)
    have hoblNB : uwmSymRNotB0.res.obligs u0 := by
      simp only [Result.obligs, uwmSymRNotB0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu0_regs, hx5, BitVec.add_zero, and_true]
      exact dp0_valid0 htbl8 htblHi (by omega) (by omega)
    have hstNB := symRun_reloc uwmSymRNotB0 uwmIndepRNotB0 hsubNB u0 hu0pc hoblNB
    set u1 := uwmSymRNotB0.res.st.toState u0 _ with hu1
    have hregNB : RegsPreserved [.x28] u0 u1 := SymState.regsPreserved (by decide) u0 _
    have hmemNB : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemRNotB0, hu0_mem]
    have hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 (dpCnt w b remK 0 (sCur - d)) := by
      simp only [hu1, SymState.toState_getReg, uwmSymRNotB0.res, RegFile.get, E.eval, BinOp.eval,
        hu0_regs, hx5, BitVec.add_zero, hu0_mem]
      exact (hdp remK hremK).2 (sCur - d) (by omega)
    have hcntEq : cnt = dpAtMost w b remK maxC (sCur - d) := by simp [cnt, hdb]
    have hcntLt : cnt < 2 ^ 64 := lt_trans (by rw [hcntEq]; exact dpAtMost_lt_2p63 w remK maxC (sCur - d) hw2 hw (by omega)) (by decide)
    -- Helper for executing `[368..374]` (`uwm_R_cmp`) given `u.getReg .x28 = BitVec.ofNat 64 cnt`
    have doCmp : ∀ (u : MachineState) (stPre cycPre : Nat),
        stPre ≤ 15 → cycPre ≤ 21 → Steps image s stPre cycPre u →
        u.pc = base + BitVec.ofNat 64 (4 * 368) →
        u.getReg .x28 = BitVec.ofNat 64 cnt →
        u.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d)) →
        (1 ≤ remK → u.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * b)) →
        (2 ≤ remK → u.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * b))) →
        u.getReg .x11 = BitVec.ofNat 64 maxC →
        u.getReg .x14 = BitVec.ofNat 64 d →
        u.getReg .x26 = BitVec.ofNat 64 rkR →
        RegsPreserved uwmRDClob s u →
        (∀ a, u.getMem a = s.getMem a) →
        ∃ t : MachineState, ∃ st cyc : Nat,
          (if rkR < cnt then st ≤ 16 ∧ cyc ≤ 22 else st ≤ 22 ∧ cyc ≤ 28) ∧
          Steps image s st cyc t ∧
          t.pc = base + BitVec.ofNat 64 (4 * (if rkR < cnt then 375 else 340)) ∧
          t.getReg .x11 = BitVec.ofNat 64 (if rkR < cnt then (if d = b then maxC - 1 else maxC) else maxC) ∧
          t.getReg .x14 = BitVec.ofNat 64 (if rkR < cnt then d else d + 1) ∧
          t.getReg .x26 = BitVec.ofNat 64 (if rkR < cnt then rkR else rkR - cnt) ∧
          (¬ rkR < cnt → d + 1 ≤ sCur →
            t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - (d + 1))) ∧
            (1 ≤ remK → t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * b)) ∧
            (2 ≤ remK → t.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * (2 * b)))) ∧
          RegsPreserved uwmRDClob s t ∧
          (∀ a, t.getMem a = s.getMem a) := by
      intro u stPre cycPre hstP hcycP hstepsP hupc hu28 hu5 hu6 hu7 hu11 hu14 hu26 hregU hmemU
      have hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 368)) uwmRCmp := by
        simpa [uwmRCmp] using CodeAt.sub hcode 368 1 (by decide)
      have hstC := symRun_reloc uwmSymRCmp uwmIndepRCmp hsubC u hupc
        (by simp [Result.obligs, uwmSymRCmp.res, Oblig.all])
      set v := uwmSymRCmp.res.st.toState u _ with hv
      have hv_regs : ∀ r, v.getReg r = u.getReg r := fun r =>
        SymState.regsPreserved (clob := []) (by decide) u _ r (by simp)
      have hv_mem : ∀ a, v.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemRCmp, hmemU]
      have hregV : RegsPreserved uwmRDClob s v := fun r hr => (hv_regs r).trans (hregU r hr)
      have hult_eq : (BitVec.ofNat 64 rkR).ult (BitVec.ofNat 64 cnt) = decide (rkR < cnt) := by
        rw [bv_ult_eq, bv_ofNat_toNat_of_lt hrk64, bv_ofNat_toNat_of_lt hcntLt]
      by_cases hlt : rkR < cnt
      · refine ⟨v, stPre + 1, cycPre + 1, by simp only [hlt, ↓reduceIte]; omega,
          Steps.of_eq (hstepsP.trans hstC) (by simp [uwmSymRCmp.res]) (by simp [uwmSymRCmp.res]),
          by simp only [hlt, hv, SymState.toState_pc, uwmSymRCmp.res, E.eval, CmpOp.eval,
               hu26, hu28, hult_eq, decide_eq_true hlt, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl,
          by simp only [hlt, hdb, ↓reduceIte]; rw [hv_regs, hu11],
          by simp only [hlt, ↓reduceIte]; rw [hv_regs, hu14],
          by simp only [hlt, ↓reduceIte]; rw [hv_regs, hu26],
          fun h => absurd hlt h, hregV, hv_mem⟩
      · have hvpc : v.pc = base + BitVec.ofNat 64 (4 * 369) := by
          simp only [hv, SymState.toState_pc, uwmSymRCmp.res, E.eval, CmpOp.eval,
            hu26, hu28, hult_eq, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubSub : CodeAt image (base + BitVec.ofNat 64 (4 * 369)) uwmRSub := by
          simpa [uwmRSub] using CodeAt.sub hcode 369 1 (by decide)
        have hstSub := symRun_reloc uwmSymRSub uwmIndepRSub hsubSub v hvpc
          (by simp [Result.obligs, uwmSymRSub.res, Oblig.all])
        set v2 := uwmSymRSub.res.st.toState v _ with hv2
        have hregSub : RegsPreserved [.x26] v v2 := SymState.regsPreserved (by decide) v _
        have hmemSub : ∀ a, v2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemRSub, hv_mem]
        obtain ⟨t, hstN, htpc, ht11, ht14, ht26, htPtr, hregT, hmemT⟩ :=
          doNext v2 (rkR - cnt)
            (by simp only [hv2, SymState.toState_pc, uwmSymRSub.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
            (by rw [hregSub .x5 (by decide), hv_regs, hu5])
            (fun h => by rw [hregSub .x6 (by decide), hv_regs, hu6 h])
            (fun h => by rw [hregSub .x7 (by decide), hv_regs, hu7 h])
            (by rw [hregSub .x11 (by decide), hv_regs, hu11])
            (by rw [hregSub .x14 (by decide), hv_regs, hu14])
            (by simp only [hv2, SymState.toState_getReg, uwmSymRSub.res, RegFile.get, E.eval, BinOp.eval,
                  hv_regs, hu26, hu28]; exact bv_ofNat_sub (by omega) hrk64)
            (hregV.trans (hregSub.mono (by decide)) (fun _ h => h) (fun _ h => h)) hmemSub
        refine ⟨t, stPre + 7, cycPre + 7, by simp only [hlt, ↓reduceIte]; omega,
          Steps.of_eq (hstepsP.trans (hstC.trans (hstSub.trans hstN)))
            (by simp [uwmSymRCmp.res, uwmSymRSub.res])
            (by simp [uwmSymRCmp.res, uwmSymRSub.res]),
          by simpa only [hlt, ↓reduceIte] using htpc,
          by simpa only [hlt, ↓reduceIte] using ht11,
          by simpa only [hlt, ↓reduceIte] using ht14,
          by simpa only [hlt, ↓reduceIte] using ht26,
          fun _ hd1 => htPtr hd1, hregT, hmemT⟩
    by_cases hmc0 : maxC = 0
    · subst hmc0
      exact doCmp u1 3 3 (by omega) (by omega)
        (Steps.of_eq (hst0.trans hstNB) (by simp [uwmSymRD0.res, uwmSymRNotB0.res]) (by simp [uwmSymRD0.res, uwmSymRNotB0.res]))
        (by simp only [hu1, SymState.toState_pc, uwmSymRNotB0.res, E.eval, CmpOp.eval, hu0_regs, hx11,
              show BitVec.ofNat 64 0 = 0#64 from rfl, beq_self_eq_true, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl)
        (by rw [hu1_28, hcntEq]; unfold dpAtMost; rfl)
        (by rw [hregNB .x5 (by decide), hu0_regs, hx5])
        (fun h => by rw [hregNB .x6 (by decide), hu0_regs, hx6 h])
        (fun h => by rw [hregNB .x7 (by decide), hu0_regs, hx7 h])
        (by rw [hregNB .x11 (by decide), hu0_regs, hx11])
        (by rw [hregNB .x14 (by decide), hu0_regs, hx14])
        (by rw [hregNB .x26 (by decide), hu0_regs, hx26])
        (fun r hr => (hregNB.mono (by decide) r hr).trans (hu0_regs r)) hmemNB
    · -- `maxC ∈ {1, 2}`: falls to `[356]` (`beq a3, zero -> [368]`)
      have hmc_ne0 : (BitVec.ofNat 64 maxC == 0#64) = false := by
        rcases (show maxC = 1 ∨ maxC = 2 by omega) with rfl | rfl <;> rfl
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 356) := by
        simp only [hu1, SymState.toState_pc, uwmSymRNotB0.res, E.eval, CmpOp.eval, hu0_regs, hx11,
          hmc_ne0, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubChk : CodeAt image (base + BitVec.ofNat 64 (4 * 356)) uwmRC1Chk := by
        simpa [uwmRC1Chk] using CodeAt.sub hcode 356 1 (by decide)
      have hstChk := symRun_reloc uwmSymRC1Chk uwmIndepRC1Chk hsubChk u1 hu1pc
        (by simp [Result.obligs, uwmSymRC1Chk.res, Oblig.all])
      set u2 := uwmSymRC1Chk.res.st.toState u1 _ with hu2
      have hu2_regs : ∀ r, u2.getReg r = u1.getReg r := fun r =>
        SymState.regsPreserved (clob := []) (by decide) u1 _ r (by simp)
      have hu2_mem : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemRC1Chk, hmemNB]
      have hreg_s2 : RegsPreserved uwmRDClob s u2 :=
        fun r hr => (hu2_regs r).trans ((hregNB.mono (by decide) r hr).trans (hu0_regs r))
      cases remK with
      | zero =>
        have hcnt0 : cnt = dpCnt w b 0 0 (sCur - d) := by
          rw [hcntEq]; unfold dpAtMost
          rcases (show maxC = 1 ∨ maxC = 2 by omega) with rfl | rfl
          · simp only [Nat.one_ne_zero, ↓reduceIte]
            have h1 : dpCnt w b 0 1 (sCur - d) = 0 := by unfold dpCnt; simp
            rw [h1, Nat.add_zero]
          · simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
            have h1 : dpCnt w b 0 1 (sCur - d) = 0 := by unfold dpCnt; simp
            have h2 : dpCnt w b 0 2 (sCur - d) = 0 := by unfold dpCnt; simp
            omega
        exact doCmp u2 4 4 (by omega) (by omega)
          (Steps.of_eq (hst0.trans (hstNB.trans hstChk))
            (by simp [uwmSymRD0.res, uwmSymRNotB0.res, uwmSymRC1Chk.res])
            (by simp [uwmSymRD0.res, uwmSymRNotB0.res, uwmSymRC1Chk.res]))
          (by simp only [hu2, SymState.toState_pc, uwmSymRC1Chk.res, E.eval, CmpOp.eval,
                hregNB .x13 (by decide), hu0_regs, hx13, show BitVec.ofNat 64 0 = 0#64 from rfl,
                beq_self_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl)
          (by rw [hu2_regs, hu1_28, hcnt0])
          (by rw [hu2_regs, hregNB .x5 (by decide), hu0_regs, hx5])
          (fun h => by omega) (fun h => by omega)
          (by rw [hu2_regs, hregNB .x11 (by decide), hu0_regs, hx11])
          (by rw [hu2_regs, hregNB .x14 (by decide), hu0_regs, hx14])
          (by rw [hu2_regs, hregNB .x26 (by decide), hu0_regs, hx26]) hreg_s2 hu2_mem
      | succ remK' =>
        have hne0 : (BitVec.ofNat 64 (remK' + 1) == 0#64) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro h; have h1 := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at h1; simp at h1
        have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 357) := by
          simp only [hu2, SymState.toState_pc, uwmSymRC1Chk.res, E.eval, CmpOp.eval,
            hregNB .x13 (by decide), hu0_regs, hx13, hne0, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubAdd : CodeAt image (base + BitVec.ofNat 64 (4 * 357)) uwmRC1Add := by
          simpa [uwmRC1Add] using CodeAt.sub hcode 357 5 (by decide)
        have hoblAdd : uwmSymRC1Add.res.obligs u2 := by
          simp only [Result.obligs, uwmSymRC1Add.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hu2_regs, hregNB .x6 (by decide), hu0_regs, hx6 (by omega), BitVec.add_zero, and_true]
          exact dp0_valid htbl8 htblHi (by omega) (by omega) (by omega)
        have hstAdd := symRun_reloc uwmSymRC1Add uwmIndepRC1Add hsubAdd u2 hu2pc hoblAdd
        set u3 := uwmSymRC1Add.res.st.toState u2 _ with hu3
        have hregAdd : RegsPreserved [.x28, .x29] u2 u3 := SymState.regsPreserved (by decide) u2 _
        have hmemAdd : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemRC1Add, hu2_mem]
        have hreg_s3 : RegsPreserved uwmRDClob s u3 :=
          hreg_s2.trans (hregAdd.mono (by decide)) (fun _ h => h) (fun _ h => h)
        have hdpSub := Dp0InMem.getMem_sub hdp (k := remK') (sv := sCur - d) (d := b) (by omega) (by omega) (by omega)
        have hterm1 : (if b ≤ sCur - d then BitVec.ofNat 64 (dpCnt w b remK' 0 (sCur - d - b)) else 0#64) *
            BitVec.ofNat 64 (remK' + 1) = BitVec.ofNat 64 (dpCnt w b (remK' + 1) 1 (sCur - d)) := by
          rw [dpCnt_one_eq_mul_zero w b (by omega) (remK' + 1) (sCur - d) (by omega), Nat.add_sub_cancel]
          split_ifs with h
          · rw [bv_ofNat_mul, Nat.mul_comm]
          · simp
        have hu3_28 : u3.getReg .x28 = BitVec.ofNat 64 (dpCnt w b (remK' + 1) 0 (sCur - d) + dpCnt w b (remK' + 1) 1 (sCur - d)) := by
          simp only [hu3, SymState.toState_getReg, uwmSymRC1Add.res, RegFile.get, E.eval, BinOp.eval,
            hu2_regs, hregNB .x6 (by decide), hregNB .x13 (by decide), hu0_regs, hx6 (by omega), hx13,
            hu1_28, BitVec.add_zero, hu2_mem, Nat.add_sub_cancel, b, hdpSub, hterm1, bv_ofNat_add]
        have hu3_29 : u3.getReg .x29 = 2#64 := by
          simp [hu3, uwmSymRC1Add.res, RegFile.get, E.eval]
        rcases (show maxC = 1 ∨ maxC = 2 by omega) with rfl | rfl
        · -- `maxC = 1`: `bne a1, 2` jumps to `[368]`
          have hcnt1 : cnt = dpCnt w b (remK' + 1) 0 (sCur - d) + dpCnt w b (remK' + 1) 1 (sCur - d) := by
            rw [hcntEq]; unfold dpAtMost; simp only [Nat.one_ne_zero, ↓reduceIte]
          exact doCmp u3 9 12 (by omega) (by omega)
            (Steps.of_eq (hst0.trans (hstNB.trans (hstChk.trans hstAdd)))
              (by simp [uwmSymRD0.res, uwmSymRNotB0.res, uwmSymRC1Chk.res, uwmSymRC1Add.res])
              (by simp [uwmSymRD0.res, uwmSymRNotB0.res, uwmSymRC1Chk.res, uwmSymRC1Add.res]))
            (by simp only [hu3, SymState.toState_pc, uwmSymRC1Add.res, E.eval, CmpOp.eval,
                  hu2_regs, hregNB .x11 (by decide), hu0_regs, hx11,
                  show (BitVec.ofNat 64 1 != 2#64) = true from rfl, ↓reduceIte]
                exact bv_reloc_off base _ _ _ rfl)
            (by rw [hu3_28, hcnt1])
            (by rw [hregAdd .x5 (by decide), hu2_regs, hregNB .x5 (by decide), hu0_regs, hx5])
            (fun h => by rw [hregAdd .x6 (by decide), hu2_regs, hregNB .x6 (by decide), hu0_regs, hx6 h])
            (fun h => by rw [hregAdd .x7 (by decide), hu2_regs, hregNB .x7 (by decide), hu0_regs, hx7 h])
            (by rw [hregAdd .x11 (by decide), hu2_regs, hregNB .x11 (by decide), hu0_regs, hx11])
            (by rw [hregAdd .x14 (by decide), hu2_regs, hregNB .x14 (by decide), hu0_regs, hx14])
            (by rw [hregAdd .x26 (by decide), hu2_regs, hregNB .x26 (by decide), hu0_regs, hx26])
            hreg_s3 hmemAdd
        · -- `maxC = 2`: falls to `[362]` (`bltu a3, t4 -> [368]`)
          have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 362) := by
            simp only [hu3, SymState.toState_pc, uwmSymRC1Add.res, E.eval, CmpOp.eval,
              hu2_regs, hregNB .x11 (by decide), hu0_regs, hx11,
              show (BitVec.ofNat 64 2 != 2#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          have hsubCK : CodeAt image (base + BitVec.ofNat 64 (4 * 362)) uwmRC2ChkK := by
            simpa [uwmRC2ChkK] using CodeAt.sub hcode 362 1 (by decide)
          have hstCK := symRun_reloc uwmSymRC2ChkK uwmIndepRC2ChkK hsubCK u3 hu3pc
            (by simp [Result.obligs, uwmSymRC2ChkK.res, Oblig.all])
          set u4 := uwmSymRC2ChkK.res.st.toState u3 _ with hu4
          have hu4_regs : ∀ r, u4.getReg r = u3.getReg r := fun r =>
            SymState.regsPreserved (clob := []) (by decide) u3 _ r (by simp)
          have hmemCK : ∀ a, u4.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemRC2ChkK, hmemAdd]
          have hreg_s4 : RegsPreserved uwmRDClob s u4 := fun r hr => (hu4_regs r).trans (hreg_s3 r hr)
          have hultK : (BitVec.ofNat 64 (remK' + 1)).ult (2#64 : Word) = decide (remK' + 1 < 2) := by
            rw [show (2#64 : Word) = BitVec.ofNat 64 2 from rfl, bv_ult_eq,
              bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
          by_cases hk2 : remK' + 1 < 2
          · have hcnt2 : cnt = dpCnt w b (remK' + 1) 0 (sCur - d) + dpCnt w b (remK' + 1) 1 (sCur - d) := by
              rw [hcntEq]; unfold dpAtMost
              simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
              rw [dpCnt_two_eq_mul_zero w b (by omega) (remK' + 1) (sCur - d), if_neg (by omega), Nat.add_zero]
            exact doCmp u4 10 13 (by omega) (by omega)
              (Steps.of_eq (hst0.trans (hstNB.trans (hstChk.trans (hstAdd.trans hstCK))))
                (by simp [uwmSymRD0.res, uwmSymRNotB0.res, uwmSymRC1Chk.res, uwmSymRC1Add.res, uwmSymRC2ChkK.res])
                (by simp [uwmSymRD0.res, uwmSymRNotB0.res, uwmSymRC1Chk.res, uwmSymRC1Add.res, uwmSymRC2ChkK.res]))
              (by simp only [hu4, SymState.toState_pc, uwmSymRC2ChkK.res, E.eval, CmpOp.eval,
                    hregAdd .x13 (by decide), hu2_regs, hregNB .x13 (by decide), hu0_regs, hx13, hu3_29,
                    hultK, decide_eq_true hk2, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl)
              (by rw [hu4_regs, hu3_28, hcnt2])
              (by rw [hu4_regs, hregAdd .x5 (by decide), hu2_regs, hregNB .x5 (by decide), hu0_regs, hx5])
              (fun h => by rw [hu4_regs, hregAdd .x6 (by decide), hu2_regs, hregNB .x6 (by decide), hu0_regs, hx6 h])
              (fun h => by omega)
              (by rw [hu4_regs, hregAdd .x11 (by decide), hu2_regs, hregNB .x11 (by decide), hu0_regs, hx11])
              (by rw [hu4_regs, hregAdd .x14 (by decide), hu2_regs, hregNB .x14 (by decide), hu0_regs, hx14])
              (by rw [hu4_regs, hregAdd .x26 (by decide), hu2_regs, hregNB .x26 (by decide), hu0_regs, hx26])
              hreg_s4 hmemCK
          · have hremK2 : 2 ≤ remK' + 1 := by omega
            have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 363) := by
              simp only [hu4, SymState.toState_pc, uwmSymRC2ChkK.res, E.eval, CmpOp.eval,
                hregAdd .x13 (by decide), hu2_regs, hregNB .x13 (by decide), hu0_regs, hx13, hu3_29,
                hultK, decide_eq_false hk2, Bool.false_eq_true, ↓reduceIte]
              exact bv_reloc_off base _ _ _ rfl
            have hsubCS : CodeAt image (base + BitVec.ofNat 64 (4 * 363)) uwmRC2ChkS := by
              simpa [uwmRC2ChkS] using CodeAt.sub hcode 363 2 (by decide)
            have hstCS := symRun_reloc uwmSymRC2ChkS uwmIndepRC2ChkS hsubCS u4 hu4pc
              (by simp [Result.obligs, uwmSymRC2ChkS.res, Oblig.all])
            set u5 := uwmSymRC2ChkS.res.st.toState u4 _ with hu5
            have hregCS : RegsPreserved [.x30] u4 u5 := SymState.regsPreserved (by decide) u4 _
            have hmemCS : ∀ a, u5.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemRC2ChkS, hmemCK]
            have hreg_s5 : RegsPreserved uwmRDClob s u5 :=
              hreg_s4.trans (hregCS.mono (by decide)) (fun _ h => h) (fun _ h => h)
            have hsubSD : BitVec.ofNat 64 sCur - BitVec.ofNat 64 d = BitVec.ofNat 64 (sCur - d) :=
              bv_ofNat_sub hds (by omega)
            have hultS : (BitVec.ofNat 64 (sCur - d)).ult (BitVec.ofNat 64 (2 * b)) = decide (sCur - d < 2 * b) := by
              rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
            by_cases hs2b : sCur - d < 2 * b
            · have hcnt2 : cnt = dpCnt w b (remK' + 1) 0 (sCur - d) + dpCnt w b (remK' + 1) 1 (sCur - d) := by
                rw [hcntEq]; unfold dpAtMost
                simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
                rw [dpCnt_two_eq_mul_zero w b (by omega) (remK' + 1) (sCur - d), if_neg (by omega), Nat.add_zero]
              exact doCmp u5 12 15 (by omega) (by omega)
                (Steps.of_eq (hst0.trans (hstNB.trans (hstChk.trans (hstAdd.trans (hstCK.trans hstCS)))))
                  (by simp [uwmSymRD0.res, uwmSymRNotB0.res, uwmSymRC1Chk.res, uwmSymRC1Add.res, uwmSymRC2ChkK.res, uwmSymRC2ChkS.res])
                  (by simp [uwmSymRD0.res, uwmSymRNotB0.res, uwmSymRC1Chk.res, uwmSymRC1Add.res, uwmSymRC2ChkK.res, uwmSymRC2ChkS.res]))
                (by simp only [hu5, SymState.toState_pc, uwmSymRC2ChkS.res, E.eval, BinOp.eval, CmpOp.eval,
                      hreg_s4 .x10 (by decide), hreg_s4 .x16 (by decide),
                      hu4_regs, hregAdd .x14 (by decide), hu2_regs, hregNB .x14 (by decide), hu0_regs,
                      hx10, hx14, hx16, hsubSD, b, hultS, decide_eq_true hs2b, ↓reduceIte]
                    exact bv_reloc_off base _ _ _ rfl)
                (by rw [hregCS .x28 (by decide), hu4_regs, hu3_28, hcnt2])
                (by rw [hregCS .x5 (by decide), hu4_regs, hregAdd .x5 (by decide), hu2_regs, hregNB .x5 (by decide), hu0_regs, hx5])
                (fun h => by rw [hregCS .x6 (by decide), hu4_regs, hregAdd .x6 (by decide), hu2_regs, hregNB .x6 (by decide), hu0_regs, hx6 h])
                (fun h => by rw [hregCS .x7 (by decide), hu4_regs, hregAdd .x7 (by decide), hu2_regs, hregNB .x7 (by decide), hu0_regs, hx7 h])
                (by rw [hregCS .x11 (by decide), hu4_regs, hregAdd .x11 (by decide), hu2_regs, hregNB .x11 (by decide), hu0_regs, hx11])
                (by rw [hregCS .x14 (by decide), hu4_regs, hregAdd .x14 (by decide), hu2_regs, hregNB .x14 (by decide), hu0_regs, hx14])
                (by rw [hregCS .x26 (by decide), hu4_regs, hregAdd .x26 (by decide), hu2_regs, hregNB .x26 (by decide), hu0_regs, hx26])
                hreg_s5 hmemCS
            · have h2b_le : 2 * b ≤ sCur - d := by omega
              have hu5pc : u5.pc = base + BitVec.ofNat 64 (4 * 365) := by
                simp only [hu5, SymState.toState_pc, uwmSymRC2ChkS.res, E.eval, BinOp.eval, CmpOp.eval,
                  hreg_s4 .x10 (by decide), hreg_s4 .x16 (by decide),
                  hu4_regs, hregAdd .x14 (by decide), hu2_regs, hregNB .x14 (by decide), hu0_regs,
                  hx10, hx14, hx16, hsubSD, b, hultS, decide_eq_false hs2b, Bool.false_eq_true, ↓reduceIte]
                exact bv_reloc_off base _ _ _ rfl
              have ht2Eq : tblBase + BitVec.ofNat 64 (8192 * (remK' + 1 - 2) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * b)) =
                  tblBase + BitVec.ofNat 64 (8192 * (remK' + 1 - 2) + 512 + 8 * (sCur - d - 2 * b)) :=
                dp0_sub2b_eq (by omega) (by omega) h2b_le
              have hsubAdd2 : CodeAt image (base + BitVec.ofNat 64 (4 * 365)) uwmRC2Add := by
                simpa [uwmRC2Add] using CodeAt.sub hcode 365 3 (by decide)
              have hoblAdd2 : uwmSymRC2Add.res.obligs u5 := by
                simp only [Result.obligs, uwmSymRC2Add.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                  hregCS .x7 (by decide), hu4_regs, hregAdd .x7 (by decide), hu2_regs, hregNB .x7 (by decide),
                  hu0_regs, hx7 hremK2, BitVec.add_zero, and_true, b, ht2Eq]
                exact dp0_valid0 htbl8 htblHi (by omega) (by omega)
              have hstAdd2 := symRun_reloc uwmSymRC2Add uwmIndepRC2Add hsubAdd2 u5 hu5pc hoblAdd2
              set u6 := uwmSymRC2Add.res.st.toState u5 _ with hu6
              have hregAdd2 : RegsPreserved [.x28, .x29] u5 u6 := SymState.regsPreserved (by decide) u5 _
              have hdpVal : s.getMem (tblBase + BitVec.ofNat 64 (8192 * (remK' + 1 - 2) + 512 + 8 * (sCur - d - 2 * b))) =
                  BitVec.ofNat 64 (dpCnt w b (remK' + 1 - 2) 0 (sCur - d - 2 * b)) :=
                (hdp (remK' + 1 - 2) (by omega)).2 (sCur - d - 2 * b) (by omega)
              have hterm2 : BitVec.ofNat 64 (dpCnt w b (remK' + 1 - 2) 0 (sCur - d - 2 * b)) *
                  BitVec.ofNat 64 ((remK' + 1) * (remK' + 1 - 1) / 2) =
                  BitVec.ofNat 64 (dpCnt w b (remK' + 1) 2 (sCur - d)) := by
                rw [bv_ofNat_mul, Nat.mul_comm, dpCnt_two_eq_mul_zero w b (by omega) (remK' + 1) (sCur - d),
                  if_pos ⟨hremK2, h2b_le⟩]
              have hu6_28 : u6.getReg .x28 = BitVec.ofNat 64 cnt := by
                simp only [hu6, SymState.toState_getReg, uwmSymRC2Add.res, RegFile.get, E.eval, BinOp.eval,
                  hregCS .x28 (by decide), hregCS .x7 (by decide), hu4_regs, hregAdd .x7 (by decide),
                  hu2_regs, hregNB .x7 (by decide), hreg_s5 .x15 (by decide), hu0_regs,
                  hu3_28, hx7 hremK2, hx15 hremK2, BitVec.add_zero, hmemCS, b, ht2Eq, hdpVal, hterm2, bv_ofNat_add]
                rw [hcntEq]; unfold dpAtMost
                simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]; rfl
              exact doCmp u6 15 21 le_rfl le_rfl
                (Steps.of_eq (hst0.trans (hstNB.trans (hstChk.trans (hstAdd.trans (hstCK.trans (hstCS.trans hstAdd2))))))
                  (by simp [uwmSymRD0.res, uwmSymRNotB0.res, uwmSymRC1Chk.res, uwmSymRC1Add.res, uwmSymRC2ChkK.res, uwmSymRC2ChkS.res, uwmSymRC2Add.res])
                  (by simp [uwmSymRD0.res, uwmSymRNotB0.res, uwmSymRC1Chk.res, uwmSymRC1Add.res, uwmSymRC2ChkK.res, uwmSymRC2ChkS.res, uwmSymRC2Add.res]))
                (by simp only [hu6, SymState.toState_pc, uwmSymRC2Add.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
                hu6_28
                (by rw [hregAdd2 .x5 (by decide), hregCS .x5 (by decide), hu4_regs, hregAdd .x5 (by decide), hu2_regs, hregNB .x5 (by decide), hu0_regs, hx5])
                (fun h => by rw [hregAdd2 .x6 (by decide), hregCS .x6 (by decide), hu4_regs, hregAdd .x6 (by decide), hu2_regs, hregNB .x6 (by decide), hu0_regs, hx6 h])
                (fun h => by rw [hregAdd2 .x7 (by decide), hregCS .x7 (by decide), hu4_regs, hregAdd .x7 (by decide), hu2_regs, hregNB .x7 (by decide), hu0_regs, hx7 h])
                (by rw [hregAdd2 .x11 (by decide), hregCS .x11 (by decide), hu4_regs, hregAdd .x11 (by decide), hu2_regs, hregNB .x11 (by decide), hu0_regs, hx11])
                (by rw [hregAdd2 .x14 (by decide), hregCS .x14 (by decide), hu4_regs, hregAdd .x14 (by decide), hu2_regs, hregNB .x14 (by decide), hu0_regs, hx14])
                (by rw [hregAdd2 .x26 (by decide), hregCS .x26 (by decide), hu4_regs, hregAdd .x26 (by decide), hu2_regs, hregNB .x26 (by decide), hu0_regs, hx26])
                (hreg_s5.trans (hregAdd2.mono (by decide)) (fun _ h => h) (fun _ h => h))
                (fun a => by rw [SymState.memEq_of_nil uwmMemRC2Add, hmemCS])

/-- Inner `d`-loop `uwm_R_d` (`[340..374]`): matches `unrankAtMostFind` with sharp bound `28 * (res.1 - d) + 22`. -/
private theorem uwm_R_d_loop {image : Image} {base tblBase : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {nh w V remK maxC sCur : Nat}
    (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 54) (hV : V ≤ 500)
    (hremK : remK ≤ nh) (hmax : maxC ≤ 2) (hsV : sCur ≤ V) :
    ∀ (span d rkR : Nat) (_hspan : d + span = w)
      (_hrk : rkR < dpAtMostSeg w (w - 2) remK maxC sCur d w) (s : MachineState),
      Dp0InMem s tblBase nh w V →
      s.pc = base + BitVec.ofNat 64 (4 * 340) →
      s.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d)) →
      (1 ≤ remK → s.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (w - 2))) →
      (2 ≤ remK → s.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * (w - 2)))) →
      s.getReg .x10 = BitVec.ofNat 64 sCur →
      s.getReg .x11 = BitVec.ofNat 64 maxC →
      s.getReg .x13 = BitVec.ofNat 64 remK →
      s.getReg .x14 = BitVec.ofNat 64 d →
      (2 ≤ remK → s.getReg .x15 = BitVec.ofNat 64 (remK * (remK - 1) / 2)) →
      s.getReg .x16 = BitVec.ofNat 64 (2 * (w - 2)) →
      s.getReg .x22 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x26 = BitVec.ofNat 64 rkR →
      let res := unrankAtMostFind w (w - 2) remK maxC sCur rkR d
      let nc := if res.1 = w - 2 then maxC - 1 else maxC
      ∃ t : MachineState, ∃ st cyc : Nat,
        st ≤ 22 * (res.1 - d) + 16 ∧ cyc ≤ 28 * (res.1 - d) + 22 ∧
        Steps image s st cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 375) ∧
        d ≤ res.1 ∧ res.1 < w ∧ res.1 ≤ sCur ∧ res.2 < dpAtMost w (w - 2) remK nc (sCur - res.1) ∧
        t.getReg .x11 = BitVec.ofNat 64 nc ∧
        t.getReg .x14 = BitVec.ofNat 64 res.1 ∧
        t.getReg .x26 = BitVec.ofNat 64 res.2 ∧
        RegsPreserved uwmRDClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro span
  induction span with
  | zero =>
    intro d rkR hspan hrk _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have hdw : d = w := by omega
    subst hdw; unfold dpAtMostSeg at hrk; simp at hrk
  | succ span ih =>
    intro d rkR hspan hrk s hdp hpc hx5 hx6 hx7 hx10 hx11 hx13 hx14 hx15 hx16 hx22 hx26
    have hdw : d < w := by omega
    have hseg := dpAtMostSeg_succ' w (w - 2) remK maxC sCur d w hdw
    have hds : d ≤ sCur := by
      by_contra h
      rw [hseg, if_neg h, Nat.zero_add, dpAtMostSeg_zero_above' _ _ _ _ _ _ _ (by omega)] at hrk; omega
    have hrk64 : rkR < 2 ^ 64 := by
      have h1 : dpAtMostSeg w (w - 2) remK maxC sCur d w ≤ dpAtMost w (w - 2) (remK + 1) maxC sCur := by
        rw [← dpAtMostSeg_full' _ _ _ _ _ hmax]; unfold dpAtMostSeg
        exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico (Nat.zero_le d) le_rfl)
      have h0 : dpCnt w (w - 2) (remK + 1) 0 sCur ≤ 54 ^ 11 :=
        le_trans (dpCnt_zero_succ_le_pow w (w - 2) remK sCur)
          (le_trans (Nat.pow_le_pow_left hw _) (Nat.pow_le_pow_right (by decide) (by omega)))
      have h2 : dpCnt w (w - 2) (remK + 1) 1 sCur ≤ 12 * 54 ^ 10 := by
        rw [dpCnt_one_eq_mul_zero w (w - 2) (by omega) (remK + 1) sCur (by omega), Nat.add_sub_cancel]
        split_ifs
        · have hle : dpCnt w (w - 2) remK 0 (sCur - (w - 2)) ≤ 54 ^ 10 := by
            cases remK with
            | zero => unfold dpCnt; split_ifs <;> decide
            | succ r' =>
              exact le_trans (dpCnt_zero_succ_le_pow w (w - 2) r' _)
                (le_trans (Nat.pow_le_pow_left hw _) (Nat.pow_le_pow_right (by decide) (by omega)))
          exact Nat.mul_le_mul (by omega) hle
        · exact Nat.zero_le _
      have h3 : dpCnt w (w - 2) (remK + 1) 2 sCur ≤ 66 * 54 ^ 9 := by
        rw [dpCnt_two_eq_mul_zero w (w - 2) (by omega) (remK + 1) sCur]
        split_ifs
        · have htri : (remK + 1) * (remK + 1 - 1) / 2 ≤ 66 := by
            rw [Nat.add_sub_cancel]
            have : (remK + 1) * remK ≤ 12 * 11 := Nat.mul_le_mul (by omega) (by omega)
            omega
          have hle : dpCnt w (w - 2) (remK + 1 - 2) 0 (sCur - 2 * (w - 2)) ≤ 54 ^ 9 := by
            cases hkm : remK + 1 - 2 with
            | zero => unfold dpCnt; split_ifs <;> decide
            | succ r' =>
              exact le_trans (dpCnt_zero_succ_le_pow w (w - 2) r' _)
                (le_trans (Nat.pow_le_pow_left hw _) (Nat.pow_le_pow_right (by decide) (by omega)))
          exact Nat.mul_le_mul htri hle
        · exact Nat.zero_le _
      have hsum : 54 ^ 11 + 12 * 54 ^ 10 + 66 * 54 ^ 9 < 2 ^ 64 := by decide
      unfold dpAtMost at h1; split_ifs at h1 <;> omega
    obtain ⟨u, st1, cyc1, hbd1, hst1, hupc, hu11, hu14, hu26, huPtr, hreg1, hmem1⟩ :=
      uwm_R_d_step hcode htbl8 htblHi hnh hw2 hw hV hremK hmax hsV hdw hds hrk64 s hdp hpc
        hx5 hx6 hx7 hx10 hx11 hx13 hx14 hx15 hx16 hx22 hx26
    set cnt := if d = w - 2 then (if maxC = 0 then 0 else dpAtMost w (w - 2) remK (maxC - 1) (sCur - d))
               else dpAtMost w (w - 2) remK maxC (sCur - d)
    have hfind_unfold : unrankAtMostFind w (w - 2) remK maxC sCur rkR d =
        if rkR < cnt then (d, rkR) else unrankAtMostFind w (w - 2) remK maxC sCur (rkR - cnt) (d + 1) := by
      rw [unrankAtMostFind, if_pos hdw, if_pos hds]
    by_cases hlt : rkR < cnt
    · rw [if_pos hlt] at hbd1 hupc hu11 hu14 hu26 hfind_unfold
      have hr2 : rkR < dpAtMost w (w - 2) remK (if d = w - 2 then maxC - 1 else maxC) (sCur - d) := by
        by_cases hdb : d = w - 2
        · have hcne : maxC ≠ 0 := by intro hc0; simp [cnt, hdb, hc0] at hlt
          simpa [cnt, hdb, hcne] using hlt
        · simpa [cnt, hdb] using hlt
      refine ⟨u, st1, cyc1, by simp only [hfind_unfold]; omega, by simp only [hfind_unfold]; omega,
        hst1, hupc, by simp only [hfind_unfold]; omega, by simp only [hfind_unfold]; exact hdw,
        by simp only [hfind_unfold]; exact hds, by simpa only [hfind_unfold] using hr2,
        by simpa only [hfind_unfold] using hu11, by simpa only [hfind_unfold] using hu14,
        by simpa only [hfind_unfold] using hu26, hreg1, hmem1⟩
    · rw [if_neg hlt] at hbd1 hupc hu11 hu14 hu26 hfind_unfold
      have hrk' : rkR - cnt < dpAtMostSeg w (w - 2) remK maxC sCur (d + 1) w := by
        rw [hseg, if_pos hds] at hrk; omega
      have hd1s : d + 1 ≤ sCur := by
        by_contra h
        rw [dpAtMostSeg_zero_above' _ _ _ _ _ _ _ (by omega)] at hrk'; omega
      obtain ⟨hu5, hu6, hu7⟩ := huPtr hlt hd1s
      have hdpU : Dp0InMem u tblBase nh w V := fun k hk =>
        ⟨fun j hj => by rw [hmem1]; exact (hdp k hk).1 j hj,
         fun sv hsv => by rw [hmem1]; exact (hdp k hk).2 sv hsv⟩
      obtain ⟨t, stT, cycT, hstT_le, hcycT_le, hstT, htpc, hres1_ge, hres1_lt, hres1_le, hres2,
              ht11, ht14, ht26, hregT, hmemT⟩ :=
        ih (d + 1) (rkR - cnt) (by omega) hrk' u hdpU hupc hu5 hu6 hu7
          (by rw [hreg1 .x10 (by decide), hx10]) hu11
          (by rw [hreg1 .x13 (by decide), hx13]) hu14
          (fun h => by rw [hreg1 .x15 (by decide), hx15 h])
          (by rw [hreg1 .x16 (by decide), hx16])
          (by rw [hreg1 .x22 (by decide), hx22]) hu26
      refine ⟨t, st1 + stT, cyc1 + cycT,
        by simp only [hfind_unfold]; omega, by simp only [hfind_unfold]; omega,
        hst1.trans hstT, htpc,
        by simp only [hfind_unfold]; omega, by simpa only [hfind_unfold] using hres1_lt,
        by simpa only [hfind_unfold] using hres1_le, by simpa only [hfind_unfold] using hres2,
        by simpa only [hfind_unfold] using ht11, by simpa only [hfind_unfold] using ht14,
        by simpa only [hfind_unfold] using ht26,
        hreg1.trans hregT (fun _ h => h) (fun _ h => h),
        fun a => by rw [hmemT, hmem1]⟩

/-- Helper for executing `[324..339]` (`uwmRInitA` + `uwmRInitB`) in 16 steps / 19 cycles. -/
private theorem uwm_R_init_spec {image : Image} {base tblBase : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm)
    {w l1 i sCur : Nat} (hl1 : l1 ≤ 11) (hi : i < l1) (hw2 : 2 ≤ w) (hw : w ≤ 54) (hsV : sCur ≤ 500)
    (s : MachineState)
    (hpc  : s.pc = base + BitVec.ofNat 64 (4 * 324))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 sCur)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 i)
    (hx19 : s.getReg .x19 = tblBase)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 l1)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (w - 2)) :
    let remK := l1 - i - 1
    let b := w - 2
    ∃ u : MachineState,
      Steps image s 16 19 u ∧
      u.pc = base + BitVec.ofNat 64 (4 * 340) ∧
      u.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - 0)) ∧
      (1 ≤ remK → u.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - 0)) - BitVec.ofNat 64 (8 * b)) ∧
      (2 ≤ remK → u.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - 0)) - BitVec.ofNat 64 (8 * (2 * b))) ∧
      u.getReg .x13 = BitVec.ofNat 64 remK ∧
      u.getReg .x14 = BitVec.ofNat 64 0 ∧
      (2 ≤ remK → u.getReg .x15 = BitVec.ofNat 64 (remK * (remK - 1) / 2)) ∧
      RegsPreserved [.x5, .x6, .x7, .x13, .x14, .x15, .x29, .x30] s u ∧
      (∀ a, u.getMem a = s.getMem a) := by
  intro remK b
  have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 324)) uwmRInitA := by
    simpa [uwmRInitA] using CodeAt.sub hcode 324 8 (by decide)
  have hstA := symRun_reloc uwmSymRInitA uwmIndepRInitA hsubA s hpc
    (by simp [Result.obligs, uwmSymRInitA.res, Oblig.all])
  set v := uwmSymRInitA.res.st.toState s _ with hv
  have hregA : RegsPreserved [.x5, .x6, .x13, .x29] s v := SymState.regsPreserved (by decide) s _
  have hmemA : ∀ a, v.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemRInitA s _
  have hremEq : BitVec.ofNat 64 l1 - BitVec.ofNat 64 i + (18446744073709551615#64 : Word) = BitVec.ofNat 64 remK := by
    rw [bv_ofNat_sub (by omega) (by omega),
      show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
      bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)]
  have hv_13 : v.getReg .x13 = BitVec.ofNat 64 remK := by
    simp only [hv, SymState.toState_getReg, uwmSymRInitA.res, RegFile.get, E.eval, BinOp.eval, hx12, hx21, hremEq]
  have hsh13 : BitVec.ofNat 64 remK <<< 13 = BitVec.ofNat 64 (8192 * remK) := by
    rw [bv_shl_ofNat_eq remK 13 (by decide) (by omega), show remK * 2 ^ 13 = 8192 * remK by omega]
  have hsh3s : BitVec.ofNat 64 sCur <<< 3 = BitVec.ofNat 64 (8 * sCur) := by
    rw [bv_shl_ofNat_eq sCur 3 (by decide) (by omega), show sCur * 2 ^ 3 = 8 * sCur by omega]
  have hv_5 : v.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * sCur) := by
    simp only [hv, SymState.toState_getReg, uwmSymRInitA.res, RegFile.get, E.eval, BinOp.eval,
      hx10, hx12, hx19, hx21, hremEq, show (13#64 : Word).toNat % 64 = 13 from rfl,
      show (3#64 : Word).toNat % 64 = 3 from rfl, hsh13, hsh3s]
    rw [show (512#64 : Word) = BitVec.ofNat 64 512 from rfl, BitVec.add_assoc tblBase, bv_ofNat_add,
      BitVec.add_assoc tblBase, bv_ofNat_add]
  have hv_29 : v.getReg .x29 = BitVec.ofNat 64 8192 := by
    simp [hv, uwmSymRInitA.res, RegFile.get, E.eval]
  have hvpc : v.pc = base + BitVec.ofNat 64 (4 * 332) := by
    simp only [hv, SymState.toState_pc, uwmSymRInitA.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 332)) uwmRInitB := by
    simpa [uwmRInitB] using CodeAt.sub hcode 332 8 (by decide)
  have hstB := symRun_reloc uwmSymRInitB uwmIndepRInitB hsubB v hvpc
    (by simp [Result.obligs, uwmSymRInitB.res, Oblig.all])
  set u := uwmSymRInitB.res.st.toState v _ with hu
  have hregB : RegsPreserved [.x6, .x7, .x14, .x15, .x29, .x30] v u := SymState.regsPreserved (by decide) v _
  have hsh3b : BitVec.ofNat 64 b <<< 3 = BitVec.ofNat 64 (8 * b) := by
    rw [bv_shl_ofNat_eq b 3 (by decide) (by omega), show b * 2 ^ 3 = 8 * b by omega]
  have hstep_bv : BitVec.ofNat 64 8192 + BitVec.ofNat 64 (8 * b) = BitVec.ofNat 64 (8192 + 8 * b) :=
    bv_ofNat_add _ _
  refine ⟨u,
    Steps.of_eq (hstA.trans hstB)
      (by simp [uwmSymRInitA.res, uwmSymRInitB.res]) (by simp [uwmSymRInitA.res, uwmSymRInitB.res]),
    by simp only [hu, SymState.toState_pc, uwmSymRInitB.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
    by rw [hregB .x5 (by decide), hv_5, Nat.sub_zero],
    fun hr1 => by
      simp only [hu, SymState.toState_getReg, uwmSymRInitB.res, RegFile.get, E.eval, BinOp.eval,
        hv_5, hv_29, hregA .x22 (by decide), hx22, show (3#64 : Word).toNat % 64 = 3 from rfl, b, hsh3b, hstep_bv,
        Nat.sub_zero]
      rw [add_sub_assoc, bv_ofNat_sub (by omega) (by omega), add_sub_assoc, bv_ofNat_sub (by omega) (by omega)]
      congr 2; omega,
    fun hr2 => by
      simp only [hu, SymState.toState_getReg, uwmSymRInitB.res, RegFile.get, E.eval, BinOp.eval,
        hv_5, hv_29, hregA .x22 (by decide), hx22, show (3#64 : Word).toNat % 64 = 3 from rfl, b, hsh3b, hstep_bv,
        Nat.sub_zero]
      rw [add_sub_assoc, add_sub_assoc, sub_sub, bv_ofNat_add,
        show 8192 + 8 * b + (8192 + 8 * b) = 8192 * 2 + 8 * (2 * b) by omega,
        (bv_ofNat_add (8192 * 2) (8 * (2 * b))).symm, ← sub_sub, bv_ofNat_sub (by omega) (by omega),
        show 8192 * remK + 512 + 8 * sCur - 8192 * 2 = 8192 * (remK - 2) + 512 + 8 * sCur by omega,
        add_sub_assoc],
    by rw [hregB .x13 (by decide), hv_13],
    by simp [hu, uwmSymRInitB.res, RegFile.get, E.eval],
    fun hr2 => by
      have hrm1 : BitVec.ofNat 64 remK + (18446744073709551615#64 : Word) = BitVec.ofNat 64 (remK - 1) := by
        rw [show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
          bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)]
      simp only [hu, SymState.toState_getReg, uwmSymRInitB.res, RegFile.get, E.eval, BinOp.eval,
        hv_13, hrm1, bv_ofNat_mul, show (1#64 : Word).toNat % 64 = 1 from rfl]
      rw [bv_shr_ofNat_eq (remK * (remK - 1)) 1 (by
        have : remK * (remK - 1) ≤ 11 * 10 := Nat.mul_le_mul (by omega) (by omega); omega)]
      rfl,
    (hregA.mono (by decide)).trans (hregB.mono (by decide)) (fun _ h => h) (fun _ h => h),
    fun a => by rw [SymState.memEq_of_nil uwmMemRInitB, hmemA]⟩

/-- Right half outer loop `uwm_R_i` (`[324..381]`): stores `unrankAtMost` into `ADDR_WOTS_DIGS[l0+i..l0+l1-1]`
    with sharp cycle bound `≤ 28 * sCur + 48 * (l1 - i)`. -/
theorem uwm_R_loop_spec {image : Image} {base tblBase : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    (htblLo : 0x1320 ≤ tblBase.toNat)
    {nh w V l0 l1 : Nat} (hnh : nh ≤ 11) (hl0 : l0 ≤ 11) (hl1 : l1 ≤ nh) (hw2 : 2 ≤ w) (hw : w ≤ 54) (hV : V ≤ 500) :
    ∀ (rem i maxC sCur rkR : Nat) (_hi : i + rem + 1 = l1) (_hmax : maxC ≤ 2) (_hsV : sCur ≤ V)
      (_hrk : rkR < dpAtMost w (w - 2) (rem + 1) maxC sCur) (s : MachineState),
      Dp0InMem s tblBase nh w V →
      s.pc = base + BitVec.ofNat 64 (4 * 324) →
      s.getReg .x10 = BitVec.ofNat 64 sCur →
      s.getReg .x11 = BitVec.ofNat 64 maxC →
      s.getReg .x12 = BitVec.ofNat 64 i →
      s.getReg .x16 = BitVec.ofNat 64 (2 * (w - 2)) →
      s.getReg .x19 = tblBase →
      s.getReg .x20 = BitVec.ofNat 64 l0 →
      s.getReg .x21 = BitVec.ofNat 64 l1 →
      s.getReg .x22 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x26 = BitVec.ofNat 64 rkR →
      s.getReg .x27 = ADDR_WOTS_DIGS →
      let out := unrankAtMost w (w - 2) (rem + 1) maxC sCur rkR
      ∃ t : MachineState, ∃ st cyc : Nat,
        st ≤ 22 * sCur + 39 * (rem + 1) ∧ cyc ≤ 28 * sCur + 48 * (rem + 1) ∧
        Steps image s st cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 382) ∧
        (∀ j < rem + 1, t.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (l0 + i + j))) =
          BitVec.ofNat 64 (out.getD j 0)) ∧
        RegsPreserved uwmRClob s t ∧
        MemEqOutside [(0x1260 + 8 * (l0 + i), 0x1260 + 8 * (l0 + l1))] s t := by
  intro rem
  induction rem with
  | zero =>
    intro i maxC sCur rkR hi hmax hsV hrk s hdp hpc hx10 hx11 hx12 hx16 hx19 hx20 hx21 hx22 hx26 hx27
    obtain ⟨u1, hstI, hu1pc, hu1_5, hu1_6, hu1_7, hu1_13, hu1_14, hu1_15, hregI, hmemI⟩ :=
      uwm_R_init_spec hcode (by omega) (by omega) hw2 hw (by omega) s hpc hx10 hx12 hx19 hx21 hx22
    have hrem0 : l1 - i - 1 = 0 := by omega
    rw [hrem0] at hu1_5 hu1_6 hu1_7 hu1_13 hu1_15
    have hdp1 : Dp0InMem u1 tblBase nh w V := fun k hk =>
      ⟨fun j hj => by rw [hmemI]; exact (hdp k hk).1 j hj,
       fun sv hsv => by rw [hmemI]; exact (hdp k hk).2 sv hsv⟩
    have hrkSeg : rkR < dpAtMostSeg w (w - 2) 0 maxC sCur 0 w := by rw [dpAtMostSeg_full' _ _ _ _ _ hmax]; exact hrk
    obtain ⟨u2, stD, cycD, hstD_le, hcycD_le, hstD, hu2pc, _, hdLt, hdLe, hres2, hu2_11, hu2_14, hu2_26, hregD, hmemD⟩ :=
      uwm_R_d_loop hcode htbl8 htblHi hnh hw2 hw hV (Nat.zero_le _) hmax hsV w 0 rkR (by omega) hrkSeg u1 hdp1
        hu1pc hu1_5 hu1_6 hu1_7
        (by rw [hregI .x10 (by decide), hx10]) (by rw [hregI .x11 (by decide), hx11]) hu1_13 hu1_14 hu1_15
        (by rw [hregI .x16 (by decide), hx16]) (by rw [hregI .x22 (by decide), hx22]) (by rw [hregI .x26 (by decide), hx26])
    have hreg_s2 : RegsPreserved uwmRClob s u2 :=
      (hregI.mono (by decide)).trans (hregD.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 i := by rw [hregD .x12 (by decide), hregI .x12 (by decide), hx12]
    have hu2_20 : u2.getReg .x20 = BitVec.ofNat 64 l0 := by rw [hreg_s2 .x20 (by decide), hx20]
    have hu2_21 : u2.getReg .x21 = BitVec.ofNat 64 l1 := by rw [hreg_s2 .x21 (by decide), hx21]
    have hu2_27 : u2.getReg .x27 = ADDR_WOTS_DIGS := by rw [hreg_s2 .x27 (by decide), hx27]
    have hidx8 : (BitVec.ofNat 64 l0 + BitVec.ofNat 64 i) <<< 3 = BitVec.ofNat 64 (8 * (l0 + i)) := by
      rw [bv_ofNat_add, bv_shl_ofNat_eq (l0 + i) 3 (by decide) (by omega), show (l0 + i) * 2 ^ 3 = 8 * (l0 + i) by omega]
    have haddr_toNat : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (l0 + i))).toNat = 0x1260 + 8 * (l0 + i) := by
      rw [BitVec.toNat_add, show ADDR_WOTS_DIGS.toNat = 0x1260 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsubP : CodeAt image (base + BitVec.ofNat 64 (4 * 375)) uwmRPicked := by
      simpa [uwmRPicked] using CodeAt.sub hcode 375 7 (by decide)
    have hoblP : uwmSymRPicked.res.obligs u2 := by
      simp only [Result.obligs, uwmSymRPicked.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu2_12, hu2_20, hu2_27, show (3#64 : Word).toNat % 64 = 3 from rfl, hidx8, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [haddr_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddr_toNat]; omega)
    have hstP := symRun_reloc uwmSymRPicked uwmIndepRPicked hsubP u2 hu2pc hoblP
    set t := uwmSymRPicked.res.st.toState u2 _ with ht
    have hregP : RegsPreserved [.x10, .x12, .x29] u2 t := SymState.regsPreserved (by decide) u2 _
    have hultF : (BitVec.ofNat 64 i + 1#64).ult (BitVec.ofNat 64 l1) = false := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, show i + 1 = l1 by omega, BitVec.ult]; simp
    refine ⟨t, 16 + stD + 7, 19 + cycD + 7, by omega, by omega,
      Steps.of_eq (hstI.trans (hstD.trans hstP))
        (by simp [uwmSymRPicked.res]; omega) (by simp [uwmSymRPicked.res]; omega),
      by simp only [ht, SymState.toState_pc, uwmSymRPicked.res, E.eval, BinOp.eval, CmpOp.eval,
           hu2_12, hu2_21, hultF, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl,
      fun j hj => by
        have hj0 : j = 0 := by omega
        subst hj0; rw [Nat.add_zero]
        simp only [ht, SymState.toState_getMem, uwmSymRPicked.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hu2_12, hu2_14, hu2_20, hu2_27, show (3#64 : Word).toNat % 64 = 3 from rfl, hidx8, BitVec.add_zero, ↓reduceIte]
        rfl,
      hreg_s2.trans (hregP.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [ht, SymState.toState_getMem, memEval_eq_of_ne u2 _ a (by
          intro kv hkv; simp only [uwmSymRPicked.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
          simp only [Addr.eval, E.eval, BinOp.eval, hu2_12, hu2_20, hu2_27, show (3#64 : Word).toNat % 64 = 3 from rfl,
            hidx8, BitVec.add_zero, haddr_toNat] at h1; omega), hmemD, hmemI]⟩
  | succ rem ih =>
    intro i maxC sCur rkR hi hmax hsV hrk s hdp hpc hx10 hx11 hx12 hx16 hx19 hx20 hx21 hx22 hx26 hx27
    obtain ⟨u1, hstI, hu1pc, hu1_5, hu1_6, hu1_7, hu1_13, hu1_14, hu1_15, hregI, hmemI⟩ :=
      uwm_R_init_spec hcode (by omega) (by omega) hw2 hw (by omega) s hpc hx10 hx12 hx19 hx21 hx22
    have hremEq : l1 - i - 1 = rem + 1 := by omega
    rw [hremEq] at hu1_5 hu1_6 hu1_7 hu1_13 hu1_15
    have hdp1 : Dp0InMem u1 tblBase nh w V := fun k hk =>
      ⟨fun j hj => by rw [hmemI]; exact (hdp k hk).1 j hj,
       fun sv hsv => by rw [hmemI]; exact (hdp k hk).2 sv hsv⟩
    have hrkSeg : rkR < dpAtMostSeg w (w - 2) (rem + 1) maxC sCur 0 w := by rw [dpAtMostSeg_full' _ _ _ _ _ hmax]; exact hrk
    obtain ⟨u2, stD, cycD, hstD_le, hcycD_le, hstD, hu2pc, _, hdLt, hdLe, hres2, hu2_11, hu2_14, hu2_26, hregD, hmemD⟩ :=
      uwm_R_d_loop hcode htbl8 htblHi hnh hw2 hw hV (by omega) hmax hsV w 0 rkR (by omega) hrkSeg u1 hdp1
        hu1pc hu1_5 hu1_6 hu1_7
        (by rw [hregI .x10 (by decide), hx10]) (by rw [hregI .x11 (by decide), hx11]) hu1_13 hu1_14 hu1_15
        (by rw [hregI .x16 (by decide), hx16]) (by rw [hregI .x22 (by decide), hx22]) (by rw [hregI .x26 (by decide), hx26])
    set res := unrankAtMostFind w (w - 2) (rem + 1) maxC sCur rkR 0
    set nc := if res.1 = w - 2 then maxC - 1 else maxC
    have hreg_s2 : RegsPreserved uwmRClob s u2 :=
      (hregI.mono (by decide)).trans (hregD.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hu2_10 : u2.getReg .x10 = BitVec.ofNat 64 sCur := by rw [hregD .x10 (by decide), hregI .x10 (by decide), hx10]
    have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 i := by rw [hregD .x12 (by decide), hregI .x12 (by decide), hx12]
    have hu2_16 : u2.getReg .x16 = BitVec.ofNat 64 (2 * (w - 2)) := by rw [hreg_s2 .x16 (by decide), hx16]
    have hu2_19 : u2.getReg .x19 = tblBase := by rw [hreg_s2 .x19 (by decide), hx19]
    have hu2_20 : u2.getReg .x20 = BitVec.ofNat 64 l0 := by rw [hreg_s2 .x20 (by decide), hx20]
    have hu2_21 : u2.getReg .x21 = BitVec.ofNat 64 l1 := by rw [hreg_s2 .x21 (by decide), hx21]
    have hu2_22 : u2.getReg .x22 = BitVec.ofNat 64 (w - 2) := by rw [hreg_s2 .x22 (by decide), hx22]
    have hu2_27 : u2.getReg .x27 = ADDR_WOTS_DIGS := by rw [hreg_s2 .x27 (by decide), hx27]
    have hidx8 : (BitVec.ofNat 64 l0 + BitVec.ofNat 64 i) <<< 3 = BitVec.ofNat 64 (8 * (l0 + i)) := by
      rw [bv_ofNat_add, bv_shl_ofNat_eq (l0 + i) 3 (by decide) (by omega), show (l0 + i) * 2 ^ 3 = 8 * (l0 + i) by omega]
    have haddr_toNat : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (l0 + i))).toNat = 0x1260 + 8 * (l0 + i) := by
      rw [BitVec.toNat_add, show ADDR_WOTS_DIGS.toNat = 0x1260 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsubP : CodeAt image (base + BitVec.ofNat 64 (4 * 375)) uwmRPicked := by
      simpa [uwmRPicked] using CodeAt.sub hcode 375 7 (by decide)
    have hoblP : uwmSymRPicked.res.obligs u2 := by
      simp only [Result.obligs, uwmSymRPicked.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu2_12, hu2_20, hu2_27, show (3#64 : Word).toNat % 64 = 3 from rfl, hidx8, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [haddr_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddr_toNat]; omega)
    have hstP := symRun_reloc uwmSymRPicked uwmIndepRPicked hsubP u2 hu2pc hoblP
    set u3 := uwmSymRPicked.res.st.toState u2 _ with hu3
    have hregP : RegsPreserved [.x10, .x12, .x29] u2 u3 := SymState.regsPreserved (by decide) u2 _
    have hmemP : MemEqOutside [(0x1260 + 8 * (l0 + i), 0x1260 + 8 * (l0 + i + 1))] s u3 := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu3, SymState.toState_getMem, memEval_eq_of_ne u2 _ a (by
        intro kv hkv; simp only [uwmSymRPicked.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hu2_12, hu2_20, hu2_27, show (3#64 : Word).toNat % 64 = 3 from rfl,
          hidx8, BitVec.add_zero, haddr_toNat] at h1; omega), hmemD, hmemI]
    have hdp3 : Dp0InMem u3 tblBase nh w V :=
      hdp.of_memEqOutside hmemP hV hnh htblHi (by intro r hr; simp at hr; subst hr; left; omega)
    have hultT : (BitVec.ofNat 64 i + 1#64).ult (BitVec.ofNat 64 l1) = true := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ult_eq,
        bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), decide_eq_true (by omega)]
    have hu3_slot : u3.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (l0 + i))) = BitVec.ofNat 64 res.1 := by
      simp only [hu3, SymState.toState_getMem, uwmSymRPicked.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hu2_12, hu2_14, hu2_20, hu2_27, show (3#64 : Word).toNat % 64 = 3 from rfl, hidx8, BitVec.add_zero, ↓reduceIte]
    have hnc_le : nc ≤ 2 := by dsimp only [nc]; split_ifs <;> omega
    obtain ⟨t, stT, cycT, hstT_le, hcycT_le, hstT, htpc, htMem, hregT, hmemT⟩ :=
      ih (i + 1) nc (sCur - res.1) res.2 (by omega) hnc_le (by omega) hres2 u3 hdp3
        (by simp only [hu3, SymState.toState_pc, uwmSymRPicked.res, E.eval, BinOp.eval, CmpOp.eval,
              hu2_12, hu2_21, hultT, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl)
        (by simp only [hu3, SymState.toState_getReg, uwmSymRPicked.res, RegFile.get, E.eval, BinOp.eval,
              hu2_10, hu2_14]; exact bv_ofNat_sub hdLe (by omega))
        (by rw [hregP .x11 (by decide), hu2_11])
        (by simp only [hu3, SymState.toState_getReg, uwmSymRPicked.res, RegFile.get, E.eval, BinOp.eval,
              hu2_12, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add])
        (by rw [hregP .x16 (by decide), hu2_16])
        (by rw [hregP .x19 (by decide), hu2_19]) (by rw [hregP .x20 (by decide), hu2_20])
        (by rw [hregP .x21 (by decide), hu2_21]) (by rw [hregP .x22 (by decide), hu2_22])
        (by rw [hregP .x26 (by decide), hu2_26]) (by rw [hregP .x27 (by decide), hu2_27])
    refine ⟨t, 16 + stD + 7 + stT, 19 + cycD + 7 + cycT,
      by omega, by omega,
      Steps.of_eq (hstI.trans (hstD.trans (hstP.trans hstT)))
        (by simp [uwmSymRPicked.res]; omega) (by simp [uwmSymRPicked.res]; omega),
      htpc,
      fun j hj => by
        cases j with
        | zero =>
          rw [Nat.add_zero, hmemT _ (by intro r hr; simp at hr; subst hr; left; rw [haddr_toNat]; omega), hu3_slot]
          rfl
        | succ j' =>
          have h := htMem j' (by omega)
          rw [show l0 + i + (j' + 1) = l0 + (i + 1) + j' by omega, h]; rfl,
      (hreg_s2.trans (hregP.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans hregT (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [hmemT a (by intro r hr; simp at hr; subst hr; omega),
          hmemP a (by intro r hr; simp at hr; subst hr; omega)]⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsRight
