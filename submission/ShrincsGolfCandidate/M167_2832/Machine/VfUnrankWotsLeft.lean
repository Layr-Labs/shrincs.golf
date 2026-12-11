import ShrincsGolfCandidate.M167_2832.Machine.VfWotsMath
import ShrincsGolfCandidate.M167_2832.Machine.MemPreds

/-!
# `M167_2832` WOTS+C MitM Unranking: Left Half Loop (`VfUnrankWotsLeft.lean`)

Proves the lexicographic left-half unranking loop in `CODE_unrank_wots_mitm` (`0x1810`):
- `uwm_L_loop_spec` (`[262..319]`): unranks `WotsCode.unrankExact w (w - 2) l0 c0 s0 rkL`
  for `c0 ∈ {0, 1, 2}` into `ADDR_WOTS_DIGS[0..l0-1]` with sharp cycle bound
  `≤ 20 * s0 + 39 * l0`.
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

def uwmLClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x25, .x28, .x29, .x30]

private abbrev uwmLDClob : List Reg := [.x5, .x6, .x7, .x11, .x14, .x25, .x28, .x29, .x30]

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

/-! ### Left Half (`[262..319]`) — Exact `c ∈ {0, 1, 2}` -/

private def uwmLInitA   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 262 8
private def uwmLInitB   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 270 8
private def uwmLD0      : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 278 1
private def uwmLBeq0    : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 279 1
private def uwmLBeq1Chk : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 280 2
private def uwmLBeq1Ld  : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 282 2
private def uwmLBeq2Chk : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 284 1
private def uwmLBeq2Ld  : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 285 2
private def uwmLBCmp    : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 287 1
private def uwmLBSub    : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 288 2
private def uwmLPickB   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 290 2
private def uwmLNotB    : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 292 1
private def uwmLC0      : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 293 2
private def uwmLC1Br    : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 295 2
private def uwmLC1Chk   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 297 1
private def uwmLC1Ld    : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 298 3
private def uwmLC2ChkK  : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 301 2
private def uwmLC2ChkS  : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 303 2
private def uwmLC2Ld    : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 305 2
private def uwmLCmp     : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 307 1
private def uwmLSub     : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 308 1
private def uwmLDNext   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 309 5
private def uwmLPicked  : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 314 6

shrincs_block uwmSymLInitA   := symRun {} uwmLInitA   0x1000#64 12
shrincs_block uwmSymLInitB   := symRun {} uwmLInitB   0x1000#64 12
shrincs_block uwmSymLD0      := symRun {} uwmLD0      0x1000#64 4
shrincs_block uwmSymLBeq0    := symRun {} uwmLBeq0    0x1000#64 4
shrincs_block uwmSymLBeq1Chk := symRun {} uwmLBeq1Chk 0x1000#64 4
shrincs_block uwmSymLBeq1Ld  := symRun {} uwmLBeq1Ld  0x1000#64 4
shrincs_block uwmSymLBeq2Chk := symRun {} uwmLBeq2Chk 0x1000#64 4
shrincs_block uwmSymLBeq2Ld  := symRun {} uwmLBeq2Ld  0x1000#64 4
shrincs_block uwmSymLBCmp    := symRun {} uwmLBCmp    0x1000#64 4
shrincs_block uwmSymLBSub    := symRun {} uwmLBSub    0x1000#64 4
shrincs_block uwmSymLPickB   := symRun {} uwmLPickB   0x1000#64 4
shrincs_block uwmSymLNotB    := symRun {} uwmLNotB    0x1000#64 4
shrincs_block uwmSymLC0      := symRun {} uwmLC0      0x1000#64 4
shrincs_block uwmSymLC1Br    := symRun {} uwmLC1Br    0x1000#64 4
shrincs_block uwmSymLC1Chk   := symRun {} uwmLC1Chk   0x1000#64 4
shrincs_block uwmSymLC1Ld    := symRun {} uwmLC1Ld    0x1000#64 5
shrincs_block uwmSymLC2ChkK  := symRun {} uwmLC2ChkK  0x1000#64 4
shrincs_block uwmSymLC2ChkS  := symRun {} uwmLC2ChkS  0x1000#64 4
shrincs_block uwmSymLC2Ld    := symRun {} uwmLC2Ld    0x1000#64 4
shrincs_block uwmSymLCmp     := symRun {} uwmLCmp     0x1000#64 4
shrincs_block uwmSymLSub     := symRun {} uwmLSub     0x1000#64 4
shrincs_block uwmSymLDNext   := symRun {} uwmLDNext   0x1000#64 8
shrincs_block uwmSymLPicked  := symRun {} uwmLPicked  0x1000#64 10

private theorem uwmIndepLInitA   : allPcIndep uwmLInitA   = true := rfl
private theorem uwmIndepLInitB   : allPcIndep uwmLInitB   = true := rfl
private theorem uwmIndepLD0      : allPcIndep uwmLD0      = true := rfl
private theorem uwmIndepLBeq0    : allPcIndep uwmLBeq0    = true := rfl
private theorem uwmIndepLBeq1Chk : allPcIndep uwmLBeq1Chk = true := rfl
private theorem uwmIndepLBeq1Ld  : allPcIndep uwmLBeq1Ld  = true := rfl
private theorem uwmIndepLBeq2Chk : allPcIndep uwmLBeq2Chk = true := rfl
private theorem uwmIndepLBeq2Ld  : allPcIndep uwmLBeq2Ld  = true := rfl
private theorem uwmIndepLBCmp    : allPcIndep uwmLBCmp    = true := rfl
private theorem uwmIndepLBSub    : allPcIndep uwmLBSub    = true := rfl
private theorem uwmIndepLPickB   : allPcIndep uwmLPickB   = true := rfl
private theorem uwmIndepLNotB    : allPcIndep uwmLNotB    = true := rfl
private theorem uwmIndepLC0      : allPcIndep uwmLC0      = true := rfl
private theorem uwmIndepLC1Br    : allPcIndep uwmLC1Br    = true := rfl
private theorem uwmIndepLC1Chk   : allPcIndep uwmLC1Chk   = true := rfl
private theorem uwmIndepLC1Ld    : allPcIndep uwmLC1Ld    = true := rfl
private theorem uwmIndepLC2ChkK  : allPcIndep uwmLC2ChkK  = true := rfl
private theorem uwmIndepLC2ChkS  : allPcIndep uwmLC2ChkS  = true := rfl
private theorem uwmIndepLC2Ld    : allPcIndep uwmLC2Ld    = true := rfl
private theorem uwmIndepLCmp     : allPcIndep uwmLCmp     = true := rfl
private theorem uwmIndepLSub     : allPcIndep uwmLSub     = true := rfl
private theorem uwmIndepLDNext   : allPcIndep uwmLDNext   = true := rfl
private theorem uwmIndepLPicked  : allPcIndep uwmLPicked  = true := rfl

private theorem uwmMemLInitA   : uwmSymLInitA.res.st.mem   = [] := rfl
private theorem uwmMemLInitB   : uwmSymLInitB.res.st.mem   = [] := rfl
private theorem uwmMemLD0      : uwmSymLD0.res.st.mem      = [] := rfl
private theorem uwmMemLBeq0    : uwmSymLBeq0.res.st.mem    = [] := rfl
private theorem uwmMemLBeq1Chk : uwmSymLBeq1Chk.res.st.mem = [] := rfl
private theorem uwmMemLBeq1Ld  : uwmSymLBeq1Ld.res.st.mem  = [] := rfl
private theorem uwmMemLBeq2Chk : uwmSymLBeq2Chk.res.st.mem = [] := rfl
private theorem uwmMemLBeq2Ld  : uwmSymLBeq2Ld.res.st.mem  = [] := rfl
private theorem uwmMemLBCmp    : uwmSymLBCmp.res.st.mem    = [] := rfl
private theorem uwmMemLBSub    : uwmSymLBSub.res.st.mem    = [] := rfl
private theorem uwmMemLPickB   : uwmSymLPickB.res.st.mem   = [] := rfl
private theorem uwmMemLNotB    : uwmSymLNotB.res.st.mem    = [] := rfl
private theorem uwmMemLC0      : uwmSymLC0.res.st.mem      = [] := rfl
private theorem uwmMemLC1Br    : uwmSymLC1Br.res.st.mem    = [] := rfl
private theorem uwmMemLC1Chk   : uwmSymLC1Chk.res.st.mem   = [] := rfl
private theorem uwmMemLC1Ld    : uwmSymLC1Ld.res.st.mem    = [] := rfl
private theorem uwmMemLC2ChkK  : uwmSymLC2ChkK.res.st.mem  = [] := rfl
private theorem uwmMemLC2ChkS  : uwmSymLC2ChkS.res.st.mem  = [] := rfl
private theorem uwmMemLC2Ld    : uwmSymLC2Ld.res.st.mem    = [] := rfl
private theorem uwmMemLCmp     : uwmSymLCmp.res.st.mem     = [] := rfl
private theorem uwmMemLSub     : uwmSymLSub.res.st.mem     = [] := rfl
private theorem uwmMemLDNext   : uwmSymLDNext.res.st.mem   = [] := rfl

/-- Single `d`-iteration of `uwm_L_d` (`[278..313]`): either picks `d` (`→ [314]`) or advances to `d + 1` (`→ [278]`). -/
private theorem uwm_L_d_step {image : Image} {base tblBase : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {nh w V remK cCur sCur rkL d : Nat}
    (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 54) (hV : V ≤ 500)
    (hremK : remK ≤ nh) (hc : cCur ≤ 2) (hsV : sCur ≤ V) (hdw : d < w) (hds : d ≤ sCur)
    (hrk64 : rkL < 2 ^ 64) (s : MachineState) (hdp : Dp0InMem s tblBase nh w V)
    (hpc  : s.pc = base + BitVec.ofNat 64 (4 * 278))
    (hx5  : s.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d)))
    (hx6  : 1 ≤ remK → s.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (w - 2)))
    (hx7  : 2 ≤ remK → s.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * (w - 2))))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 sCur)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 cCur)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 remK)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 d)
    (hx15 : 2 ≤ remK → s.getReg .x15 = BitVec.ofNat 64 (remK * (remK - 1) / 2))
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 (2 * (w - 2)))
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (w - 2))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 rkL) :
    let b := w - 2
    let cnt := if d = b then (if cCur = 0 then 0 else dpCnt w b remK (cCur - 1) (sCur - d))
               else dpCnt w b remK cCur (sCur - d)
    ∃ t : MachineState, ∃ st cyc : Nat,
      (if rkL < cnt then st ≤ 11 ∧ cyc ≤ 14 else st ≤ 17 ∧ cyc ≤ 20) ∧
      Steps image s st cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if rkL < cnt then 314 else 278)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (if rkL < cnt then (if d = b then cCur - 1 else cCur) else cCur) ∧
      t.getReg .x14 = BitVec.ofNat 64 (if rkL < cnt then d else d + 1) ∧
      t.getReg .x25 = BitVec.ofNat 64 (if rkL < cnt then rkL else rkL - cnt) ∧
      (¬ rkL < cnt → d + 1 ≤ sCur →
        t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - (d + 1))) ∧
        (1 ≤ remK → t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * b)) ∧
        (2 ≤ remK → t.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * (2 * b)))) ∧
      RegsPreserved uwmLDClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro b cnt
  -- Helper for executing `uwmLDNext` (`[309..313]`) from any intermediate state `u`
  have doNext : ∀ (u : MachineState) (rkNext : Nat),
      u.pc = base + BitVec.ofNat 64 (4 * 309) →
      u.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d)) →
      (1 ≤ remK → u.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * b)) →
      (2 ≤ remK → u.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * b))) →
      u.getReg .x11 = BitVec.ofNat 64 cCur →
      u.getReg .x14 = BitVec.ofNat 64 d →
      u.getReg .x25 = BitVec.ofNat 64 rkNext →
      RegsPreserved uwmLDClob s u →
      (∀ a, u.getMem a = s.getMem a) →
      ∃ t : MachineState, Steps image u 5 5 t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 278) ∧
        t.getReg .x11 = BitVec.ofNat 64 cCur ∧
        t.getReg .x14 = BitVec.ofNat 64 (d + 1) ∧
        t.getReg .x25 = BitVec.ofNat 64 rkNext ∧
        (d + 1 ≤ sCur →
          t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - (d + 1))) ∧
          (1 ≤ remK → t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * b)) ∧
          (2 ≤ remK → t.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * (2 * b)))) ∧
        RegsPreserved uwmLDClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
    intro u rkNext hupc hu5 hu6 hu7 hu11 hu14 hu25 hregU hmemU
    have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 309)) uwmLDNext := by
      simpa [uwmLDNext] using CodeAt.sub hcode 309 5 (by decide)
    have hstN := symRun_reloc uwmSymLDNext uwmIndepLDNext hsubN u hupc
      (by simp [Result.obligs, uwmSymLDNext.res, Oblig.all])
    set t := uwmSymLDNext.res.st.toState u _ with ht
    have hregN : RegsPreserved [.x5, .x6, .x7, .x14] u t := SymState.regsPreserved (by decide) u _
    refine ⟨t, Steps.of_eq hstN (by simp [uwmSymLDNext.res]) (by simp [uwmSymLDNext.res]),
      by simp only [ht, SymState.toState_pc, uwmSymLDNext.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
      by rw [hregN .x11 (by decide), hu11],
      by simp only [ht, SymState.toState_getReg, uwmSymLDNext.res, RegFile.get, E.eval, BinOp.eval, hu14,
           show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
      by rw [hregN .x25 (by decide), hu25],
      fun hd1 => ⟨
        by simp only [ht, SymState.toState_getReg, uwmSymLDNext.res, RegFile.get, E.eval, BinOp.eval, hu5]
           rw [BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
             show 8192 * remK + 512 + 8 * (sCur - d) - 8 = 8192 * remK + 512 + 8 * (sCur - (d + 1)) by omega],
        fun hr1 => by
           simp only [ht, SymState.toState_getReg, uwmSymLDNext.res, RegFile.get, E.eval, BinOp.eval, hu6 hr1]
           rw [BitVec.sub_add_comm, BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
             show 8192 * (remK - 1) + 512 + 8 * (sCur - d) - 8 = 8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1)) by omega],
        fun hr2 => by
           simp only [ht, SymState.toState_getReg, uwmSymLDNext.res, RegFile.get, E.eval, BinOp.eval, hu7 hr2]
           rw [BitVec.sub_add_comm, BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
             show 8192 * (remK - 2) + 512 + 8 * (sCur - d) - 8 = 8192 * (remK - 2) + 512 + 8 * (sCur - (d + 1)) by omega]⟩,
      hregU.trans (hregN.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [SymState.memEq_of_nil uwmMemLDNext, hmemU]⟩
  -- `[278]` bne a4, s6 -> [292]
  have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 278)) uwmLD0 := by
    simpa [uwmLD0] using CodeAt.sub hcode 278 1 (by decide)
  have hst0 := symRun_reloc uwmSymLD0 uwmIndepLD0 hsub0 s hpc
    (by simp [Result.obligs, uwmSymLD0.res, Oblig.all])
  set u0 := uwmSymLD0.res.st.toState s _ with hu0
  have hu0_regs : ∀ r, u0.getReg r = s.getReg r := fun r =>
    SymState.regsPreserved (clob := []) (by decide) s _ r (by simp)
  have hu0_mem : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemLD0 s _
  by_cases hdb : d = b
  · -- `d == b` branch (`[279..291]`)
    have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 279) := by
      simp only [hu0, SymState.toState_pc, uwmSymLD0.res, E.eval, CmpOp.eval, hx14, hx22, b, hdb,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hsubB0 : CodeAt image (base + BitVec.ofNat 64 (4 * 279)) uwmLBeq0 := by
      simpa [uwmLBeq0] using CodeAt.sub hcode 279 1 (by decide)
    have hstB0 := symRun_reloc uwmSymLBeq0 uwmIndepLBeq0 hsubB0 u0 hu0pc
      (by simp [Result.obligs, uwmSymLBeq0.res, Oblig.all])
    set u1 := uwmSymLBeq0.res.st.toState u0 _ with hu1
    have hu1_regs : ∀ r, u1.getReg r = s.getReg r := fun r =>
      (SymState.regsPreserved (clob := []) (by decide) u0 _ r (by simp)).trans (hu0_regs r)
    have hu1_mem : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemLBeq0, hu0_mem]
    -- Helper for `[287..291]` (`uwmLBCmp`, `uwmLBSub`, `uwmLPickB`) given `u.getReg .x28 = BitVec.ofNat 64 cnt`
    have doBCmp : ∀ (u : MachineState) (stPre cycPre : Nat),
        stPre ≤ 7 → cycPre ≤ 10 → Steps image s stPre cycPre u →
        u.pc = base + BitVec.ofNat 64 (4 * 287) →
        cnt < 2 ^ 64 →
        u.getReg .x28 = BitVec.ofNat 64 cnt →
        u.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d)) →
        (1 ≤ remK → u.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * b)) →
        (2 ≤ remK → u.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * b))) →
        u.getReg .x11 = BitVec.ofNat 64 cCur →
        u.getReg .x14 = BitVec.ofNat 64 d →
        u.getReg .x25 = BitVec.ofNat 64 rkL →
        RegsPreserved uwmLDClob s u →
        (∀ a, u.getMem a = s.getMem a) →
        1 ≤ cCur →
        ∃ t : MachineState, ∃ st cyc : Nat,
          (if rkL < cnt then st ≤ 11 ∧ cyc ≤ 14 else st ≤ 17 ∧ cyc ≤ 20) ∧
          Steps image s st cyc t ∧
          t.pc = base + BitVec.ofNat 64 (4 * (if rkL < cnt then 314 else 278)) ∧
          t.getReg .x11 = BitVec.ofNat 64 (if rkL < cnt then (if d = b then cCur - 1 else cCur) else cCur) ∧
          t.getReg .x14 = BitVec.ofNat 64 (if rkL < cnt then d else d + 1) ∧
          t.getReg .x25 = BitVec.ofNat 64 (if rkL < cnt then rkL else rkL - cnt) ∧
          (¬ rkL < cnt → d + 1 ≤ sCur →
            t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - (d + 1))) ∧
            (1 ≤ remK → t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * b)) ∧
            (2 ≤ remK → t.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * (2 * b)))) ∧
          RegsPreserved uwmLDClob s t ∧
          (∀ a, t.getMem a = s.getMem a) := by
      intro u stPre cycPre hstP hcycP hstepsP hupc hcntLt hu28 hu5 hu6 hu7 hu11 hu14 hu25 hregU hmemU hcPos
      have hsubBC : CodeAt image (base + BitVec.ofNat 64 (4 * 287)) uwmLBCmp := by
        simpa [uwmLBCmp] using CodeAt.sub hcode 287 1 (by decide)
      have hstBC := symRun_reloc uwmSymLBCmp uwmIndepLBCmp hsubBC u hupc
        (by simp [Result.obligs, uwmSymLBCmp.res, Oblig.all])
      set v := uwmSymLBCmp.res.st.toState u _ with hv
      have hv_regs : ∀ r, v.getReg r = u.getReg r := fun r =>
        SymState.regsPreserved (clob := []) (by decide) u _ r (by simp)
      have hv_mem : ∀ a, v.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemLBCmp, hmemU]
      have hregV : RegsPreserved uwmLDClob s v := fun r hr => (hv_regs r).trans (hregU r hr)
      have hult_eq : (BitVec.ofNat 64 rkL).ult (BitVec.ofNat 64 cnt) = decide (rkL < cnt) := by
        rw [bv_ult_eq, bv_ofNat_toNat_of_lt hrk64, bv_ofNat_toNat_of_lt hcntLt]
      by_cases hlt : rkL < cnt
      · have hvpc : v.pc = base + BitVec.ofNat 64 (4 * 290) := by
          simp only [hv, SymState.toState_pc, uwmSymLBCmp.res, E.eval, CmpOp.eval,
            hu25, hu28, hult_eq, decide_eq_true hlt, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubP : CodeAt image (base + BitVec.ofNat 64 (4 * 290)) uwmLPickB := by
          simpa [uwmLPickB] using CodeAt.sub hcode 290 2 (by decide)
        have hstP' := symRun_reloc uwmSymLPickB uwmIndepLPickB hsubP v hvpc
          (by simp [Result.obligs, uwmSymLPickB.res, Oblig.all])
        set t := uwmSymLPickB.res.st.toState v _ with ht
        have hregP : RegsPreserved [.x11] v t := SymState.regsPreserved (by decide) v _
        have hcSub : BitVec.ofNat 64 cCur + (18446744073709551615#64 : Word) = BitVec.ofNat 64 (cCur - 1) := by
          rw [show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
            bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)]
        refine ⟨t, stPre + 3, cycPre + 3, by simp only [hlt, ↓reduceIte]; omega,
          Steps.of_eq (hstepsP.trans (hstBC.trans hstP'))
            (by simp [uwmSymLBCmp.res, uwmSymLPickB.res])
            (by simp [uwmSymLBCmp.res, uwmSymLPickB.res]),
          by simp only [hlt, ↓reduceIte, ht, SymState.toState_pc, uwmSymLPickB.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
          by simp only [hlt, hdb, ↓reduceIte, ht, SymState.toState_getReg, uwmSymLPickB.res, RegFile.get, E.eval, BinOp.eval,
               hv_regs, hu11, hcSub],
          by simp only [hlt, ↓reduceIte]; rw [hregP .x14 (by decide), hv_regs, hu14],
          by simp only [hlt, ↓reduceIte]; rw [hregP .x25 (by decide), hv_regs, hu25],
          fun h => absurd hlt h,
          hregV.trans (hregP.mono (by decide)) (fun _ h => h) (fun _ h => h),
          fun a => by rw [SymState.memEq_of_nil uwmMemLPickB, hv_mem]⟩
      · have hvpc : v.pc = base + BitVec.ofNat 64 (4 * 288) := by
          simp only [hv, SymState.toState_pc, uwmSymLBCmp.res, E.eval, CmpOp.eval,
            hu25, hu28, hult_eq, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubS : CodeAt image (base + BitVec.ofNat 64 (4 * 288)) uwmLBSub := by
          simpa [uwmLBSub] using CodeAt.sub hcode 288 2 (by decide)
        have hstS := symRun_reloc uwmSymLBSub uwmIndepLBSub hsubS v hvpc
          (by simp [Result.obligs, uwmSymLBSub.res, Oblig.all])
        set v2 := uwmSymLBSub.res.st.toState v _ with hv2
        have hregS : RegsPreserved [.x25] v v2 := SymState.regsPreserved (by decide) v _
        have hmemS : ∀ a, v2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemLBSub, hv_mem]
        obtain ⟨t, hstN, htpc, ht11, ht14, ht25, htPtr, hregT, hmemT⟩ :=
          doNext v2 (rkL - cnt)
            (by simp only [hv2, SymState.toState_pc, uwmSymLBSub.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
            (by rw [hregS .x5 (by decide), hv_regs, hu5])
            (fun h => by rw [hregS .x6 (by decide), hv_regs, hu6 h])
            (fun h => by rw [hregS .x7 (by decide), hv_regs, hu7 h])
            (by rw [hregS .x11 (by decide), hv_regs, hu11])
            (by rw [hregS .x14 (by decide), hv_regs, hu14])
            (by simp only [hv2, SymState.toState_getReg, uwmSymLBSub.res, RegFile.get, E.eval, BinOp.eval,
                  hv_regs, hu25, hu28]; exact bv_ofNat_sub (by omega) hrk64)
            (hregV.trans (hregS.mono (by decide)) (fun _ h => h) (fun _ h => h)) hmemS
        refine ⟨t, stPre + 8, cycPre + 8, by simp only [hlt, ↓reduceIte]; omega,
          Steps.of_eq (hstepsP.trans (hstBC.trans (hstS.trans hstN)))
            (by simp [uwmSymLBCmp.res, uwmSymLBSub.res])
            (by simp [uwmSymLBCmp.res, uwmSymLBSub.res]),
          by simpa only [hlt, ↓reduceIte] using htpc,
          by simpa only [hlt, ↓reduceIte] using ht11,
          by simpa only [hlt, ↓reduceIte] using ht14,
          by simpa only [hlt, ↓reduceIte] using ht25,
          fun _ hd1 => htPtr hd1, hregT, hmemT⟩
    rcases (show cCur = 0 ∨ cCur = 1 ∨ cCur = 2 by omega) with rfl | rfl | rfl
    · -- `cCur = 0`: `beq a1, zero -> [309]`
      have hcnt0 : cnt = 0 := by simp [cnt, hdb]
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 309) := by
        simp only [hu1, SymState.toState_pc, uwmSymLBeq0.res, E.eval, CmpOp.eval, hu0_regs, hx11,
          show BitVec.ofNat 64 0 = 0#64 from rfl, beq_self_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      obtain ⟨t, hstN, htpc, ht11, ht14, ht25, htPtr, hregT, hmemT⟩ :=
        doNext u1 rkL hu1pc (by rw [hu1_regs, hx5]) (fun h => by rw [hu1_regs, hx6 h])
          (fun h => by rw [hu1_regs, hx7 h]) (by rw [hu1_regs, hx11]) (by rw [hu1_regs, hx14])
          (by rw [hu1_regs, hx25]) (fun r _ => hu1_regs r) hu1_mem
      have hnotLt : ¬ rkL < cnt := by omega
      refine ⟨t, 7, 7, by simp only [hnotLt, ↓reduceIte]; omega,
        Steps.of_eq (hst0.trans (hstB0.trans hstN))
          (by simp [uwmSymLD0.res, uwmSymLBeq0.res]) (by simp [uwmSymLD0.res, uwmSymLBeq0.res]),
        by simpa only [hnotLt, ↓reduceIte] using htpc,
        by simpa only [hnotLt, ↓reduceIte] using ht11,
        by simpa only [hnotLt, ↓reduceIte] using ht14,
        by simp only [hnotLt, ↓reduceIte, hcnt0, Nat.sub_zero]; exact ht25,
        fun _ hd1 => htPtr hd1, hregT, hmemT⟩
    · -- `cCur = 1`: `280..281` falls through to `282..283` (`ld t3, 0(t0); jal [287]`)
      have hcntEq : cnt = dpCnt w b remK 0 (sCur - d) := by simp [cnt, hdb]
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 280) := by
        simp only [hu1, SymState.toState_pc, uwmSymLBeq0.res, E.eval, CmpOp.eval, hu0_regs, hx11,
          show (BitVec.ofNat 64 1 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubB1C : CodeAt image (base + BitVec.ofNat 64 (4 * 280)) uwmLBeq1Chk := by
        simpa [uwmLBeq1Chk] using CodeAt.sub hcode 280 2 (by decide)
      have hstB1C := symRun_reloc uwmSymLBeq1Chk uwmIndepLBeq1Chk hsubB1C u1 hu1pc
        (by simp [Result.obligs, uwmSymLBeq1Chk.res, Oblig.all])
      set u2 := uwmSymLBeq1Chk.res.st.toState u1 _ with hu2
      have hregB1C : RegsPreserved [.x29] u1 u2 := SymState.regsPreserved (by decide) u1 _
      have hmemB1C : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemLBeq1Chk, hu1_mem]
      have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 282) := by
        simp only [hu2, SymState.toState_pc, uwmSymLBeq1Chk.res, E.eval, CmpOp.eval, hu1_regs, hx11,
          show (BitVec.ofNat 64 1 != 1#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubB1L : CodeAt image (base + BitVec.ofNat 64 (4 * 282)) uwmLBeq1Ld := by
        simpa [uwmLBeq1Ld] using CodeAt.sub hcode 282 2 (by decide)
      have hoblB1L : uwmSymLBeq1Ld.res.obligs u2 := by
        simp only [Result.obligs, uwmSymLBeq1Ld.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hregB1C .x5 (by decide), hu1_regs, hx5, BitVec.add_zero, and_true]
        exact dp0_valid0 htbl8 htblHi (by omega) (by omega)
      have hstB1L := symRun_reloc uwmSymLBeq1Ld uwmIndepLBeq1Ld hsubB1L u2 hu2pc hoblB1L
      set u3 := uwmSymLBeq1Ld.res.st.toState u2 _ with hu3
      have hregB1L : RegsPreserved [.x28] u2 u3 := SymState.regsPreserved (by decide) u2 _
      exact doBCmp u3 6 6 (by omega) (by omega)
        (Steps.of_eq (hst0.trans (hstB0.trans (hstB1C.trans hstB1L)))
          (by simp [uwmSymLD0.res, uwmSymLBeq0.res, uwmSymLBeq1Chk.res, uwmSymLBeq1Ld.res])
          (by simp [uwmSymLD0.res, uwmSymLBeq0.res, uwmSymLBeq1Chk.res, uwmSymLBeq1Ld.res]))
        (by simp only [hu3, SymState.toState_pc, uwmSymLBeq1Ld.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (lt_trans (by rw [hcntEq]; exact dpCnt_zero_lt_2p63 w remK (sCur - d) hw2 hw (by omega)) (by decide))
        (by simp only [hu3, SymState.toState_getReg, uwmSymLBeq1Ld.res, RegFile.get, E.eval, BinOp.eval,
              hregB1C .x5 (by decide), hu1_regs, hx5, BitVec.add_zero, hmemB1C, hcntEq]
            exact (hdp remK hremK).2 (sCur - d) (by omega))
        (by rw [hregB1L .x5 (by decide), hregB1C .x5 (by decide), hu1_regs, hx5])
        (fun h => by rw [hregB1L .x6 (by decide), hregB1C .x6 (by decide), hu1_regs, hx6 h])
        (fun h => by rw [hregB1L .x7 (by decide), hregB1C .x7 (by decide), hu1_regs, hx7 h])
        (by rw [hregB1L .x11 (by decide), hregB1C .x11 (by decide), hu1_regs, hx11])
        (by rw [hregB1L .x14 (by decide), hregB1C .x14 (by decide), hu1_regs, hx14])
        (by rw [hregB1L .x25 (by decide), hregB1C .x25 (by decide), hu1_regs, hx25])
        (fun r hr => (hregB1L.mono (by decide) r hr).trans ((hregB1C.mono (by decide) r hr).trans (hu1_regs r)))
        (fun a => by rw [SymState.memEq_of_nil uwmMemLBeq1Ld, hmemB1C]) (by omega)
    · -- `cCur = 2`: `280..281` branches to `284` (`beq a3, zero -> [309]`)
      have hcntEq : cnt = dpCnt w b remK 1 (sCur - d) := by simp [cnt, hdb]
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 280) := by
        simp only [hu1, SymState.toState_pc, uwmSymLBeq0.res, E.eval, CmpOp.eval, hu0_regs, hx11,
          show (BitVec.ofNat 64 2 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubB1C : CodeAt image (base + BitVec.ofNat 64 (4 * 280)) uwmLBeq1Chk := by
        simpa [uwmLBeq1Chk] using CodeAt.sub hcode 280 2 (by decide)
      have hstB1C := symRun_reloc uwmSymLBeq1Chk uwmIndepLBeq1Chk hsubB1C u1 hu1pc
        (by simp [Result.obligs, uwmSymLBeq1Chk.res, Oblig.all])
      set u2 := uwmSymLBeq1Chk.res.st.toState u1 _ with hu2
      have hregB1C : RegsPreserved [.x29] u1 u2 := SymState.regsPreserved (by decide) u1 _
      have hmemB1C : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemLBeq1Chk, hu1_mem]
      have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 284) := by
        simp only [hu2, SymState.toState_pc, uwmSymLBeq1Chk.res, E.eval, CmpOp.eval, hu1_regs, hx11,
          show (BitVec.ofNat 64 2 != 1#64) = true from rfl, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubB2C : CodeAt image (base + BitVec.ofNat 64 (4 * 284)) uwmLBeq2Chk := by
        simpa [uwmLBeq2Chk] using CodeAt.sub hcode 284 1 (by decide)
      have hstB2C := symRun_reloc uwmSymLBeq2Chk uwmIndepLBeq2Chk hsubB2C u2 hu2pc
        (by simp [Result.obligs, uwmSymLBeq2Chk.res, Oblig.all])
      set u3 := uwmSymLBeq2Chk.res.st.toState u2 _ with hu3
      have hu3_regs : ∀ r, u3.getReg r = u2.getReg r := fun r =>
        SymState.regsPreserved (clob := []) (by decide) u2 _ r (by simp)
      have hmemB2C : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemLBeq2Chk, hmemB1C]
      have hreg_s3 : RegsPreserved uwmLDClob s u3 :=
        fun r hr => (hu3_regs r).trans ((hregB1C.mono (by decide) r hr).trans (hu1_regs r))
      cases remK with
      | zero =>
        have hcnt0 : cnt = 0 := by rw [hcntEq]; unfold dpCnt; simp
        have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 309) := by
          simp only [hu3, SymState.toState_pc, uwmSymLBeq2Chk.res, E.eval, CmpOp.eval,
            hregB1C .x13 (by decide), hu1_regs, hx13,
            show BitVec.ofNat 64 0 = 0#64 from rfl, beq_self_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        obtain ⟨t, hstN, htpc, ht11, ht14, ht25, htPtr, hregT, hmemT⟩ :=
          doNext u3 rkL hu3pc
            (by rw [hu3_regs, hregB1C .x5 (by decide), hu1_regs, hx5])
            (fun h => by omega) (fun h => by omega)
            (by rw [hu3_regs, hregB1C .x11 (by decide), hu1_regs, hx11])
            (by rw [hu3_regs, hregB1C .x14 (by decide), hu1_regs, hx14])
            (by rw [hu3_regs, hregB1C .x25 (by decide), hu1_regs, hx25])
            hreg_s3 hmemB2C
        have hnotLt : ¬ rkL < cnt := by omega
        refine ⟨t, 10, 10, by simp only [hnotLt, ↓reduceIte]; omega,
          Steps.of_eq (hst0.trans (hstB0.trans (hstB1C.trans (hstB2C.trans hstN))))
            (by simp [uwmSymLD0.res, uwmSymLBeq0.res, uwmSymLBeq1Chk.res, uwmSymLBeq2Chk.res])
            (by simp [uwmSymLD0.res, uwmSymLBeq0.res, uwmSymLBeq1Chk.res, uwmSymLBeq2Chk.res]),
          by simpa only [hnotLt, ↓reduceIte] using htpc,
          by simpa only [hnotLt, ↓reduceIte] using ht11,
          by simpa only [hnotLt, ↓reduceIte] using ht14,
          by simp only [hnotLt, ↓reduceIte, hcnt0, Nat.sub_zero]; exact ht25,
          fun _ hd1 => htPtr hd1, hregT, hmemT⟩
      | succ remK' =>
        have hne0 : (BitVec.ofNat 64 (remK' + 1) == 0#64) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro h; have h1 := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at h1; simp at h1
        have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 285) := by
          simp only [hu3, SymState.toState_pc, uwmSymLBeq2Chk.res, E.eval, CmpOp.eval,
            hregB1C .x13 (by decide), hu1_regs, hx13, hne0, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubB2L : CodeAt image (base + BitVec.ofNat 64 (4 * 285)) uwmLBeq2Ld := by
          simpa [uwmLBeq2Ld] using CodeAt.sub hcode 285 2 (by decide)
        have hoblB2L : uwmSymLBeq2Ld.res.obligs u3 := by
          simp only [Result.obligs, uwmSymLBeq2Ld.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hu3_regs, hregB1C .x6 (by decide), hu1_regs, hx6 (by omega), BitVec.add_zero, and_true]
          exact dp0_valid htbl8 htblHi (by omega) (by omega) (by omega)
        have hstB2L := symRun_reloc uwmSymLBeq2Ld uwmIndepLBeq2Ld hsubB2L u3 hu3pc hoblB2L
        set u4 := uwmSymLBeq2Ld.res.st.toState u3 _ with hu4
        have hregB2L : RegsPreserved [.x28] u3 u4 := SymState.regsPreserved (by decide) u3 _
        have hdpSub := Dp0InMem.getMem_sub hdp (k := remK') (sv := sCur - d) (d := b) (by omega) (by omega) (by omega)
        have hu4_28 : u4.getReg .x28 = BitVec.ofNat 64 cnt := by
          simp only [hu4, SymState.toState_getReg, uwmSymLBeq2Ld.res, RegFile.get, E.eval, BinOp.eval,
            hu3_regs, hregB1C .x6 (by decide), hregB1C .x13 (by decide), hu1_regs, hx6 (by omega), hx13,
            BitVec.add_zero, hmemB2C, Nat.add_sub_cancel, b, hdpSub]
          rw [hcntEq, dpCnt_one_eq_mul_zero w b (by omega) (remK' + 1) (sCur - d) (by omega), Nat.add_sub_cancel]
          split_ifs with h
          · rw [bv_ofNat_mul, Nat.mul_comm]
          · simp
        exact doBCmp u4 7 10 le_rfl le_rfl
          (Steps.of_eq (hst0.trans (hstB0.trans (hstB1C.trans (hstB2C.trans hstB2L))))
            (by simp [uwmSymLD0.res, uwmSymLBeq0.res, uwmSymLBeq1Chk.res, uwmSymLBeq2Chk.res, uwmSymLBeq2Ld.res])
            (by simp [uwmSymLD0.res, uwmSymLBeq0.res, uwmSymLBeq1Chk.res, uwmSymLBeq2Chk.res, uwmSymLBeq2Ld.res]))
          (by simp only [hu4, SymState.toState_pc, uwmSymLBeq2Ld.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
          (lt_trans (by rw [hcntEq]; exact dpCnt_one_lt_2p63 w (remK' + 1) (sCur - d) hw2 hw (by omega)) (by decide))
          hu4_28
          (by rw [hregB2L .x5 (by decide), hu3_regs, hregB1C .x5 (by decide), hu1_regs, hx5])
          (fun h => by rw [hregB2L .x6 (by decide), hu3_regs, hregB1C .x6 (by decide), hu1_regs, hx6 h])
          (fun h => by rw [hregB2L .x7 (by decide), hu3_regs, hregB1C .x7 (by decide), hu1_regs, hx7 h])
          (by rw [hregB2L .x11 (by decide), hu3_regs, hregB1C .x11 (by decide), hu1_regs, hx11])
          (by rw [hregB2L .x14 (by decide), hu3_regs, hregB1C .x14 (by decide), hu1_regs, hx14])
          (by rw [hregB2L .x25 (by decide), hu3_regs, hregB1C .x25 (by decide), hu1_regs, hx25])
          (hreg_s3.trans (hregB2L.mono (by decide)) (fun _ h => h) (fun _ h => h))
          (fun a => by rw [SymState.memEq_of_nil uwmMemLBeq2Ld, hmemB2C]) (by omega)
  · -- `d ≠ b`: branches to `[292]` (`uwm_L_not_b`)
    have hne_bv : (BitVec.ofNat 64 d != BitVec.ofNat 64 (w - 2)) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h; have h1 := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1; exact hdb h1
    have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 292) := by
      simp only [hu0, SymState.toState_pc, uwmSymLD0.res, E.eval, CmpOp.eval, hx14, hx22, hne_bv, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hsubNB : CodeAt image (base + BitVec.ofNat 64 (4 * 292)) uwmLNotB := by
      simpa [uwmLNotB] using CodeAt.sub hcode 292 1 (by decide)
    have hstNB := symRun_reloc uwmSymLNotB uwmIndepLNotB hsubNB u0 hu0pc
      (by simp [Result.obligs, uwmSymLNotB.res, Oblig.all])
    set u1 := uwmSymLNotB.res.st.toState u0 _ with hu1
    have hu1_regs : ∀ r, u1.getReg r = s.getReg r := fun r =>
      (SymState.regsPreserved (clob := []) (by decide) u0 _ r (by simp)).trans (hu0_regs r)
    have hu1_mem : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemLNotB, hu0_mem]
    have hcntEq : cnt = dpCnt w b remK cCur (sCur - d) := by simp [cnt, hdb]
    -- Helper for executing `[307..313]` (`uwm_L_cmp`) given `u.getReg .x28 = BitVec.ofNat 64 cnt`
    have doCmp : ∀ (u : MachineState) (stPre cycPre : Nat),
        stPre ≤ 10 → cycPre ≤ 13 → Steps image s stPre cycPre u →
        u.pc = base + BitVec.ofNat 64 (4 * 307) →
        cnt < 2 ^ 64 →
        u.getReg .x28 = BitVec.ofNat 64 cnt →
        u.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d)) →
        (1 ≤ remK → u.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * b)) →
        (2 ≤ remK → u.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * b))) →
        u.getReg .x11 = BitVec.ofNat 64 cCur →
        u.getReg .x14 = BitVec.ofNat 64 d →
        u.getReg .x25 = BitVec.ofNat 64 rkL →
        RegsPreserved uwmLDClob s u →
        (∀ a, u.getMem a = s.getMem a) →
        ∃ t : MachineState, ∃ st cyc : Nat,
          (if rkL < cnt then st ≤ 11 ∧ cyc ≤ 14 else st ≤ 17 ∧ cyc ≤ 20) ∧
          Steps image s st cyc t ∧
          t.pc = base + BitVec.ofNat 64 (4 * (if rkL < cnt then 314 else 278)) ∧
          t.getReg .x11 = BitVec.ofNat 64 (if rkL < cnt then (if d = b then cCur - 1 else cCur) else cCur) ∧
          t.getReg .x14 = BitVec.ofNat 64 (if rkL < cnt then d else d + 1) ∧
          t.getReg .x25 = BitVec.ofNat 64 (if rkL < cnt then rkL else rkL - cnt) ∧
          (¬ rkL < cnt → d + 1 ≤ sCur →
            t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - (d + 1))) ∧
            (1 ≤ remK → t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * b)) ∧
            (2 ≤ remK → t.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * (2 * b)))) ∧
          RegsPreserved uwmLDClob s t ∧
          (∀ a, t.getMem a = s.getMem a) := by
      intro u stPre cycPre hstP hcycP hstepsP hupc hcntLt hu28 hu5 hu6 hu7 hu11 hu14 hu25 hregU hmemU
      have hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 307)) uwmLCmp := by
        simpa [uwmLCmp] using CodeAt.sub hcode 307 1 (by decide)
      have hstC := symRun_reloc uwmSymLCmp uwmIndepLCmp hsubC u hupc
        (by simp [Result.obligs, uwmSymLCmp.res, Oblig.all])
      set v := uwmSymLCmp.res.st.toState u _ with hv
      have hv_regs : ∀ r, v.getReg r = u.getReg r := fun r =>
        SymState.regsPreserved (clob := []) (by decide) u _ r (by simp)
      have hv_mem : ∀ a, v.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemLCmp, hmemU]
      have hregV : RegsPreserved uwmLDClob s v := fun r hr => (hv_regs r).trans (hregU r hr)
      have hult_eq : (BitVec.ofNat 64 rkL).ult (BitVec.ofNat 64 cnt) = decide (rkL < cnt) := by
        rw [bv_ult_eq, bv_ofNat_toNat_of_lt hrk64, bv_ofNat_toNat_of_lt hcntLt]
      by_cases hlt : rkL < cnt
      · refine ⟨v, stPre + 1, cycPre + 1, by simp only [hlt, ↓reduceIte]; omega,
          Steps.of_eq (hstepsP.trans hstC) (by simp [uwmSymLCmp.res]) (by simp [uwmSymLCmp.res]),
          by simp only [hlt, hv, SymState.toState_pc, uwmSymLCmp.res, E.eval, CmpOp.eval,
               hu25, hu28, hult_eq, decide_eq_true hlt, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl,
          by simp only [hlt, hdb, ↓reduceIte]; rw [hv_regs, hu11],
          by simp only [hlt, ↓reduceIte]; rw [hv_regs, hu14],
          by simp only [hlt, ↓reduceIte]; rw [hv_regs, hu25],
          fun h => absurd hlt h, hregV, hv_mem⟩
      · have hvpc : v.pc = base + BitVec.ofNat 64 (4 * 308) := by
          simp only [hv, SymState.toState_pc, uwmSymLCmp.res, E.eval, CmpOp.eval,
            hu25, hu28, hult_eq, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubSub : CodeAt image (base + BitVec.ofNat 64 (4 * 308)) uwmLSub := by
          simpa [uwmLSub] using CodeAt.sub hcode 308 1 (by decide)
        have hstSub := symRun_reloc uwmSymLSub uwmIndepLSub hsubSub v hvpc
          (by simp [Result.obligs, uwmSymLSub.res, Oblig.all])
        set v2 := uwmSymLSub.res.st.toState v _ with hv2
        have hregSub : RegsPreserved [.x25] v v2 := SymState.regsPreserved (by decide) v _
        have hmemSub : ∀ a, v2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemLSub, hv_mem]
        obtain ⟨t, hstN, htpc, ht11, ht14, ht25, htPtr, hregT, hmemT⟩ :=
          doNext v2 (rkL - cnt)
            (by simp only [hv2, SymState.toState_pc, uwmSymLSub.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
            (by rw [hregSub .x5 (by decide), hv_regs, hu5])
            (fun h => by rw [hregSub .x6 (by decide), hv_regs, hu6 h])
            (fun h => by rw [hregSub .x7 (by decide), hv_regs, hu7 h])
            (by rw [hregSub .x11 (by decide), hv_regs, hu11])
            (by rw [hregSub .x14 (by decide), hv_regs, hu14])
            (by simp only [hv2, SymState.toState_getReg, uwmSymLSub.res, RegFile.get, E.eval, BinOp.eval,
                  hv_regs, hu25, hu28]; exact bv_ofNat_sub (by omega) hrk64)
            (hregV.trans (hregSub.mono (by decide)) (fun _ h => h) (fun _ h => h)) hmemSub
        refine ⟨t, stPre + 7, cycPre + 7, by simp only [hlt, ↓reduceIte]; omega,
          Steps.of_eq (hstepsP.trans (hstC.trans (hstSub.trans hstN)))
            (by simp [uwmSymLCmp.res, uwmSymLSub.res])
            (by simp [uwmSymLCmp.res, uwmSymLSub.res]),
          by simpa only [hlt, ↓reduceIte] using htpc,
          by simpa only [hlt, ↓reduceIte] using ht11,
          by simpa only [hlt, ↓reduceIte] using ht14,
          by simpa only [hlt, ↓reduceIte] using ht25,
          fun _ hd1 => htPtr hd1, hregT, hmemT⟩
    rcases (show cCur = 0 ∨ cCur = 1 ∨ cCur = 2 by omega) with rfl | rfl | rfl
    · -- `cCur = 0`: falls into `[293..294]` (`uwmLC0`)
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 293) := by
        simp only [hu1, SymState.toState_pc, uwmSymLNotB.res, E.eval, CmpOp.eval, hu0_regs, hx11,
          show BitVec.ofNat 64 0 = 0#64 from rfl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubC0 : CodeAt image (base + BitVec.ofNat 64 (4 * 293)) uwmLC0 := by
        simpa [uwmLC0] using CodeAt.sub hcode 293 2 (by decide)
      have hoblC0 : uwmSymLC0.res.obligs u1 := by
        simp only [Result.obligs, uwmSymLC0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu1_regs, hx5, BitVec.add_zero, and_true]
        exact dp0_valid0 htbl8 htblHi (by omega) (by omega)
      have hstC0 := symRun_reloc uwmSymLC0 uwmIndepLC0 hsubC0 u1 hu1pc hoblC0
      set u2 := uwmSymLC0.res.st.toState u1 _ with hu2
      have hregC0 : RegsPreserved [.x28] u1 u2 := SymState.regsPreserved (by decide) u1 _
      exact doCmp u2 4 4 (by omega) (by omega)
        (Steps.of_eq (hst0.trans (hstNB.trans hstC0))
          (by simp [uwmSymLD0.res, uwmSymLNotB.res, uwmSymLC0.res])
          (by simp [uwmSymLD0.res, uwmSymLNotB.res, uwmSymLC0.res]))
        (by simp only [hu2, SymState.toState_pc, uwmSymLC0.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (lt_trans (by rw [hcntEq]; exact dpCnt_zero_lt_2p63 w remK (sCur - d) hw2 hw (by omega)) (by decide))
        (by simp only [hu2, SymState.toState_getReg, uwmSymLC0.res, RegFile.get, E.eval, BinOp.eval,
              hu1_regs, hx5, BitVec.add_zero, hu1_mem, hcntEq]; exact (hdp remK hremK).2 (sCur - d) (by omega))
        (by rw [hregC0 .x5 (by decide), hu1_regs, hx5])
        (fun h => by rw [hregC0 .x6 (by decide), hu1_regs, hx6 h])
        (fun h => by rw [hregC0 .x7 (by decide), hu1_regs, hx7 h])
        (by rw [hregC0 .x11 (by decide), hu1_regs, hx11])
        (by rw [hregC0 .x14 (by decide), hu1_regs, hx14])
        (by rw [hregC0 .x25 (by decide), hu1_regs, hx25])
        (fun r hr => (hregC0.mono (by decide) r hr).trans (hu1_regs r))
        (fun a => by rw [SymState.memEq_of_nil uwmMemLC0, hu1_mem])
    · -- `cCur = 1`: branches to `[295..296]`, falls to `[297]`
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 295) := by
        simp only [hu1, SymState.toState_pc, uwmSymLNotB.res, E.eval, CmpOp.eval, hu0_regs, hx11,
          show (BitVec.ofNat 64 1 != 0#64) = true from rfl, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubBr : CodeAt image (base + BitVec.ofNat 64 (4 * 295)) uwmLC1Br := by
        simpa [uwmLC1Br] using CodeAt.sub hcode 295 2 (by decide)
      have hstBr := symRun_reloc uwmSymLC1Br uwmIndepLC1Br hsubBr u1 hu1pc
        (by simp [Result.obligs, uwmSymLC1Br.res, Oblig.all])
      set u2 := uwmSymLC1Br.res.st.toState u1 _ with hu2
      have hregBr : RegsPreserved [.x29] u1 u2 := SymState.regsPreserved (by decide) u1 _
      have hmemBr : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemLC1Br, hu1_mem]
      have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 297) := by
        simp only [hu2, SymState.toState_pc, uwmSymLC1Br.res, E.eval, CmpOp.eval, hu1_regs, hx11,
          show (BitVec.ofNat 64 1 != 1#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubChk : CodeAt image (base + BitVec.ofNat 64 (4 * 297)) uwmLC1Chk := by
        simpa [uwmLC1Chk] using CodeAt.sub hcode 297 1 (by decide)
      have hstChk := symRun_reloc uwmSymLC1Chk uwmIndepLC1Chk hsubChk u2 hu2pc
        (by simp [Result.obligs, uwmSymLC1Chk.res, Oblig.all])
      set u3 := uwmSymLC1Chk.res.st.toState u2 _ with hu3
      have hu3_regs : ∀ r, u3.getReg r = u2.getReg r := fun r =>
        SymState.regsPreserved (clob := []) (by decide) u2 _ r (by simp)
      have hmemChk : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemLC1Chk, hmemBr]
      have hreg_s3 : RegsPreserved uwmLDClob s u3 :=
        fun r hr => (hu3_regs r).trans ((hregBr.mono (by decide) r hr).trans (hu1_regs r))
      cases remK with
      | zero =>
        have hcnt0 : cnt = 0 := by rw [hcntEq]; unfold dpCnt; simp
        have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 309) := by
          simp only [hu3, SymState.toState_pc, uwmSymLC1Chk.res, E.eval, CmpOp.eval,
            hregBr .x13 (by decide), hu1_regs, hx13,
            show BitVec.ofNat 64 0 = 0#64 from rfl, beq_self_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        obtain ⟨t, hstN, htpc, ht11, ht14, ht25, htPtr, hregT, hmemT⟩ :=
          doNext u3 rkL hu3pc
            (by rw [hu3_regs, hregBr .x5 (by decide), hu1_regs, hx5])
            (fun h => by omega) (fun h => by omega)
            (by rw [hu3_regs, hregBr .x11 (by decide), hu1_regs, hx11])
            (by rw [hu3_regs, hregBr .x14 (by decide), hu1_regs, hx14])
            (by rw [hu3_regs, hregBr .x25 (by decide), hu1_regs, hx25])
            hreg_s3 hmemChk
        have hnotLt : ¬ rkL < cnt := by omega
        refine ⟨t, 10, 10, by simp only [hnotLt, ↓reduceIte]; omega,
          Steps.of_eq (hst0.trans (hstNB.trans (hstBr.trans (hstChk.trans hstN))))
            (by simp [uwmSymLD0.res, uwmSymLNotB.res, uwmSymLC1Br.res, uwmSymLC1Chk.res])
            (by simp [uwmSymLD0.res, uwmSymLNotB.res, uwmSymLC1Br.res, uwmSymLC1Chk.res]),
          by simpa only [hnotLt, ↓reduceIte] using htpc,
          by simpa only [hnotLt, ↓reduceIte] using ht11,
          by simpa only [hnotLt, ↓reduceIte] using ht14,
          by simp only [hnotLt, ↓reduceIte, hcnt0, Nat.sub_zero]; exact ht25,
          fun _ hd1 => htPtr hd1, hregT, hmemT⟩
      | succ remK' =>
        have hne0 : (BitVec.ofNat 64 (remK' + 1) == 0#64) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro h; have h1 := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at h1; simp at h1
        have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 298) := by
          simp only [hu3, SymState.toState_pc, uwmSymLC1Chk.res, E.eval, CmpOp.eval,
            hregBr .x13 (by decide), hu1_regs, hx13, hne0, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubLd : CodeAt image (base + BitVec.ofNat 64 (4 * 298)) uwmLC1Ld := by
          simpa [uwmLC1Ld] using CodeAt.sub hcode 298 3 (by decide)
        have hoblLd : uwmSymLC1Ld.res.obligs u3 := by
          simp only [Result.obligs, uwmSymLC1Ld.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hu3_regs, hregBr .x6 (by decide), hu1_regs, hx6 (by omega), BitVec.add_zero, and_true]
          exact dp0_valid htbl8 htblHi (by omega) (by omega) (by omega)
        have hstLd := symRun_reloc uwmSymLC1Ld uwmIndepLC1Ld hsubLd u3 hu3pc hoblLd
        set u4 := uwmSymLC1Ld.res.st.toState u3 _ with hu4
        have hregLd : RegsPreserved [.x28] u3 u4 := SymState.regsPreserved (by decide) u3 _
        have hdpSub := Dp0InMem.getMem_sub hdp (k := remK') (sv := sCur - d) (d := b) (by omega) (by omega) (by omega)
        have hu4_28 : u4.getReg .x28 = BitVec.ofNat 64 cnt := by
          simp only [hu4, SymState.toState_getReg, uwmSymLC1Ld.res, RegFile.get, E.eval, BinOp.eval,
            hu3_regs, hregBr .x6 (by decide), hregBr .x13 (by decide), hu1_regs, hx6 (by omega), hx13,
            BitVec.add_zero, hmemChk, Nat.add_sub_cancel, b, hdpSub]
          rw [hcntEq, dpCnt_one_eq_mul_zero w b (by omega) (remK' + 1) (sCur - d) (by omega), Nat.add_sub_cancel]
          split_ifs with h
          · rw [bv_ofNat_mul, Nat.mul_comm]
          · simp
        exact doCmp u4 8 11 (by omega) (by omega)
          (Steps.of_eq (hst0.trans (hstNB.trans (hstBr.trans (hstChk.trans hstLd))))
            (by simp [uwmSymLD0.res, uwmSymLNotB.res, uwmSymLC1Br.res, uwmSymLC1Chk.res, uwmSymLC1Ld.res])
            (by simp [uwmSymLD0.res, uwmSymLNotB.res, uwmSymLC1Br.res, uwmSymLC1Chk.res, uwmSymLC1Ld.res]))
          (by simp only [hu4, SymState.toState_pc, uwmSymLC1Ld.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
          (lt_trans (by rw [hcntEq]; exact dpCnt_one_lt_2p63 w (remK' + 1) (sCur - d) hw2 hw (by omega)) (by decide))
          hu4_28
          (by rw [hregLd .x5 (by decide), hu3_regs, hregBr .x5 (by decide), hu1_regs, hx5])
          (fun h => by rw [hregLd .x6 (by decide), hu3_regs, hregBr .x6 (by decide), hu1_regs, hx6 h])
          (fun h => by rw [hregLd .x7 (by decide), hu3_regs, hregBr .x7 (by decide), hu1_regs, hx7 h])
          (by rw [hregLd .x11 (by decide), hu3_regs, hregBr .x11 (by decide), hu1_regs, hx11])
          (by rw [hregLd .x14 (by decide), hu3_regs, hregBr .x14 (by decide), hu1_regs, hx14])
          (by rw [hregLd .x25 (by decide), hu3_regs, hregBr .x25 (by decide), hu1_regs, hx25])
          (hreg_s3.trans (hregLd.mono (by decide)) (fun _ h => h) (fun _ h => h))
          (fun a => by rw [SymState.memEq_of_nil uwmMemLC1Ld, hmemChk])
    · -- `cCur = 2`: branches to `[295..296]`, then `[301..302]` (`bltu a3, 2`), `[303..304]` (`bltu sCur-d, 2*b`), `[305..306]`
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 295) := by
        simp only [hu1, SymState.toState_pc, uwmSymLNotB.res, E.eval, CmpOp.eval, hu0_regs, hx11,
          show (BitVec.ofNat 64 2 != 0#64) = true from rfl, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubBr : CodeAt image (base + BitVec.ofNat 64 (4 * 295)) uwmLC1Br := by
        simpa [uwmLC1Br] using CodeAt.sub hcode 295 2 (by decide)
      have hstBr := symRun_reloc uwmSymLC1Br uwmIndepLC1Br hsubBr u1 hu1pc
        (by simp [Result.obligs, uwmSymLC1Br.res, Oblig.all])
      set u2 := uwmSymLC1Br.res.st.toState u1 _ with hu2
      have hregBr : RegsPreserved [.x29] u1 u2 := SymState.regsPreserved (by decide) u1 _
      have hmemBr : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemLC1Br, hu1_mem]
      have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 301) := by
        simp only [hu2, SymState.toState_pc, uwmSymLC1Br.res, E.eval, CmpOp.eval, hu1_regs, hx11,
          show (BitVec.ofNat 64 2 != 1#64) = true from rfl, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubCK : CodeAt image (base + BitVec.ofNat 64 (4 * 301)) uwmLC2ChkK := by
        simpa [uwmLC2ChkK] using CodeAt.sub hcode 301 2 (by decide)
      have hstCK := symRun_reloc uwmSymLC2ChkK uwmIndepLC2ChkK hsubCK u2 hu2pc
        (by simp [Result.obligs, uwmSymLC2ChkK.res, Oblig.all])
      set u3 := uwmSymLC2ChkK.res.st.toState u2 _ with hu3
      have hregCK : RegsPreserved [.x29] u2 u3 := SymState.regsPreserved (by decide) u2 _
      have hmemCK : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemLC2ChkK, hmemBr]
      have hreg_s3 : RegsPreserved uwmLDClob s u3 :=
        fun r hr => (hregCK.mono (by decide) r hr).trans ((hregBr.mono (by decide) r hr).trans (hu1_regs r))
      have hultK : (BitVec.ofNat 64 remK).ult (2#64 : Word) = decide (remK < 2) := by
        rw [show (2#64 : Word) = BitVec.ofNat 64 2 from rfl, bv_ult_eq,
          bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
      by_cases hk2 : remK < 2
      · have hcnt0 : cnt = 0 := by
          rw [hcntEq, dpCnt_two_eq_mul_zero w b (by omega) remK (sCur - d), if_neg (by omega)]
        have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 309) := by
          simp only [hu3, SymState.toState_pc, uwmSymLC2ChkK.res, E.eval, CmpOp.eval,
            hregBr .x13 (by decide), hu1_regs, hx13, hultK, decide_eq_true hk2, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        obtain ⟨t, hstN, htpc, ht11, ht14, ht25, htPtr, hregT, hmemT⟩ :=
          doNext u3 rkL hu3pc
            (by rw [hregCK .x5 (by decide), hregBr .x5 (by decide), hu1_regs, hx5])
            (fun h => by rw [hregCK .x6 (by decide), hregBr .x6 (by decide), hu1_regs, hx6 h])
            (fun h => by omega)
            (by rw [hregCK .x11 (by decide), hregBr .x11 (by decide), hu1_regs, hx11])
            (by rw [hregCK .x14 (by decide), hregBr .x14 (by decide), hu1_regs, hx14])
            (by rw [hregCK .x25 (by decide), hregBr .x25 (by decide), hu1_regs, hx25])
            hreg_s3 hmemCK
        have hnotLt : ¬ rkL < cnt := by omega
        refine ⟨t, 11, 11, by simp only [hnotLt, ↓reduceIte]; omega,
          Steps.of_eq (hst0.trans (hstNB.trans (hstBr.trans (hstCK.trans hstN))))
            (by simp [uwmSymLD0.res, uwmSymLNotB.res, uwmSymLC1Br.res, uwmSymLC2ChkK.res])
            (by simp [uwmSymLD0.res, uwmSymLNotB.res, uwmSymLC1Br.res, uwmSymLC2ChkK.res]),
          by simpa only [hnotLt, ↓reduceIte] using htpc,
          by simpa only [hnotLt, ↓reduceIte] using ht11,
          by simpa only [hnotLt, ↓reduceIte] using ht14,
          by simp only [hnotLt, ↓reduceIte, hcnt0, Nat.sub_zero]; exact ht25,
          fun _ hd1 => htPtr hd1, hregT, hmemT⟩
      · have hremK2 : 2 ≤ remK := by omega
        have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 303) := by
          simp only [hu3, SymState.toState_pc, uwmSymLC2ChkK.res, E.eval, CmpOp.eval,
            hregBr .x13 (by decide), hu1_regs, hx13, hultK, decide_eq_false hk2, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubCS : CodeAt image (base + BitVec.ofNat 64 (4 * 303)) uwmLC2ChkS := by
          simpa [uwmLC2ChkS] using CodeAt.sub hcode 303 2 (by decide)
        have hstCS := symRun_reloc uwmSymLC2ChkS uwmIndepLC2ChkS hsubCS u3 hu3pc
          (by simp [Result.obligs, uwmSymLC2ChkS.res, Oblig.all])
        set u4 := uwmSymLC2ChkS.res.st.toState u3 _ with hu4
        have hregCS : RegsPreserved [.x30] u3 u4 := SymState.regsPreserved (by decide) u3 _
        have hmemCS : ∀ a, u4.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemLC2ChkS, hmemCK]
        have hreg_s4 : RegsPreserved uwmLDClob s u4 :=
          hreg_s3.trans (hregCS.mono (by decide)) (fun _ h => h) (fun _ h => h)
        have hsubSD : BitVec.ofNat 64 sCur - BitVec.ofNat 64 d = BitVec.ofNat 64 (sCur - d) :=
          bv_ofNat_sub hds (by omega)
        have hultS : (BitVec.ofNat 64 (sCur - d)).ult (BitVec.ofNat 64 (2 * b)) = decide (sCur - d < 2 * b) := by
          rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
        by_cases hs2b : sCur - d < 2 * b
        · have hcnt0 : cnt = 0 := by
            rw [hcntEq, dpCnt_two_eq_mul_zero w b (by omega) remK (sCur - d), if_neg (by omega)]
          have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 309) := by
            simp only [hu4, SymState.toState_pc, uwmSymLC2ChkS.res, E.eval, BinOp.eval, CmpOp.eval,
              hreg_s3 .x10 (by decide), hreg_s3 .x16 (by decide), hregCK .x14 (by decide),
              hregBr .x14 (by decide), hu1_regs, hx10, hx14, hx16, hsubSD, b, hultS, decide_eq_true hs2b, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          obtain ⟨t, hstN, htpc, ht11, ht14, ht25, htPtr, hregT, hmemT⟩ :=
            doNext u4 rkL hu4pc
              (by rw [hregCS .x5 (by decide), hregCK .x5 (by decide), hregBr .x5 (by decide), hu1_regs, hx5])
              (fun h => by rw [hregCS .x6 (by decide), hregCK .x6 (by decide), hregBr .x6 (by decide), hu1_regs, hx6 h])
              (fun h => by rw [hregCS .x7 (by decide), hregCK .x7 (by decide), hregBr .x7 (by decide), hu1_regs, hx7 h])
              (by rw [hregCS .x11 (by decide), hregCK .x11 (by decide), hregBr .x11 (by decide), hu1_regs, hx11])
              (by rw [hregCS .x14 (by decide), hregCK .x14 (by decide), hregBr .x14 (by decide), hu1_regs, hx14])
              (by rw [hregCS .x25 (by decide), hregCK .x25 (by decide), hregBr .x25 (by decide), hu1_regs, hx25])
              hreg_s4 hmemCS
          have hnotLt : ¬ rkL < cnt := by omega
          refine ⟨t, 13, 13, by simp only [hnotLt, ↓reduceIte]; omega,
            Steps.of_eq (hst0.trans (hstNB.trans (hstBr.trans (hstCK.trans (hstCS.trans hstN)))))
              (by simp [uwmSymLD0.res, uwmSymLNotB.res, uwmSymLC1Br.res, uwmSymLC2ChkK.res, uwmSymLC2ChkS.res])
              (by simp [uwmSymLD0.res, uwmSymLNotB.res, uwmSymLC1Br.res, uwmSymLC2ChkK.res, uwmSymLC2ChkS.res]),
            by simpa only [hnotLt, ↓reduceIte] using htpc,
            by simpa only [hnotLt, ↓reduceIte] using ht11,
            by simpa only [hnotLt, ↓reduceIte] using ht14,
            by simp only [hnotLt, ↓reduceIte, hcnt0, Nat.sub_zero]; exact ht25,
            fun _ hd1 => htPtr hd1, hregT, hmemT⟩
        · have h2b_le : 2 * b ≤ sCur - d := by omega
          have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 305) := by
            simp only [hu4, SymState.toState_pc, uwmSymLC2ChkS.res, E.eval, BinOp.eval, CmpOp.eval,
              hreg_s3 .x10 (by decide), hreg_s3 .x16 (by decide), hregCK .x14 (by decide),
              hregBr .x14 (by decide), hu1_regs, hx10, hx14, hx16, hsubSD, b, hultS,
              decide_eq_false hs2b, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          have ht2Eq : tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * b)) =
              tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - d - 2 * b)) :=
            dp0_sub2b_eq (by omega) (by omega) h2b_le
          have hsubLd : CodeAt image (base + BitVec.ofNat 64 (4 * 305)) uwmLC2Ld := by
            simpa [uwmLC2Ld] using CodeAt.sub hcode 305 2 (by decide)
          have hoblLd : uwmSymLC2Ld.res.obligs u4 := by
            simp only [Result.obligs, uwmSymLC2Ld.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hregCS .x7 (by decide), hregCK .x7 (by decide), hregBr .x7 (by decide), hu1_regs, hx7 hremK2,
              BitVec.add_zero, and_true, b, ht2Eq]
            exact dp0_valid0 htbl8 htblHi (by omega) (by omega)
          have hstLd := symRun_reloc uwmSymLC2Ld uwmIndepLC2Ld hsubLd u4 hu4pc hoblLd
          set u5 := uwmSymLC2Ld.res.st.toState u4 _ with hu5
          have hregLd : RegsPreserved [.x28] u4 u5 := SymState.regsPreserved (by decide) u4 _
          have hdpVal : s.getMem (tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - d - 2 * b))) =
              BitVec.ofNat 64 (dpCnt w b (remK - 2) 0 (sCur - d - 2 * b)) :=
            (hdp (remK - 2) (by omega)).2 (sCur - d - 2 * b) (by omega)
          have hu5_28 : u5.getReg .x28 = BitVec.ofNat 64 cnt := by
            simp only [hu5, SymState.toState_getReg, uwmSymLC2Ld.res, RegFile.get, E.eval, BinOp.eval,
              hregCS .x7 (by decide), hregCK .x7 (by decide), hregBr .x7 (by decide),
              hreg_s4 .x15 (by decide), hu1_regs, hx7 hremK2, hx15 hremK2,
              BitVec.add_zero, hmemCS, b, ht2Eq, hdpVal]
            rw [bv_ofNat_mul, Nat.mul_comm, hcntEq, dpCnt_two_eq_mul_zero w b (by omega) remK (sCur - d),
              if_pos ⟨hremK2, h2b_le⟩]
          exact doCmp u5 10 13 le_rfl le_rfl
            (Steps.of_eq (hst0.trans (hstNB.trans (hstBr.trans (hstCK.trans (hstCS.trans hstLd)))))
              (by simp [uwmSymLD0.res, uwmSymLNotB.res, uwmSymLC1Br.res, uwmSymLC2ChkK.res, uwmSymLC2ChkS.res, uwmSymLC2Ld.res])
              (by simp [uwmSymLD0.res, uwmSymLNotB.res, uwmSymLC1Br.res, uwmSymLC2ChkK.res, uwmSymLC2ChkS.res, uwmSymLC2Ld.res]))
            (by simp only [hu5, SymState.toState_pc, uwmSymLC2Ld.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
            (lt_trans (by rw [hcntEq]; exact dpCnt_two_lt_2p63 w remK (sCur - d) hw2 hw (by omega)) (by decide))
            hu5_28
            (by rw [hregLd .x5 (by decide), hregCS .x5 (by decide), hregCK .x5 (by decide), hregBr .x5 (by decide), hu1_regs, hx5])
            (fun h => by rw [hregLd .x6 (by decide), hregCS .x6 (by decide), hregCK .x6 (by decide), hregBr .x6 (by decide), hu1_regs, hx6 h])
            (fun h => by rw [hregLd .x7 (by decide), hregCS .x7 (by decide), hregCK .x7 (by decide), hregBr .x7 (by decide), hu1_regs, hx7 h])
            (by rw [hregLd .x11 (by decide), hregCS .x11 (by decide), hregCK .x11 (by decide), hregBr .x11 (by decide), hu1_regs, hx11])
            (by rw [hregLd .x14 (by decide), hregCS .x14 (by decide), hregCK .x14 (by decide), hregBr .x14 (by decide), hu1_regs, hx14])
            (by rw [hregLd .x25 (by decide), hregCS .x25 (by decide), hregCK .x25 (by decide), hregBr .x25 (by decide), hu1_regs, hx25])
            (hreg_s4.trans (hregLd.mono (by decide)) (fun _ h => h) (fun _ h => h))
            (fun a => by rw [SymState.memEq_of_nil uwmMemLC2Ld, hmemCS])

/-- Inner `d`-loop `uwm_L_d` (`[278..313]`): matches `unrankExactFind` with sharp bound `20 * (res.1 - d) + 14`. -/
private theorem uwm_L_d_loop {image : Image} {base tblBase : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {nh w V remK cCur sCur : Nat}
    (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 54) (hV : V ≤ 500)
    (hremK : remK ≤ nh) (hc : cCur ≤ 2) (hsV : sCur ≤ V) :
    ∀ (span d rkL : Nat) (_hspan : d + span = w)
      (_hrk : rkL < dpExactSeg w (w - 2) remK cCur sCur d w) (s : MachineState),
      Dp0InMem s tblBase nh w V →
      s.pc = base + BitVec.ofNat 64 (4 * 278) →
      s.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d)) →
      (1 ≤ remK → s.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (w - 2))) →
      (2 ≤ remK → s.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * (w - 2)))) →
      s.getReg .x10 = BitVec.ofNat 64 sCur →
      s.getReg .x11 = BitVec.ofNat 64 cCur →
      s.getReg .x13 = BitVec.ofNat 64 remK →
      s.getReg .x14 = BitVec.ofNat 64 d →
      (2 ≤ remK → s.getReg .x15 = BitVec.ofNat 64 (remK * (remK - 1) / 2)) →
      s.getReg .x16 = BitVec.ofNat 64 (2 * (w - 2)) →
      s.getReg .x22 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x25 = BitVec.ofNat 64 rkL →
      let res := unrankExactFind w (w - 2) remK cCur sCur rkL d
      let nc := if res.1 = w - 2 then cCur - 1 else cCur
      ∃ t : MachineState, ∃ st cyc : Nat,
        st ≤ 17 * (res.1 - d) + 11 ∧ cyc ≤ 20 * (res.1 - d) + 14 ∧
        Steps image s st cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 314) ∧
        d ≤ res.1 ∧ res.1 < w ∧ res.1 ≤ sCur ∧ res.2 < dpCnt w (w - 2) remK nc (sCur - res.1) ∧
        t.getReg .x11 = BitVec.ofNat 64 nc ∧
        t.getReg .x14 = BitVec.ofNat 64 res.1 ∧
        t.getReg .x25 = BitVec.ofNat 64 res.2 ∧
        RegsPreserved uwmLDClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro span
  induction span with
  | zero =>
    intro d rkL hspan hrk _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have hdw : d = w := by omega
    subst hdw; unfold dpExactSeg at hrk; simp at hrk
  | succ span ih =>
    intro d rkL hspan hrk s hdp hpc hx5 hx6 hx7 hx10 hx11 hx13 hx14 hx15 hx16 hx22 hx25
    have hdw : d < w := by omega
    have hseg := dpExactSeg_succ' w (w - 2) remK cCur sCur d w hdw
    have hds : d ≤ sCur := by
      by_contra h
      rw [hseg, if_neg h, Nat.zero_add, dpExactSeg_zero_above' _ _ _ _ _ _ _ (by omega)] at hrk; omega
    have hrk64 : rkL < 2 ^ 64 := by
      have h1 : dpExactSeg w (w - 2) remK cCur sCur d w ≤ dpCnt w (w - 2) (remK + 1) cCur sCur := by
        rw [← dpExactSeg_full']; unfold dpExactSeg
        exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico (Nat.zero_le d) le_rfl)
      have h2 : dpCnt w (w - 2) (remK + 1) cCur sCur < 2 ^ 64 := by
        rcases (show cCur = 0 ∨ cCur = 1 ∨ cCur = 2 by omega) with rfl | rfl | rfl
        · exact lt_of_le_of_lt (dpCnt_zero_succ_le_pow w (w - 2) remK sCur)
            (lt_of_le_of_lt (Nat.pow_le_pow_left hw _) (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : remK ≤ 11)) (by decide)))
        · rw [dpCnt_one_eq_mul_zero w (w - 2) (by omega) (remK + 1) sCur (by omega), Nat.add_sub_cancel]
          split_ifs
          · have hle : dpCnt w (w - 2) remK 0 (sCur - (w - 2)) ≤ 54 ^ 10 := by
              cases remK with
              | zero => unfold dpCnt; split_ifs <;> decide
              | succ r' =>
                exact le_trans (dpCnt_zero_succ_le_pow w (w - 2) r' _)
                  (le_trans (Nat.pow_le_pow_left hw _) (Nat.pow_le_pow_right (by decide) (by omega)))
            exact lt_of_le_of_lt (Nat.mul_le_mul (by omega : remK + 1 ≤ 12) hle) (by decide)
          · decide
        · rw [dpCnt_two_eq_mul_zero w (w - 2) (by omega) (remK + 1) sCur]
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
            exact lt_of_le_of_lt (Nat.mul_le_mul htri hle) (by decide)
          · decide
      omega
    obtain ⟨u, st1, cyc1, hbd1, hst1, hupc, hu11, hu14, hu25, huPtr, hreg1, hmem1⟩ :=
      uwm_L_d_step hcode htbl8 htblHi hnh hw2 hw hV hremK hc hsV hdw hds hrk64 s hdp hpc
        hx5 hx6 hx7 hx10 hx11 hx13 hx14 hx15 hx16 hx22 hx25
    set cnt := if d = w - 2 then (if cCur = 0 then 0 else dpCnt w (w - 2) remK (cCur - 1) (sCur - d))
               else dpCnt w (w - 2) remK cCur (sCur - d)
    have hfind_unfold : unrankExactFind w (w - 2) remK cCur sCur rkL d =
        if rkL < cnt then (d, rkL) else unrankExactFind w (w - 2) remK cCur sCur (rkL - cnt) (d + 1) := by
      rw [unrankExactFind, if_pos hdw, if_pos hds]
    by_cases hlt : rkL < cnt
    · rw [if_pos hlt] at hbd1 hupc hu11 hu14 hu25 hfind_unfold
      have hr2 : rkL < dpCnt w (w - 2) remK (if d = w - 2 then cCur - 1 else cCur) (sCur - d) := by
        by_cases hdb : d = w - 2
        · have hcne : cCur ≠ 0 := by intro hc0; simp [cnt, hdb, hc0] at hlt
          simpa [cnt, hdb, hcne] using hlt
        · simpa [cnt, hdb] using hlt
      refine ⟨u, st1, cyc1, by simp only [hfind_unfold]; omega, by simp only [hfind_unfold]; omega,
        hst1, hupc, by simp only [hfind_unfold]; omega, by simp only [hfind_unfold]; exact hdw,
        by simp only [hfind_unfold]; exact hds, by simpa only [hfind_unfold] using hr2,
        by simpa only [hfind_unfold] using hu11, by simpa only [hfind_unfold] using hu14,
        by simpa only [hfind_unfold] using hu25, hreg1, hmem1⟩
    · rw [if_neg hlt] at hbd1 hupc hu11 hu14 hu25 hfind_unfold
      have hrk' : rkL - cnt < dpExactSeg w (w - 2) remK cCur sCur (d + 1) w := by
        rw [hseg, if_pos hds] at hrk; omega
      have hd1s : d + 1 ≤ sCur := by
        by_contra h
        rw [dpExactSeg_zero_above' _ _ _ _ _ _ _ (by omega)] at hrk'; omega
      obtain ⟨hu5, hu6, hu7⟩ := huPtr hlt hd1s
      have hdpU : Dp0InMem u tblBase nh w V := fun k hk =>
        ⟨fun j hj => by rw [hmem1]; exact (hdp k hk).1 j hj,
         fun sv hsv => by rw [hmem1]; exact (hdp k hk).2 sv hsv⟩
      obtain ⟨t, stT, cycT, hstT_le, hcycT_le, hstT, htpc, hres1_ge, hres1_lt, hres1_le, hres2,
              ht11, ht14, ht25, hregT, hmemT⟩ :=
        ih (d + 1) (rkL - cnt) (by omega) hrk' u hdpU hupc hu5 hu6 hu7
          (by rw [hreg1 .x10 (by decide), hx10]) hu11
          (by rw [hreg1 .x13 (by decide), hx13]) hu14
          (fun h => by rw [hreg1 .x15 (by decide), hx15 h])
          (by rw [hreg1 .x16 (by decide), hx16])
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

/-- Helper for executing `[262..277]` (`uwmLInitA` + `uwmLInitB`) in 16 steps / 19 cycles. -/
private theorem uwm_L_init_spec {image : Image} {base tblBase : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm)
    {w l0 i sCur : Nat} (hl0 : l0 ≤ 11) (hi : i < l0) (hw2 : 2 ≤ w) (hw : w ≤ 54) (hsV : sCur ≤ 500)
    (s : MachineState)
    (hpc  : s.pc = base + BitVec.ofNat 64 (4 * 262))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 sCur)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 i)
    (hx19 : s.getReg .x19 = tblBase)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 l0)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (w - 2)) :
    let remK := l0 - i - 1
    let b := w - 2
    ∃ u : MachineState,
      Steps image s 16 19 u ∧
      u.pc = base + BitVec.ofNat 64 (4 * 278) ∧
      u.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - 0)) ∧
      (1 ≤ remK → u.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - 0)) - BitVec.ofNat 64 (8 * b)) ∧
      (2 ≤ remK → u.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 512 + 8 * (sCur - 0)) - BitVec.ofNat 64 (8 * (2 * b))) ∧
      u.getReg .x13 = BitVec.ofNat 64 remK ∧
      u.getReg .x14 = BitVec.ofNat 64 0 ∧
      (2 ≤ remK → u.getReg .x15 = BitVec.ofNat 64 (remK * (remK - 1) / 2)) ∧
      RegsPreserved [.x5, .x6, .x7, .x13, .x14, .x15, .x29, .x30] s u ∧
      (∀ a, u.getMem a = s.getMem a) := by
  intro remK b
  have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 262)) uwmLInitA := by
    simpa [uwmLInitA] using CodeAt.sub hcode 262 8 (by decide)
  have hstA := symRun_reloc uwmSymLInitA uwmIndepLInitA hsubA s hpc
    (by simp [Result.obligs, uwmSymLInitA.res, Oblig.all])
  set v := uwmSymLInitA.res.st.toState s _ with hv
  have hregA : RegsPreserved [.x5, .x6, .x13, .x29] s v := SymState.regsPreserved (by decide) s _
  have hmemA : ∀ a, v.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemLInitA s _
  have hremEq : BitVec.ofNat 64 l0 - BitVec.ofNat 64 i + (18446744073709551615#64 : Word) = BitVec.ofNat 64 remK := by
    rw [bv_ofNat_sub (by omega) (by omega),
      show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
      bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)]
  have hv_13 : v.getReg .x13 = BitVec.ofNat 64 remK := by
    simp only [hv, SymState.toState_getReg, uwmSymLInitA.res, RegFile.get, E.eval, BinOp.eval, hx12, hx20, hremEq]
  have hsh13 : BitVec.ofNat 64 remK <<< 13 = BitVec.ofNat 64 (8192 * remK) := by
    rw [bv_shl_ofNat_eq remK 13 (by decide) (by omega), show remK * 2 ^ 13 = 8192 * remK by omega]
  have hsh3s : BitVec.ofNat 64 sCur <<< 3 = BitVec.ofNat 64 (8 * sCur) := by
    rw [bv_shl_ofNat_eq sCur 3 (by decide) (by omega), show sCur * 2 ^ 3 = 8 * sCur by omega]
  have hv_5 : v.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * sCur) := by
    simp only [hv, SymState.toState_getReg, uwmSymLInitA.res, RegFile.get, E.eval, BinOp.eval,
      hx10, hx12, hx19, hx20, hremEq, show (13#64 : Word).toNat % 64 = 13 from rfl,
      show (3#64 : Word).toNat % 64 = 3 from rfl, hsh13, hsh3s]
    rw [show (512#64 : Word) = BitVec.ofNat 64 512 from rfl, BitVec.add_assoc tblBase, bv_ofNat_add,
      BitVec.add_assoc tblBase, bv_ofNat_add]
  have hv_29 : v.getReg .x29 = BitVec.ofNat 64 8192 := by
    simp [hv, uwmSymLInitA.res, RegFile.get, E.eval]
  have hvpc : v.pc = base + BitVec.ofNat 64 (4 * 270) := by
    simp only [hv, SymState.toState_pc, uwmSymLInitA.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 270)) uwmLInitB := by
    simpa [uwmLInitB] using CodeAt.sub hcode 270 8 (by decide)
  have hstB := symRun_reloc uwmSymLInitB uwmIndepLInitB hsubB v hvpc
    (by simp [Result.obligs, uwmSymLInitB.res, Oblig.all])
  set u := uwmSymLInitB.res.st.toState v _ with hu
  have hregB : RegsPreserved [.x6, .x7, .x14, .x15, .x29, .x30] v u := SymState.regsPreserved (by decide) v _
  have hsh3b : BitVec.ofNat 64 b <<< 3 = BitVec.ofNat 64 (8 * b) := by
    rw [bv_shl_ofNat_eq b 3 (by decide) (by omega), show b * 2 ^ 3 = 8 * b by omega]
  have hstep_bv : BitVec.ofNat 64 8192 + BitVec.ofNat 64 (8 * b) = BitVec.ofNat 64 (8192 + 8 * b) :=
    bv_ofNat_add _ _
  refine ⟨u,
    Steps.of_eq (hstA.trans hstB)
      (by simp [uwmSymLInitA.res, uwmSymLInitB.res]) (by simp [uwmSymLInitA.res, uwmSymLInitB.res]),
    by simp only [hu, SymState.toState_pc, uwmSymLInitB.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
    by rw [hregB .x5 (by decide), hv_5, Nat.sub_zero],
    fun hr1 => by
      simp only [hu, SymState.toState_getReg, uwmSymLInitB.res, RegFile.get, E.eval, BinOp.eval,
        hv_5, hv_29, hregA .x22 (by decide), hx22, show (3#64 : Word).toNat % 64 = 3 from rfl, b, hsh3b, hstep_bv,
        Nat.sub_zero]
      rw [add_sub_assoc, bv_ofNat_sub (by omega) (by omega), add_sub_assoc, bv_ofNat_sub (by omega) (by omega)]
      congr 2; omega,
    fun hr2 => by
      simp only [hu, SymState.toState_getReg, uwmSymLInitB.res, RegFile.get, E.eval, BinOp.eval,
        hv_5, hv_29, hregA .x22 (by decide), hx22, show (3#64 : Word).toNat % 64 = 3 from rfl, b, hsh3b, hstep_bv,
        Nat.sub_zero]
      rw [add_sub_assoc, add_sub_assoc, sub_sub, bv_ofNat_add,
        show 8192 + 8 * b + (8192 + 8 * b) = 8192 * 2 + 8 * (2 * b) by omega,
        (bv_ofNat_add (8192 * 2) (8 * (2 * b))).symm, ← sub_sub, bv_ofNat_sub (by omega) (by omega),
        show 8192 * remK + 512 + 8 * sCur - 8192 * 2 = 8192 * (remK - 2) + 512 + 8 * sCur by omega,
        add_sub_assoc],
    by rw [hregB .x13 (by decide), hv_13],
    by simp [hu, uwmSymLInitB.res, RegFile.get, E.eval],
    fun hr2 => by
      have hrm1 : BitVec.ofNat 64 remK + (18446744073709551615#64 : Word) = BitVec.ofNat 64 (remK - 1) := by
        rw [show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
          bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)]
      simp only [hu, SymState.toState_getReg, uwmSymLInitB.res, RegFile.get, E.eval, BinOp.eval,
        hv_13, hrm1, bv_ofNat_mul, show (1#64 : Word).toNat % 64 = 1 from rfl]
      rw [bv_shr_ofNat_eq (remK * (remK - 1)) 1 (by
        have : remK * (remK - 1) ≤ 11 * 10 := Nat.mul_le_mul (by omega) (by omega); omega)]
      rfl,
    (hregA.mono (by decide)).trans (hregB.mono (by decide)) (fun _ h => h) (fun _ h => h),
    fun a => by rw [SymState.memEq_of_nil uwmMemLInitB, hmemA]⟩

/-- Left half outer loop `uwm_L_i` (`[262..319]`): stores `unrankExact` into `ADDR_WOTS_DIGS[i..l0-1]`
    with sharp cycle bound `≤ 20 * sCur + 39 * (l0 - i)`. -/
theorem uwm_L_loop_spec {image : Image} {base tblBase : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    (htblLo : 0x1320 ≤ tblBase.toNat)
    {nh w V l0 : Nat} (hnh : nh ≤ 11) (hl0 : l0 ≤ nh) (hw2 : 2 ≤ w) (hw : w ≤ 54) (hV : V ≤ 500) :
    ∀ (rem i cCur sCur rkL : Nat) (_hi : i + rem + 1 = l0) (_hc : cCur ≤ 2) (_hsV : sCur ≤ V)
      (_hrk : rkL < dpCnt w (w - 2) (rem + 1) cCur sCur) (s : MachineState),
      Dp0InMem s tblBase nh w V →
      s.pc = base + BitVec.ofNat 64 (4 * 262) →
      s.getReg .x10 = BitVec.ofNat 64 sCur →
      s.getReg .x11 = BitVec.ofNat 64 cCur →
      s.getReg .x12 = BitVec.ofNat 64 i →
      s.getReg .x16 = BitVec.ofNat 64 (2 * (w - 2)) →
      s.getReg .x19 = tblBase →
      s.getReg .x20 = BitVec.ofNat 64 l0 →
      s.getReg .x22 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x25 = BitVec.ofNat 64 rkL →
      s.getReg .x27 = ADDR_WOTS_DIGS →
      let out := unrankExact w (w - 2) (rem + 1) cCur sCur rkL
      ∃ t : MachineState, ∃ st cyc : Nat,
        st ≤ 17 * sCur + 33 * (rem + 1) ∧ cyc ≤ 20 * sCur + 39 * (rem + 1) ∧
        Steps image s st cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 320) ∧
        (∀ j < rem + 1, t.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (i + j))) =
          BitVec.ofNat 64 (out.getD j 0)) ∧
        RegsPreserved uwmLClob s t ∧
        MemEqOutside [(0x1260 + 8 * i, 0x1260 + 8 * l0)] s t := by
  intro rem
  induction rem with
  | zero =>
    intro i cCur sCur rkL hi hc hsV hrk s hdp hpc hx10 hx11 hx12 hx16 hx19 hx20 hx22 hx25 hx27
    obtain ⟨u1, hstI, hu1pc, hu1_5, hu1_6, hu1_7, hu1_13, hu1_14, hu1_15, hregI, hmemI⟩ :=
      uwm_L_init_spec hcode (by omega) (by omega) hw2 hw (by omega) s hpc hx10 hx12 hx19 hx20 hx22
    have hrem0 : l0 - i - 1 = 0 := by omega
    rw [hrem0] at hu1_5 hu1_6 hu1_7 hu1_13 hu1_15
    have hdp1 : Dp0InMem u1 tblBase nh w V := fun k hk =>
      ⟨fun j hj => by rw [hmemI]; exact (hdp k hk).1 j hj,
       fun sv hsv => by rw [hmemI]; exact (hdp k hk).2 sv hsv⟩
    have hrkSeg : rkL < dpExactSeg w (w - 2) 0 cCur sCur 0 w := by rw [dpExactSeg_full']; exact hrk
    obtain ⟨u2, stD, cycD, hstD_le, hcycD_le, hstD, hu2pc, _, hdLt, hdLe, hres2, hu2_11, hu2_14, hu2_25, hregD, hmemD⟩ :=
      uwm_L_d_loop hcode htbl8 htblHi hnh hw2 hw hV (Nat.zero_le _) hc hsV w 0 rkL (by omega) hrkSeg u1 hdp1
        hu1pc hu1_5 hu1_6 hu1_7
        (by rw [hregI .x10 (by decide), hx10]) (by rw [hregI .x11 (by decide), hx11]) hu1_13 hu1_14 hu1_15
        (by rw [hregI .x16 (by decide), hx16]) (by rw [hregI .x22 (by decide), hx22]) (by rw [hregI .x25 (by decide), hx25])
    have hreg_s2 : RegsPreserved uwmLClob s u2 :=
      (hregI.mono (by decide)).trans (hregD.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 i := by rw [hregD .x12 (by decide), hregI .x12 (by decide), hx12]
    have hu2_20 : u2.getReg .x20 = BitVec.ofNat 64 l0 := by rw [hreg_s2 .x20 (by decide), hx20]
    have hu2_27 : u2.getReg .x27 = ADDR_WOTS_DIGS := by rw [hreg_s2 .x27 (by decide), hx27]
    have hi8 : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
      rw [bv_shl_ofNat_eq i 3 (by decide) (by omega), show i * 2 ^ 3 = 8 * i by omega]
    have haddr_toNat : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1260 + 8 * i := by
      rw [BitVec.toNat_add, show ADDR_WOTS_DIGS.toNat = 0x1260 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsubP : CodeAt image (base + BitVec.ofNat 64 (4 * 314)) uwmLPicked := by
      simpa [uwmLPicked] using CodeAt.sub hcode 314 6 (by decide)
    have hoblP : uwmSymLPicked.res.obligs u2 := by
      simp only [Result.obligs, uwmSymLPicked.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu2_12, hu2_27, show (3#64 : Word).toNat % 64 = 3 from rfl, hi8, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [haddr_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddr_toNat]; omega)
    have hstP := symRun_reloc uwmSymLPicked uwmIndepLPicked hsubP u2 hu2pc hoblP
    set t := uwmSymLPicked.res.st.toState u2 _ with ht
    have hregP : RegsPreserved [.x10, .x12, .x29] u2 t := SymState.regsPreserved (by decide) u2 _
    have hultF : (BitVec.ofNat 64 i + 1#64).ult (BitVec.ofNat 64 l0) = false := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, show i + 1 = l0 by omega, BitVec.ult]; simp
    refine ⟨t, 16 + stD + 6, 19 + cycD + 6, by omega, by omega,
      Steps.of_eq (hstI.trans (hstD.trans hstP))
        (by simp [uwmSymLPicked.res]; omega) (by simp [uwmSymLPicked.res]; omega),
      by simp only [ht, SymState.toState_pc, uwmSymLPicked.res, E.eval, BinOp.eval, CmpOp.eval,
           hu2_12, hu2_20, hultF, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl,
      fun j hj => by
        have hj0 : j = 0 := by omega
        subst hj0; rw [Nat.add_zero]
        simp only [ht, SymState.toState_getMem, uwmSymLPicked.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hu2_12, hu2_14, hu2_27, show (3#64 : Word).toNat % 64 = 3 from rfl, hi8, BitVec.add_zero, ↓reduceIte]
        rfl,
      hreg_s2.trans (hregP.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [ht, SymState.toState_getMem, memEval_eq_of_ne u2 _ a (by
          intro kv hkv; simp only [uwmSymLPicked.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
          simp only [Addr.eval, E.eval, BinOp.eval, hu2_12, hu2_27, show (3#64 : Word).toNat % 64 = 3 from rfl,
            hi8, BitVec.add_zero, haddr_toNat] at h1; omega), hmemD, hmemI]⟩
  | succ rem ih =>
    intro i cCur sCur rkL hi hc hsV hrk s hdp hpc hx10 hx11 hx12 hx16 hx19 hx20 hx22 hx25 hx27
    obtain ⟨u1, hstI, hu1pc, hu1_5, hu1_6, hu1_7, hu1_13, hu1_14, hu1_15, hregI, hmemI⟩ :=
      uwm_L_init_spec hcode (by omega) (by omega) hw2 hw (by omega) s hpc hx10 hx12 hx19 hx20 hx22
    have hremEq : l0 - i - 1 = rem + 1 := by omega
    rw [hremEq] at hu1_5 hu1_6 hu1_7 hu1_13 hu1_15
    have hdp1 : Dp0InMem u1 tblBase nh w V := fun k hk =>
      ⟨fun j hj => by rw [hmemI]; exact (hdp k hk).1 j hj,
       fun sv hsv => by rw [hmemI]; exact (hdp k hk).2 sv hsv⟩
    have hrkSeg : rkL < dpExactSeg w (w - 2) (rem + 1) cCur sCur 0 w := by rw [dpExactSeg_full']; exact hrk
    obtain ⟨u2, stD, cycD, hstD_le, hcycD_le, hstD, hu2pc, _, hdLt, hdLe, hres2, hu2_11, hu2_14, hu2_25, hregD, hmemD⟩ :=
      uwm_L_d_loop hcode htbl8 htblHi hnh hw2 hw hV (by omega) hc hsV w 0 rkL (by omega) hrkSeg u1 hdp1
        hu1pc hu1_5 hu1_6 hu1_7
        (by rw [hregI .x10 (by decide), hx10]) (by rw [hregI .x11 (by decide), hx11]) hu1_13 hu1_14 hu1_15
        (by rw [hregI .x16 (by decide), hx16]) (by rw [hregI .x22 (by decide), hx22]) (by rw [hregI .x25 (by decide), hx25])
    set res := unrankExactFind w (w - 2) (rem + 1) cCur sCur rkL 0
    set nc := if res.1 = w - 2 then cCur - 1 else cCur
    have hreg_s2 : RegsPreserved uwmLClob s u2 :=
      (hregI.mono (by decide)).trans (hregD.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hu2_10 : u2.getReg .x10 = BitVec.ofNat 64 sCur := by rw [hregD .x10 (by decide), hregI .x10 (by decide), hx10]
    have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 i := by rw [hregD .x12 (by decide), hregI .x12 (by decide), hx12]
    have hu2_16 : u2.getReg .x16 = BitVec.ofNat 64 (2 * (w - 2)) := by rw [hreg_s2 .x16 (by decide), hx16]
    have hu2_19 : u2.getReg .x19 = tblBase := by rw [hreg_s2 .x19 (by decide), hx19]
    have hu2_20 : u2.getReg .x20 = BitVec.ofNat 64 l0 := by rw [hreg_s2 .x20 (by decide), hx20]
    have hu2_22 : u2.getReg .x22 = BitVec.ofNat 64 (w - 2) := by rw [hreg_s2 .x22 (by decide), hx22]
    have hu2_27 : u2.getReg .x27 = ADDR_WOTS_DIGS := by rw [hreg_s2 .x27 (by decide), hx27]
    have hi8 : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
      rw [bv_shl_ofNat_eq i 3 (by decide) (by omega), show i * 2 ^ 3 = 8 * i by omega]
    have haddr_toNat : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1260 + 8 * i := by
      rw [BitVec.toNat_add, show ADDR_WOTS_DIGS.toNat = 0x1260 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsubP : CodeAt image (base + BitVec.ofNat 64 (4 * 314)) uwmLPicked := by
      simpa [uwmLPicked] using CodeAt.sub hcode 314 6 (by decide)
    have hoblP : uwmSymLPicked.res.obligs u2 := by
      simp only [Result.obligs, uwmSymLPicked.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu2_12, hu2_27, show (3#64 : Word).toNat % 64 = 3 from rfl, hi8, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [haddr_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddr_toNat]; omega)
    have hstP := symRun_reloc uwmSymLPicked uwmIndepLPicked hsubP u2 hu2pc hoblP
    set u3 := uwmSymLPicked.res.st.toState u2 _ with hu3
    have hregP : RegsPreserved [.x10, .x12, .x29] u2 u3 := SymState.regsPreserved (by decide) u2 _
    have hmemP : MemEqOutside [(0x1260 + 8 * i, 0x1260 + 8 * (i + 1))] s u3 := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu3, SymState.toState_getMem, memEval_eq_of_ne u2 _ a (by
        intro kv hkv; simp only [uwmSymLPicked.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hu2_12, hu2_27, show (3#64 : Word).toNat % 64 = 3 from rfl,
          hi8, BitVec.add_zero, haddr_toNat] at h1; omega), hmemD, hmemI]
    have hdp3 : Dp0InMem u3 tblBase nh w V :=
      hdp.of_memEqOutside hmemP hV hnh htblHi (by intro r hr; simp at hr; subst hr; left; omega)
    have hultT : (BitVec.ofNat 64 i + 1#64).ult (BitVec.ofNat 64 l0) = true := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ult_eq,
        bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), decide_eq_true (by omega)]
    have hu3_slot : u3.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 res.1 := by
      simp only [hu3, SymState.toState_getMem, uwmSymLPicked.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hu2_12, hu2_14, hu2_27, show (3#64 : Word).toNat % 64 = 3 from rfl, hi8, BitVec.add_zero, ↓reduceIte]
    have hnc_le : nc ≤ 2 := by dsimp only [nc]; split_ifs <;> omega
    obtain ⟨t, stT, cycT, hstT_le, hcycT_le, hstT, htpc, htMem, hregT, hmemT⟩ :=
      ih (i + 1) nc (sCur - res.1) res.2 (by omega) hnc_le (by omega) hres2 u3 hdp3
        (by simp only [hu3, SymState.toState_pc, uwmSymLPicked.res, E.eval, BinOp.eval, CmpOp.eval,
              hu2_12, hu2_20, hultT, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl)
        (by simp only [hu3, SymState.toState_getReg, uwmSymLPicked.res, RegFile.get, E.eval, BinOp.eval,
              hu2_10, hu2_14]; exact bv_ofNat_sub hdLe (by omega))
        (by rw [hregP .x11 (by decide), hu2_11])
        (by simp only [hu3, SymState.toState_getReg, uwmSymLPicked.res, RegFile.get, E.eval, BinOp.eval,
              hu2_12, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add])
        (by rw [hregP .x16 (by decide), hu2_16])
        (by rw [hregP .x19 (by decide), hu2_19]) (by rw [hregP .x20 (by decide), hu2_20])
        (by rw [hregP .x22 (by decide), hu2_22]) (by rw [hregP .x25 (by decide), hu2_25])
        (by rw [hregP .x27 (by decide), hu2_27])
    refine ⟨t, 16 + stD + 6 + stT, 19 + cycD + 6 + cycT,
      by omega, by omega,
      Steps.of_eq (hstI.trans (hstD.trans (hstP.trans hstT)))
        (by simp [uwmSymLPicked.res]; omega) (by simp [uwmSymLPicked.res]; omega),
      htpc,
      fun j hj => by
        cases j with
        | zero =>
          rw [Nat.add_zero, hmemT _ (by intro r hr; simp at hr; subst hr; left; rw [haddr_toNat]; omega), hu3_slot]
          rfl
        | succ j' =>
          have h := htMem j' (by omega)
          rw [show i + (j' + 1) = i + 1 + j' by omega, h]; rfl,
      (hreg_s2.trans (hregP.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans hregT (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [hmemT a (by intro r hr; simp at hr; subst hr; omega),
          hmemP a (by intro r hr; simp at hr; subst hr; omega)]⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsLeft
