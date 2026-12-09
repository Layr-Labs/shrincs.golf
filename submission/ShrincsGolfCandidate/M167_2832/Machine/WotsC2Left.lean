import ShrincsGolfCandidate.M167_2832.Machine.VfCumAProof
import ShrincsGolfCandidate.M167_2832.Machine.MemPreds

/-!
# `M167_2832` W19 Shared `C = 2` Left-Half Unranker (`WotsC2Left.lean`)

Proves `wots_unrank_left_c2_spec` for `CODE_wots_unrank_left_c2` (51 instructions, shared verbatim
between `verifyImage` at `0x2ae0` and `signImage` at `0x36e8`):
- Unranks `WotsCode.unrankExact w (w - 2) l0 cL s0 rA` into `ADDR_WOTS_DIGS[0..l0-1]`.
- Exact `cL ∈ {0, 1, 2}` using pointer-decrementing `DP0[k]`, `DP0[k-1]`, `DP0[k-2]`.
- Preserves all regs outside `wotsLeftClob` (including `x1..x4, x8, x9, x18..x24, x26, x27, x30`).
- Writes ONLY `[(0x1260, 0x1260 + 8 * l0)]`.
- Sharp bounds: `st ≤ 18 * s0 + 33 * l0 + 7`, `cyc ≤ 23 * s0 + 43 * l0 + 7`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.WotsC2Left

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

def wotsLeftClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x25, .x28, .x29, .x31]

private def wlInit   : List (BitVec 32) := sliceCode CODE_wots_unrank_left_c2 0  6
private def wlOuter  : List (BitVec 32) := sliceCode CODE_wots_unrank_left_c2 6  13
private def wlInner0 : List (BitVec 32) := sliceCode CODE_wots_unrank_left_c2 19 2
private def wlBeq0   : List (BitVec 32) := sliceCode CODE_wots_unrank_left_c2 21 1
private def wlDecC   : List (BitVec 32) := sliceCode CODE_wots_unrank_left_c2 22 1
private def wlSel0   : List (BitVec 32) := sliceCode CODE_wots_unrank_left_c2 23 1
private def wlLd0    : List (BitVec 32) := sliceCode CODE_wots_unrank_left_c2 24 2
private def wlSel1   : List (BitVec 32) := sliceCode CODE_wots_unrank_left_c2 26 3
private def wlChkK0  : List (BitVec 32) := sliceCode CODE_wots_unrank_left_c2 29 1
private def wlLd1    : List (BitVec 32) := sliceCode CODE_wots_unrank_left_c2 30 3
private def wlChkK2  : List (BitVec 32) := sliceCode CODE_wots_unrank_left_c2 33 1
private def wlLd2    : List (BitVec 32) := sliceCode CODE_wots_unrank_left_c2 34 2
private def wlCmp    : List (BitVec 32) := sliceCode CODE_wots_unrank_left_c2 36 1
private def wlSub    : List (BitVec 32) := sliceCode CODE_wots_unrank_left_c2 37 1
private def wlNextD  : List (BitVec 32) := sliceCode CODE_wots_unrank_left_c2 38 5
private def wlChosen : List (BitVec 32) := sliceCode CODE_wots_unrank_left_c2 43 7

shrincs_block wlSymInit   := symRun {} wlInit   0x1000#64 8
shrincs_block wlSymOuter  := symRun {} wlOuter  0x1000#64 16
shrincs_block wlSymInner0 := symRun {} wlInner0 0x1000#64 4
shrincs_block wlSymBeq0   := symRun {} wlBeq0   0x1000#64 2
shrincs_block wlSymDecC   := symRun {} wlDecC   0x1000#64 2
shrincs_block wlSymSel0   := symRun {} wlSel0   0x1000#64 2
shrincs_block wlSymLd0    := symRun {} wlLd0    0x1000#64 4
shrincs_block wlSymSel1   := symRun {} wlSel1   0x1000#64 4
shrincs_block wlSymChkK0  := symRun {} wlChkK0  0x1000#64 2
shrincs_block wlSymLd1    := symRun {} wlLd1    0x1000#64 4
shrincs_block wlSymChkK2  := symRun {} wlChkK2  0x1000#64 2
shrincs_block wlSymLd2    := symRun {} wlLd2    0x1000#64 4
shrincs_block wlSymCmp    := symRun {} wlCmp    0x1000#64 2
shrincs_block wlSymSub    := symRun {} wlSub    0x1000#64 2
shrincs_block wlSymNextD  := symRun {} wlNextD  0x1000#64 6
shrincs_block wlSymChosen := symRun {} wlChosen 0x1000#64 10

private theorem wlIndepInit   : allPcIndep wlInit   = true := rfl
private theorem wlIndepOuter  : allPcIndep wlOuter  = true := rfl
private theorem wlIndepInner0 : allPcIndep wlInner0 = true := rfl
private theorem wlIndepBeq0   : allPcIndep wlBeq0   = true := rfl
private theorem wlIndepDecC   : allPcIndep wlDecC   = true := rfl
private theorem wlIndepSel0   : allPcIndep wlSel0   = true := rfl
private theorem wlIndepLd0    : allPcIndep wlLd0    = true := rfl
private theorem wlIndepSel1   : allPcIndep wlSel1   = true := rfl
private theorem wlIndepChkK0  : allPcIndep wlChkK0  = true := rfl
private theorem wlIndepLd1    : allPcIndep wlLd1    = true := rfl
private theorem wlIndepChkK2  : allPcIndep wlChkK2  = true := rfl
private theorem wlIndepLd2    : allPcIndep wlLd2    = true := rfl
private theorem wlIndepCmp    : allPcIndep wlCmp    = true := rfl
private theorem wlIndepSub    : allPcIndep wlSub    = true := rfl
private theorem wlIndepNextD  : allPcIndep wlNextD  = true := rfl
private theorem wlIndepChosen : allPcIndep wlChosen = true := rfl

private theorem wlMemInit   : wlSymInit.res.st.mem   = [] := rfl
private theorem wlMemOuter  : wlSymOuter.res.st.mem  = [] := rfl
private theorem wlMemInner0 : wlSymInner0.res.st.mem = [] := rfl
private theorem wlMemBeq0   : wlSymBeq0.res.st.mem   = [] := rfl
private theorem wlMemDecC   : wlSymDecC.res.st.mem   = [] := rfl
private theorem wlMemSel0   : wlSymSel0.res.st.mem   = [] := rfl
private theorem wlMemLd0    : wlSymLd0.res.st.mem    = [] := rfl
private theorem wlMemSel1   : wlSymSel1.res.st.mem   = [] := rfl
private theorem wlMemChkK0  : wlSymChkK0.res.st.mem  = [] := rfl
private theorem wlMemLd1    : wlSymLd1.res.st.mem    = [] := rfl
private theorem wlMemChkK2  : wlSymChkK2.res.st.mem  = [] := rfl
private theorem wlMemLd2    : wlSymLd2.res.st.mem    = [] := rfl
private theorem wlMemCmp    : wlSymCmp.res.st.mem    = [] := rfl
private theorem wlMemSub    : wlSymSub.res.st.mem    = [] := rfl
private theorem wlMemNextD  : wlSymNextD.res.st.mem  = [] := rfl

/-! ### Arithmetic & Address Helpers -/

private theorem bv_sub8_ofNat {n : Nat} (h1 : 8 ≤ n) (h2 : n < 2 ^ 64) :
    BitVec.ofNat 64 n + (18446744073709551608#64 : Word) = BitVec.ofNat 64 (n - 8) := by
  rw [show (18446744073709551608#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 8) from rfl,
    bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt h2]; omega), bv_ofNat_toNat_of_lt h2]

private theorem dp0_addr_toNat {tblBase : Word} (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {k sv d : Nat} (hk : k ≤ 11) (hsv : sv ≤ 540) (hd : d ≤ 128) :
    (tblBase + BitVec.ofNat 64 (8192 * k + 1024 + 8 * sv) - BitVec.ofNat 64 (8 * d)).toNat =
      tblBase.toNat + (8192 * k + 1024 + 8 * sv - 8 * d) := by
  rw [add_sub_assoc, bv_ofNat_sub (by omega) (by omega), BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
  exact Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at htblHi; omega)

private theorem dp0_valid {tblBase : Word} (htbl8 : tblBase.toNat % 8 = 0)
    (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {k sv d : Nat} (hk : k ≤ 11) (hsv : sv ≤ 540) (hd : d ≤ 128) :
    accessValid (tblBase + BitVec.ofNat 64 (8192 * k + 1024 + 8 * sv) - BitVec.ofNat 64 (8 * d)) 8 = true := by
  have h := dp0_addr_toNat htblHi hk hsv hd
  exact accessValid_of_nat _ 8 (by rw [h]; unfold MEMORY_BYTES at *; omega) (by rw [h]; omega)

private theorem dp0_valid0 {tblBase : Word} (htbl8 : tblBase.toNat % 8 = 0)
    (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {k sv : Nat} (hk : k ≤ 11) (hsv : sv ≤ 540) :
    accessValid (tblBase + BitVec.ofNat 64 (8192 * k + 1024 + 8 * sv)) 8 = true := by
  have h := dp0_valid htbl8 htblHi hk hsv (d := 0) (by decide)
  simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] using h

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

private theorem choose2_bv (k : Nat) (hk : k ≤ 11) :
    (BitVec.ofNat 64 k * (BitVec.ofNat 64 k + 18446744073709551615#64)) >>> ((1#64 : Word).toNat % 64) =
      BitVec.ofNat 64 (k * (k - 1) / 2) := by
  interval_cases k <;> decide

private theorem dpCnt_1_read {s : MachineState} {tblBase : Word} {nh w V k sv : Nat}
    (hdp : Dp0InMem s tblBase nh w V) (hw2 : 2 ≤ w) (hw : w ≤ 66)
    (hk1 : 1 ≤ k) (hknh : k ≤ nh) (hsv : sv ≤ V) :
    s.getMem (tblBase + BitVec.ofNat 64 (8192 * (k - 1) + 1024 + 8 * sv) - BitVec.ofNat 64 (8 * (w - 2))) *
        BitVec.ofNat 64 k = BitVec.ofNat 64 (dpCnt w (w - 2) k 1 sv) := by
  rw [Dp0InMem.getMem_sub hdp (k := k - 1) (by omega) (by omega) (by omega)]
  rw [dpCnt_one_eq w (w - 2) (by omega) k sv]
  split_ifs with hle
  · rw [bv_ofNat_mul, Nat.mul_comm]
  · simp

private theorem dpCnt_2_read {s : MachineState} {tblBase : Word} {nh w V k sv : Nat}
    (hdp : Dp0InMem s tblBase nh w V) (hw2 : 2 ≤ w) (hw : w ≤ 65)
    (hk2 : 2 ≤ k) (hknh : k ≤ nh) (hsv : sv ≤ V) :
    s.getMem (tblBase + BitVec.ofNat 64 (8192 * (k - 2) + 1024 + 8 * sv) - BitVec.ofNat 64 (8 * (2 * (w - 2)))) *
        BitVec.ofNat 64 (k * (k - 1) / 2) = BitVec.ofNat 64 (dpCnt w (w - 2) k 2 sv) := by
  rw [Dp0InMem.getMem_sub hdp (k := k - 2) (by omega) (by omega) (by omega)]
  rw [dpCnt_two_eq_mul_zero w (w - 2) (by omega) k sv]
  split_ifs with hle
  · rw [bv_ofNat_mul, Nat.mul_comm]
  · simp

private theorem dpCnt_lt_2p64 {w k c s : Nat} (hw2 : 2 ≤ w) (hw : w ≤ 65)
    (hk : k ≤ 11) (hc : c ≤ 2) :
    dpCnt w (w - 2) k c s < 2 ^ 64 := by
  have h1 := dpAtMost_lt_2p63 w k 2 s hw2 (by omega) hk
  have h2 : dpCnt w (w - 2) k c s ≤ dpAtMost w (w - 2) k 2 s := by
    simp only [dpAtMost]
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;> omega
  omega

private theorem bv_shl3 (n : Nat) (hn : n < 2 ^ 60) :
    BitVec.ofNat 64 n <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega : n < 2 ^ 64),
    bv_ofNat_toNat_of_lt (by omega : 8 * n < 2 ^ 64)]
  change (n <<< 3) % 2 ^ 64 = 8 * n
  rw [Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega)]; ring

private theorem bv_shl13 (n : Nat) (hn : n < 2 ^ 50) :
    BitVec.ofNat 64 n <<< ((13#64 : Word).toNat % 64) = BitVec.ofNat 64 (8192 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega : n < 2 ^ 64),
    bv_ofNat_toNat_of_lt (by omega : 8192 * n < 2 ^ 64)]
  change (n <<< 13) % 2 ^ 64 = 8192 * n
  rw [Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega)]; ring

private theorem list_getD_cons_of_lt {α : Type} (x : α) (xs : List α) (d : α) (j : Nat) (hj : 0 < j) :
    (x :: xs).getD j d = xs.getD (j - 1) d := by
  cases j with
  | zero => omega
  | succ j' => simp

/-! ### Inner `d`-Step (`[19..42]`) -/

private theorem wl_d_step {image : Image} {base tblBase : Word}
    (hcode : CodeAt image base CODE_wots_unrank_left_c2)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {nh w V remK cCur sCur rkL d : Nat}
    (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 65) (hV : V ≤ 540)
    (hremK : remK < nh) (hc : cCur ≤ 2) (hsV : sCur ≤ V) (hdw : d < w) (hds : d ≤ sCur)
    (hrk64 : rkL < 2 ^ 64) (s : MachineState) (hdp : Dp0InMem s tblBase nh w V)
    (hpc  : s.pc = base + BitVec.ofNat 64 (4 * 19))
    (hx5  : s.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 1024 + 8 * (sCur - d)))
    (hx6  : 1 ≤ remK → s.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 1024 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (w - 2)))
    (hx7  : 2 ≤ remK → s.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 1024 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * (w - 2))))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 cCur)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 remK)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 d)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 (remK * (remK - 1) / 2))
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (w - 2))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 rkL) :
    let b := w - 2
    let cnt := if d = b then (if cCur = 0 then 0 else dpCnt w b remK (cCur - 1) (sCur - d))
               else dpCnt w b remK cCur (sCur - d)
    ∃ st cyc : Nat, ∃ t : MachineState,
      (if rkL < cnt then st ≤ 13 ∧ cyc ≤ 18 else st ≤ 19 ∧ cyc ≤ 24) ∧
      Steps image s st cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if rkL < cnt then 43 else 19)) ∧
      (rkL < cnt → t.getReg .x15 = BitVec.ofNat 64 (if d = b then cCur - 1 else cCur)) ∧
      t.getReg .x14 = BitVec.ofNat 64 (if rkL < cnt then d else d + 1) ∧
      t.getReg .x25 = BitVec.ofNat 64 (if rkL < cnt then rkL else rkL - cnt) ∧
      (¬ rkL < cnt → d + 1 ≤ sCur →
        t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 1024 + 8 * (sCur - (d + 1))) ∧
        (1 ≤ remK → t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 1024 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * b)) ∧
        (2 ≤ remK → t.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 1024 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * (2 * b)))) ∧
      RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x25, .x28, .x31] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro b cnt
  have hcntLt : cnt < 2 ^ 64 := by
    dsimp only [cnt]; split_ifs
    · decide
    · exact dpCnt_lt_2p64 hw2 hw (by omega) (by omega)
    · exact dpCnt_lt_2p64 hw2 hw (by omega) (by omega)
  -- Helper 1: `[38..42]` (`wlNextD`)
  have doNext : ∀ (u : MachineState) (rkNext : Nat),
      u.pc = base + BitVec.ofNat 64 (4 * 38) →
      u.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 1024 + 8 * (sCur - d)) →
      (1 ≤ remK → u.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 1024 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * b)) →
      (2 ≤ remK → u.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 1024 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * b))) →
      u.getReg .x14 = BitVec.ofNat 64 d →
      u.getReg .x25 = BitVec.ofNat 64 rkNext →
      RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x25, .x28, .x31] s u →
      (∀ a, u.getMem a = s.getMem a) →
      ∃ t : MachineState, Steps image u 5 5 t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 19) ∧
        t.getReg .x14 = BitVec.ofNat 64 (d + 1) ∧
        t.getReg .x25 = BitVec.ofNat 64 rkNext ∧
        (d + 1 ≤ sCur →
          t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 1024 + 8 * (sCur - (d + 1))) ∧
          (1 ≤ remK → t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 1024 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * b)) ∧
          (2 ≤ remK → t.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 1024 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * (2 * b)))) ∧
        RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x25, .x28, .x31] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
    intro u rkNext hupc hu5 hu6 hu7 hu14 hu25 hregU hmemU
    have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 38)) wlNextD := by
      simpa [wlNextD] using CodeAt.sub hcode 38 5 (by decide)
    have hstN := symRun_reloc wlSymNextD wlIndepNextD hsubN u hupc
      (by simp [Result.obligs, wlSymNextD.res, Oblig.all])
    set t := wlSymNextD.res.st.toState u _ with ht
    have hregN : RegsPreserved [.x5, .x6, .x7, .x14] u t := SymState.regsPreserved (by decide) u _
    refine ⟨t, Steps.of_eq hstN (by simp [wlSymNextD.res]) (by simp [wlSymNextD.res]),
      by simp only [ht, SymState.toState_pc, wlSymNextD.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
      by simp only [ht, SymState.toState_getReg, wlSymNextD.res, RegFile.get, E.eval, BinOp.eval, hu14,
           show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
      by rw [hregN .x25 (by decide), hu25],
      fun hd1 => ⟨
        by simp only [ht, SymState.toState_getReg, wlSymNextD.res, RegFile.get, E.eval, BinOp.eval, hu5]
           rw [BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
             show 8192 * remK + 1024 + 8 * (sCur - d) - 8 = 8192 * remK + 1024 + 8 * (sCur - (d + 1)) by omega],
        fun hr1 => by
           simp only [ht, SymState.toState_getReg, wlSymNextD.res, RegFile.get, E.eval, BinOp.eval, hu6 hr1]
           rw [BitVec.sub_add_comm, BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
             show 8192 * (remK - 1) + 1024 + 8 * (sCur - d) - 8 = 8192 * (remK - 1) + 1024 + 8 * (sCur - (d + 1)) by omega],
        fun hr2 => by
           simp only [ht, SymState.toState_getReg, wlSymNextD.res, RegFile.get, E.eval, BinOp.eval, hu7 hr2]
           rw [BitVec.sub_add_comm, BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
             show 8192 * (remK - 2) + 1024 + 8 * (sCur - d) - 8 = 8192 * (remK - 2) + 1024 + 8 * (sCur - (d + 1)) by omega]⟩,
      hregU.trans (hregN.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [SymState.memEq_of_nil wlMemNextD, hmemU]⟩
  -- Helper 2: `[36..42]` (`wlCmp` + optional `wlSub` + `wlNextD`) once `x28 = cnt`
  have doCmp : ∀ (u : MachineState) (st0 cyc0 : Nat),
      st0 ≤ 12 → cyc0 ≤ 17 →
      Steps image s st0 cyc0 u →
      u.pc = base + BitVec.ofNat 64 (4 * 36) →
      u.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 1024 + 8 * (sCur - d)) →
      (1 ≤ remK → u.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 1024 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * b)) →
      (2 ≤ remK → u.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 1024 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * b))) →
      u.getReg .x14 = BitVec.ofNat 64 d →
      u.getReg .x15 = BitVec.ofNat 64 (if d = b then cCur - 1 else cCur) →
      u.getReg .x25 = BitVec.ofNat 64 rkL →
      u.getReg .x28 = BitVec.ofNat 64 cnt →
      RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x25, .x28, .x31] s u →
      (∀ a, u.getMem a = s.getMem a) →
      ∃ st cyc : Nat, ∃ t : MachineState,
        (if rkL < cnt then st ≤ 13 ∧ cyc ≤ 18 else st ≤ 19 ∧ cyc ≤ 24) ∧
        Steps image s st cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * (if rkL < cnt then 43 else 19)) ∧
        (rkL < cnt → t.getReg .x15 = BitVec.ofNat 64 (if d = b then cCur - 1 else cCur)) ∧
        t.getReg .x14 = BitVec.ofNat 64 (if rkL < cnt then d else d + 1) ∧
        t.getReg .x25 = BitVec.ofNat 64 (if rkL < cnt then rkL else rkL - cnt) ∧
        (¬ rkL < cnt → d + 1 ≤ sCur →
          t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 1024 + 8 * (sCur - (d + 1))) ∧
          (1 ≤ remK → t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 1024 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * b)) ∧
          (2 ≤ remK → t.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 1024 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * (2 * b)))) ∧
        RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x25, .x28, .x31] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
    intro u st0 cyc0 hst0 hcyc0 hstU hupc hu5 hu6 hu7 hu14 hu15 hu25 hu28 hregU hmemU
    have hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 36)) wlCmp := by
      simpa [wlCmp] using CodeAt.sub hcode 36 1 (by decide)
    have hstC := symRun_reloc wlSymCmp wlIndepCmp hsubC u hupc
      (by simp [Result.obligs, wlSymCmp.res, Oblig.all])
    set c1 := wlSymCmp.res.st.toState u _ with hc1
    have hc1_regs : ∀ r, c1.getReg r = u.getReg r := fun r =>
      SymState.regsPreserved (clob := []) (by decide) u _ r (by simp)
    have hc1_mem : ∀ a, c1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil wlMemCmp, hmemU]
    have hult : BitVec.ult (BitVec.ofNat 64 rkL) (BitVec.ofNat 64 cnt) = decide (rkL < cnt) := by
      rw [BitVec.ult_eq_decide, bv_ofNat_toNat_of_lt hrk64, bv_ofNat_toNat_of_lt hcntLt]
    by_cases hlt : rkL < cnt
    · refine ⟨_, _, c1,
        by simp only [hlt, ↓reduceIte]; dsimp only [wlSymCmp.res]; omega,
        hstU.trans hstC,
        by simp only [hlt, ↓reduceIte, hc1, SymState.toState_pc, wlSymCmp.res, E.eval, CmpOp.eval,
             hu25, hu28, hult, decide_true]; exact bv_reloc_off base _ _ _ rfl,
        fun _ => by rw [hc1_regs, hu15],
        by simp only [hlt, ↓reduceIte, hc1_regs, hu14],
        by simp only [hlt, ↓reduceIte, hc1_regs, hu25],
        fun h => absurd hlt h,
        fun r hr => (hc1_regs r).trans (hregU r hr),
        hc1_mem⟩
    · have hc1pc : c1.pc = base + BitVec.ofNat 64 (4 * 37) := by
        simp only [hc1, SymState.toState_pc, wlSymCmp.res, E.eval, CmpOp.eval, hu25, hu28, hult,
          show decide (rkL < cnt) = false from decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubS : CodeAt image (base + BitVec.ofNat 64 (4 * 37)) wlSub := by
        simpa [wlSub] using CodeAt.sub hcode 37 1 (by decide)
      have hstS := symRun_reloc wlSymSub wlIndepSub hsubS c1 hc1pc
        (by simp [Result.obligs, wlSymSub.res, Oblig.all])
      set c2 := wlSymSub.res.st.toState c1 _ with hc2
      have hregS : RegsPreserved [.x25] c1 c2 := SymState.regsPreserved (by decide) c1 _
      have hc2_mem : ∀ a, c2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil wlMemSub, hc1_mem]
      obtain ⟨t, hstN, htpc, ht14, ht25, htPtr, hregT, hmemT⟩ := doNext c2 (rkL - cnt)
        (by simp only [hc2, SymState.toState_pc, wlSymSub.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by rw [hregS .x5 (by decide), hc1_regs, hu5])
        (fun h => by rw [hregS .x6 (by decide), hc1_regs, hu6 h])
        (fun h => by rw [hregS .x7 (by decide), hc1_regs, hu7 h])
        (by rw [hregS .x14 (by decide), hc1_regs, hu14])
        (by simp only [hc2, SymState.toState_getReg, wlSymSub.res, RegFile.get, E.eval, BinOp.eval,
              hc1_regs, hu25, hu28, bv_ofNat_sub (by omega : cnt ≤ rkL) hrk64])
        (fun r hr => (hregS r (by intro hm; simp only [List.mem_singleton] at hm; subst hm; exact hr (by decide))).trans
          ((hc1_regs r).trans (hregU r hr)))
        hc2_mem
      exact ⟨_, _, t,
        by simp only [hlt, ↓reduceIte]; dsimp only [wlSymCmp.res, wlSymSub.res]; omega,
        hstU.trans (hstC.trans (hstS.trans hstN)),
        by simp only [hlt, ↓reduceIte, htpc],
        fun h => absurd h hlt,
        by simp only [hlt, ↓reduceIte, ht14],
        by simp only [hlt, ↓reduceIte, ht25],
        fun _ => htPtr, hregT, hmemT⟩
  -- Helper 3: `[23..35]` (`sel0`/`sel1`/`sel2`) once at `[23]` with `x15 = c'` and `cnt = dpCnt w b remK c' (sCur - d)`
  have doSel : ∀ (u : MachineState) (c' st0 cyc0 : Nat),
      c' ≤ 2 → st0 ≤ 4 → cyc0 ≤ 4 →
      c' = (if d = b then cCur - 1 else cCur) →
      cnt = dpCnt w b remK c' (sCur - d) →
      Steps image s st0 cyc0 u →
      u.pc = base + BitVec.ofNat 64 (4 * 23) →
      u.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 1024 + 8 * (sCur - d)) →
      (1 ≤ remK → u.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 1024 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * b)) →
      (2 ≤ remK → u.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 1024 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * b))) →
      u.getReg .x13 = BitVec.ofNat 64 remK →
      u.getReg .x14 = BitVec.ofNat 64 d →
      u.getReg .x15 = BitVec.ofNat 64 c' →
      u.getReg .x16 = BitVec.ofNat 64 (remK * (remK - 1) / 2) →
      u.getReg .x25 = BitVec.ofNat 64 rkL →
      RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x25, .x28, .x31] s u →
      (∀ a, u.getMem a = s.getMem a) →
      ∃ st cyc : Nat, ∃ t : MachineState,
        (if rkL < cnt then st ≤ 13 ∧ cyc ≤ 18 else st ≤ 19 ∧ cyc ≤ 24) ∧
        Steps image s st cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * (if rkL < cnt then 43 else 19)) ∧
        (rkL < cnt → t.getReg .x15 = BitVec.ofNat 64 (if d = b then cCur - 1 else cCur)) ∧
        t.getReg .x14 = BitVec.ofNat 64 (if rkL < cnt then d else d + 1) ∧
        t.getReg .x25 = BitVec.ofNat 64 (if rkL < cnt then rkL else rkL - cnt) ∧
        (¬ rkL < cnt → d + 1 ≤ sCur →
          t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 1024 + 8 * (sCur - (d + 1))) ∧
          (1 ≤ remK → t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 1024 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * b)) ∧
          (2 ≤ remK → t.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 1024 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * (2 * b)))) ∧
        RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x25, .x28, .x31] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
    intro u c' st0 cyc0 hc' hst0 hcyc0 hc'Eq hcntEq hstU hupc hu5 hu6 hu7 hu13 hu14 hu15 hu16 hu25 hregU hmemU
    have hsubS0 : CodeAt image (base + BitVec.ofNat 64 (4 * 23)) wlSel0 := by
      simpa [wlSel0] using CodeAt.sub hcode 23 1 (by decide)
    have hstS0 := symRun_reloc wlSymSel0 wlIndepSel0 hsubS0 u hupc
      (by simp [Result.obligs, wlSymSel0.res, Oblig.all])
    set p0 := wlSymSel0.res.st.toState u _ with hp0
    have hp0_regs : ∀ r, p0.getReg r = u.getReg r := fun r =>
      SymState.regsPreserved (clob := []) (by decide) u _ r (by simp)
    have hp0_mem : ∀ a, p0.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil wlMemSel0, hmemU]
    rcases (by omega : c' = 0 ∨ c' = 1 ∨ c' = 2) with rfl | rfl | rfl
    · -- `c' = 0`: `[24..25]` `ld x28, 0(x5); j [36]`
      have hp0pc : p0.pc = base + BitVec.ofNat 64 (4 * 24) := by
        simp only [hp0, SymState.toState_pc, wlSymSel0.res, E.eval, CmpOp.eval, hu15,
          show BitVec.ofNat 64 0 = 0#64 from rfl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubL0 : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) wlLd0 := by
        simpa [wlLd0] using CodeAt.sub hcode 24 2 (by decide)
      have hstL0 := symRun_reloc wlSymLd0 wlIndepLd0 hsubL0 p0 hp0pc (by
        simp only [Result.obligs, wlSymLd0.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, hp0_regs, hu5,
          BitVec.add_zero]
        exact dp0_valid0 htbl8 htblHi (by omega) (by omega))
      set p1 := wlSymLd0.res.st.toState p0 _ with hp1
      have hregL0 : RegsPreserved [.x28] p0 p1 := SymState.regsPreserved (by decide) p0 _
      have hp1_mem : ∀ a, p1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil wlMemLd0, hp0_mem]
      exact doCmp p1 _ _ (by dsimp only [wlSymSel0.res, wlSymLd0.res]; omega)
        (by dsimp only [wlSymSel0.res, wlSymLd0.res]; omega)
        (hstU.trans (hstS0.trans hstL0))
        (by simp only [hp1, SymState.toState_pc, wlSymLd0.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by rw [hregL0 .x5 (by decide), hp0_regs, hu5])
        (fun h => by rw [hregL0 .x6 (by decide), hp0_regs, hu6 h])
        (fun h => by rw [hregL0 .x7 (by decide), hp0_regs, hu7 h])
        (by rw [hregL0 .x14 (by decide), hp0_regs, hu14])
        (by rw [hregL0 .x15 (by decide), hp0_regs, hu15, ← hc'Eq])
        (by rw [hregL0 .x25 (by decide), hp0_regs, hu25])
        (by simp only [hp1, SymState.toState_getReg, wlSymLd0.res, RegFile.get, E.eval, Addr.eval,
              hp0_regs, hu5, BitVec.add_zero, hp0_mem, hcntEq]
            exact (hdp remK (by omega)).2 (sCur - d) (by omega))
        (fun r hr => (hregL0 r (by intro hm; simp only [List.mem_singleton] at hm; subst hm; exact hr (by decide))).trans
          ((hp0_regs r).trans (hregU r hr)))
        hp1_mem
    · -- `c' = 1`: `[26..28]` -> `[29]` -> (if `k=0` then `0` else `k * DP0[k-1][s-d-b]`)
      have hp0pc : p0.pc = base + BitVec.ofNat 64 (4 * 26) := by
        simp only [hp0, SymState.toState_pc, wlSymSel0.res, E.eval, CmpOp.eval, hu15]
        have hne : (BitVec.ofNat 64 1 != 0#64) = true := by decide
        rw [hne]; exact bv_reloc_off base _ _ _ rfl
      have hsubS1 : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) wlSel1 := by
        simpa [wlSel1] using CodeAt.sub hcode 26 3 (by decide)
      have hstS1 := symRun_reloc wlSymSel1 wlIndepSel1 hsubS1 p0 hp0pc
        (by simp [Result.obligs, wlSymSel1.res, Oblig.all])
      set p1 := wlSymSel1.res.st.toState p0 _ with hp1
      have hregS1 : RegsPreserved [.x28, .x31] p0 p1 := SymState.regsPreserved (by decide) p0 _
      have hp1_mem : ∀ a, p1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil wlMemSel1, hp0_mem]
      have hp1pc : p1.pc = base + BitVec.ofNat 64 (4 * 29) := by
        simp only [hp1, SymState.toState_pc, wlSymSel1.res, E.eval, CmpOp.eval, hp0_regs, hu15]
        simp only [show (BitVec.ofNat 64 1 != 1#64) = false from by decide, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubK0 : CodeAt image (base + BitVec.ofNat 64 (4 * 29)) wlChkK0 := by
        simpa [wlChkK0] using CodeAt.sub hcode 29 1 (by decide)
      have hstK0 := symRun_reloc wlSymChkK0 wlIndepChkK0 hsubK0 p1 hp1pc
        (by simp [Result.obligs, wlSymChkK0.res, Oblig.all])
      set p2 := wlSymChkK0.res.st.toState p1 _ with hp2
      have hp2_regs : ∀ r, p2.getReg r = p1.getReg r := fun r =>
        SymState.regsPreserved (clob := []) (by decide) p1 _ r (by simp)
      have hp2_mem : ∀ a, p2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil wlMemChkK0, hp1_mem]
      have hregSU2 : RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x25, .x28, .x31] s p2 :=
        fun r hr => (hp2_regs r).trans ((hregS1 r (by intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> exact hr (by decide))).trans ((hp0_regs r).trans (hregU r hr)))
      by_cases hk0 : remK = 0
      · have hcnt0 : cnt = 0 := by rw [hcntEq, hk0]; simp [dpCnt]
        exact doCmp p2 _ _ (by dsimp only [wlSymSel0.res, wlSymSel1.res, wlSymChkK0.res]; omega)
          (by dsimp only [wlSymSel0.res, wlSymSel1.res, wlSymChkK0.res]; omega)
          (hstU.trans (hstS0.trans (hstS1.trans hstK0)))
          (by simp only [hp2, SymState.toState_pc, wlSymChkK0.res, E.eval, CmpOp.eval,
                hregS1 .x13 (by decide), hp0_regs, hu13, hk0,
                show BitVec.ofNat 64 0 = 0#64 from rfl, beq_self_eq_true, ↓reduceIte]
              exact bv_reloc_off base _ _ _ rfl)
          (by rw [hp2_regs, hregS1 .x5 (by decide), hp0_regs, hu5])
          (fun h => by omega)
          (fun h => by omega)
          (by rw [hp2_regs, hregS1 .x14 (by decide), hp0_regs, hu14])
          (by rw [hp2_regs, hregS1 .x15 (by decide), hp0_regs, hu15, ← hc'Eq])
          (by rw [hp2_regs, hregS1 .x25 (by decide), hp0_regs, hu25])
          (by rw [hp2_regs, hcnt0]; simp only [hp1, SymState.toState_getReg, wlSymSel1.res, RegFile.get, E.eval])
          hregSU2 hp2_mem
      · have hk1 : 1 ≤ remK := by omega
        have hneK : (BitVec.ofNat 64 remK == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact hk0 this
        have hp2pc : p2.pc = base + BitVec.ofNat 64 (4 * 30) := by
          simp only [hp2, SymState.toState_pc, wlSymChkK0.res, E.eval, CmpOp.eval,
            hregS1 .x13 (by decide), hp0_regs, hu13, hneK, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubL1 : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) wlLd1 := by
          simpa [wlLd1] using CodeAt.sub hcode 30 3 (by decide)
        have hstL1 := symRun_reloc wlSymLd1 wlIndepLd1 hsubL1 p2 hp2pc (by
          simp only [Result.obligs, wlSymLd1.res, Oblig.all, Oblig.holds, E.eval, Addr.eval,
            hp2_regs, hregS1 .x6 (by decide), hp0_regs, hu6 hk1, BitVec.add_zero]
          exact dp0_valid htbl8 htblHi (by omega : remK - 1 ≤ 11) (by omega : sCur - d ≤ 540) (by omega : w - 2 ≤ 128))
        set p3 := wlSymLd1.res.st.toState p2 _ with hp3
        have hregL1 : RegsPreserved [.x28] p2 p3 := SymState.regsPreserved (by decide) p2 _
        have hp3_mem : ∀ a, p3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil wlMemLd1, hp2_mem]
        exact doCmp p3 _ _ (by dsimp only [wlSymSel0.res, wlSymSel1.res, wlSymChkK0.res, wlSymLd1.res]; omega)
          (by dsimp only [wlSymSel0.res, wlSymSel1.res, wlSymChkK0.res, wlSymLd1.res]; omega)
          (hstU.trans (hstS0.trans (hstS1.trans (hstK0.trans hstL1))))
          (by simp only [hp3, SymState.toState_pc, wlSymLd1.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
          (by rw [hregL1 .x5 (by decide), hp2_regs, hregS1 .x5 (by decide), hp0_regs, hu5])
          (fun h => by rw [hregL1 .x6 (by decide), hp2_regs, hregS1 .x6 (by decide), hp0_regs, hu6 h])
          (fun h => by rw [hregL1 .x7 (by decide), hp2_regs, hregS1 .x7 (by decide), hp0_regs, hu7 h])
          (by rw [hregL1 .x14 (by decide), hp2_regs, hregS1 .x14 (by decide), hp0_regs, hu14])
          (by rw [hregL1 .x15 (by decide), hp2_regs, hregS1 .x15 (by decide), hp0_regs, hu15, ← hc'Eq])
          (by rw [hregL1 .x25 (by decide), hp2_regs, hregS1 .x25 (by decide), hp0_regs, hu25])
          (by simp only [hp3, SymState.toState_getReg, wlSymLd1.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
                hp2_regs, hregS1 .x6 (by decide), hregS1 .x13 (by decide), hp0_regs, hu6 hk1, hu13,
                BitVec.add_zero, hp2_mem, hcntEq]
              exact dpCnt_1_read hdp hw2 (by omega) hk1 (by omega) (by omega))
          (fun r hr => (hregL1 r (by intro hm; simp only [List.mem_singleton] at hm; subst hm; exact hr (by decide))).trans (hregSU2 r hr))
          hp3_mem
    · -- `c' = 2`: `[26..28]` -> `[33]` -> (if `k<2` then `0` else `k*(k-1)/2 * DP0[k-2][s-d-2b]`)
      have hp0pc : p0.pc = base + BitVec.ofNat 64 (4 * 26) := by
        simp only [hp0, SymState.toState_pc, wlSymSel0.res, E.eval, CmpOp.eval, hu15]
        have hne : (BitVec.ofNat 64 2 != 0#64) = true := by decide
        rw [hne]; exact bv_reloc_off base _ _ _ rfl
      have hsubS1 : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) wlSel1 := by
        simpa [wlSel1] using CodeAt.sub hcode 26 3 (by decide)
      have hstS1 := symRun_reloc wlSymSel1 wlIndepSel1 hsubS1 p0 hp0pc
        (by simp [Result.obligs, wlSymSel1.res, Oblig.all])
      set p1 := wlSymSel1.res.st.toState p0 _ with hp1
      have hregS1 : RegsPreserved [.x28, .x31] p0 p1 := SymState.regsPreserved (by decide) p0 _
      have hp1_mem : ∀ a, p1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil wlMemSel1, hp0_mem]
      have hp1pc : p1.pc = base + BitVec.ofNat 64 (4 * 33) := by
        simp only [hp1, SymState.toState_pc, wlSymSel1.res, E.eval, CmpOp.eval, hp0_regs, hu15]
        simp only [show (BitVec.ofNat 64 2 != 1#64) = true from by decide, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubK2 : CodeAt image (base + BitVec.ofNat 64 (4 * 33)) wlChkK2 := by
        simpa [wlChkK2] using CodeAt.sub hcode 33 1 (by decide)
      have hstK2 := symRun_reloc wlSymChkK2 wlIndepChkK2 hsubK2 p1 hp1pc
        (by simp [Result.obligs, wlSymChkK2.res, Oblig.all])
      set p2 := wlSymChkK2.res.st.toState p1 _ with hp2
      have hp2_regs : ∀ r, p2.getReg r = p1.getReg r := fun r =>
        SymState.regsPreserved (clob := []) (by decide) p1 _ r (by simp)
      have hp2_mem : ∀ a, p2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil wlMemChkK2, hp1_mem]
      have hregSU2 : RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x25, .x28, .x31] s p2 :=
        fun r hr => (hp2_regs r).trans ((hregS1 r (by intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> exact hr (by decide))).trans ((hp0_regs r).trans (hregU r hr)))
      by_cases hklt2 : remK < 2
      · have hch0 : remK * (remK - 1) / 2 = 0 := by rcases (by omega : remK = 0 ∨ remK = 1) with rfl | rfl <;> decide
        have hcnt0 : cnt = 0 := by
          rw [hcntEq, dpCnt_two_eq_mul_zero w b (by omega) remK (sCur - d), hch0]; simp
        exact doCmp p2 _ _ (by dsimp only [wlSymSel0.res, wlSymSel1.res, wlSymChkK2.res]; omega)
          (by dsimp only [wlSymSel0.res, wlSymSel1.res, wlSymChkK2.res]; omega)
          (hstU.trans (hstS0.trans (hstS1.trans hstK2)))
          (by simp only [hp2, SymState.toState_pc, wlSymChkK2.res, E.eval, CmpOp.eval,
                hregS1 .x16 (by decide), hp0_regs, hu16, hch0,
                show BitVec.ofNat 64 0 = 0#64 from rfl, beq_self_eq_true, ↓reduceIte]
              exact bv_reloc_off base _ _ _ rfl)
          (by rw [hp2_regs, hregS1 .x5 (by decide), hp0_regs, hu5])
          (fun h => by rw [hp2_regs, hregS1 .x6 (by decide), hp0_regs, hu6 h])
          (fun h => by omega)
          (by rw [hp2_regs, hregS1 .x14 (by decide), hp0_regs, hu14])
          (by rw [hp2_regs, hregS1 .x15 (by decide), hp0_regs, hu15, ← hc'Eq])
          (by rw [hp2_regs, hregS1 .x25 (by decide), hp0_regs, hu25])
          (by rw [hp2_regs, hcnt0]; simp only [hp1, SymState.toState_getReg, wlSymSel1.res, RegFile.get, E.eval])
          hregSU2 hp2_mem
      · have hk2 : 2 ≤ remK := by omega
        have hchPos : 0 < remK * (remK - 1) / 2 := by
          have : 2 * 1 ≤ remK * (remK - 1) := Nat.mul_le_mul hk2 (by omega)
          omega
        have hchLt : remK * (remK - 1) / 2 < 2 ^ 64 := by
          have : remK * (remK - 1) ≤ 11 * 11 := Nat.mul_le_mul (by omega) (by omega)
          omega
        have hneCh : (BitVec.ofNat 64 (remK * (remK - 1) / 2) == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt hchLt, show (0#64 : Word).toNat = 0 from rfl] at this; omega
        have hp2pc : p2.pc = base + BitVec.ofNat 64 (4 * 34) := by
          simp only [hp2, SymState.toState_pc, wlSymChkK2.res, E.eval, CmpOp.eval,
            hregS1 .x16 (by decide), hp0_regs, hu16, hneCh, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubL2 : CodeAt image (base + BitVec.ofNat 64 (4 * 34)) wlLd2 := by
          simpa [wlLd2] using CodeAt.sub hcode 34 2 (by decide)
        have hstL2 := symRun_reloc wlSymLd2 wlIndepLd2 hsubL2 p2 hp2pc (by
          simp only [Result.obligs, wlSymLd2.res, Oblig.all, Oblig.holds, E.eval, Addr.eval,
            hp2_regs, hregS1 .x7 (by decide), hp0_regs, hu7 hk2, BitVec.add_zero]
          exact dp0_valid htbl8 htblHi (by omega : remK - 2 ≤ 11) (by omega : sCur - d ≤ 540) (by omega : 2 * (w - 2) ≤ 128))
        set p3 := wlSymLd2.res.st.toState p2 _ with hp3
        have hregL2 : RegsPreserved [.x28] p2 p3 := SymState.regsPreserved (by decide) p2 _
        have hp3_mem : ∀ a, p3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil wlMemLd2, hp2_mem]
        exact doCmp p3 _ _ (by dsimp only [wlSymSel0.res, wlSymSel1.res, wlSymChkK2.res, wlSymLd2.res]; omega)
          (by dsimp only [wlSymSel0.res, wlSymSel1.res, wlSymChkK2.res, wlSymLd2.res]; omega)
          (hstU.trans (hstS0.trans (hstS1.trans (hstK2.trans hstL2))))
          (by simp only [hp3, SymState.toState_pc, wlSymLd2.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
          (by rw [hregL2 .x5 (by decide), hp2_regs, hregS1 .x5 (by decide), hp0_regs, hu5])
          (fun h => by rw [hregL2 .x6 (by decide), hp2_regs, hregS1 .x6 (by decide), hp0_regs, hu6 h])
          (fun h => by rw [hregL2 .x7 (by decide), hp2_regs, hregS1 .x7 (by decide), hp0_regs, hu7 h])
          (by rw [hregL2 .x14 (by decide), hp2_regs, hregS1 .x14 (by decide), hp0_regs, hu14])
          (by rw [hregL2 .x15 (by decide), hp2_regs, hregS1 .x15 (by decide), hp0_regs, hu15, ← hc'Eq])
          (by rw [hregL2 .x25 (by decide), hp2_regs, hregS1 .x25 (by decide), hp0_regs, hu25])
          (by simp only [hp3, SymState.toState_getReg, wlSymLd2.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
                hp2_regs, hregS1 .x7 (by decide), hregS1 .x16 (by decide), hp0_regs, hu7 hk2, hu16,
                BitVec.add_zero, hp2_mem, hcntEq]
              exact dpCnt_2_read hdp hw2 hw hk2 (by omega) (by omega))
          (fun r hr => (hregL2 r (by intro hm; simp only [List.mem_singleton] at hm; subst hm; exact hr (by decide))).trans (hregSU2 r hr))
          hp3_mem
  -- Entry `[19..20]`: `x15 = cCur; bne d, b -> [23]`
  have hsubI0 : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) wlInner0 := by
    simpa [wlInner0] using CodeAt.sub hcode 19 2 (by decide)
  have hstI0 := symRun_reloc wlSymInner0 wlIndepInner0 hsubI0 s hpc
    (by simp [Result.obligs, wlSymInner0.res, Oblig.all])
  set u0 := wlSymInner0.res.st.toState s _ with hu0
  have hregI0 : RegsPreserved [.x15] s u0 := SymState.regsPreserved (by decide) s _
  have hu0_mem : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil wlMemInner0 s _
  have hu0_x15 : u0.getReg .x15 = BitVec.ofNat 64 cCur := by
    simp only [hu0, SymState.toState_getReg, wlSymInner0.res, RegFile.get, E.eval, BinOp.eval, hx11, BitVec.add_zero]
  by_cases hdb : d = b
  · have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 21) := by
      simp only [hu0, SymState.toState_pc, wlSymInner0.res, E.eval, CmpOp.eval, hx14, hx22, b, hdb,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hsubB0 : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) wlBeq0 := by
      simpa [wlBeq0] using CodeAt.sub hcode 21 1 (by decide)
    have hstB0 := symRun_reloc wlSymBeq0 wlIndepBeq0 hsubB0 u0 hu0pc
      (by simp [Result.obligs, wlSymBeq0.res, Oblig.all])
    set u1 := wlSymBeq0.res.st.toState u0 _ with hu1
    have hu1_regs : ∀ r, u1.getReg r = u0.getReg r := fun r =>
      SymState.regsPreserved (clob := []) (by decide) u0 _ r (by simp)
    have hu1_mem : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil wlMemBeq0, hu0_mem]
    by_cases hc0 : cCur = 0
    · have hcnt0 : cnt = 0 := by simp [cnt, hdb, hc0]
      have hnotLt : ¬ rkL < cnt := by omega
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 38) := by
        simp only [hu1, SymState.toState_pc, wlSymBeq0.res, E.eval, CmpOp.eval,
          hregI0 .x11 (by decide), hx11, hc0, show BitVec.ofNat 64 0 = 0#64 from rfl,
          beq_self_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      obtain ⟨t, hstN, htpc, ht14, ht25, htPtr, hregT, hmemT⟩ := doNext u1 rkL hu1pc
        (by rw [hu1_regs, hregI0 .x5 (by decide), hx5])
        (fun h => by rw [hu1_regs, hregI0 .x6 (by decide), hx6 h])
        (fun h => by rw [hu1_regs, hregI0 .x7 (by decide), hx7 h])
        (by rw [hu1_regs, hregI0 .x14 (by decide), hx14])
        (by rw [hu1_regs, hregI0 .x25 (by decide), hx25])
        (fun r hr => (hu1_regs r).trans (hregI0 r (by intro hm; simp only [List.mem_singleton] at hm; subst hm; exact hr (by decide))))
        hu1_mem
      exact ⟨_, _, t,
        by simp only [hnotLt, ↓reduceIte]; dsimp only [wlSymInner0.res, wlSymBeq0.res]; omega,
        hstI0.trans (hstB0.trans hstN),
        by simp only [hnotLt, ↓reduceIte, htpc],
        fun h => absurd h hnotLt,
        by simp only [hnotLt, ↓reduceIte, ht14],
        by rw [if_neg hnotLt, hcnt0, Nat.sub_zero, ht25],
        fun _ => htPtr, hregT, hmemT⟩
    · have hne0 : (BitVec.ofNat 64 cCur == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact hc0 this
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 22) := by
        simp only [hu1, SymState.toState_pc, wlSymBeq0.res, E.eval, CmpOp.eval,
          hregI0 .x11 (by decide), hx11, hne0, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubDec : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) wlDecC := by
        simpa [wlDecC] using CodeAt.sub hcode 22 1 (by decide)
      have hstDec := symRun_reloc wlSymDecC wlIndepDecC hsubDec u1 hu1pc
        (by simp [Result.obligs, wlSymDecC.res, Oblig.all])
      set u2 := wlSymDecC.res.st.toState u1 _ with hu2
      have hregDec : RegsPreserved [.x15] u1 u2 := SymState.regsPreserved (by decide) u1 _
      have hu2_mem : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil wlMemDecC, hu1_mem]
      have hsub1 : BitVec.ofNat 64 cCur + 18446744073709551615#64 = BitVec.ofNat 64 (cCur - 1) := by
        rcases (by omega : cCur = 1 ∨ cCur = 2) with rfl | rfl <;> decide
      exact doSel u2 (cCur - 1) _ _ (by omega)
        (by dsimp only [wlSymInner0.res, wlSymBeq0.res, wlSymDecC.res]; omega)
        (by dsimp only [wlSymInner0.res, wlSymBeq0.res, wlSymDecC.res]; omega)
        (by rw [if_pos hdb]) (by dsimp only [cnt]; rw [if_pos hdb, if_neg hc0])
        (hstI0.trans (hstB0.trans hstDec))
        (by simp only [hu2, SymState.toState_pc, wlSymDecC.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by rw [hregDec .x5 (by decide), hu1_regs, hregI0 .x5 (by decide), hx5])
        (fun h => by rw [hregDec .x6 (by decide), hu1_regs, hregI0 .x6 (by decide), hx6 h])
        (fun h => by rw [hregDec .x7 (by decide), hu1_regs, hregI0 .x7 (by decide), hx7 h])
        (by rw [hregDec .x13 (by decide), hu1_regs, hregI0 .x13 (by decide), hx13])
        (by rw [hregDec .x14 (by decide), hu1_regs, hregI0 .x14 (by decide), hx14])
        (by simp only [hu2, SymState.toState_getReg, wlSymDecC.res, RegFile.get, E.eval, BinOp.eval,
              hu1_regs, hregI0 .x11 (by decide), hx11, hsub1])
        (by rw [hregDec .x16 (by decide), hu1_regs, hregI0 .x16 (by decide), hx16])
        (by rw [hregDec .x25 (by decide), hu1_regs, hregI0 .x25 (by decide), hx25])
        (fun r hr => (hregDec r (by intro hm; simp only [List.mem_singleton] at hm; subst hm; exact hr (by decide))).trans
          ((hu1_regs r).trans (hregI0 r (by intro hm; simp only [List.mem_singleton] at hm; subst hm; exact hr (by decide)))))
        hu2_mem
  · have hneB : (BitVec.ofNat 64 d != BitVec.ofNat 64 b) = true := by
      rw [bne_iff_ne]; intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact hdb this
    have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 23) := by
      simp only [hu0, SymState.toState_pc, wlSymInner0.res, E.eval, CmpOp.eval, hx14, hx22, b, hneB, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    exact doSel u0 cCur _ _ hc (by dsimp only [wlSymInner0.res]; omega) (by dsimp only [wlSymInner0.res]; omega)
      (by rw [if_neg hdb]) (by dsimp only [cnt]; rw [if_neg hdb]) hstI0 hu0pc
      (by rw [hregI0 .x5 (by decide), hx5])
      (fun h => by rw [hregI0 .x6 (by decide), hx6 h])
      (fun h => by rw [hregI0 .x7 (by decide), hx7 h])
      (by rw [hregI0 .x13 (by decide), hx13])
      (by rw [hregI0 .x14 (by decide), hx14])
      hu0_x15
      (by rw [hregI0 .x16 (by decide), hx16])
      (by rw [hregI0 .x25 (by decide), hx25])
      (hregI0.mono (by decide)) hu0_mem

/-! ### Inner `d`-Loop (`[19..42] → [43]`) -/

private theorem wl_d_loop {image : Image} {base tblBase : Word}
    (hcode : CodeAt image base CODE_wots_unrank_left_c2)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {nh w V remK cCur sCur : Nat}
    (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 65) (hV : V ≤ 540)
    (hremK : remK < nh) (hc : cCur ≤ 2) (hsV : sCur ≤ V) :
    ∀ rem d rkL, d + rem = w → rkL < dpExactSeg w (w - 2) remK cCur sCur d w →
      ∀ s : MachineState, Dp0InMem s tblBase nh w V →
      s.pc = base + BitVec.ofNat 64 (4 * 19) →
      s.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 1024 + 8 * (sCur - d)) →
      (1 ≤ remK → s.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 1024 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (w - 2))) →
      (2 ≤ remK → s.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 1024 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * (w - 2)))) →
      s.getReg .x11 = BitVec.ofNat 64 cCur →
      s.getReg .x13 = BitVec.ofNat 64 remK →
      s.getReg .x14 = BitVec.ofNat 64 d →
      s.getReg .x16 = BitVec.ofNat 64 (remK * (remK - 1) / 2) →
      s.getReg .x22 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x25 = BitVec.ofNat 64 rkL →
      let res := unrankExactFind w (w - 2) remK cCur sCur rkL d
      ∃ st cyc : Nat, ∃ t : MachineState,
        d ≤ res.1 ∧ res.1 ≤ sCur ∧ res.1 < w ∧
        st ≤ 19 * (res.1 - d) + 13 ∧ cyc ≤ 24 * (res.1 - d) + 18 ∧
        Steps image s st cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 43) ∧
        t.getReg .x14 = BitVec.ofNat 64 res.1 ∧
        t.getReg .x15 = BitVec.ofNat 64 (if res.1 = w - 2 then cCur - 1 else cCur) ∧
        t.getReg .x25 = BitVec.ofNat 64 res.2 ∧
        res.2 < dpCnt w (w - 2) remK (if res.1 = w - 2 then cCur - 1 else cCur) (sCur - res.1) ∧
        (res.1 = w - 2 → 1 ≤ cCur) ∧
        RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x25, .x28, .x31] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro rem
  induction rem with
  | zero =>
    intro d rkL hdw hrk; unfold dpExactSeg at hrk; simp [show d = w by omega] at hrk
  | succ rem ih =>
    intro d rkL hdw hrk s hdp hpc hx5 hx6 hx7 hx11 hx13 hx14 hx16 hx22 hx25
    have hds : d ≤ sCur := by
      by_contra hlt; have hz := dpExactSeg_zero_above' w (w - 2) remK cCur sCur d w (by omega); omega
    have hrk64 : rkL < 2 ^ 64 := by
      have hsegLe : dpExactSeg w (w - 2) remK cCur sCur d w ≤ dpCnt w (w - 2) (remK + 1) cCur sCur := by
        rw [← dpExactSeg_full']; unfold dpExactSeg
        exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico (Nat.zero_le d) le_rfl)
      have hlt64 : dpCnt w (w - 2) (remK + 1) cCur sCur < 2 ^ 64 := dpCnt_lt_2p64 hw2 hw (by omega : remK + 1 ≤ 11) hc
      omega
    rw [dpExactSeg_succ' w (w - 2) remK cCur sCur d w (by omega), if_pos hds] at hrk
    set cnt := if d = w - 2 then (if cCur = 0 then 0 else dpCnt w (w - 2) remK (cCur - 1) (sCur - d))
               else dpCnt w (w - 2) remK cCur (sCur - d)
    obtain ⟨st1, cyc1, u, hbd1, hst1, hupc, hu15, hu14, hu25, huPtr, hreg1, hmem1⟩ :=
      wl_d_step hcode htbl8 htblHi hnh hw2 hw hV hremK hc hsV (by omega) hds hrk64
        s hdp hpc hx5 hx6 hx7 hx11 hx13 hx14 hx16 hx22 hx25
    by_cases hlt : rkL < cnt
    · change (if rkL < cnt then _ else _) at hbd1
      change _ = base + BitVec.ofNat 64 (4 * (if rkL < cnt then 43 else 19)) at hupc
      change _ = BitVec.ofNat 64 (if rkL < cnt then d else d + 1) at hu14
      change _ = BitVec.ofNat 64 (if rkL < cnt then rkL else rkL - cnt) at hu25
      rw [if_pos hlt] at hbd1 hupc hu14 hu25
      have hres : unrankExactFind w (w - 2) remK cCur sCur rkL d = (d, rkL) := by
        rw [unrankExactFind, if_pos (by omega), if_pos hds, if_pos hlt]
      have hbdC : d = w - 2 → 1 ≤ cCur := by
        intro hdb; by_contra h0; have : cCur = 0 := by omega
        dsimp only [cnt] at hlt; rw [if_pos hdb, if_pos this] at hlt; omega
      have hrkNext : rkL < dpCnt w (w - 2) remK (if d = w - 2 then cCur - 1 else cCur) (sCur - d) := by
        by_cases hdb : d = w - 2
        · have hc1 := hbdC hdb; rw [if_pos hdb]
          dsimp only [cnt] at hlt; rw [if_pos hdb, if_neg (by omega)] at hlt; exact hlt
        · rw [if_neg hdb]; dsimp only [cnt] at hlt; rw [if_neg hdb] at hlt; exact hlt
      exact ⟨st1, cyc1, u, by rw [hres], by rw [hres]; exact hds, by rw [hres]; omega,
        by rw [hres]; omega, by rw [hres]; omega, hst1, hupc,
        by rw [hres]; exact hu14, by rw [hres]; exact hu15 hlt, by rw [hres]; exact hu25,
        by rw [hres]; exact hrkNext, by rw [hres]; exact hbdC, hreg1, hmem1⟩
    · change (if rkL < cnt then _ else _) at hbd1
      change _ = base + BitVec.ofNat 64 (4 * (if rkL < cnt then 43 else 19)) at hupc
      change _ = BitVec.ofNat 64 (if rkL < cnt then d else d + 1) at hu14
      change _ = BitVec.ofNat 64 (if rkL < cnt then rkL else rkL - cnt) at hu25
      rw [if_neg hlt] at hbd1 hupc hu14 hu25
      have hrkRem : rkL - cnt < dpExactSeg w (w - 2) remK cCur sCur (d + 1) w := by omega
      have hd1s : d + 1 ≤ sCur := by
        by_contra hlt2; have hz := dpExactSeg_zero_above' w (w - 2) remK cCur sCur (d + 1) w (by omega); omega
      obtain ⟨hu5, hu6, hu7⟩ := huPtr hlt hd1s
      have hres : unrankExactFind w (w - 2) remK cCur sCur rkL d =
          unrankExactFind w (w - 2) remK cCur sCur (rkL - cnt) (d + 1) := by
        rw [unrankExactFind, if_pos (by omega), if_pos hds, if_neg hlt]
      obtain ⟨st2, cyc2, t, hdLo, hdHi, hdW, hst2Le, hcyc2Le, hst2, htpc, ht14, ht15, ht25,
              hrk2, hbd2, hreg2, hmem2⟩ :=
        ih (d + 1) (rkL - cnt) (by omega) hrkRem u
          (fun k hk => ⟨fun j hj => (hmem1 _).trans ((hdp k hk).1 j hj),
                        fun sv hsv => (hmem1 _).trans ((hdp k hk).2 sv hsv)⟩)
          hupc hu5 hu6 hu7
          (by rw [hreg1 .x11 (by decide), hx11])
          (by rw [hreg1 .x13 (by decide), hx13])
          hu14
          (by rw [hreg1 .x16 (by decide), hx16])
          (by rw [hreg1 .x22 (by decide), hx22])
          hu25
      refine ⟨st1 + st2, cyc1 + cyc2, t, ?_, ?_, ?_, ?_, ?_, hst1.trans hst2, htpc, ?_, ?_, ?_, ?_, ?_,
        hreg1.trans hreg2 (fun _ h => h) (fun _ h => h), fun a => (hmem2 a).trans (hmem1 a)⟩
      all_goals rw [hres]
      · omega
      · exact hdHi
      · exact hdW
      · omega
      · omega
      · exact ht14
      · exact ht15
      · exact ht25
      · exact hrk2
      · exact hbd2

/-! ### Outer Digit Loop (`[6..49] → [50]`) -/

private theorem wl_outer_loop {image : Image} {base tblBase : Word}
    (hcode : CodeAt image base CODE_wots_unrank_left_c2)
    (htbl8 : tblBase.toNat % 8 = 0) (htblLo : 0x1320 ≤ tblBase.toNat) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {nh w V : Nat} (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 65) (hV : V ≤ 540) :
    ∀ rem j cCur sCur rkL, j + (rem + 1) = nh → cCur ≤ 2 → sCur ≤ V →
      rkL < dpCnt w (w - 2) (rem + 1) cCur sCur →
      ∀ s : MachineState, Dp0InMem s tblBase nh w V →
      s.pc = base + BitVec.ofNat 64 (4 * 6) →
      s.getReg .x10 = BitVec.ofNat 64 sCur →
      s.getReg .x11 = BitVec.ofNat 64 cCur →
      s.getReg .x12 = BitVec.ofNat 64 j →
      s.getReg .x17 = BitVec.ofNat 64 (8192 + 8 * (w - 2)) →
      s.getReg .x19 = tblBase →
      s.getReg .x20 = BitVec.ofNat 64 nh →
      s.getReg .x22 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x25 = BitVec.ofNat 64 rkL →
      s.getReg .x27 = ADDR_WOTS_DIGS →
      ∃ st cyc : Nat, ∃ t : MachineState,
        st ≤ 19 * sCur + 34 * (rem + 1) ∧ cyc ≤ 24 * sCur + 44 * (rem + 1) ∧
        Steps image s st cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 50) ∧
        (∀ i < rem + 1, t.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (j + i))) =
          BitVec.ofNat 64 ((unrankExact w (w - 2) (rem + 1) cCur sCur rkL).getD i 0)) ∧
        RegsPreserved wotsLeftClob s t ∧
        MemEqOutside [(0x1260 + 8 * j, 0x1260 + 8 * nh)] s t := by
  intro rem
  induction rem with
  | zero =>
    intro j cCur sCur rkL hjn hc hsV hrk s hdp hpc hx10 hx11 hx12 hx17 hx19 hx20 hx22 hx25 hx27
    have hremK : nh - j - 1 = 0 := by omega
    -- `[6..18]` outer setup
    have hsubO : CodeAt image (base + BitVec.ofNat 64 (4 * 6)) wlOuter := by
      simpa [wlOuter] using CodeAt.sub hcode 6 13 (by decide)
    have hstO := symRun_reloc wlSymOuter wlIndepOuter hsubO s hpc
      (by simp [Result.obligs, wlSymOuter.res, Oblig.all])
    set u1 := wlSymOuter.res.st.toState s _ with hu1
    have hregO : RegsPreserved [.x5, .x6, .x7, .x13, .x14, .x16] s u1 := SymState.regsPreserved (by decide) s _
    have hmemO : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil wlMemOuter s _
    have hk_eq : BitVec.ofNat 64 nh - BitVec.ofNat 64 j + 18446744073709551615#64 = BitVec.ofNat 64 0 := by
      rw [bv_ofNat_sub (by omega) (by omega), show nh - j = 1 by omega]; decide
    have hs_shl := bv_shl3 sCur (by omega)
    have hu1_x5 : u1.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * 0 + 1024 + 8 * (sCur - 0)) := by
      simp only [hu1, SymState.toState_getReg, wlSymOuter.res, RegFile.get, E.eval, BinOp.eval,
        hx10, hx12, hx19, hx20, hk_eq, hs_shl]
      rw [show (BitVec.ofNat 64 0 <<< ((13#64 : Word).toNat % 64)) = 0#64 from rfl, BitVec.add_zero,
        BitVec.add_assoc, show (1024#64 : Word) = BitVec.ofNat 64 1024 from rfl, bv_ofNat_add]
      rfl
    have hu1_x13 : u1.getReg .x13 = BitVec.ofNat 64 0 := by
      simp only [hu1, SymState.toState_getReg, wlSymOuter.res, RegFile.get, E.eval, BinOp.eval, hx12, hx20, hk_eq]
    have hu1_x16 : u1.getReg .x16 = BitVec.ofNat 64 (0 * (0 - 1) / 2) := by
      simp only [hu1, SymState.toState_getReg, wlSymOuter.res, RegFile.get, E.eval, BinOp.eval, hx12, hx20, hk_eq,
        BitVec.zero_mul]; decide
    -- `[19..42]` inner d-loop
    obtain ⟨stD, cycD, u2, _, hdLeS, hdLtW, hstDLe, hcycDLe, hstD, hu2pc, hu2_14, hu2_15, hu2_25,
            _, _, hregD, hmemD⟩ :=
      wl_d_loop hcode htbl8 htblHi hnh hw2 hw hV (remK := 0) (by omega) hc hsV w 0 rkL (by omega)
        (by rw [dpExactSeg_full']; exact hrk) u1
        (fun k hk => ⟨fun i hi => (hmemO _).trans ((hdp k hk).1 i hi),
                      fun sv hsv => (hmemO _).trans ((hdp k hk).2 sv hsv)⟩)
        (by simp only [hu1, SymState.toState_pc, wlSymOuter.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        hu1_x5 (fun h => by omega) (fun h => by omega)
        (by rw [hregO .x11 (by decide), hx11]) hu1_x13
        (by simp only [hu1, SymState.toState_getReg, wlSymOuter.res, RegFile.get, E.eval])
        hu1_x16
        (by rw [hregO .x22 (by decide), hx22])
        (by rw [hregO .x25 (by decide), hx25])
    set res := unrankExactFind w (w - 2) 0 cCur sCur rkL 0
    -- `[43..49]` store `res.1`, exit loop (`j + 1 = nh`)
    have hjshl := bv_shl3 j (by omega)
    have hregSU2 : RegsPreserved wotsLeftClob s u2 :=
      (hregO.mono (by decide)).trans (hregD.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 j := by rw [hregD .x12 (by decide), hregO .x12 (by decide), hx12]
    have hu2_10 : u2.getReg .x10 = BitVec.ofNat 64 sCur := by rw [hregD .x10 (by decide), hregO .x10 (by decide), hx10]
    have hu2_20 : u2.getReg .x20 = BitVec.ofNat 64 nh := by rw [hregSU2 .x20 (by decide), hx20]
    have hu2_27 : u2.getReg .x27 = ADDR_WOTS_DIGS := by rw [hregSU2 .x27 (by decide), hx27]
    have hjVal : accessValid (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * j)) 8 = true := by
      have hto : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * j)).toNat = 0x1260 + 8 * j := by
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : 8 * j < 2 ^ 64)]
        exact Nat.mod_eq_of_lt (by omega : 4704 + 8 * j < 2 ^ 64)
      exact accessValid_of_nat _ 8 (by rw [hto]; unfold MEMORY_BYTES; omega) (by rw [hto]; omega)
    have hsubCh : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) wlChosen := by
      simpa [wlChosen] using CodeAt.sub hcode 43 7 (by decide)
    have hstCh := symRun_reloc wlSymChosen wlIndepChosen hsubCh u2 hu2pc (by
      simp only [Result.obligs, wlSymChosen.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, BinOp.eval,
        hu2_12, hu2_27, hjshl, BitVec.add_zero]
      exact hjVal)
    set t := wlSymChosen.res.st.toState u2 _ with ht
    have hregCh : RegsPreserved [.x10, .x11, .x12, .x29] u2 t := SymState.regsPreserved (by decide) u2 _
    have hultEnd : BitVec.ult (BitVec.ofNat 64 j + 1#64) (BitVec.ofNat 64 nh) = false := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add,
        BitVec.ult_eq_decide, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      exact decide_eq_false (by omega)
    refine ⟨_, _, t,
      by dsimp only [wlSymOuter.res, wlSymChosen.res]; omega,
      by dsimp only [wlSymOuter.res, wlSymChosen.res]; omega,
      hstO.trans (hstD.trans hstCh),
      by simp only [ht, SymState.toState_pc, wlSymChosen.res, E.eval, BinOp.eval, CmpOp.eval,
           hu2_12, hu2_20, hultEnd, Bool.false_eq_true, ↓reduceIte]
         exact bv_reloc_off base _ _ _ rfl,
      fun i hi => by
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [Nat.add_zero, unrankExact, List.getD_cons_zero, ht, SymState.toState_getMem,
          wlSymChosen.res, memEval, E.eval, Addr.eval, BinOp.eval, hu2_12, hu2_27, hu2_14, hjshl,
          BitVec.add_zero, beq_self_eq_true, ↓reduceIte]; rfl,
      hregSU2.trans (hregCh.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have hne : a ≠ ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * j) := by
          intro heq; have h1 := ha (0x1260 + 8 * j, 0x1260 + 8 * nh) (by simp)
          have h2 : a.toNat = 0x1260 + 8 * j := by
            rw [heq, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : 8 * j < 2 ^ 64)]
            exact Nat.mod_eq_of_lt (by omega : 4704 + 8 * j < 2 ^ 64)
          omega
        simp only [ht, SymState.toState_getMem, wlSymChosen.res, memEval, E.eval, Addr.eval, BinOp.eval,
          hu2_12, hu2_27, hjshl, BitVec.add_zero, beq_iff_eq, hne, ↓reduceIte, hmemD a, hmemO a]⟩
  | succ rem ih =>
    intro j cCur sCur rkL hjn hc hsV hrk s hdp hpc hx10 hx11 hx12 hx17 hx19 hx20 hx22 hx25 hx27
    set k := rem + 1
    -- `[6..18]` outer setup
    have hsubO : CodeAt image (base + BitVec.ofNat 64 (4 * 6)) wlOuter := by
      simpa [wlOuter] using CodeAt.sub hcode 6 13 (by decide)
    have hstO := symRun_reloc wlSymOuter wlIndepOuter hsubO s hpc
      (by simp [Result.obligs, wlSymOuter.res, Oblig.all])
    set u1 := wlSymOuter.res.st.toState s _ with hu1
    have hregO : RegsPreserved [.x5, .x6, .x7, .x13, .x14, .x16] s u1 := SymState.regsPreserved (by decide) s _
    have hmemO : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil wlMemOuter s _
    have hk_eq : BitVec.ofNat 64 nh - BitVec.ofNat 64 j + 18446744073709551615#64 = BitVec.ofNat 64 k := by
      rw [bv_ofNat_sub (by omega) (by omega),
        show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
        bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
        bv_ofNat_toNat_of_lt (by omega)]
      congr 1; omega
    have hk_shl := bv_shl13 k (by omega)
    have hs_shl := bv_shl3 sCur (by omega)
    have hu1_x5 : u1.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * k + 1024 + 8 * (sCur - 0)) := by
      simp only [hu1, SymState.toState_getReg, wlSymOuter.res, RegFile.get, E.eval, BinOp.eval,
        hx10, hx12, hx19, hx20, hk_eq, hk_shl, hs_shl]
      rw [BitVec.add_assoc, BitVec.add_assoc, show (1024#64 : Word) = BitVec.ofNat 64 1024 from rfl,
        bv_ofNat_add, bv_ofNat_add]; congr 2; omega
    have hstride_sub1 : tblBase + BitVec.ofNat 64 (8192 * k + 1024 + 8 * sCur) - BitVec.ofNat 64 (8192 + 8 * (w - 2)) =
        tblBase + BitVec.ofNat 64 (8192 * (k - 1) + 1024 + 8 * sCur) - BitVec.ofNat 64 (8 * (w - 2)) := by
      have h1 : BitVec.ofNat 64 (8192 * k + 1024 + 8 * sCur) =
          BitVec.ofNat 64 (8192 * (k - 1) + 1024 + 8 * sCur) + BitVec.ofNat 64 8192 := by
        rw [bv_ofNat_add]; congr 1; omega
      have h2 : BitVec.ofNat 64 (8192 + 8 * (w - 2)) =
          BitVec.ofNat 64 8192 + BitVec.ofNat 64 (8 * (w - 2)) := (bv_ofNat_add _ _).symm
      rw [h1, h2]; abel
    have hstride_sub2 : 2 ≤ k →
        tblBase + BitVec.ofNat 64 (8192 * (k - 1) + 1024 + 8 * sCur) - BitVec.ofNat 64 (8 * (w - 2)) -
          BitVec.ofNat 64 (8192 + 8 * (w - 2)) =
        tblBase + BitVec.ofNat 64 (8192 * (k - 2) + 1024 + 8 * sCur) - BitVec.ofNat 64 (8 * (2 * (w - 2))) := by
      intro hk2
      have h1 : BitVec.ofNat 64 (8192 * (k - 1) + 1024 + 8 * sCur) =
          BitVec.ofNat 64 (8192 * (k - 2) + 1024 + 8 * sCur) + BitVec.ofNat 64 8192 := by
        rw [bv_ofNat_add]; congr 1; omega
      have h2 : BitVec.ofNat 64 (8192 + 8 * (w - 2)) =
          BitVec.ofNat 64 8192 + BitVec.ofNat 64 (8 * (w - 2)) := (bv_ofNat_add _ _).symm
      have h3 : BitVec.ofNat 64 (8 * (2 * (w - 2))) =
          BitVec.ofNat 64 (8 * (w - 2)) + BitVec.ofNat 64 (8 * (w - 2)) := by
        rw [bv_ofNat_add]; congr 1; omega
      rw [h1, h2, h3]; abel
    have hu1_x6 : 1 ≤ k → u1.getReg .x6 =
        tblBase + BitVec.ofNat 64 (8192 * (k - 1) + 1024 + 8 * (sCur - 0)) - BitVec.ofNat 64 (8 * (w - 2)) := by
      intro _
      simp only [hu1, SymState.toState_getReg, wlSymOuter.res, RegFile.get, E.eval, BinOp.eval,
        hx10, hx12, hx17, hx19, hx20, hk_eq, hk_shl, hs_shl, Nat.sub_zero]
      rw [BitVec.add_assoc, BitVec.add_assoc, show (1024#64 : Word) = BitVec.ofNat 64 1024 from rfl,
        bv_ofNat_add, bv_ofNat_add, show 8192 * k + (1024 + 8 * sCur) = 8192 * k + 1024 + 8 * sCur by omega]
      exact hstride_sub1
    have hu1_x7 : 2 ≤ k → u1.getReg .x7 =
        tblBase + BitVec.ofNat 64 (8192 * (k - 2) + 1024 + 8 * (sCur - 0)) - BitVec.ofNat 64 (8 * (2 * (w - 2))) := by
      intro hk2
      simp only [hu1, SymState.toState_getReg, wlSymOuter.res, RegFile.get, E.eval, BinOp.eval,
        hx10, hx12, hx17, hx19, hx20, hk_eq, hk_shl, hs_shl, Nat.sub_zero]
      rw [BitVec.add_assoc, BitVec.add_assoc, show (1024#64 : Word) = BitVec.ofNat 64 1024 from rfl,
        bv_ofNat_add, bv_ofNat_add, show 8192 * k + (1024 + 8 * sCur) = 8192 * k + 1024 + 8 * sCur by omega,
        hstride_sub1]
      exact hstride_sub2 hk2
    have hu1_x13 : u1.getReg .x13 = BitVec.ofNat 64 k := by
      simp only [hu1, SymState.toState_getReg, wlSymOuter.res, RegFile.get, E.eval, BinOp.eval, hx12, hx20, hk_eq]
    have hk_eq2 : BitVec.ofNat 64 nh - BitVec.ofNat 64 j + 18446744073709551614#64 =
        BitVec.ofNat 64 k + 18446744073709551615#64 := by
      have h1 : (18446744073709551614#64 : Word) = 18446744073709551615#64 + 18446744073709551615#64 := by decide
      rw [h1, ← BitVec.add_assoc, hk_eq]
    have hu1_x16 : u1.getReg .x16 = BitVec.ofNat 64 (k * (k - 1) / 2) := by
      simp only [hu1, SymState.toState_getReg, wlSymOuter.res, RegFile.get, E.eval, BinOp.eval,
        hx12, hx20, hk_eq, hk_eq2]
      exact choose2_bv k (by omega)
    -- `[19..42]` inner d-loop
    obtain ⟨stD, cycD, u2, _, hdLeS, hdLtW, hstDLe, hcycDLe, hstD, hu2pc, hu2_14, hu2_15, hu2_25,
            hrkNext, _, hregD, hmemD⟩ :=
      wl_d_loop hcode htbl8 htblHi hnh hw2 hw hV (remK := k) (by omega) hc hsV w 0 rkL (by omega)
        (by rw [dpExactSeg_full']; exact hrk) u1
        (fun m hm => ⟨fun i hi => (hmemO _).trans ((hdp m hm).1 i hi),
                      fun sv hsv => (hmemO _).trans ((hdp m hm).2 sv hsv)⟩)
        (by simp only [hu1, SymState.toState_pc, wlSymOuter.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        hu1_x5 hu1_x6 hu1_x7
        (by rw [hregO .x11 (by decide), hx11]) hu1_x13
        (by simp only [hu1, SymState.toState_getReg, wlSymOuter.res, RegFile.get, E.eval])
        hu1_x16
        (by rw [hregO .x22 (by decide), hx22])
        (by rw [hregO .x25 (by decide), hx25])
    set res := unrankExactFind w (w - 2) k cCur sCur rkL 0
    set nc := if res.1 = w - 2 then cCur - 1 else cCur
    -- `[43..49]` store `res.1`, loop back to `[6]`
    have hjshl := bv_shl3 j (by omega)
    have hregSU2 : RegsPreserved wotsLeftClob s u2 :=
      (hregO.mono (by decide)).trans (hregD.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 j := by rw [hregD .x12 (by decide), hregO .x12 (by decide), hx12]
    have hu2_10 : u2.getReg .x10 = BitVec.ofNat 64 sCur := by rw [hregD .x10 (by decide), hregO .x10 (by decide), hx10]
    have hu2_17 : u2.getReg .x17 = BitVec.ofNat 64 (8192 + 8 * (w - 2)) := by rw [hregD .x17 (by decide), hregO .x17 (by decide), hx17]
    have hu2_19 : u2.getReg .x19 = tblBase := by rw [hregSU2 .x19 (by decide), hx19]
    have hu2_20 : u2.getReg .x20 = BitVec.ofNat 64 nh := by rw [hregSU2 .x20 (by decide), hx20]
    have hu2_22 : u2.getReg .x22 = BitVec.ofNat 64 (w - 2) := by rw [hregSU2 .x22 (by decide), hx22]
    have hu2_27 : u2.getReg .x27 = ADDR_WOTS_DIGS := by rw [hregSU2 .x27 (by decide), hx27]
    have hjVal : accessValid (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * j)) 8 = true := by
      have hto : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * j)).toNat = 0x1260 + 8 * j := by
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : 8 * j < 2 ^ 64)]
        exact Nat.mod_eq_of_lt (by omega : 4704 + 8 * j < 2 ^ 64)
      exact accessValid_of_nat _ 8 (by rw [hto]; unfold MEMORY_BYTES; omega) (by rw [hto]; omega)
    have hsubCh : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) wlChosen := by
      simpa [wlChosen] using CodeAt.sub hcode 43 7 (by decide)
    have hstCh := symRun_reloc wlSymChosen wlIndepChosen hsubCh u2 hu2pc (by
      simp only [Result.obligs, wlSymChosen.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, BinOp.eval,
        hu2_12, hu2_27, hjshl, BitVec.add_zero]
      exact hjVal)
    set u3 := wlSymChosen.res.st.toState u2 _ with hu3
    have hregCh : RegsPreserved [.x10, .x11, .x12, .x29] u2 u3 := SymState.regsPreserved (by decide) u2 _
    have hmemCh : MemEqOutside [(0x1260 + 8 * j, 0x1260 + 8 * (j + 1))] s u3 := by
      intro a ha
      have hne : a ≠ ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * j) := by
        intro heq; have h1 := ha (0x1260 + 8 * j, 0x1260 + 8 * (j + 1)) (by simp)
        have h2 : a.toNat = 0x1260 + 8 * j := by
          rw [heq, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : 8 * j < 2 ^ 64)]
          exact Nat.mod_eq_of_lt (by omega : 4704 + 8 * j < 2 ^ 64)
        omega
      simp only [hu3, SymState.toState_getMem, wlSymChosen.res, memEval, E.eval, Addr.eval, BinOp.eval,
        hu2_12, hu2_27, hjshl, BitVec.add_zero, beq_iff_eq, hne, ↓reduceIte, hmemD a, hmemO a]
    have hultCont : BitVec.ult (BitVec.ofNat 64 j + 1#64) (BitVec.ofNat 64 nh) = true := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add,
        BitVec.ult_eq_decide, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      exact decide_eq_true (by omega)
    have hdp3 : Dp0InMem u3 tblBase nh w V :=
      Dp0InMem.of_memEqOutside hdp hmemCh (by omega) hnh htblHi (by
        intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
        exact Or.inl (by omega))
    obtain ⟨stR, cycR, t, hstRLe, hcycRLe, hstR, htpc, htDigs, hregR, hmemR⟩ :=
      ih (j + 1) nc (sCur - res.1) res.2 (by omega) (by dsimp only [nc]; split_ifs <;> omega) (by omega) hrkNext
        u3 hdp3
        (by simp only [hu3, SymState.toState_pc, wlSymChosen.res, E.eval, BinOp.eval, CmpOp.eval,
              hu2_12, hu2_20, hultCont, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl)
        (by simp only [hu3, SymState.toState_getReg, wlSymChosen.res, RegFile.get, E.eval, BinOp.eval,
              hu2_10, hu2_14, bv_ofNat_sub hdLeS (by omega)])
        (by simp only [hu3, SymState.toState_getReg, wlSymChosen.res, RegFile.get, E.eval, BinOp.eval,
              hu2_15, BitVec.add_zero])
        (by simp only [hu3, SymState.toState_getReg, wlSymChosen.res, RegFile.get, E.eval, BinOp.eval,
              hu2_12, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add])
        (by rw [hregCh .x17 (by decide), hu2_17])
        (by rw [hregCh .x19 (by decide), hu2_19])
        (by rw [hregCh .x20 (by decide), hu2_20])
        (by rw [hregCh .x22 (by decide), hu2_22])
        (by rw [hregCh .x25 (by decide), hu2_25])
        (by rw [hregCh .x27 (by decide), hu2_27])
    have hmemAll : MemEqOutside [(0x1260 + 8 * j, 0x1260 + 8 * nh)] s t := by
      intro a ha
      have hOut := ha (0x1260 + 8 * j, 0x1260 + 8 * nh) (by simp)
      have h1 := hmemCh a (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; omega)
      have h2 := hmemR a (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; omega)
      exact h2.trans h1
    have htAll : ∀ i < rem + 2, t.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (j + i))) =
        BitVec.ofNat 64 ((unrankExact w (w - 2) (rem + 2) cCur sCur rkL).getD i 0) := by
      intro i hi
      cases i with
      | zero =>
        simp only [Nat.add_zero, unrankExact, List.getD_cons_zero]
        have hPres : t.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * j)) =
            u3.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * j)) :=
          hmemR _ (by
            intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
            have hto : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * j)).toNat = 0x1260 + 8 * j := by
              rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : 8 * j < 2 ^ 64)]
              exact Nat.mod_eq_of_lt (by omega : 4704 + 8 * j < 2 ^ 64)
            omega)
        rw [hPres]
        simp only [hu3, SymState.toState_getMem, wlSymChosen.res, memEval, E.eval, Addr.eval, BinOp.eval,
          hu2_12, hu2_27, hu2_14, hjshl, BitVec.add_zero, beq_self_eq_true, ↓reduceIte]; rfl
      | succ i' =>
        have hsub := htDigs i' (by omega)
        rw [show j + 1 + i' = j + (i' + 1) by omega] at hsub
        rw [hsub]; conv_rhs => rw [unrankExact]; rw [list_getD_cons_of_lt _ _ _ (i' + 1) (by omega), Nat.add_sub_cancel]
    exact ⟨_, _, t,
      by dsimp only [wlSymOuter.res, wlSymChosen.res]; omega,
      by dsimp only [wlSymOuter.res, wlSymChosen.res]; omega,
      ((hstO.trans hstD).trans hstCh).trans hstR,
      htpc, htAll,
      (hregSU2.trans (hregCh.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans hregR (fun _ h => h) (fun _ h => h),
      hmemAll⟩

/-- Complete specification of `CODE_wots_unrank_left_c2` (51 instructions, shared by Verify and Sign). -/
theorem wots_unrank_left_c2_spec {image : Image} {base tblBase : Word}
    (hcode : CodeAt image base CODE_wots_unrank_left_c2)
    (htbl8 : tblBase.toNat % 8 = 0) (htblLo : 0x1320 ≤ tblBase.toNat)
    (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {nh w V cL s0 rA : Nat}
    (hnhPos : 1 ≤ nh) (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 65) (hV : V ≤ 540)
    (hcL : cL ≤ 2) (hs0 : s0 ≤ V) (hrA : rA < dpCnt w (w - 2) nh cL s0)
    (s : MachineState) (hdp : Dp0InMem s tblBase nh w V)
    (hpc  : s.pc = base)
    (hx19 : s.getReg .x19 = tblBase)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 nh)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (w - 2))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 s0)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 cL)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 rA)
    (hx27 : s.getReg .x27 = ADDR_WOTS_DIGS) :
    ∃ st cyc : Nat, ∃ t : MachineState,
      st ≤ 19 * s0 + 34 * nh + 7 ∧ cyc ≤ 24 * s0 + 44 * nh + 7 ∧
      Steps image s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ i < nh, t.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)) =
        BitVec.ofNat 64 ((unrankExact w (w - 2) nh cL s0 rA).getD i 0)) ∧
      RegsPreserved wotsLeftClob s t ∧
      MemEqOutside [(0x1260, 0x1260 + 8 * nh)] s t := by
  -- `[0..5]` init
  have hsubI : CodeAt image (base + BitVec.ofNat 64 (4 * 0)) wlInit := by
    simpa [wlInit, sliceCode] using CodeAt.sub hcode 0 6 (by decide)
  have hstI := symRun_reloc wlSymInit wlIndepInit hsubI s (by simpa using hpc)
    (by simp [Result.obligs, wlSymInit.res, Oblig.all])
  set s1 := wlSymInit.res.st.toState s _ with hs1
  have hregI : RegsPreserved [.x10, .x11, .x12, .x17, .x31] s s1 := SymState.regsPreserved (by decide) s _
  have hmemI : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil wlMemInit s _
  have hbshl := bv_shl3 (w - 2) (by omega)
  have hstride : (0x2000#64 : Word) + BitVec.ofNat 64 (8 * (w - 2)) = BitVec.ofNat 64 (8192 + 8 * (w - 2)) := by
    rw [show (0x2000#64 : Word) = BitVec.ofNat 64 8192 from rfl, bv_ofNat_add]
  obtain ⟨stO, cycO, s2, hstOLe, hcycOLe, hstO, hs2pc, hs2Digs, hregO, hmemO⟩ :=
    wl_outer_loop hcode htbl8 htblLo htblHi hnh hw2 hw hV (nh - 1) 0 cL s0 rA (by omega) hcL hs0
      (by rwa [show nh - 1 + 1 = nh by omega]) s1
      (fun k hk => ⟨fun i hi => (hmemI _).trans ((hdp k hk).1 i hi),
                    fun sv hsv => (hmemI _).trans ((hdp k hk).2 sv hsv)⟩)
      (by simp only [hs1, SymState.toState_pc, wlSymInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp only [hs1, SymState.toState_getReg, wlSymInit.res, RegFile.get, E.eval, BinOp.eval, hx23, BitVec.add_zero])
      (by simp only [hs1, SymState.toState_getReg, wlSymInit.res, RegFile.get, E.eval, BinOp.eval, hx24, BitVec.add_zero])
      (by simp only [hs1, SymState.toState_getReg, wlSymInit.res, RegFile.get, E.eval])
      (by simp only [hs1, SymState.toState_getReg, wlSymInit.res, RegFile.get, E.eval, BinOp.eval, hx22, hbshl]; rw [show (8192#64 : Word) = BitVec.ofNat 64 8192 from rfl, bv_ofNat_add]; congr 1; omega)
      (by rw [hregI .x19 (by decide), hx19])
      (by rw [hregI .x20 (by decide), hx20])
      (by rw [hregI .x22 (by decide), hx22])
      (by rw [hregI .x25 (by decide), hx25])
      (by rw [hregI .x27 (by decide), hx27])
  have hret := Steps.of_ret hcode 50 rfl s2 hs2pc
  set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
  have hregAll : RegsPreserved wotsLeftClob s t := by
    intro r hr; change s2.getReg r = s.getReg r
    exact (hregO r hr).trans (hregI r (by intro hm; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide))
  refine ⟨_, _, t,
    by dsimp only [wlSymInit.res]; omega,
    by dsimp only [wlSymInit.res]; omega,
    (hstI.trans hstO).trans hret,
    by change s2.getReg .x1 &&& ~~~1#64 = _; have hx1 : s2.getReg .x1 = s.getReg .x1 := hregAll .x1 (by decide); rw [hx1],
    fun i hi => by
      have h1 := hs2Digs i (by omega)
      simp only [Nat.zero_add, show nh - 1 + 1 = nh by omega] at h1
      exact h1,
    hregAll,
    fun a ha => by
      change s2.getMem a = s.getMem a
      rw [hmemO a (by simpa using ha), hmemI a]⟩

end ShrincsGolfCandidate.M167_2832.Machine.WotsC2Left
