import ShrincsGolfCandidate.M167_2832.Machine.VfCumAProof
import ShrincsGolfCandidate.M167_2832.Machine.MemPreds

/-!
# `M167_2832` W19 Shared `C = 2` Right-Half Unranker (`WotsC2Right.lean`)

Proves `wots_unrank_right_c2_spec` for `CODE_wots_unrank_right_c2` (52 instructions, shared verbatim
between `verifyImage` at `0x2bac` and `signImage` at `0x37b4`):
- Unranks `WotsCode.unrankAtMost w (w - 2) l1 (2 - cL) (V - s0) rB` into `ADDR_WOTS_DIGS[l0..l0+l1-1]`.
- Uses pointer-decrementing `DP0[k]`, `DP0[k-1]`, `DP0[k-2]`.
- Preserves all regs outside `wotsRightClob` (including `x1..x4, x8, x9, x18..x25, x27`).
- Writes ONLY `[(0x1260 + 8 * l0, 0x1260 + 8 * (l0 + l1))]` (disjoint from Left half!).
- Sharp bounds: `st ≤ 24 * (V - s0) + 39 * l1 + 8`, `cyc ≤ 35 * (V - s0) + 55 * l1 + 8`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.WotsC2Right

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

def wotsRightClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x26, .x28, .x29, .x30, .x31]

private def wrInit   : List (BitVec 32) := sliceCode CODE_wots_unrank_right_c2 0  7
private def wrOuter  : List (BitVec 32) := sliceCode CODE_wots_unrank_right_c2 7  13
private def wrInner0 : List (BitVec 32) := sliceCode CODE_wots_unrank_right_c2 20 2
private def wrBeq0   : List (BitVec 32) := sliceCode CODE_wots_unrank_right_c2 22 1
private def wrDecC   : List (BitVec 32) := sliceCode CODE_wots_unrank_right_c2 23 1
private def wrCalc0  : List (BitVec 32) := sliceCode CODE_wots_unrank_right_c2 24 2
private def wrChkK0  : List (BitVec 32) := sliceCode CODE_wots_unrank_right_c2 26 1
private def wrCalc1  : List (BitVec 32) := sliceCode CODE_wots_unrank_right_c2 27 5
private def wrChkK2  : List (BitVec 32) := sliceCode CODE_wots_unrank_right_c2 32 1
private def wrCalc2  : List (BitVec 32) := sliceCode CODE_wots_unrank_right_c2 33 3
private def wrCmp    : List (BitVec 32) := sliceCode CODE_wots_unrank_right_c2 36 1
private def wrSub    : List (BitVec 32) := sliceCode CODE_wots_unrank_right_c2 37 1
private def wrNextD  : List (BitVec 32) := sliceCode CODE_wots_unrank_right_c2 38 5
private def wrChosen : List (BitVec 32) := sliceCode CODE_wots_unrank_right_c2 43 8

shrincs_block wrSymInit   := symRun {} wrInit   0x1000#64 8
shrincs_block wrSymOuter  := symRun {} wrOuter  0x1000#64 16
shrincs_block wrSymInner0 := symRun {} wrInner0 0x1000#64 4
shrincs_block wrSymBeq0   := symRun {} wrBeq0   0x1000#64 2
shrincs_block wrSymDecC   := symRun {} wrDecC   0x1000#64 2
shrincs_block wrSymCalc0  := symRun {} wrCalc0  0x1000#64 4
shrincs_block wrSymChkK0  := symRun {} wrChkK0  0x1000#64 2
shrincs_block wrSymCalc1  := symRun {} wrCalc1  0x1000#64 8
shrincs_block wrSymChkK2  := symRun {} wrChkK2  0x1000#64 2
shrincs_block wrSymCalc2  := symRun {} wrCalc2  0x1000#64 6
shrincs_block wrSymCmp    := symRun {} wrCmp    0x1000#64 2
shrincs_block wrSymSub    := symRun {} wrSub    0x1000#64 2
shrincs_block wrSymNextD  := symRun {} wrNextD  0x1000#64 6
shrincs_block wrSymChosen := symRun {} wrChosen 0x1000#64 10

private theorem wrIndepInit   : allPcIndep wrInit   = true := rfl
private theorem wrIndepOuter  : allPcIndep wrOuter  = true := rfl
private theorem wrIndepInner0 : allPcIndep wrInner0 = true := rfl
private theorem wrIndepBeq0   : allPcIndep wrBeq0   = true := rfl
private theorem wrIndepDecC   : allPcIndep wrDecC   = true := rfl
private theorem wrIndepCalc0  : allPcIndep wrCalc0  = true := rfl
private theorem wrIndepChkK0  : allPcIndep wrChkK0  = true := rfl
private theorem wrIndepCalc1  : allPcIndep wrCalc1  = true := rfl
private theorem wrIndepChkK2  : allPcIndep wrChkK2  = true := rfl
private theorem wrIndepCalc2  : allPcIndep wrCalc2  = true := rfl
private theorem wrIndepCmp    : allPcIndep wrCmp    = true := rfl
private theorem wrIndepSub    : allPcIndep wrSub    = true := rfl
private theorem wrIndepNextD  : allPcIndep wrNextD  = true := rfl
private theorem wrIndepChosen : allPcIndep wrChosen = true := rfl

private theorem wrMemInit   : wrSymInit.res.st.mem   = [] := rfl
private theorem wrMemOuter  : wrSymOuter.res.st.mem  = [] := rfl
private theorem wrMemInner0 : wrSymInner0.res.st.mem = [] := rfl
private theorem wrMemBeq0   : wrSymBeq0.res.st.mem   = [] := rfl
private theorem wrMemDecC   : wrSymDecC.res.st.mem   = [] := rfl
private theorem wrMemCalc0  : wrSymCalc0.res.st.mem  = [] := rfl
private theorem wrMemChkK0  : wrSymChkK0.res.st.mem  = [] := rfl
private theorem wrMemCalc1  : wrSymCalc1.res.st.mem  = [] := rfl
private theorem wrMemChkK2  : wrSymChkK2.res.st.mem  = [] := rfl
private theorem wrMemCalc2  : wrSymCalc2.res.st.mem  = [] := rfl
private theorem wrMemCmp    : wrSymCmp.res.st.mem    = [] := rfl
private theorem wrMemSub    : wrSymSub.res.st.mem    = [] := rfl
private theorem wrMemNextD  : wrSymNextD.res.st.mem  = [] := rfl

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

private theorem dpAtMost_lt_2p64 {w k maxC s : Nat} (hw2 : 2 ≤ w) (hw : w ≤ 65)
    (hk : k ≤ 11) (hmax : maxC ≤ 2) :
    dpAtMost w (w - 2) k maxC s < 2 ^ 64 := by
  have h1 := dpAtMost_lt_2p63 w k 2 s hw2 (by omega) hk
  have h2 : dpAtMost w (w - 2) k maxC s ≤ dpAtMost w (w - 2) k 2 s := by
    rcases (by omega : maxC = 0 ∨ maxC = 1 ∨ maxC = 2) with rfl | rfl | rfl <;> simp only [dpAtMost] <;> omega
  omega

private theorem bv_shl3 (n : Nat) (hn : n < 2 ^ 60) :
    BitVec.ofNat 64 n <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega : n < 2 ^ 64),
    bv_ofNat_toNat_of_lt (by omega : 8 * n < 2 ^ 64)]
  change (n <<< 3) % 2 ^ 64 = 8 * n
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring

private theorem bv_shl13 (n : Nat) (hn : n < 2 ^ 50) :
    BitVec.ofNat 64 n <<< ((13#64 : Word).toNat % 64) = BitVec.ofNat 64 (8192 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega : n < 2 ^ 64),
    bv_ofNat_toNat_of_lt (by omega : 8192 * n < 2 ^ 64)]
  change (n <<< 13) % 2 ^ 64 = 8192 * n
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring

private theorem list_getD_cons_of_lt {α : Type} (x : α) (xs : List α) (d : α) (j : Nat) (hj : 0 < j) :
    (x :: xs).getD j d = xs.getD (j - 1) d := by
  cases j with
  | zero => omega
  | succ j' => simp

/-! ### Inner `d`-Step (`[20..42]`) -/

private theorem wr_d_step {image : Image} {base tblBase : Word}
    (hcode : CodeAt image base CODE_wots_unrank_right_c2)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {nh w V remK maxC sCur rkR d : Nat}
    (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 65) (hV : V ≤ 540)
    (hremK : remK < nh) (hmax : maxC ≤ 2) (hsV : sCur ≤ V) (hdw : d < w) (hds : d ≤ sCur)
    (hrk64 : rkR < 2 ^ 64) (s : MachineState) (hdp : Dp0InMem s tblBase nh w V)
    (hpc  : s.pc = base + BitVec.ofNat 64 (4 * 20))
    (hx5  : s.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 1024 + 8 * (sCur - d)))
    (hx6  : 1 ≤ remK → s.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 1024 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (w - 2)))
    (hx7  : 2 ≤ remK → s.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 1024 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * (w - 2))))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 maxC)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 remK)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 d)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 (remK * (remK - 1) / 2))
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (w - 2))
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 rkR) :
    let b := w - 2
    let cnt := if d = b then (if maxC = 0 then 0 else dpAtMost w b remK (maxC - 1) (sCur - d))
               else dpAtMost w b remK maxC (sCur - d)
    ∃ st cyc : Nat, ∃ t : MachineState,
      (if rkR < cnt then st ≤ 17 ∧ cyc ≤ 28 else st ≤ 23 ∧ cyc ≤ 34) ∧
      Steps image s st cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if rkR < cnt then 43 else 20)) ∧
      (rkR < cnt → t.getReg .x15 = BitVec.ofNat 64 (if d = b then maxC - 1 else maxC)) ∧
      t.getReg .x14 = BitVec.ofNat 64 (if rkR < cnt then d else d + 1) ∧
      t.getReg .x26 = BitVec.ofNat 64 (if rkR < cnt then rkR else rkR - cnt) ∧
      (¬ rkR < cnt → d + 1 ≤ sCur →
        t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 1024 + 8 * (sCur - (d + 1))) ∧
        (1 ≤ remK → t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 1024 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * b)) ∧
        (2 ≤ remK → t.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 1024 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * (2 * b)))) ∧
      RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x26, .x28, .x29, .x30, .x31] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro b cnt
  have hcntLt : cnt < 2 ^ 64 := by
    dsimp only [cnt]; split_ifs
    · decide
    · exact dpAtMost_lt_2p64 hw2 hw (by omega) (by omega)
    · exact dpAtMost_lt_2p64 hw2 hw (by omega) (by omega)
  -- Helper 1: `[38..42]` (`wrNextD`)
  have doNext : ∀ (u : MachineState) (rkNext : Nat),
      u.pc = base + BitVec.ofNat 64 (4 * 38) →
      u.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 1024 + 8 * (sCur - d)) →
      (1 ≤ remK → u.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 1024 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * b)) →
      (2 ≤ remK → u.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 1024 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * b))) →
      u.getReg .x14 = BitVec.ofNat 64 d →
      u.getReg .x26 = BitVec.ofNat 64 rkNext →
      RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x26, .x28, .x29, .x30, .x31] s u →
      (∀ a, u.getMem a = s.getMem a) →
      ∃ t : MachineState, Steps image u 5 5 t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 20) ∧
        t.getReg .x14 = BitVec.ofNat 64 (d + 1) ∧
        t.getReg .x26 = BitVec.ofNat 64 rkNext ∧
        (d + 1 ≤ sCur →
          t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 1024 + 8 * (sCur - (d + 1))) ∧
          (1 ≤ remK → t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 1024 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * b)) ∧
          (2 ≤ remK → t.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 1024 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * (2 * b)))) ∧
        RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x26, .x28, .x29, .x30, .x31] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
    intro u rkNext hupc hu5 hu6 hu7 hu14 hu26 hregU hmemU
    have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 38)) wrNextD := by
      simpa [wrNextD] using CodeAt.sub hcode 38 5 (by decide)
    have hstN := symRun_reloc wrSymNextD wrIndepNextD hsubN u hupc
      (by simp [Result.obligs, wrSymNextD.res, Oblig.all])
    set t := wrSymNextD.res.st.toState u _ with ht
    have hregN : RegsPreserved [.x5, .x6, .x7, .x14] u t := SymState.regsPreserved (by decide) u _
    refine ⟨t, Steps.of_eq hstN (by simp [wrSymNextD.res]) (by simp [wrSymNextD.res]),
      by simp only [ht, SymState.toState_pc, wrSymNextD.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
      by simp only [ht, SymState.toState_getReg, wrSymNextD.res, RegFile.get, E.eval, BinOp.eval, hu14,
           show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
      by rw [hregN .x26 (by decide), hu26],
      fun hd1 => ⟨
        by simp only [ht, SymState.toState_getReg, wrSymNextD.res, RegFile.get, E.eval, BinOp.eval, hu5]
           rw [BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
             show 8192 * remK + 1024 + 8 * (sCur - d) - 8 = 8192 * remK + 1024 + 8 * (sCur - (d + 1)) by omega],
        fun hr1 => by
           simp only [ht, SymState.toState_getReg, wrSymNextD.res, RegFile.get, E.eval, BinOp.eval, hu6 hr1]
           rw [BitVec.sub_add_comm, BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
             show 8192 * (remK - 1) + 1024 + 8 * (sCur - d) - 8 = 8192 * (remK - 1) + 1024 + 8 * (sCur - (d + 1)) by omega],
        fun hr2 => by
           simp only [ht, SymState.toState_getReg, wrSymNextD.res, RegFile.get, E.eval, BinOp.eval, hu7 hr2]
           rw [BitVec.sub_add_comm, BitVec.add_assoc, bv_sub8_ofNat (by omega) (by omega),
             show 8192 * (remK - 2) + 1024 + 8 * (sCur - d) - 8 = 8192 * (remK - 2) + 1024 + 8 * (sCur - (d + 1)) by omega]⟩,
      hregU.trans (hregN.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [SymState.memEq_of_nil wrMemNextD, hmemU]⟩
  -- Helper 2: `[36..42]` (`wrCmp` + optional `wrSub` + `wrNextD`) once `x28 = cnt`
  have doCmp : ∀ (u : MachineState) (st0 cyc0 : Nat),
      st0 ≤ 16 → cyc0 ≤ 27 →
      Steps image s st0 cyc0 u →
      u.pc = base + BitVec.ofNat 64 (4 * 36) →
      u.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 1024 + 8 * (sCur - d)) →
      (1 ≤ remK → u.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 1024 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * b)) →
      (2 ≤ remK → u.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 1024 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * b))) →
      u.getReg .x14 = BitVec.ofNat 64 d →
      u.getReg .x15 = BitVec.ofNat 64 (if d = b then maxC - 1 else maxC) →
      u.getReg .x26 = BitVec.ofNat 64 rkR →
      u.getReg .x28 = BitVec.ofNat 64 cnt →
      RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x26, .x28, .x29, .x30, .x31] s u →
      (∀ a, u.getMem a = s.getMem a) →
      ∃ st cyc : Nat, ∃ t : MachineState,
        (if rkR < cnt then st ≤ 17 ∧ cyc ≤ 28 else st ≤ 23 ∧ cyc ≤ 34) ∧
        Steps image s st cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * (if rkR < cnt then 43 else 20)) ∧
        (rkR < cnt → t.getReg .x15 = BitVec.ofNat 64 (if d = b then maxC - 1 else maxC)) ∧
        t.getReg .x14 = BitVec.ofNat 64 (if rkR < cnt then d else d + 1) ∧
        t.getReg .x26 = BitVec.ofNat 64 (if rkR < cnt then rkR else rkR - cnt) ∧
        (¬ rkR < cnt → d + 1 ≤ sCur →
          t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 1024 + 8 * (sCur - (d + 1))) ∧
          (1 ≤ remK → t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 1024 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * b)) ∧
          (2 ≤ remK → t.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 1024 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * (2 * b)))) ∧
        RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x26, .x28, .x29, .x30, .x31] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
    intro u st0 cyc0 hst0 hcyc0 hstU hupc hu5 hu6 hu7 hu14 hu15 hu26 hu28 hregU hmemU
    have hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 36)) wrCmp := by
      simpa [wrCmp] using CodeAt.sub hcode 36 1 (by decide)
    have hstC := symRun_reloc wrSymCmp wrIndepCmp hsubC u hupc
      (by simp [Result.obligs, wrSymCmp.res, Oblig.all])
    set c1 := wrSymCmp.res.st.toState u _ with hc1
    have hc1_regs : ∀ r, c1.getReg r = u.getReg r := fun r =>
      SymState.regsPreserved (clob := []) (by decide) u _ r (by simp)
    have hc1_mem : ∀ a, c1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil wrMemCmp, hmemU]
    have hult : BitVec.ult (BitVec.ofNat 64 rkR) (BitVec.ofNat 64 cnt) = decide (rkR < cnt) := by
      rw [BitVec.ult_eq_decide, bv_ofNat_toNat_of_lt hrk64, bv_ofNat_toNat_of_lt hcntLt]
    by_cases hlt : rkR < cnt
    · refine ⟨_, _, c1,
        by simp only [hlt, ↓reduceIte]; dsimp only [wrSymCmp.res]; omega,
        hstU.trans hstC,
        by simp only [hlt, ↓reduceIte, hc1, SymState.toState_pc, wrSymCmp.res, E.eval, CmpOp.eval,
             hu26, hu28, hult, decide_true]; exact bv_reloc_off base _ _ _ rfl,
        fun _ => by rw [hc1_regs, hu15],
        by simp only [hlt, ↓reduceIte, hc1_regs, hu14],
        by simp only [hlt, ↓reduceIte, hc1_regs, hu26],
        fun h => absurd hlt h,
        fun r hr => (hc1_regs r).trans (hregU r hr),
        hc1_mem⟩
    · have hc1pc : c1.pc = base + BitVec.ofNat 64 (4 * 37) := by
        simp only [hc1, SymState.toState_pc, wrSymCmp.res, E.eval, CmpOp.eval, hu26, hu28, hult,
          show decide (rkR < cnt) = false from decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubS : CodeAt image (base + BitVec.ofNat 64 (4 * 37)) wrSub := by
        simpa [wrSub] using CodeAt.sub hcode 37 1 (by decide)
      have hstS := symRun_reloc wrSymSub wrIndepSub hsubS c1 hc1pc
        (by simp [Result.obligs, wrSymSub.res, Oblig.all])
      set c2 := wrSymSub.res.st.toState c1 _ with hc2
      have hregS : RegsPreserved [.x26] c1 c2 := SymState.regsPreserved (by decide) c1 _
      have hc2_mem : ∀ a, c2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil wrMemSub, hc1_mem]
      obtain ⟨t, hstN, htpc, ht14, ht26, htPtr, hregT, hmemT⟩ := doNext c2 (rkR - cnt)
        (by simp only [hc2, SymState.toState_pc, wrSymSub.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by rw [hregS .x5 (by decide), hc1_regs, hu5])
        (fun h => by rw [hregS .x6 (by decide), hc1_regs, hu6 h])
        (fun h => by rw [hregS .x7 (by decide), hc1_regs, hu7 h])
        (by rw [hregS .x14 (by decide), hc1_regs, hu14])
        (by simp only [hc2, SymState.toState_getReg, wrSymSub.res, RegFile.get, E.eval, BinOp.eval,
              hc1_regs, hu26, hu28, bv_ofNat_sub (by omega : cnt ≤ rkR) hrk64])
        (fun r hr => (hregS r (by intro hm; simp only [List.mem_singleton] at hm; subst hm; exact hr (by decide))).trans
          ((hc1_regs r).trans (hregU r hr)))
        hc2_mem
      exact ⟨_, _, t,
        by simp only [hlt, ↓reduceIte]; dsimp only [wrSymCmp.res, wrSymSub.res]; omega,
        hstU.trans (hstC.trans (hstS.trans hstN)),
        by simp only [hlt, ↓reduceIte, htpc],
        fun h => absurd h hlt,
        by simp only [hlt, ↓reduceIte, ht14],
        by simp only [hlt, ↓reduceIte, ht26],
        fun _ => htPtr, hregT, hmemT⟩
  -- Helper 3: `[24..35]` (`calc0`/`calc1`/`calc2`) once at `[24]` with `x15 = m'` and `cnt = dpAtMost w b remK m' (sCur - d)`
  have doCalc : ∀ (u : MachineState) (m' st0 cyc0 : Nat),
      m' ≤ 2 → st0 ≤ 4 → cyc0 ≤ 4 →
      (m' = 2 → st0 ≤ 2 ∧ cyc0 ≤ 2) →
      m' = (if d = b then maxC - 1 else maxC) →
      cnt = dpAtMost w b remK m' (sCur - d) →
      Steps image s st0 cyc0 u →
      u.pc = base + BitVec.ofNat 64 (4 * 24) →
      u.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 1024 + 8 * (sCur - d)) →
      (1 ≤ remK → u.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 1024 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * b)) →
      (2 ≤ remK → u.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 1024 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * b))) →
      u.getReg .x13 = BitVec.ofNat 64 remK →
      u.getReg .x14 = BitVec.ofNat 64 d →
      u.getReg .x15 = BitVec.ofNat 64 m' →
      u.getReg .x16 = BitVec.ofNat 64 (remK * (remK - 1) / 2) →
      u.getReg .x26 = BitVec.ofNat 64 rkR →
      RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x26, .x28, .x29, .x30, .x31] s u →
      (∀ a, u.getMem a = s.getMem a) →
      ∃ st cyc : Nat, ∃ t : MachineState,
        (if rkR < cnt then st ≤ 17 ∧ cyc ≤ 28 else st ≤ 23 ∧ cyc ≤ 34) ∧
        Steps image s st cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * (if rkR < cnt then 43 else 20)) ∧
        (rkR < cnt → t.getReg .x15 = BitVec.ofNat 64 (if d = b then maxC - 1 else maxC)) ∧
        t.getReg .x14 = BitVec.ofNat 64 (if rkR < cnt then d else d + 1) ∧
        t.getReg .x26 = BitVec.ofNat 64 (if rkR < cnt then rkR else rkR - cnt) ∧
        (¬ rkR < cnt → d + 1 ≤ sCur →
          t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 1024 + 8 * (sCur - (d + 1))) ∧
          (1 ≤ remK → t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 1024 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * b)) ∧
          (2 ≤ remK → t.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 1024 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * (2 * b)))) ∧
        RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x26, .x28, .x29, .x30, .x31] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
    intro u m' st0 cyc0 hm' hst0 hcyc0 hm'2 hm'Eq hcntEq hstU hupc hu5 hu6 hu7 hu13 hu14 hu15 hu16 hu26 hregU hmemU
    -- `[24..25]` `ld x28, 0(x5); beq x15, 0 -> [36]`
    have hsubC0 : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) wrCalc0 := by
      simpa [wrCalc0] using CodeAt.sub hcode 24 2 (by decide)
    have hstC0 := symRun_reloc wrSymCalc0 wrIndepCalc0 hsubC0 u hupc (by
      simp only [Result.obligs, wrSymCalc0.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, hu5, BitVec.add_zero]
      exact dp0_valid0 htbl8 htblHi (by omega) (by omega))
    set p0 := wrSymCalc0.res.st.toState u _ with hp0
    have hregC0 : RegsPreserved [.x28] u p0 := SymState.regsPreserved (by decide) u _
    have hp0_mem : ∀ a, p0.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil wrMemCalc0, hmemU]
    have hp0_x28 : p0.getReg .x28 = BitVec.ofNat 64 (dpCnt w b remK 0 (sCur - d)) := by
      simp only [hp0, SymState.toState_getReg, wrSymCalc0.res, RegFile.get, E.eval, Addr.eval, hu5,
        BitVec.add_zero, hmemU]
      exact (hdp remK (by omega)).2 (sCur - d) (by omega)
    have hregSP0 : RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x26, .x28, .x29, .x30, .x31] s p0 :=
      fun r hr => (hregC0 r (by intro hm; simp only [List.mem_singleton] at hm; subst hm; exact hr (by decide))).trans (hregU r hr)
    by_cases hm0 : m' = 0
    · subst hm0
      have hcnt0 : cnt = dpCnt w b remK 0 (sCur - d) := by rw [hcntEq]; rfl
      exact doCmp p0 _ _ (by dsimp only [wrSymCalc0.res]; omega) (by dsimp only [wrSymCalc0.res]; omega)
        (hstU.trans hstC0)
        (by simp only [hp0, SymState.toState_pc, wrSymCalc0.res, E.eval, CmpOp.eval, hu15,
              show BitVec.ofNat 64 0 = 0#64 from rfl, beq_self_eq_true, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl)
        (by rw [hregC0 .x5 (by decide), hu5])
        (fun h => by rw [hregC0 .x6 (by decide), hu6 h])
        (fun h => by rw [hregC0 .x7 (by decide), hu7 h])
        (by rw [hregC0 .x14 (by decide), hu14])
        (by rw [hregC0 .x15 (by decide), hu15, ← hm'Eq])
        (by rw [hregC0 .x26 (by decide), hu26])
        (by rw [hp0_x28, hcnt0])
        hregSP0 hp0_mem
    · -- `m' ∈ {1, 2}`: `[26]` `beq k, 0 -> [36]`
      have hneM0 : (BitVec.ofNat 64 m' == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), show (0#64 : Word).toNat = 0 from rfl] at this; exact hm0 this
      have hp0pc : p0.pc = base + BitVec.ofNat 64 (4 * 26) := by
        simp only [hp0, SymState.toState_pc, wrSymCalc0.res, E.eval, CmpOp.eval, hu15, hneM0,
          Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubK0 : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) wrChkK0 := by
        simpa [wrChkK0] using CodeAt.sub hcode 26 1 (by decide)
      have hstK0 := symRun_reloc wrSymChkK0 wrIndepChkK0 hsubK0 p0 hp0pc
        (by simp [Result.obligs, wrSymChkK0.res, Oblig.all])
      set p1 := wrSymChkK0.res.st.toState p0 _ with hp1
      have hp1_regs : ∀ r, p1.getReg r = p0.getReg r := fun r =>
        SymState.regsPreserved (clob := []) (by decide) p0 _ r (by simp)
      have hp1_mem : ∀ a, p1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil wrMemChkK0, hp0_mem]
      by_cases hk0 : remK = 0
      · have hcnt0 : cnt = dpCnt w b remK 0 (sCur - d) := by
          rw [hcntEq, hk0]; rcases (by omega : m' = 1 ∨ m' = 2) with rfl | rfl <;> simp [dpAtMost, dpCnt]
        exact doCmp p1 _ _ (by dsimp only [wrSymCalc0.res, wrSymChkK0.res]; omega)
          (by dsimp only [wrSymCalc0.res, wrSymChkK0.res]; omega)
          (hstU.trans (hstC0.trans hstK0))
          (by simp only [hp1, SymState.toState_pc, wrSymChkK0.res, E.eval, CmpOp.eval,
                hregC0 .x13 (by decide), hu13, hk0, show BitVec.ofNat 64 0 = 0#64 from rfl,
                beq_self_eq_true, ↓reduceIte]
              exact bv_reloc_off base _ _ _ rfl)
          (by rw [hp1_regs, hregC0 .x5 (by decide), hu5])
          (fun h => by omega)
          (fun h => by omega)
          (by rw [hp1_regs, hregC0 .x14 (by decide), hu14])
          (by rw [hp1_regs, hregC0 .x15 (by decide), hu15, ← hm'Eq])
          (by rw [hp1_regs, hregC0 .x26 (by decide), hu26])
          (by rw [hp1_regs, hp0_x28, hcnt0])
          (fun r hr => (hp1_regs r).trans (hregSP0 r hr)) hp1_mem
      · have hk1 : 1 ≤ remK := by omega
        have hneK0 : (BitVec.ofNat 64 remK == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega), show (0#64 : Word).toNat = 0 from rfl] at this; exact hk0 this
        have hp1pc : p1.pc = base + BitVec.ofNat 64 (4 * 27) := by
          simp only [hp1, SymState.toState_pc, wrSymChkK0.res, E.eval, CmpOp.eval,
            hregC0 .x13 (by decide), hu13, hneK0, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        -- `[27..31]` `ld x29, 0(x6); mul x29, x29, k; add x28, x28, x29; x31=1; beq x15, 1 -> [36]`
        have hsubC1 : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) wrCalc1 := by
          simpa [wrCalc1] using CodeAt.sub hcode 27 5 (by decide)
        have hstC1 := symRun_reloc wrSymCalc1 wrIndepCalc1 hsubC1 p1 hp1pc (by
          simp only [Result.obligs, wrSymCalc1.res, Oblig.all, Oblig.holds, E.eval, Addr.eval,
            hp1_regs, hregC0 .x6 (by decide), hu6 hk1, BitVec.add_zero]
          exact dp0_valid htbl8 htblHi (by omega : remK - 1 ≤ 11) (by omega : sCur - d ≤ 540) (by omega : w - 2 ≤ 128))
        set p2 := wrSymCalc1.res.st.toState p1 _ with hp2
        have hregC1 : RegsPreserved [.x28, .x29, .x31] p1 p2 := SymState.regsPreserved (by decide) p1 _
        have hp2_mem : ∀ a, p2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil wrMemCalc1, hp1_mem]
        have hp2_x28 : p2.getReg .x28 = BitVec.ofNat 64 (dpCnt w b remK 0 (sCur - d) + dpCnt w b remK 1 (sCur - d)) := by
          simp only [hp2, SymState.toState_getReg, wrSymCalc1.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
            hp1_regs, hp0_x28, hregC0 .x6 (by decide), hregC0 .x13 (by decide), hu6 hk1, hu13,
            BitVec.add_zero, hp1_mem]
          rw [dpCnt_1_read hdp hw2 (by omega) hk1 (by omega) (by omega), bv_ofNat_add]
        have hregSP2 : RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x26, .x28, .x29, .x30, .x31] s p2 :=
          fun r hr => (hregC1 r (by intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl <;> exact hr (by decide))).trans ((hp1_regs r).trans (hregSP0 r hr))
        rcases (by omega : m' = 1 ∨ m' = 2) with rfl | rfl
        · have hcnt1 : cnt = dpCnt w b remK 0 (sCur - d) + dpCnt w b remK 1 (sCur - d) := by rw [hcntEq]; rfl
          exact doCmp p2 _ _ (by dsimp only [wrSymCalc0.res, wrSymChkK0.res, wrSymCalc1.res]; omega)
            (by dsimp only [wrSymCalc0.res, wrSymChkK0.res, wrSymCalc1.res]; omega)
            (hstU.trans (hstC0.trans (hstK0.trans hstC1)))
            (by simp only [hp2, SymState.toState_pc, wrSymCalc1.res, E.eval, CmpOp.eval,
                  hp1_regs, hregC0 .x15 (by decide), hu15]
                simp only [show (BitVec.ofNat 64 1 == 1#64) = true from by decide, ↓reduceIte]
                exact bv_reloc_off base _ _ _ rfl)
            (by rw [hregC1 .x5 (by decide), hp1_regs, hregC0 .x5 (by decide), hu5])
            (fun h => by rw [hregC1 .x6 (by decide), hp1_regs, hregC0 .x6 (by decide), hu6 h])
            (fun h => by rw [hregC1 .x7 (by decide), hp1_regs, hregC0 .x7 (by decide), hu7 h])
            (by rw [hregC1 .x14 (by decide), hp1_regs, hregC0 .x14 (by decide), hu14])
            (by rw [hregC1 .x15 (by decide), hp1_regs, hregC0 .x15 (by decide), hu15, ← hm'Eq])
            (by rw [hregC1 .x26 (by decide), hp1_regs, hregC0 .x26 (by decide), hu26])
            (by rw [hp2_x28, hcnt1])
            hregSP2 hp2_mem
        · -- `m' = 2`: `st0 ≤ 2, cyc0 ≤ 2`! Check `[32]` `beq a6, 0 -> [36]`
          obtain ⟨hst0_2, hcyc0_2⟩ := hm'2 rfl
          have hp2pc : p2.pc = base + BitVec.ofNat 64 (4 * 32) := by
            simp only [hp2, SymState.toState_pc, wrSymCalc1.res, E.eval, CmpOp.eval,
              hp1_regs, hregC0 .x15 (by decide), hu15]
            simp only [show (BitVec.ofNat 64 2 == 1#64) = false from by decide, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          have hsubK2 : CodeAt image (base + BitVec.ofNat 64 (4 * 32)) wrChkK2 := by
            simpa [wrChkK2] using CodeAt.sub hcode 32 1 (by decide)
          have hstK2 := symRun_reloc wrSymChkK2 wrIndepChkK2 hsubK2 p2 hp2pc
            (by simp [Result.obligs, wrSymChkK2.res, Oblig.all])
          set p3 := wrSymChkK2.res.st.toState p2 _ with hp3
          have hp3_regs : ∀ r, p3.getReg r = p2.getReg r := fun r =>
            SymState.regsPreserved (clob := []) (by decide) p2 _ r (by simp)
          have hp3_mem : ∀ a, p3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil wrMemChkK2, hp2_mem]
          by_cases hklt2 : remK < 2
          · have hch0 : remK * (remK - 1) / 2 = 0 := by rcases (by omega : remK = 1) with rfl; decide
            have hdp2z : dpCnt w b remK 2 (sCur - d) = 0 := by
              rw [dpCnt_two_eq_mul_zero w b (by omega) remK (sCur - d), hch0]; simp
            have hcnt2 : cnt = dpCnt w b remK 0 (sCur - d) + dpCnt w b remK 1 (sCur - d) := by
              rw [hcntEq]; simp only [dpAtMost, hdp2z, Nat.add_zero]
            exact doCmp p3 _ _ (by dsimp only [wrSymCalc0.res, wrSymChkK0.res, wrSymCalc1.res, wrSymChkK2.res]; omega)
              (by dsimp only [wrSymCalc0.res, wrSymChkK0.res, wrSymCalc1.res, wrSymChkK2.res]; omega)
              (hstU.trans (hstC0.trans (hstK0.trans (hstC1.trans hstK2))))
              (by simp only [hp3, SymState.toState_pc, wrSymChkK2.res, E.eval, CmpOp.eval,
                    hregC1 .x16 (by decide), hp1_regs, hregC0 .x16 (by decide), hu16, hch0,
                    show BitVec.ofNat 64 0 = 0#64 from rfl, beq_self_eq_true, ↓reduceIte]
                  exact bv_reloc_off base _ _ _ rfl)
              (by rw [hp3_regs, hregC1 .x5 (by decide), hp1_regs, hregC0 .x5 (by decide), hu5])
              (fun h => by rw [hp3_regs, hregC1 .x6 (by decide), hp1_regs, hregC0 .x6 (by decide), hu6 h])
              (fun h => by omega)
              (by rw [hp3_regs, hregC1 .x14 (by decide), hp1_regs, hregC0 .x14 (by decide), hu14])
              (by rw [hp3_regs, hregC1 .x15 (by decide), hp1_regs, hregC0 .x15 (by decide), hu15, ← hm'Eq])
              (by rw [hp3_regs, hregC1 .x26 (by decide), hp1_regs, hregC0 .x26 (by decide), hu26])
              (by rw [hp3_regs, hp2_x28, hcnt2])
              (fun r hr => (hp3_regs r).trans (hregSP2 r hr)) hp3_mem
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
            have hp3pc : p3.pc = base + BitVec.ofNat 64 (4 * 33) := by
              simp only [hp3, SymState.toState_pc, wrSymChkK2.res, E.eval, CmpOp.eval,
                hregC1 .x16 (by decide), hp1_regs, hregC0 .x16 (by decide), hu16, hneCh,
                Bool.false_eq_true, ↓reduceIte]
              exact bv_reloc_off base _ _ _ rfl
            have hsubC2 : CodeAt image (base + BitVec.ofNat 64 (4 * 33)) wrCalc2 := by
              simpa [wrCalc2] using CodeAt.sub hcode 33 3 (by decide)
            have hstC2 := symRun_reloc wrSymCalc2 wrIndepCalc2 hsubC2 p3 hp3pc (by
              simp only [Result.obligs, wrSymCalc2.res, Oblig.all, Oblig.holds, E.eval, Addr.eval,
                hp3_regs, hregC1 .x7 (by decide), hp1_regs, hregC0 .x7 (by decide), hu7 hk2, BitVec.add_zero]
              exact dp0_valid htbl8 htblHi (by omega : remK - 2 ≤ 11) (by omega : sCur - d ≤ 540) (by omega : 2 * (w - 2) ≤ 128))
            set p4 := wrSymCalc2.res.st.toState p3 _ with hp4
            have hregC2 : RegsPreserved [.x28, .x30] p3 p4 := SymState.regsPreserved (by decide) p3 _
            have hp4_mem : ∀ a, p4.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil wrMemCalc2, hp3_mem]
            exact doCmp p4 _ _
              (by dsimp only [wrSymCalc0.res, wrSymChkK0.res, wrSymCalc1.res, wrSymChkK2.res, wrSymCalc2.res]; omega)
              (by dsimp only [wrSymCalc0.res, wrSymChkK0.res, wrSymCalc1.res, wrSymChkK2.res, wrSymCalc2.res]; omega)
              (hstU.trans (hstC0.trans (hstK0.trans (hstC1.trans (hstK2.trans hstC2)))))
              (by simp only [hp4, SymState.toState_pc, wrSymCalc2.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
              (by rw [hregC2 .x5 (by decide), hp3_regs, hregC1 .x5 (by decide), hp1_regs, hregC0 .x5 (by decide), hu5])
              (fun h => by rw [hregC2 .x6 (by decide), hp3_regs, hregC1 .x6 (by decide), hp1_regs, hregC0 .x6 (by decide), hu6 h])
              (fun h => by rw [hregC2 .x7 (by decide), hp3_regs, hregC1 .x7 (by decide), hp1_regs, hregC0 .x7 (by decide), hu7 h])
              (by rw [hregC2 .x14 (by decide), hp3_regs, hregC1 .x14 (by decide), hp1_regs, hregC0 .x14 (by decide), hu14])
              (by rw [hregC2 .x15 (by decide), hp3_regs, hregC1 .x15 (by decide), hp1_regs, hregC0 .x15 (by decide), hu15, ← hm'Eq])
              (by rw [hregC2 .x26 (by decide), hp3_regs, hregC1 .x26 (by decide), hp1_regs, hregC0 .x26 (by decide), hu26])
              (by simp only [hp4, SymState.toState_getReg, wrSymCalc2.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
                    hp3_regs, hp2_x28, hregC1 .x7 (by decide), hregC1 .x16 (by decide), hp1_regs,
                    hregC0 .x7 (by decide), hregC0 .x16 (by decide), hu7 hk2, hu16, BitVec.add_zero, hp3_mem, hcntEq]
                  rw [dpCnt_2_read hdp hw2 hw hk2 (by omega) (by omega), bv_ofNat_add]; rfl)
              (fun r hr => (hregC2 r (by intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> exact hr (by decide))).trans ((hp3_regs r).trans (hregSP2 r hr)))
              hp4_mem
  -- Entry `[20..21]`: `x15 = maxC; bne d, b -> [24]`
  have hsubI0 : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) wrInner0 := by
    simpa [wrInner0] using CodeAt.sub hcode 20 2 (by decide)
  have hstI0 := symRun_reloc wrSymInner0 wrIndepInner0 hsubI0 s hpc
    (by simp [Result.obligs, wrSymInner0.res, Oblig.all])
  set u0 := wrSymInner0.res.st.toState s _ with hu0
  have hregI0 : RegsPreserved [.x15] s u0 := SymState.regsPreserved (by decide) s _
  have hu0_mem : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil wrMemInner0 s _
  have hu0_x15 : u0.getReg .x15 = BitVec.ofNat 64 maxC := by
    simp only [hu0, SymState.toState_getReg, wrSymInner0.res, RegFile.get, E.eval, BinOp.eval, hx11, BitVec.add_zero]
  by_cases hdb : d = b
  · have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 22) := by
      simp only [hu0, SymState.toState_pc, wrSymInner0.res, E.eval, CmpOp.eval, hx14, hx22, b, hdb,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hsubB0 : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) wrBeq0 := by
      simpa [wrBeq0] using CodeAt.sub hcode 22 1 (by decide)
    have hstB0 := symRun_reloc wrSymBeq0 wrIndepBeq0 hsubB0 u0 hu0pc
      (by simp [Result.obligs, wrSymBeq0.res, Oblig.all])
    set u1 := wrSymBeq0.res.st.toState u0 _ with hu1
    have hu1_regs : ∀ r, u1.getReg r = u0.getReg r := fun r =>
      SymState.regsPreserved (clob := []) (by decide) u0 _ r (by simp)
    have hu1_mem : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil wrMemBeq0, hu0_mem]
    by_cases hc0 : maxC = 0
    · have hcnt0 : cnt = 0 := by simp [cnt, hdb, hc0]
      have hnotLt : ¬ rkR < cnt := by omega
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 38) := by
        simp only [hu1, SymState.toState_pc, wrSymBeq0.res, E.eval, CmpOp.eval,
          hregI0 .x11 (by decide), hx11, hc0, show BitVec.ofNat 64 0 = 0#64 from rfl,
          beq_self_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      obtain ⟨t, hstN, htpc, ht14, ht26, htPtr, hregT, hmemT⟩ := doNext u1 rkR hu1pc
        (by rw [hu1_regs, hregI0 .x5 (by decide), hx5])
        (fun h => by rw [hu1_regs, hregI0 .x6 (by decide), hx6 h])
        (fun h => by rw [hu1_regs, hregI0 .x7 (by decide), hx7 h])
        (by rw [hu1_regs, hregI0 .x14 (by decide), hx14])
        (by rw [hu1_regs, hregI0 .x26 (by decide), hx26])
        (fun r hr => (hu1_regs r).trans (hregI0 r (by intro hm; simp only [List.mem_singleton] at hm; subst hm; exact hr (by decide))))
        hu1_mem
      exact ⟨_, _, t,
        by simp only [hnotLt, ↓reduceIte]; dsimp only [wrSymInner0.res, wrSymBeq0.res]; omega,
        hstI0.trans (hstB0.trans hstN),
        by simp only [hnotLt, ↓reduceIte, htpc],
        fun h => absurd h hnotLt,
        by simp only [hnotLt, ↓reduceIte, ht14],
        by rw [if_neg hnotLt, hcnt0, Nat.sub_zero, ht26],
        fun _ => htPtr, hregT, hmemT⟩
    · have hne0 : (BitVec.ofNat 64 maxC == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), show (0#64 : Word).toNat = 0 from rfl] at this; exact hc0 this
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 23) := by
        simp only [hu1, SymState.toState_pc, wrSymBeq0.res, E.eval, CmpOp.eval,
          hregI0 .x11 (by decide), hx11, hne0, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubDec : CodeAt image (base + BitVec.ofNat 64 (4 * 23)) wrDecC := by
        simpa [wrDecC] using CodeAt.sub hcode 23 1 (by decide)
      have hstDec := symRun_reloc wrSymDecC wrIndepDecC hsubDec u1 hu1pc
        (by simp [Result.obligs, wrSymDecC.res, Oblig.all])
      set u2 := wrSymDecC.res.st.toState u1 _ with hu2
      have hregDec : RegsPreserved [.x15] u1 u2 := SymState.regsPreserved (by decide) u1 _
      have hu2_mem : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil wrMemDecC, hu1_mem]
      have hsub1 : BitVec.ofNat 64 maxC + 18446744073709551615#64 = BitVec.ofNat 64 (maxC - 1) := by
        rcases (by omega : maxC = 1 ∨ maxC = 2) with rfl | rfl <;> decide
      exact doCalc u2 (maxC - 1) _ _ (by omega)
        (by dsimp only [wrSymInner0.res, wrSymBeq0.res, wrSymDecC.res]; omega)
        (by dsimp only [wrSymInner0.res, wrSymBeq0.res, wrSymDecC.res]; omega)
        (fun h => by omega)
        (by rw [if_pos hdb]) (by dsimp only [cnt]; rw [if_pos hdb, if_neg hc0])
        (hstI0.trans (hstB0.trans hstDec))
        (by simp only [hu2, SymState.toState_pc, wrSymDecC.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by rw [hregDec .x5 (by decide), hu1_regs, hregI0 .x5 (by decide), hx5])
        (fun h => by rw [hregDec .x6 (by decide), hu1_regs, hregI0 .x6 (by decide), hx6 h])
        (fun h => by rw [hregDec .x7 (by decide), hu1_regs, hregI0 .x7 (by decide), hx7 h])
        (by rw [hregDec .x13 (by decide), hu1_regs, hregI0 .x13 (by decide), hx13])
        (by rw [hregDec .x14 (by decide), hu1_regs, hregI0 .x14 (by decide), hx14])
        (by simp only [hu2, SymState.toState_getReg, wrSymDecC.res, RegFile.get, E.eval, BinOp.eval,
              hu1_regs, hregI0 .x11 (by decide), hx11, hsub1])
        (by rw [hregDec .x16 (by decide), hu1_regs, hregI0 .x16 (by decide), hx16])
        (by rw [hregDec .x26 (by decide), hu1_regs, hregI0 .x26 (by decide), hx26])
        (fun r hr => (hregDec r (by intro hm; simp only [List.mem_singleton] at hm; subst hm; exact hr (by decide))).trans
          ((hu1_regs r).trans (hregI0 r (by intro hm; simp only [List.mem_singleton] at hm; subst hm; exact hr (by decide)))))
        hu2_mem
  · have hneB : (BitVec.ofNat 64 d != BitVec.ofNat 64 b) = true := by
      rw [bne_iff_ne]; intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact hdb this
    have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 24) := by
      simp only [hu0, SymState.toState_pc, wrSymInner0.res, E.eval, CmpOp.eval, hx14, hx22, b, hneB, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    exact doCalc u0 maxC _ _ hmax
      (by dsimp only [wrSymInner0.res]; omega) (by dsimp only [wrSymInner0.res]; omega)
      (fun _ => by dsimp only [wrSymInner0.res]; omega)
      (by rw [if_neg hdb]) (by dsimp only [cnt]; rw [if_neg hdb]) hstI0 hu0pc
      (by rw [hregI0 .x5 (by decide), hx5])
      (fun h => by rw [hregI0 .x6 (by decide), hx6 h])
      (fun h => by rw [hregI0 .x7 (by decide), hx7 h])
      (by rw [hregI0 .x13 (by decide), hx13])
      (by rw [hregI0 .x14 (by decide), hx14])
      hu0_x15
      (by rw [hregI0 .x16 (by decide), hx16])
      (by rw [hregI0 .x26 (by decide), hx26])
      (hregI0.mono (by decide)) hu0_mem

/-! ### Inner `d`-Loop (`[20..42] → [43]`) -/

private theorem wr_d_loop {image : Image} {base tblBase : Word}
    (hcode : CodeAt image base CODE_wots_unrank_right_c2)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {nh w V remK maxC sCur : Nat}
    (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 65) (hV : V ≤ 540)
    (hremK : remK < nh) (hmax : maxC ≤ 2) (hsV : sCur ≤ V) :
    ∀ rem d rkR, d + rem = w → rkR < dpAtMostSeg w (w - 2) remK maxC sCur d w →
      ∀ s : MachineState, Dp0InMem s tblBase nh w V →
      s.pc = base + BitVec.ofNat 64 (4 * 20) →
      s.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 1024 + 8 * (sCur - d)) →
      (1 ≤ remK → s.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 1024 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (w - 2))) →
      (2 ≤ remK → s.getReg .x7 = tblBase + BitVec.ofNat 64 (8192 * (remK - 2) + 1024 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (2 * (w - 2)))) →
      s.getReg .x11 = BitVec.ofNat 64 maxC →
      s.getReg .x13 = BitVec.ofNat 64 remK →
      s.getReg .x14 = BitVec.ofNat 64 d →
      s.getReg .x16 = BitVec.ofNat 64 (remK * (remK - 1) / 2) →
      s.getReg .x22 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x26 = BitVec.ofNat 64 rkR →
      let res := unrankAtMostFind w (w - 2) remK maxC sCur rkR d
      ∃ st cyc : Nat, ∃ t : MachineState,
        d ≤ res.1 ∧ res.1 ≤ sCur ∧ res.1 < w ∧
        st ≤ 23 * (res.1 - d) + 17 ∧ cyc ≤ 34 * (res.1 - d) + 28 ∧
        Steps image s st cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 43) ∧
        t.getReg .x14 = BitVec.ofNat 64 res.1 ∧
        t.getReg .x15 = BitVec.ofNat 64 (if res.1 = w - 2 then maxC - 1 else maxC) ∧
        t.getReg .x26 = BitVec.ofNat 64 res.2 ∧
        res.2 < dpAtMost w (w - 2) remK (if res.1 = w - 2 then maxC - 1 else maxC) (sCur - res.1) ∧
        (res.1 = w - 2 → 1 ≤ maxC) ∧
        RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x26, .x28, .x29, .x30, .x31] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro rem
  induction rem with
  | zero =>
    intro d rkR hdw hrk; unfold dpAtMostSeg at hrk; simp [show d = w by omega] at hrk
  | succ rem ih =>
    intro d rkR hdw hrk s hdp hpc hx5 hx6 hx7 hx11 hx13 hx14 hx16 hx22 hx26
    have hds : d ≤ sCur := by
      by_contra hlt; have hz := dpAtMostSeg_zero_above' w (w - 2) remK maxC sCur d w (by omega); omega
    have hrk64 : rkR < 2 ^ 64 := by
      have hsegLe : dpAtMostSeg w (w - 2) remK maxC sCur d w ≤ dpAtMost w (w - 2) (remK + 1) maxC sCur := by
        rw [← dpAtMostSeg_full' w (w - 2) remK maxC sCur hmax]; unfold dpAtMostSeg
        exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico (Nat.zero_le d) le_rfl)
      have hlt64 : dpAtMost w (w - 2) (remK + 1) maxC sCur < 2 ^ 64 :=
        dpAtMost_lt_2p64 hw2 hw (by omega : remK + 1 ≤ 11) hmax
      omega
    rw [dpAtMostSeg_succ' w (w - 2) remK maxC sCur d w (by omega), if_pos hds] at hrk
    set cnt := if d = w - 2 then (if maxC = 0 then 0 else dpAtMost w (w - 2) remK (maxC - 1) (sCur - d))
               else dpAtMost w (w - 2) remK maxC (sCur - d)
    obtain ⟨st1, cyc1, u, hbd1, hst1, hupc, hu15, hu14, hu26, huPtr, hreg1, hmem1⟩ :=
      wr_d_step hcode htbl8 htblHi hnh hw2 hw hV hremK hmax hsV (by omega) hds hrk64
        s hdp hpc hx5 hx6 hx7 hx11 hx13 hx14 hx16 hx22 hx26
    by_cases hlt : rkR < cnt
    · change (if rkR < cnt then _ else _) at hbd1
      change _ = base + BitVec.ofNat 64 (4 * (if rkR < cnt then 43 else 20)) at hupc
      change _ = BitVec.ofNat 64 (if rkR < cnt then d else d + 1) at hu14
      change _ = BitVec.ofNat 64 (if rkR < cnt then rkR else rkR - cnt) at hu26
      rw [if_pos hlt] at hbd1 hupc hu14 hu26
      have hres : unrankAtMostFind w (w - 2) remK maxC sCur rkR d = (d, rkR) := by
        rw [unrankAtMostFind, if_pos (by omega), if_pos hds, if_pos hlt]
      have hbdC : d = w - 2 → 1 ≤ maxC := by
        intro hdb; by_contra h0; have : maxC = 0 := by omega
        dsimp only [cnt] at hlt; rw [if_pos hdb, if_pos this] at hlt; omega
      have hrkNext : rkR < dpAtMost w (w - 2) remK (if d = w - 2 then maxC - 1 else maxC) (sCur - d) := by
        by_cases hdb : d = w - 2
        · have hc1 := hbdC hdb; rw [if_pos hdb]
          dsimp only [cnt] at hlt; rw [if_pos hdb, if_neg (by omega)] at hlt; exact hlt
        · rw [if_neg hdb]; dsimp only [cnt] at hlt; rw [if_neg hdb] at hlt; exact hlt
      exact ⟨st1, cyc1, u, by rw [hres], by rw [hres]; exact hds, by rw [hres]; omega,
        by rw [hres]; omega, by rw [hres]; omega, hst1, hupc,
        by rw [hres]; exact hu14, by rw [hres]; exact hu15 hlt, by rw [hres]; exact hu26,
        by rw [hres]; exact hrkNext, by rw [hres]; exact hbdC, hreg1, hmem1⟩
    · change (if rkR < cnt then _ else _) at hbd1
      change _ = base + BitVec.ofNat 64 (4 * (if rkR < cnt then 43 else 20)) at hupc
      change _ = BitVec.ofNat 64 (if rkR < cnt then d else d + 1) at hu14
      change _ = BitVec.ofNat 64 (if rkR < cnt then rkR else rkR - cnt) at hu26
      rw [if_neg hlt] at hbd1 hupc hu14 hu26
      have hrkRem : rkR - cnt < dpAtMostSeg w (w - 2) remK maxC sCur (d + 1) w := by omega
      have hd1s : d + 1 ≤ sCur := by
        by_contra hlt2; have hz := dpAtMostSeg_zero_above' w (w - 2) remK maxC sCur (d + 1) w (by omega); omega
      obtain ⟨hu5, hu6, hu7⟩ := huPtr hlt hd1s
      have hres : unrankAtMostFind w (w - 2) remK maxC sCur rkR d =
          unrankAtMostFind w (w - 2) remK maxC sCur (rkR - cnt) (d + 1) := by
        rw [unrankAtMostFind, if_pos (by omega), if_pos hds, if_neg hlt]
      obtain ⟨st2, cyc2, t, hdLo, hdHi, hdW, hst2Le, hcyc2Le, hst2, htpc, ht14, ht15, ht26,
              hrk2, hbd2, hreg2, hmem2⟩ :=
        ih (d + 1) (rkR - cnt) (by omega) hrkRem u
          (fun k hk => ⟨fun j hj => (hmem1 _).trans ((hdp k hk).1 j hj),
                        fun sv hsv => (hmem1 _).trans ((hdp k hk).2 sv hsv)⟩)
          hupc hu5 hu6 hu7
          (by rw [hreg1 .x11 (by decide), hx11])
          (by rw [hreg1 .x13 (by decide), hx13])
          hu14
          (by rw [hreg1 .x16 (by decide), hx16])
          (by rw [hreg1 .x22 (by decide), hx22])
          hu26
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
      · exact ht26
      · exact hrk2
      · exact hbd2

/-! ### Outer Digit Loop (`[7..50] → [51]`) -/

private theorem wr_outer_loop {image : Image} {base tblBase : Word}
    (hcode : CodeAt image base CODE_wots_unrank_right_c2)
    (htbl8 : tblBase.toNat % 8 = 0) (htblLo : 0x1320 ≤ tblBase.toNat)
    (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {l0 l1 w V : Nat} (hl0 : l0 ≤ 11) (hl1 : l1 ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 65) (hV : V ≤ 540) :
    ∀ rem j maxC sCur rkR, j + (rem + 1) = l1 → maxC ≤ 2 → sCur ≤ V →
      rkR < dpAtMost w (w - 2) (rem + 1) maxC sCur →
      ∀ s : MachineState, Dp0InMem s tblBase l1 w V →
      s.pc = base + BitVec.ofNat 64 (4 * 7) →
      s.getReg .x10 = BitVec.ofNat 64 sCur →
      s.getReg .x11 = BitVec.ofNat 64 maxC →
      s.getReg .x12 = BitVec.ofNat 64 j →
      s.getReg .x17 = BitVec.ofNat 64 (8192 + 8 * (w - 2)) →
      s.getReg .x19 = tblBase →
      s.getReg .x20 = BitVec.ofNat 64 l0 →
      s.getReg .x21 = BitVec.ofNat 64 l1 →
      s.getReg .x22 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x26 = BitVec.ofNat 64 rkR →
      s.getReg .x27 = ADDR_WOTS_DIGS →
      ∃ st cyc : Nat, ∃ t : MachineState,
        st ≤ 23 * sCur + 38 * (rem + 1) ∧ cyc ≤ 34 * sCur + 54 * (rem + 1) ∧
        Steps image s st cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 51) ∧
        (∀ i < rem + 1, t.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (l0 + j + i))) =
          BitVec.ofNat 64 ((unrankAtMost w (w - 2) (rem + 1) maxC sCur rkR).getD i 0)) ∧
        RegsPreserved wotsRightClob s t ∧
        MemEqOutside [(0x1260 + 8 * (l0 + j), 0x1260 + 8 * (l0 + l1))] s t := by
  intro rem
  induction rem with
  | zero =>
    intro j maxC sCur rkR hjl hmax hsV hrk s hdp hpc hx10 hx11 hx12 hx17 hx19 hx20 hx21 hx22 hx26 hx27
    have hsubO : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) wrOuter := by
      simpa [wrOuter] using CodeAt.sub hcode 7 13 (by decide)
    have hstO := symRun_reloc wrSymOuter wrIndepOuter hsubO s hpc
      (by simp [Result.obligs, wrSymOuter.res, Oblig.all])
    set u1 := wrSymOuter.res.st.toState s _ with hu1
    have hregO : RegsPreserved [.x5, .x6, .x7, .x13, .x14, .x16] s u1 := SymState.regsPreserved (by decide) s _
    have hmemO : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil wrMemOuter s _
    have hk_eq : BitVec.ofNat 64 l1 - BitVec.ofNat 64 j + 18446744073709551615#64 = BitVec.ofNat 64 0 := by
      rw [bv_ofNat_sub (by omega) (by omega), show l1 - j = 1 by omega]; decide
    have hs_shl := bv_shl3 sCur (by omega)
    have hu1_x5 : u1.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * 0 + 1024 + 8 * (sCur - 0)) := by
      simp only [hu1, SymState.toState_getReg, wrSymOuter.res, RegFile.get, E.eval, BinOp.eval,
        hx10, hx12, hx19, hx21, hk_eq, hs_shl]
      rw [show (BitVec.ofNat 64 0 <<< ((13#64 : Word).toNat % 64)) = 0#64 from rfl, BitVec.add_zero,
        BitVec.add_assoc, show (1024#64 : Word) = BitVec.ofNat 64 1024 from rfl, bv_ofNat_add]
      rfl
    have hu1_x13 : u1.getReg .x13 = BitVec.ofNat 64 0 := by
      simp only [hu1, SymState.toState_getReg, wrSymOuter.res, RegFile.get, E.eval, BinOp.eval, hx12, hx21, hk_eq]
    have hu1_x16 : u1.getReg .x16 = BitVec.ofNat 64 (0 * (0 - 1) / 2) := by
      simp only [hu1, SymState.toState_getReg, wrSymOuter.res, RegFile.get, E.eval, BinOp.eval,
        hx12, hx21, hk_eq, BitVec.zero_mul]; decide
    obtain ⟨stD, cycD, u2, _, hdLeS, hdLtW, hstDLe, hcycDLe, hstD, hu2pc, hu2_14, hu2_15, hu2_26,
            _, _, hregD, hmemD⟩ :=
      wr_d_loop hcode htbl8 htblHi hl1 hw2 hw hV (remK := 0) (by omega) hmax hsV w 0 rkR (by omega)
        (by rw [dpAtMostSeg_full' _ _ _ _ _ hmax]; exact hrk) u1
        (fun k hk => ⟨fun i hi => (hmemO _).trans ((hdp k hk).1 i hi),
                      fun sv hsv => (hmemO _).trans ((hdp k hk).2 sv hsv)⟩)
        (by simp only [hu1, SymState.toState_pc, wrSymOuter.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        hu1_x5 (fun h => by omega) (fun h => by omega)
        (by rw [hregO .x11 (by decide), hx11]) hu1_x13
        (by simp only [hu1, SymState.toState_getReg, wrSymOuter.res, RegFile.get, E.eval])
        hu1_x16
        (by rw [hregO .x22 (by decide), hx22])
        (by rw [hregO .x26 (by decide), hx26])
    set res := unrankAtMostFind w (w - 2) 0 maxC sCur rkR 0
    have hl0j_shl := bv_shl3 (l0 + j) (by omega)
    have hregSU2 : RegsPreserved wotsRightClob s u2 :=
      (hregO.mono (by decide)).trans (hregD.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 j := by rw [hregD .x12 (by decide), hregO .x12 (by decide), hx12]
    have hu2_20 : u2.getReg .x20 = BitVec.ofNat 64 l0 := by rw [hregSU2 .x20 (by decide), hx20]
    have hu2_21 : u2.getReg .x21 = BitVec.ofNat 64 l1 := by rw [hregSU2 .x21 (by decide), hx21]
    have hu2_27 : u2.getReg .x27 = ADDR_WOTS_DIGS := by rw [hregSU2 .x27 (by decide), hx27]
    have hjVal : accessValid (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (l0 + j))) 8 = true := by
      have hto : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (l0 + j))).toNat = 0x1260 + 8 * (l0 + j) := by
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : 8 * (l0 + j) < 2 ^ 64)]
        exact Nat.mod_eq_of_lt (by omega : 4704 + 8 * (l0 + j) < 2 ^ 64)
      exact accessValid_of_nat _ 8 (by rw [hto]; unfold MEMORY_BYTES; omega) (by rw [hto]; omega)
    have hsubCh : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) wrChosen := by
      simpa [wrChosen] using CodeAt.sub hcode 43 8 (by decide)
    have hstCh := symRun_reloc wrSymChosen wrIndepChosen hsubCh u2 hu2pc (by
      simp only [Result.obligs, wrSymChosen.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, BinOp.eval,
        hu2_12, hu2_20, hu2_27, bv_ofNat_add l0 j, hl0j_shl, BitVec.add_zero]
      exact hjVal)
    set t := wrSymChosen.res.st.toState u2 _ with ht
    have hregCh : RegsPreserved [.x10, .x11, .x12, .x29] u2 t := SymState.regsPreserved (by decide) u2 _
    have hultEnd : BitVec.ult (BitVec.ofNat 64 j + 1#64) (BitVec.ofNat 64 l1) = false := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add,
        BitVec.ult_eq_decide, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      exact decide_eq_false (by omega)
    refine ⟨_, _, t,
      by dsimp only [wrSymOuter.res, wrSymChosen.res]; omega,
      by dsimp only [wrSymOuter.res, wrSymChosen.res]; omega,
      hstO.trans (hstD.trans hstCh),
      by simp only [ht, SymState.toState_pc, wrSymChosen.res, E.eval, BinOp.eval, CmpOp.eval,
           hu2_12, hu2_21, hultEnd, Bool.false_eq_true, ↓reduceIte]
         exact bv_reloc_off base _ _ _ rfl,
      fun i hi => by
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [Nat.add_zero, unrankAtMost, List.getD_cons_zero, ht, SymState.toState_getMem,
          wrSymChosen.res, memEval, E.eval, Addr.eval, BinOp.eval, hu2_12, hu2_20, hu2_27, hu2_14,
          bv_ofNat_add l0 j, hl0j_shl, BitVec.add_zero, beq_self_eq_true, ↓reduceIte]; rfl,
      hregSU2.trans (hregCh.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have hne : a ≠ ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (l0 + j)) := by
          intro heq; have h1 := ha (0x1260 + 8 * (l0 + j), 0x1260 + 8 * (l0 + l1)) (by simp)
          have h2 : a.toNat = 0x1260 + 8 * (l0 + j) := by
            rw [heq, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : 8 * (l0 + j) < 2 ^ 64)]
            exact Nat.mod_eq_of_lt (by omega : 4704 + 8 * (l0 + j) < 2 ^ 64)
          omega
        simp only [ht, SymState.toState_getMem, wrSymChosen.res, memEval, E.eval, Addr.eval, BinOp.eval,
          hu2_12, hu2_20, hu2_27, bv_ofNat_add l0 j, hl0j_shl, BitVec.add_zero, beq_iff_eq, hne, ↓reduceIte,
          hmemD a, hmemO a]⟩
  | succ rem ih =>
    intro j maxC sCur rkR hjl hmax hsV hrk s hdp hpc hx10 hx11 hx12 hx17 hx19 hx20 hx21 hx22 hx26 hx27
    set k := rem + 1
    have hsubO : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) wrOuter := by
      simpa [wrOuter] using CodeAt.sub hcode 7 13 (by decide)
    have hstO := symRun_reloc wrSymOuter wrIndepOuter hsubO s hpc
      (by simp [Result.obligs, wrSymOuter.res, Oblig.all])
    set u1 := wrSymOuter.res.st.toState s _ with hu1
    have hregO : RegsPreserved [.x5, .x6, .x7, .x13, .x14, .x16] s u1 := SymState.regsPreserved (by decide) s _
    have hmemO : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil wrMemOuter s _
    have hk_eq : BitVec.ofNat 64 l1 - BitVec.ofNat 64 j + 18446744073709551615#64 = BitVec.ofNat 64 k := by
      rw [bv_ofNat_sub (by omega) (by omega),
        show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
        bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
        bv_ofNat_toNat_of_lt (by omega)]
      congr 1; omega
    have hk_eq2 : BitVec.ofNat 64 l1 - BitVec.ofNat 64 j + 18446744073709551614#64 =
        BitVec.ofNat 64 k + 18446744073709551615#64 := by
      have h1 : (18446744073709551614#64 : Word) = 18446744073709551615#64 + 18446744073709551615#64 := by decide
      rw [h1, ← BitVec.add_assoc, hk_eq]
    have hk_shl := bv_shl13 k (by omega)
    have hs_shl := bv_shl3 sCur (by omega)
    have hu1_x5 : u1.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * k + 1024 + 8 * (sCur - 0)) := by
      simp only [hu1, SymState.toState_getReg, wrSymOuter.res, RegFile.get, E.eval, BinOp.eval,
        hx10, hx12, hx19, hx21, hk_eq, hk_shl, hs_shl]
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
      simp only [hu1, SymState.toState_getReg, wrSymOuter.res, RegFile.get, E.eval, BinOp.eval,
        hx10, hx12, hx17, hx19, hx21, hk_eq, hk_shl, hs_shl, Nat.sub_zero]
      rw [BitVec.add_assoc, BitVec.add_assoc, show (1024#64 : Word) = BitVec.ofNat 64 1024 from rfl,
        bv_ofNat_add, bv_ofNat_add, show 8192 * k + (1024 + 8 * sCur) = 8192 * k + 1024 + 8 * sCur by omega]
      exact hstride_sub1
    have hu1_x7 : 2 ≤ k → u1.getReg .x7 =
        tblBase + BitVec.ofNat 64 (8192 * (k - 2) + 1024 + 8 * (sCur - 0)) - BitVec.ofNat 64 (8 * (2 * (w - 2))) := by
      intro hk2
      simp only [hu1, SymState.toState_getReg, wrSymOuter.res, RegFile.get, E.eval, BinOp.eval,
        hx10, hx12, hx17, hx19, hx21, hk_eq, hk_shl, hs_shl, Nat.sub_zero]
      rw [BitVec.add_assoc, BitVec.add_assoc, show (1024#64 : Word) = BitVec.ofNat 64 1024 from rfl,
        bv_ofNat_add, bv_ofNat_add, show 8192 * k + (1024 + 8 * sCur) = 8192 * k + 1024 + 8 * sCur by omega,
        hstride_sub1]
      exact hstride_sub2 hk2
    have hu1_x13 : u1.getReg .x13 = BitVec.ofNat 64 k := by
      simp only [hu1, SymState.toState_getReg, wrSymOuter.res, RegFile.get, E.eval, BinOp.eval, hx12, hx21, hk_eq]
    have hu1_x16 : u1.getReg .x16 = BitVec.ofNat 64 (k * (k - 1) / 2) := by
      simp only [hu1, SymState.toState_getReg, wrSymOuter.res, RegFile.get, E.eval, BinOp.eval,
        hx12, hx21, hk_eq, hk_eq2]
      exact choose2_bv k (by omega)
    obtain ⟨stD, cycD, u2, _, hdLeS, hdLtW, hstDLe, hcycDLe, hstD, hu2pc, hu2_14, hu2_15, hu2_26,
            hrkNext, _, hregD, hmemD⟩ :=
      wr_d_loop hcode htbl8 htblHi hl1 hw2 hw hV (remK := k) (by omega) hmax hsV w 0 rkR (by omega)
        (by rw [dpAtMostSeg_full' _ _ _ _ _ hmax]; exact hrk) u1
        (fun m hm => ⟨fun i hi => (hmemO _).trans ((hdp m hm).1 i hi),
                      fun sv hsv => (hmemO _).trans ((hdp m hm).2 sv hsv)⟩)
        (by simp only [hu1, SymState.toState_pc, wrSymOuter.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        hu1_x5 hu1_x6 hu1_x7
        (by rw [hregO .x11 (by decide), hx11]) hu1_x13
        (by simp only [hu1, SymState.toState_getReg, wrSymOuter.res, RegFile.get, E.eval])
        hu1_x16
        (by rw [hregO .x22 (by decide), hx22])
        (by rw [hregO .x26 (by decide), hx26])
    set res := unrankAtMostFind w (w - 2) k maxC sCur rkR 0
    set nc := if res.1 = w - 2 then maxC - 1 else maxC
    have hl0j_shl := bv_shl3 (l0 + j) (by omega)
    have hregSU2 : RegsPreserved wotsRightClob s u2 :=
      (hregO.mono (by decide)).trans (hregD.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 j := by rw [hregD .x12 (by decide), hregO .x12 (by decide), hx12]
    have hu2_10 : u2.getReg .x10 = BitVec.ofNat 64 sCur := by rw [hregD .x10 (by decide), hregO .x10 (by decide), hx10]
    have hu2_17 : u2.getReg .x17 = BitVec.ofNat 64 (8192 + 8 * (w - 2)) := by rw [hregD .x17 (by decide), hregO .x17 (by decide), hx17]
    have hu2_19 : u2.getReg .x19 = tblBase := by rw [hregSU2 .x19 (by decide), hx19]
    have hu2_20 : u2.getReg .x20 = BitVec.ofNat 64 l0 := by rw [hregSU2 .x20 (by decide), hx20]
    have hu2_21 : u2.getReg .x21 = BitVec.ofNat 64 l1 := by rw [hregSU2 .x21 (by decide), hx21]
    have hu2_22 : u2.getReg .x22 = BitVec.ofNat 64 (w - 2) := by rw [hregSU2 .x22 (by decide), hx22]
    have hu2_27 : u2.getReg .x27 = ADDR_WOTS_DIGS := by rw [hregSU2 .x27 (by decide), hx27]
    have hjVal : accessValid (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (l0 + j))) 8 = true := by
      have hto : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (l0 + j))).toNat = 0x1260 + 8 * (l0 + j) := by
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : 8 * (l0 + j) < 2 ^ 64)]
        exact Nat.mod_eq_of_lt (by omega : 4704 + 8 * (l0 + j) < 2 ^ 64)
      exact accessValid_of_nat _ 8 (by rw [hto]; unfold MEMORY_BYTES; omega) (by rw [hto]; omega)
    have hsubCh : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) wrChosen := by
      simpa [wrChosen] using CodeAt.sub hcode 43 8 (by decide)
    have hstCh := symRun_reloc wrSymChosen wrIndepChosen hsubCh u2 hu2pc (by
      simp only [Result.obligs, wrSymChosen.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, BinOp.eval,
        hu2_12, hu2_20, hu2_27, bv_ofNat_add l0 j, hl0j_shl, BitVec.add_zero]
      exact hjVal)
    set u3 := wrSymChosen.res.st.toState u2 _ with hu3
    have hregCh : RegsPreserved [.x10, .x11, .x12, .x29] u2 u3 := SymState.regsPreserved (by decide) u2 _
    have hmemCh : MemEqOutside [(0x1260 + 8 * (l0 + j), 0x1260 + 8 * (l0 + j + 1))] s u3 := by
      intro a ha
      have hne : a ≠ ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (l0 + j)) := by
        intro heq; have h1 := ha (0x1260 + 8 * (l0 + j), 0x1260 + 8 * (l0 + j + 1)) (by simp)
        have h2 : a.toNat = 0x1260 + 8 * (l0 + j) := by
          rw [heq, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : 8 * (l0 + j) < 2 ^ 64)]
          exact Nat.mod_eq_of_lt (by omega : 4704 + 8 * (l0 + j) < 2 ^ 64)
        omega
      simp only [hu3, SymState.toState_getMem, wrSymChosen.res, memEval, E.eval, Addr.eval, BinOp.eval,
        hu2_12, hu2_20, hu2_27, bv_ofNat_add l0 j, hl0j_shl, BitVec.add_zero, beq_iff_eq, hne, ↓reduceIte,
        hmemD a, hmemO a]
    have hultCont : BitVec.ult (BitVec.ofNat 64 j + 1#64) (BitVec.ofNat 64 l1) = true := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add,
        BitVec.ult_eq_decide, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      exact decide_eq_true (by omega)
    have hdp3 : Dp0InMem u3 tblBase l1 w V :=
      Dp0InMem.of_memEqOutside hdp hmemCh (by omega) hl1 htblHi (by
        intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
        exact Or.inl (by omega))
    obtain ⟨stR, cycR, t, hstRLe, hcycRLe, hstR, htpc, htDigs, hregR, hmemR⟩ :=
      ih (j + 1) nc (sCur - res.1) res.2 (by omega) (by dsimp only [nc]; split_ifs <;> omega) (by omega) hrkNext
        u3 hdp3
        (by simp only [hu3, SymState.toState_pc, wrSymChosen.res, E.eval, BinOp.eval, CmpOp.eval,
              hu2_12, hu2_21, hultCont, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl)
        (by simp only [hu3, SymState.toState_getReg, wrSymChosen.res, RegFile.get, E.eval, BinOp.eval,
              hu2_10, hu2_14, bv_ofNat_sub hdLeS (by omega)])
        (by simp only [hu3, SymState.toState_getReg, wrSymChosen.res, RegFile.get, E.eval, BinOp.eval,
              hu2_15, BitVec.add_zero])
        (by simp only [hu3, SymState.toState_getReg, wrSymChosen.res, RegFile.get, E.eval, BinOp.eval,
              hu2_12, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add])
        (by rw [hregCh .x17 (by decide), hu2_17])
        (by rw [hregCh .x19 (by decide), hu2_19])
        (by rw [hregCh .x20 (by decide), hu2_20])
        (by rw [hregCh .x21 (by decide), hu2_21])
        (by rw [hregCh .x22 (by decide), hu2_22])
        (by rw [hregCh .x26 (by decide), hu2_26])
        (by rw [hregCh .x27 (by decide), hu2_27])
    have hmemAll : MemEqOutside [(0x1260 + 8 * (l0 + j), 0x1260 + 8 * (l0 + l1))] s t := by
      intro a ha
      have hOut := ha (0x1260 + 8 * (l0 + j), 0x1260 + 8 * (l0 + l1)) (by simp)
      have h1 := hmemCh a (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; omega)
      have h2 := hmemR a (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; omega)
      exact h2.trans h1
    have htAll : ∀ i < rem + 2, t.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (l0 + j + i))) =
        BitVec.ofNat 64 ((unrankAtMost w (w - 2) (rem + 2) maxC sCur rkR).getD i 0) := by
      intro i hi
      cases i with
      | zero =>
        simp only [Nat.add_zero, unrankAtMost, List.getD_cons_zero]
        have hPres : t.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (l0 + j))) =
            u3.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (l0 + j))) :=
          hmemR _ (by
            intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
            have hto : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (l0 + j))).toNat = 0x1260 + 8 * (l0 + j) := by
              rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : 8 * (l0 + j) < 2 ^ 64)]
              exact Nat.mod_eq_of_lt (by omega : 4704 + 8 * (l0 + j) < 2 ^ 64)
            omega)
        rw [hPres]
        simp only [hu3, SymState.toState_getMem, wrSymChosen.res, memEval, E.eval, Addr.eval, BinOp.eval,
          hu2_12, hu2_20, hu2_27, hu2_14, bv_ofNat_add l0 j, hl0j_shl, BitVec.add_zero, beq_self_eq_true, ↓reduceIte]; rfl
      | succ i' =>
        have hsub := htDigs i' (by omega)
        rw [show l0 + (j + 1) + i' = l0 + j + (i' + 1) by omega] at hsub
        rw [hsub]; conv_rhs => rw [unrankAtMost]
        rw [list_getD_cons_of_lt _ _ _ (i' + 1) (by omega), Nat.add_sub_cancel]
    exact ⟨_, _, t,
      by dsimp only [wrSymOuter.res, wrSymChosen.res]; omega,
      by dsimp only [wrSymOuter.res, wrSymChosen.res]; omega,
      ((hstO.trans hstD).trans hstCh).trans hstR,
      htpc, htAll,
      (hregSU2.trans (hregCh.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans hregR (fun _ h => h) (fun _ h => h),
      hmemAll⟩

/-- Complete specification of `CODE_wots_unrank_right_c2` (52 instructions, shared by Verify and Sign). -/
theorem wots_unrank_right_c2_spec {image : Image} {base tblBase : Word}
    (hcode : CodeAt image base CODE_wots_unrank_right_c2)
    (htbl8 : tblBase.toNat % 8 = 0) (htblLo : 0x1320 ≤ tblBase.toNat)
    (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {l0 l1 w V cL s0 rB : Nat}
    (hl0 : l0 ≤ 11) (hl1Pos : 1 ≤ l1) (hl1 : l1 ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 65) (hV : V ≤ 540)
    (hcL : cL ≤ 2) (hs0 : s0 ≤ V) (hrB : rB < dpAtMost w (w - 2) l1 (2 - cL) (V - s0))
    (s : MachineState) (hdp : Dp0InMem s tblBase l1 w V)
    (hpc  : s.pc = base)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 V)
    (hx19 : s.getReg .x19 = tblBase)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 l0)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 l1)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (w - 2))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 s0)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 cL)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 rB)
    (hx27 : s.getReg .x27 = ADDR_WOTS_DIGS) :
    ∃ st cyc : Nat, ∃ t : MachineState,
      st ≤ 23 * (V - s0) + 38 * l1 + 8 ∧ cyc ≤ 34 * (V - s0) + 54 * l1 + 8 ∧
      Steps image s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ i < l1, t.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (l0 + i))) =
        BitVec.ofNat 64 ((unrankAtMost w (w - 2) l1 (2 - cL) (V - s0) rB).getD i 0)) ∧
      RegsPreserved wotsRightClob s t ∧
      MemEqOutside [(0x1260 + 8 * l0, 0x1260 + 8 * (l0 + l1))] s t := by
  have hsubI : CodeAt image (base + BitVec.ofNat 64 (4 * 0)) wrInit := by
    simpa [wrInit, sliceCode] using CodeAt.sub hcode 0 7 (by decide)
  have hstI := symRun_reloc wrSymInit wrIndepInit hsubI s (by simpa using hpc)
    (by simp [Result.obligs, wrSymInit.res, Oblig.all])
  set s1 := wrSymInit.res.st.toState s _ with hs1
  have hregI : RegsPreserved [.x5, .x10, .x11, .x12, .x17, .x31] s s1 := SymState.regsPreserved (by decide) s _
  have hmemI : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil wrMemInit s _
  have hbshl := bv_shl3 (w - 2) (by omega)
  obtain ⟨stO, cycO, s2, hstOLe, hcycOLe, hstO, hs2pc, hs2Digs, hregO, hmemO⟩ :=
    wr_outer_loop hcode htbl8 htblLo htblHi hl0 hl1 hw2 hw hV (l1 - 1) 0 (2 - cL) (V - s0) rB
      (by omega) (by omega) (by omega) (by rwa [show l1 - 1 + 1 = l1 by omega]) s1
      (fun k hk => ⟨fun i hi => (hmemI _).trans ((hdp k hk).1 i hi),
                    fun sv hsv => (hmemI _).trans ((hdp k hk).2 sv hsv)⟩)
      (by simp only [hs1, SymState.toState_pc, wrSymInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp only [hs1, SymState.toState_getReg, wrSymInit.res, RegFile.get, E.eval, BinOp.eval,
            hx18, hx23, bv_ofNat_sub hs0 (by omega)])
      (by simp only [hs1, SymState.toState_getReg, wrSymInit.res, RegFile.get, E.eval, BinOp.eval,
            hx24, show (2#64 : Word) = BitVec.ofNat 64 2 from rfl, bv_ofNat_sub hcL (by decide)])
      (by simp only [hs1, SymState.toState_getReg, wrSymInit.res, RegFile.get, E.eval])
      (by simp only [hs1, SymState.toState_getReg, wrSymInit.res, RegFile.get, E.eval, BinOp.eval,
            hx22, hbshl]; rw [show (8192#64 : Word) = BitVec.ofNat 64 8192 from rfl, bv_ofNat_add]; congr 1; omega)
      (by rw [hregI .x19 (by decide), hx19])
      (by rw [hregI .x20 (by decide), hx20])
      (by rw [hregI .x21 (by decide), hx21])
      (by rw [hregI .x22 (by decide), hx22])
      (by rw [hregI .x26 (by decide), hx26])
      (by rw [hregI .x27 (by decide), hx27])
  have hret := Steps.of_ret hcode 51 rfl s2 hs2pc
  set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
  have hregAll : RegsPreserved wotsRightClob s t := by
    intro r hr; change s2.getReg r = s.getReg r
    exact (hregO r hr).trans (hregI r (by intro hm; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  refine ⟨_, _, t,
    by dsimp only [wrSymInit.res]; omega,
    by dsimp only [wrSymInit.res]; omega,
    (hstI.trans hstO).trans hret,
    by change s2.getReg .x1 &&& ~~~1#64 = _; have hx1 : s2.getReg .x1 = s.getReg .x1 := hregAll .x1 (by decide); rw [hx1],
    fun i hi => by
      have h1 := hs2Digs i (by omega)
      simp only [Nat.add_zero, show l1 - 1 + 1 = l1 by omega] at h1
      exact h1,
    hregAll,
    fun a ha => by
      change s2.getMem a = s.getMem a
      rw [hmemO a (by simpa using ha), hmemI a]⟩

end ShrincsGolfCandidate.M167_2832.Machine.WotsC2Right
