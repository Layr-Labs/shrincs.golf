import ShrincsGolfCandidate.M167_2832.Machine.VfWotsMath
import ShrincsGolfCandidate.M167_2832.Machine.MemPreds

/-!
# `M167_2832` WOTS+C MitM Unranking: Left & Right Half Loops (`VfUnrankWotsLeft.lean`)

Proves the two lexicographic half-unranking loops in `CODE_unrank_wots_mitm` (`0x17ec`):
1. `uwm_L_loop_spec` (`[132..169]`): unranks `WotsCode.unrankExact w (w - 2) l0 c0 s0 rkL`
   into `ADDR_WOTS_DIGS[0..l0-1]` with sharp cycle bound `≤ 14 * s0 + 27 * l0`.
2. `uwm_R_loop_spec` (`[174..212]`): unranks `WotsCode.unrankAtMost w (w - 2) l1 maxC s1 rkR`
   into `ADDR_WOTS_DIGS[l0..l0+l1-1]` with sharp cycle bound `≤ 16 * s1 + 30 * l1`.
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

def uwmLClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x25, .x28, .x29]

/-! ### Shared Arithmetic Helpers -/

private theorem bv_sub8_ofNat {n : Nat} (h1 : 8 ≤ n) (h2 : n < 2 ^ 64) :
    BitVec.ofNat 64 n + (18446744073709551608#64 : Word) = BitVec.ofNat 64 (n - 8) := by
  rw [show (18446744073709551608#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 8) from rfl,
    bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt h2]; omega), bv_ofNat_toNat_of_lt h2]

private theorem dp0_addr_toNat {tblBase : Word} (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {k sv d : Nat} (hk : k ≤ 11) (hsv : sv ≤ 560) (hd : d ≤ 64) :
    (tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * d)).toNat =
      tblBase.toNat + (8192 * k + 512 + 8 * sv - 8 * d) := by
  rw [add_sub_assoc, bv_ofNat_sub (by omega) (by omega), BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
  exact Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at htblHi; omega)

private theorem dp0_valid {tblBase : Word} (htbl8 : tblBase.toNat % 8 = 0)
    (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {k sv d : Nat} (hk : k ≤ 11) (hsv : sv ≤ 560) (hd : d ≤ 64) :
    accessValid (tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * d)) 8 = true := by
  have h := dp0_addr_toNat htblHi hk hsv hd
  exact accessValid_of_nat _ 8 (by rw [h]; unfold MEMORY_BYTES at *; omega) (by rw [h]; omega)

private theorem dp0_valid0 {tblBase : Word} (htbl8 : tblBase.toNat % 8 = 0)
    (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {k sv : Nat} (hk : k ≤ 11) (hsv : sv ≤ 560) :
    accessValid (tblBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv)) 8 = true := by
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

private theorem dpAtMostSeg_full' (w b k maxC s : Nat) (hmax : maxC ≤ 1) :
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

private theorem list_getD_cons_of_lt {α : Type} (x : α) (xs : List α) (d : α) (j : Nat) (hj : 0 < j) :
    (x :: xs).getD j d = xs.getD (j - 1) d := by
  cases j with
  | zero => omega
  | succ j' => simp

/-! ### Part 1: Left Half (`[132..169]`) — Exact `c ∈ {0, 1}` -/

private def uwmLInit   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 124 12
private def uwmLD0     : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 136 1
private def uwmLBeq0   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 137 1
private def uwmLBeq1   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 138 2
private def uwmLBSub   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 140 2
private def uwmLPickB  : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 142 2
private def uwmLNotB   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 144 1
private def uwmLC0     : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 145 2
private def uwmLC1Chk  : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 147 1
private def uwmLC1Ld   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 148 2
private def uwmLCmp    : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 150 1
private def uwmLSub    : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 151 1
private def uwmLDNext  : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 152 4
private def uwmLPicked : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 156 6

shrincs_block uwmSymLInit   := symRun {} uwmLInit   0x1000#64 16
shrincs_block uwmSymLD0     := symRun {} uwmLD0     0x1000#64 4
shrincs_block uwmSymLBeq0   := symRun {} uwmLBeq0   0x1000#64 4
shrincs_block uwmSymLBeq1   := symRun {} uwmLBeq1   0x1000#64 4
shrincs_block uwmSymLBSub   := symRun {} uwmLBSub   0x1000#64 4
shrincs_block uwmSymLPickB  := symRun {} uwmLPickB  0x1000#64 4
shrincs_block uwmSymLNotB   := symRun {} uwmLNotB   0x1000#64 4
shrincs_block uwmSymLC0     := symRun {} uwmLC0     0x1000#64 4
shrincs_block uwmSymLC1Chk  := symRun {} uwmLC1Chk  0x1000#64 4
shrincs_block uwmSymLC1Ld   := symRun {} uwmLC1Ld   0x1000#64 4
shrincs_block uwmSymLCmp    := symRun {} uwmLCmp    0x1000#64 4
shrincs_block uwmSymLSub    := symRun {} uwmLSub    0x1000#64 4
shrincs_block uwmSymLDNext  := symRun {} uwmLDNext  0x1000#64 6
shrincs_block uwmSymLPicked := symRun {} uwmLPicked 0x1000#64 10

private theorem uwmIndepLInit   : allPcIndep uwmLInit   = true := rfl
private theorem uwmIndepLD0     : allPcIndep uwmLD0     = true := rfl
private theorem uwmIndepLBeq0   : allPcIndep uwmLBeq0   = true := rfl
private theorem uwmIndepLBeq1   : allPcIndep uwmLBeq1   = true := rfl
private theorem uwmIndepLBSub   : allPcIndep uwmLBSub   = true := rfl
private theorem uwmIndepLPickB  : allPcIndep uwmLPickB  = true := rfl
private theorem uwmIndepLNotB   : allPcIndep uwmLNotB   = true := rfl
private theorem uwmIndepLC0     : allPcIndep uwmLC0     = true := rfl
private theorem uwmIndepLC1Chk  : allPcIndep uwmLC1Chk  = true := rfl
private theorem uwmIndepLC1Ld   : allPcIndep uwmLC1Ld   = true := rfl
private theorem uwmIndepLCmp    : allPcIndep uwmLCmp    = true := rfl
private theorem uwmIndepLSub    : allPcIndep uwmLSub    = true := rfl
private theorem uwmIndepLDNext  : allPcIndep uwmLDNext  = true := rfl
private theorem uwmIndepLPicked : allPcIndep uwmLPicked = true := rfl

private theorem uwmMemLInit   : uwmSymLInit.res.st.mem  = [] := rfl
private theorem uwmMemLD0     : uwmSymLD0.res.st.mem    = [] := rfl
private theorem uwmMemLBeq0   : uwmSymLBeq0.res.st.mem  = [] := rfl
private theorem uwmMemLBeq1   : uwmSymLBeq1.res.st.mem  = [] := rfl
private theorem uwmMemLBSub   : uwmSymLBSub.res.st.mem  = [] := rfl
private theorem uwmMemLPickB  : uwmSymLPickB.res.st.mem = [] := rfl
private theorem uwmMemLNotB   : uwmSymLNotB.res.st.mem  = [] := rfl
private theorem uwmMemLC0     : uwmSymLC0.res.st.mem    = [] := rfl
private theorem uwmMemLC1Chk  : uwmSymLC1Chk.res.st.mem = [] := rfl
private theorem uwmMemLC1Ld   : uwmSymLC1Ld.res.st.mem  = [] := rfl
private theorem uwmMemLCmp    : uwmSymLCmp.res.st.mem   = [] := rfl
private theorem uwmMemLSub    : uwmSymLSub.res.st.mem   = [] := rfl
private theorem uwmMemLDNext  : uwmSymLDNext.res.st.mem = [] := rfl

/-- Single `d`-iteration of `uwm_L_d` (`[144..163]`): either picks `d` (`→ [164]`) or advances to `d + 1` (`→ [144]`). -/
private theorem uwm_L_d_step {image : Image} {base tblBase : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {nh w V remK cCur sCur rkL d : Nat}
    (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 65) (hV : V ≤ 560)
    (hremK : remK + 1 ≤ nh) (hc : cCur ≤ 1) (hsV : sCur ≤ V) (hdw : d < w) (hds : d ≤ sCur)
    (hrk64 : rkL < 2 ^ 64) (s : MachineState) (hdp : Dp0InMem s tblBase nh w V)
    (hpc  : s.pc = base + BitVec.ofNat 64 (4 * 136))
    (hx5  : s.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d)))
    (hx6  : 1 ≤ remK → s.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (w - 2)))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 cCur)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 remK)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 d)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (w - 2))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 rkL) :
    let b := w - 2
    let cnt := if d = b then (if cCur = 0 then 0 else dpCnt w b remK (cCur - 1) (sCur - d))
               else dpCnt w b remK cCur (sCur - d)
    ∃ t : MachineState, ∃ st cyc : Nat,
      (if rkL < cnt then st ≤ 6 ∧ cyc ≤ 9 else st ≤ 11 ∧ cyc ≤ 14) ∧
      Steps image s st cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if rkL < cnt then 156 else 136)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (if rkL < cnt then (if d = b then cCur - 1 else cCur) else cCur) ∧
      t.getReg .x14 = BitVec.ofNat 64 (if rkL < cnt then d else d + 1) ∧
      t.getReg .x25 = BitVec.ofNat 64 (if rkL < cnt then rkL else rkL - cnt) ∧
      (¬ rkL < cnt → d + 1 ≤ sCur →
        t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - (d + 1))) ∧
        (1 ≤ remK → t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * b))) ∧
      RegsPreserved [.x5, .x6, .x11, .x14, .x25, .x28] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro b cnt
  -- Helper for executing `uwmLDNext` (`[160..163]`) from any intermediate state `u`
  have doNext : ∀ (u : MachineState) (rkNext : Nat),
      u.pc = base + BitVec.ofNat 64 (4 * 152) →
      u.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d)) →
      (1 ≤ remK → u.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * b)) →
      u.getReg .x11 = BitVec.ofNat 64 cCur →
      u.getReg .x14 = BitVec.ofNat 64 d →
      u.getReg .x25 = BitVec.ofNat 64 rkNext →
      RegsPreserved [.x5, .x6, .x11, .x14, .x25, .x28] s u →
      (∀ a, u.getMem a = s.getMem a) →
      ∃ t : MachineState, Steps image u 4 4 t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 136) ∧
        t.getReg .x11 = BitVec.ofNat 64 cCur ∧
        t.getReg .x14 = BitVec.ofNat 64 (d + 1) ∧
        t.getReg .x25 = BitVec.ofNat 64 rkNext ∧
        (d + 1 ≤ sCur →
          t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - (d + 1))) ∧
          (1 ≤ remK → t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * b))) ∧
        RegsPreserved [.x5, .x6, .x11, .x14, .x25, .x28] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
    intro u rkNext hupc hu5 hu6 hu11 hu14 hu25 hregU hmemU
    have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 152)) uwmLDNext := by
      simpa [uwmLDNext] using CodeAt.sub hcode 152 4 (by decide)
    have hstN := symRun_reloc uwmSymLDNext uwmIndepLDNext hsubN u hupc
      (by simp [Result.obligs, uwmSymLDNext.res, Oblig.all])
    set t := uwmSymLDNext.res.st.toState u _ with ht
    have hregN : RegsPreserved [.x5, .x6, .x14] u t := SymState.regsPreserved (by decide) u _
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
             show 8192 * (remK - 1) + 512 + 8 * (sCur - d) - 8 = 8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1)) by omega]⟩,
      hregU.trans (hregN.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [SymState.memEq_of_nil uwmMemLDNext, hmemU]⟩
  -- `[144]` bne a4, s6 -> [152]
  have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 136)) uwmLD0 := by
    simpa [uwmLD0] using CodeAt.sub hcode 136 1 (by decide)
  have hst0 := symRun_reloc uwmSymLD0 uwmIndepLD0 hsub0 s hpc
    (by simp [Result.obligs, uwmSymLD0.res, Oblig.all])
  set u0 := uwmSymLD0.res.st.toState s _ with hu0
  have hu0_regs : ∀ r, u0.getReg r = s.getReg r := fun r =>
    SymState.regsPreserved (clob := []) (by decide) s _ r (by simp)
  have hu0_mem : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemLD0 s _
  have hreg0 : RegsPreserved [.x5, .x6, .x11, .x14, .x25, .x28] s u0 := fun r _ => hu0_regs r
  by_cases hdb : d = b
  · have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 137) := by
      simp only [hu0, SymState.toState_pc, uwmSymLD0.res, E.eval, CmpOp.eval, hx14, hx22, b, hdb,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hsubB0 : CodeAt image (base + BitVec.ofNat 64 (4 * 137)) uwmLBeq0 := by
      simpa [uwmLBeq0] using CodeAt.sub hcode 137 1 (by decide)
    have hstB0 := symRun_reloc uwmSymLBeq0 uwmIndepLBeq0 hsubB0 u0 hu0pc
      (by simp [Result.obligs, uwmSymLBeq0.res, Oblig.all])
    set u1 := uwmSymLBeq0.res.st.toState u0 _ with hu1
    have hu1_regs : ∀ r, u1.getReg r = s.getReg r := fun r =>
      (SymState.regsPreserved (clob := []) (by decide) u0 _ r (by simp)).trans (hu0_regs r)
    have hu1_mem : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemLBeq0, hu0_mem]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
    · have hcnt0 : cnt = 0 := by simp [cnt, hdb]
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 152) := by
        simp only [hu1, SymState.toState_pc, uwmSymLBeq0.res, E.eval, CmpOp.eval, hu0_regs, hx11,
          show BitVec.ofNat 64 0 = 0#64 from rfl, beq_self_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      obtain ⟨t, hstN, htpc, ht11, ht14, ht25, htPtr, hregT, hmemT⟩ :=
        doNext u1 rkL hu1pc (by rw [hu1_regs, hx5]) (fun h => by rw [hu1_regs, hx6 h])
          (by rw [hu1_regs, hx11]) (by rw [hu1_regs, hx14]) (by rw [hu1_regs, hx25])
          (fun r _ => hu1_regs r) hu1_mem
      have hnotLt : ¬ rkL < cnt := by omega
      refine ⟨t, 6, 6, by simp only [hnotLt, ↓reduceIte]; omega,
        Steps.of_eq (hst0.trans (hstB0.trans hstN))
          (by simp [uwmSymLD0.res, uwmSymLBeq0.res]) (by simp [uwmSymLD0.res, uwmSymLBeq0.res]),
        by simpa only [hnotLt, ↓reduceIte] using htpc,
        by simpa only [hnotLt, ↓reduceIte] using ht11,
        by simpa only [hnotLt, ↓reduceIte] using ht14,
        by simp only [hnotLt, ↓reduceIte, hcnt0, Nat.sub_zero]; exact ht25,
        fun _ hd1 => htPtr hd1, hregT, hmemT⟩
    · have hcntEq : cnt = dpCnt w b remK 0 (sCur - d) := by simp [cnt, hdb]
      have hcntLt : cnt < 2 ^ 64 := lt_trans (by rw [hcntEq]; exact dpCnt_zero_lt_2p63 w remK (sCur - d) hw2 hw (by omega)) (by decide)
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 138) := by
        simp only [hu1, SymState.toState_pc, uwmSymLBeq0.res, E.eval, CmpOp.eval, hu0_regs, hx11,
          show (BitVec.ofNat 64 1 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubB1 : CodeAt image (base + BitVec.ofNat 64 (4 * 138)) uwmLBeq1 := by
        simpa [uwmLBeq1] using CodeAt.sub hcode 138 2 (by decide)
      have hoblB1 : uwmSymLBeq1.res.obligs u1 := by
        simp only [Result.obligs, uwmSymLBeq1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu1_regs, hx5, BitVec.add_zero, and_true]
        exact dp0_valid0 htbl8 htblHi (by omega) (by omega)
      have hstB1 := symRun_reloc uwmSymLBeq1 uwmIndepLBeq1 hsubB1 u1 hu1pc hoblB1
      set u2 := uwmSymLBeq1.res.st.toState u1 _ with hu2
      have hregB1 : RegsPreserved [.x28] u1 u2 := SymState.regsPreserved (by decide) u1 _
      have hmemB1 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemLBeq1, hu1_mem]
      have hdpVal : s.getMem (tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d))) =
          BitVec.ofNat 64 cnt := by rw [hcntEq]; exact (hdp remK (by omega)).2 (sCur - d) (by omega)
      have hult_eq : (BitVec.ofNat 64 rkL).ult (BitVec.ofNat 64 cnt) = decide (rkL < cnt) := by
        rw [bv_ult_eq, bv_ofNat_toNat_of_lt hrk64, bv_ofNat_toNat_of_lt hcntLt]
      by_cases hlt : rkL < cnt
      · have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 142) := by
          simp only [hu2, SymState.toState_pc, uwmSymLBeq1.res, E.eval, BinOp.eval, CmpOp.eval,
            hu1_regs, hx5, hx25, BitVec.add_zero, hu1_mem, hdpVal, hult_eq, decide_eq_true hlt, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubP : CodeAt image (base + BitVec.ofNat 64 (4 * 142)) uwmLPickB := by
          simpa [uwmLPickB] using CodeAt.sub hcode 142 2 (by decide)
        have hstP := symRun_reloc uwmSymLPickB uwmIndepLPickB hsubP u2 hu2pc
          (by simp [Result.obligs, uwmSymLPickB.res, Oblig.all])
        set t := uwmSymLPickB.res.st.toState u2 _ with ht
        have hregP : RegsPreserved [.x11] u2 t := SymState.regsPreserved (by decide) u2 _
        refine ⟨t, 6, 6, by simp only [hlt, ↓reduceIte]; omega,
          Steps.of_eq (hst0.trans (hstB0.trans (hstB1.trans hstP)))
            (by simp [uwmSymLD0.res, uwmSymLBeq0.res, uwmSymLBeq1.res, uwmSymLPickB.res])
            (by simp [uwmSymLD0.res, uwmSymLBeq0.res, uwmSymLBeq1.res, uwmSymLPickB.res]),
          by simp only [hlt, ↓reduceIte, ht, SymState.toState_pc, uwmSymLPickB.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
          by simp only [hlt, hdb, ↓reduceIte, Nat.sub_self, ht, SymState.toState_getReg, uwmSymLPickB.res, RegFile.get, E.eval],
          by simp only [hlt, ↓reduceIte]; rw [hregP .x14 (by decide), hregB1 .x14 (by decide), hu1_regs, hx14],
          by simp only [hlt, ↓reduceIte]; rw [hregP .x25 (by decide), hregB1 .x25 (by decide), hu1_regs, hx25],
          fun h => absurd hlt h,
          (fun r hr => (hregP.mono (by decide) r hr).trans ((hregB1.mono (by decide) r hr).trans (hu1_regs r))),
          fun a => by rw [SymState.memEq_of_nil uwmMemLPickB, hmemB1]⟩
      · have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 140) := by
          simp only [hu2, SymState.toState_pc, uwmSymLBeq1.res, E.eval, BinOp.eval, CmpOp.eval,
            hu1_regs, hx5, hx25, BitVec.add_zero, hu1_mem, hdpVal, hult_eq, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hu2_28 : u2.getReg .x28 = BitVec.ofNat 64 cnt := by
          simp only [hu2, SymState.toState_getReg, uwmSymLBeq1.res, RegFile.get, E.eval, BinOp.eval,
            hu1_regs, hx5, BitVec.add_zero, hu1_mem, hdpVal]
        have hsubS : CodeAt image (base + BitVec.ofNat 64 (4 * 140)) uwmLBSub := by
          simpa [uwmLBSub] using CodeAt.sub hcode 140 2 (by decide)
        have hstS := symRun_reloc uwmSymLBSub uwmIndepLBSub hsubS u2 hu2pc
          (by simp [Result.obligs, uwmSymLBSub.res, Oblig.all])
        set u3 := uwmSymLBSub.res.st.toState u2 _ with hu3
        have hregS : RegsPreserved [.x25] u2 u3 := SymState.regsPreserved (by decide) u2 _
        have hreg_s3 : RegsPreserved [.x5, .x6, .x11, .x14, .x25, .x28] s u3 :=
          fun r hr => (hregS.mono (by decide) r hr).trans ((hregB1.mono (by decide) r hr).trans (hu1_regs r))
        have hmemS : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemLBSub, hmemB1]
        obtain ⟨t, hstN, htpc, ht11, ht14, ht25, htPtr, hregT, hmemT⟩ :=
          doNext u3 (rkL - cnt)
            (by simp only [hu3, SymState.toState_pc, uwmSymLBSub.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
            (by rw [hregS .x5 (by decide), hregB1 .x5 (by decide), hu1_regs, hx5])
            (fun h => by rw [hregS .x6 (by decide), hregB1 .x6 (by decide), hu1_regs, hx6 h])
            (by rw [hregS .x11 (by decide), hregB1 .x11 (by decide), hu1_regs, hx11])
            (by rw [hregS .x14 (by decide), hregB1 .x14 (by decide), hu1_regs, hx14])
            (by simp only [hu3, SymState.toState_getReg, uwmSymLBSub.res, RegFile.get, E.eval, BinOp.eval,
                  hregB1 .x25 (by decide), hu1_regs, hx25, hu2_28]; exact bv_ofNat_sub (by omega) hrk64)
            hreg_s3 hmemS
        refine ⟨t, 10, 10, by simp only [hlt, ↓reduceIte]; omega,
          Steps.of_eq (hst0.trans (hstB0.trans (hstB1.trans (hstS.trans hstN))))
            (by simp [uwmSymLD0.res, uwmSymLBeq0.res, uwmSymLBeq1.res, uwmSymLBSub.res])
            (by simp [uwmSymLD0.res, uwmSymLBeq0.res, uwmSymLBeq1.res, uwmSymLBSub.res]),
          by simpa only [hlt, ↓reduceIte] using htpc,
          by simpa only [hlt, ↓reduceIte] using ht11,
          by simpa only [hlt, ↓reduceIte] using ht14,
          by simpa only [hlt, ↓reduceIte] using ht25,
          fun _ hd1 => htPtr hd1, hregT, hmemT⟩
  · -- `d ≠ b`: branches to `[152]` (`uwm_L_not_b`)
    have hne_bv : (BitVec.ofNat 64 d != BitVec.ofNat 64 (w - 2)) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h; have h1 := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1; exact hdb h1
    have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 144) := by
      simp only [hu0, SymState.toState_pc, uwmSymLD0.res, E.eval, CmpOp.eval, hx14, hx22, hne_bv, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hsubNB : CodeAt image (base + BitVec.ofNat 64 (4 * 144)) uwmLNotB := by
      simpa [uwmLNotB] using CodeAt.sub hcode 144 1 (by decide)
    have hstNB := symRun_reloc uwmSymLNotB uwmIndepLNotB hsubNB u0 hu0pc
      (by simp [Result.obligs, uwmSymLNotB.res, Oblig.all])
    set u1 := uwmSymLNotB.res.st.toState u0 _ with hu1
    have hu1_regs : ∀ r, u1.getReg r = s.getReg r := fun r =>
      (SymState.regsPreserved (clob := []) (by decide) u0 _ r (by simp)).trans (hu0_regs r)
    have hu1_mem : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemLNotB, hu0_mem]
    have hcntEq : cnt = dpCnt w b remK cCur (sCur - d) := by simp [cnt, hdb]
    -- Helper for executing `[158..163]` (`uwm_L_cmp`) given `u.getReg .x28 = BitVec.ofNat 64 cnt`
    have doCmp : ∀ (u : MachineState) (stPre cycPre : Nat),
        stPre ≤ 5 → cycPre ≤ 8 → Steps image s stPre cycPre u →
        u.pc = base + BitVec.ofNat 64 (4 * 150) →
        cnt < 2 ^ 64 →
        u.getReg .x28 = BitVec.ofNat 64 cnt →
        u.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d)) →
        (1 ≤ remK → u.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * b)) →
        u.getReg .x11 = BitVec.ofNat 64 cCur →
        u.getReg .x14 = BitVec.ofNat 64 d →
        u.getReg .x25 = BitVec.ofNat 64 rkL →
        RegsPreserved [.x5, .x6, .x11, .x14, .x25, .x28] s u →
        (∀ a, u.getMem a = s.getMem a) →
        ∃ t : MachineState, ∃ st cyc : Nat,
          (if rkL < cnt then st ≤ 6 ∧ cyc ≤ 9 else st ≤ 11 ∧ cyc ≤ 14) ∧
          Steps image s st cyc t ∧
          t.pc = base + BitVec.ofNat 64 (4 * (if rkL < cnt then 156 else 136)) ∧
          t.getReg .x11 = BitVec.ofNat 64 (if rkL < cnt then (if d = b then cCur - 1 else cCur) else cCur) ∧
          t.getReg .x14 = BitVec.ofNat 64 (if rkL < cnt then d else d + 1) ∧
          t.getReg .x25 = BitVec.ofNat 64 (if rkL < cnt then rkL else rkL - cnt) ∧
          (¬ rkL < cnt → d + 1 ≤ sCur →
            t.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - (d + 1))) ∧
            (1 ≤ remK → t.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - (d + 1))) - BitVec.ofNat 64 (8 * b))) ∧
          RegsPreserved [.x5, .x6, .x11, .x14, .x25, .x28] s t ∧
          (∀ a, t.getMem a = s.getMem a) := by
      intro u stPre cycPre hstP hcycP hstepsP hupc hcntLt hu28 hu5 hu6 hu11 hu14 hu25 hregU hmemU
      have hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 150)) uwmLCmp := by
        simpa [uwmLCmp] using CodeAt.sub hcode 150 1 (by decide)
      have hstC := symRun_reloc uwmSymLCmp uwmIndepLCmp hsubC u hupc
        (by simp [Result.obligs, uwmSymLCmp.res, Oblig.all])
      set v := uwmSymLCmp.res.st.toState u _ with hv
      have hv_regs : ∀ r, v.getReg r = u.getReg r := fun r =>
        SymState.regsPreserved (clob := []) (by decide) u _ r (by simp)
      have hv_mem : ∀ a, v.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemLCmp, hmemU]
      have hregV : RegsPreserved [.x5, .x6, .x11, .x14, .x25, .x28] s v := fun r hr => (hv_regs r).trans (hregU r hr)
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
      · have hvpc : v.pc = base + BitVec.ofNat 64 (4 * 151) := by
          simp only [hv, SymState.toState_pc, uwmSymLCmp.res, E.eval, CmpOp.eval,
            hu25, hu28, hult_eq, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubSub : CodeAt image (base + BitVec.ofNat 64 (4 * 151)) uwmLSub := by
          simpa [uwmLSub] using CodeAt.sub hcode 151 1 (by decide)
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
            (by rw [hregSub .x11 (by decide), hv_regs, hu11])
            (by rw [hregSub .x14 (by decide), hv_regs, hu14])
            (by simp only [hv2, SymState.toState_getReg, uwmSymLSub.res, RegFile.get, E.eval, BinOp.eval,
                  hv_regs, hu25, hu28]; exact bv_ofNat_sub (by omega) hrk64)
            (hregV.trans (hregSub.mono (by decide)) (fun _ h => h) (fun _ h => h)) hmemSub
        refine ⟨t, stPre + 6, cycPre + 6, by simp only [hlt, ↓reduceIte]; omega,
          Steps.of_eq (hstepsP.trans (hstC.trans (hstSub.trans hstN)))
            (by simp [uwmSymLCmp.res, uwmSymLSub.res])
            (by simp [uwmSymLCmp.res, uwmSymLSub.res]),
          by simpa only [hlt, ↓reduceIte] using htpc,
          by simpa only [hlt, ↓reduceIte] using ht11,
          by simpa only [hlt, ↓reduceIte] using ht14,
          by simpa only [hlt, ↓reduceIte] using ht25,
          fun _ hd1 => htPtr hd1, hregT, hmemT⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
    · -- `cCur = 0`: falls into `[153..154]` (`uwmLC0`)
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 145) := by
        simp only [hu1, SymState.toState_pc, uwmSymLNotB.res, E.eval, CmpOp.eval, hu0_regs, hx11,
          show BitVec.ofNat 64 0 = 0#64 from rfl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubC0 : CodeAt image (base + BitVec.ofNat 64 (4 * 145)) uwmLC0 := by
        simpa [uwmLC0] using CodeAt.sub hcode 145 2 (by decide)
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
              hu1_regs, hx5, BitVec.add_zero, hu1_mem, hcntEq]; exact (hdp remK (by omega)).2 (sCur - d) (by omega))
        (by rw [hregC0 .x5 (by decide), hu1_regs, hx5])
        (fun h => by rw [hregC0 .x6 (by decide), hu1_regs, hx6 h])
        (by rw [hregC0 .x11 (by decide), hu1_regs, hx11])
        (by rw [hregC0 .x14 (by decide), hu1_regs, hx14])
        (by rw [hregC0 .x25 (by decide), hu1_regs, hx25])
        (fun r hr => (hregC0.mono (by decide) r hr).trans (hu1_regs r))
        (fun a => by rw [SymState.memEq_of_nil uwmMemLC0, hu1_mem])
    · -- `cCur = 1`: branches to `[155]` (`uwm_L_c1`)
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 147) := by
        simp only [hu1, SymState.toState_pc, uwmSymLNotB.res, E.eval, CmpOp.eval, hu0_regs, hx11,
          show (BitVec.ofNat 64 1 != 0#64) = true from rfl, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubChk : CodeAt image (base + BitVec.ofNat 64 (4 * 147)) uwmLC1Chk := by
        simpa [uwmLC1Chk] using CodeAt.sub hcode 147 1 (by decide)
      have hstChk := symRun_reloc uwmSymLC1Chk uwmIndepLC1Chk hsubChk u1 hu1pc
        (by simp [Result.obligs, uwmSymLC1Chk.res, Oblig.all])
      set u2 := uwmSymLC1Chk.res.st.toState u1 _ with hu2
      have hu2_regs : ∀ r, u2.getReg r = s.getReg r := fun r =>
        (SymState.regsPreserved (clob := []) (by decide) u1 _ r (by simp)).trans (hu1_regs r)
      have hu2_mem : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemLC1Chk, hu1_mem]
      cases remK with
      | zero =>
        have hcnt0 : cnt = 0 := by rw [hcntEq]; unfold dpCnt; simp
        have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 152) := by
          simp only [hu2, SymState.toState_pc, uwmSymLC1Chk.res, E.eval, CmpOp.eval, hu1_regs, hx13,
            show BitVec.ofNat 64 0 = 0#64 from rfl, beq_self_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        obtain ⟨t, hstN, htpc, ht11, ht14, ht25, htPtr, hregT, hmemT⟩ :=
          doNext u2 rkL hu2pc (by rw [hu2_regs, hx5]) (fun h => by omega)
            (by rw [hu2_regs, hx11]) (by rw [hu2_regs, hx14]) (by rw [hu2_regs, hx25])
            (fun r _ => hu2_regs r) hu2_mem
        have hnotLt : ¬ rkL < cnt := by omega
        refine ⟨t, 7, 7, by simp only [hnotLt, ↓reduceIte]; omega,
          Steps.of_eq (hst0.trans (hstNB.trans (hstChk.trans hstN)))
            (by simp [uwmSymLD0.res, uwmSymLNotB.res, uwmSymLC1Chk.res])
            (by simp [uwmSymLD0.res, uwmSymLNotB.res, uwmSymLC1Chk.res]),
          by simpa only [hnotLt, ↓reduceIte] using htpc,
          by simpa only [hnotLt, ↓reduceIte] using ht11,
          by simpa only [hnotLt, ↓reduceIte] using ht14,
          by simp only [hnotLt, ↓reduceIte, hcnt0, Nat.sub_zero]; exact ht25,
          fun _ hd1 => htPtr hd1, hregT, hmemT⟩
      | succ remK' =>
        have hne0 : (BitVec.ofNat 64 (remK' + 1) == 0#64) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro h; have h1 := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at h1; simp at h1
        have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 148) := by
          simp only [hu2, SymState.toState_pc, uwmSymLC1Chk.res, E.eval, CmpOp.eval, hu1_regs, hx13,
            hne0, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubLd : CodeAt image (base + BitVec.ofNat 64 (4 * 148)) uwmLC1Ld := by
          simpa [uwmLC1Ld] using CodeAt.sub hcode 148 2 (by decide)
        have hoblLd : uwmSymLC1Ld.res.obligs u2 := by
          simp only [Result.obligs, uwmSymLC1Ld.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hu2_regs, hx6 (by omega), BitVec.add_zero, and_true]
          exact dp0_valid htbl8 htblHi (by omega) (by omega) (by omega)
        have hstLd := symRun_reloc uwmSymLC1Ld uwmIndepLC1Ld hsubLd u2 hu2pc hoblLd
        set u3 := uwmSymLC1Ld.res.st.toState u2 _ with hu3
        have hregLd : RegsPreserved [.x28] u2 u3 := SymState.regsPreserved (by decide) u2 _
        have hdpSub := Dp0InMem.getMem_sub hdp (k := remK') (sv := sCur - d) (d := b) (by omega) (by omega) (by omega)
        have hu3_28 : u3.getReg .x28 = BitVec.ofNat 64 cnt := by
          simp only [hu3, SymState.toState_getReg, uwmSymLC1Ld.res, RegFile.get, E.eval, BinOp.eval,
            hu2_regs, hx6 (by omega), hx13, BitVec.add_zero, hu2_mem, Nat.add_sub_cancel, b, hdpSub]
          rw [hcntEq, dpCnt_one_eq_mul_zero w b (by omega) (remK' + 1) (sCur - d) (by omega), Nat.add_sub_cancel]
          split_ifs with h
          · rw [bv_ofNat_mul, Nat.mul_comm]
          · simp
        exact doCmp u3 5 8 le_rfl le_rfl
          (Steps.of_eq (hst0.trans (hstNB.trans (hstChk.trans hstLd)))
            (by simp [uwmSymLD0.res, uwmSymLNotB.res, uwmSymLC1Chk.res, uwmSymLC1Ld.res])
            (by simp [uwmSymLD0.res, uwmSymLNotB.res, uwmSymLC1Chk.res, uwmSymLC1Ld.res]))
          (by simp only [hu3, SymState.toState_pc, uwmSymLC1Ld.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
          (lt_trans (by rw [hcntEq]; exact dpCnt_one_lt_2p63 w (remK' + 1) (sCur - d) hw2 hw (by omega)) (by decide))
          hu3_28
          (by rw [hregLd .x5 (by decide), hu2_regs, hx5])
          (fun h => by rw [hregLd .x6 (by decide), hu2_regs, hx6 h])
          (by rw [hregLd .x11 (by decide), hu2_regs, hx11])
          (by rw [hregLd .x14 (by decide), hu2_regs, hx14])
          (by rw [hregLd .x25 (by decide), hu2_regs, hx25])
          (fun r hr => (hregLd.mono (by decide) r hr).trans (hu2_regs r))
          (fun a => by rw [SymState.memEq_of_nil uwmMemLC1Ld, hu2_mem])

/-- Inner `d`-loop `uwm_L_d` (`[144..163]`): matches `unrankExactFind` with sharp bound `14 * (res.1 - d) + 9`. -/
private theorem uwm_L_d_loop {image : Image} {base tblBase : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    {nh w V remK cCur sCur : Nat}
    (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 65) (hV : V ≤ 560)
    (hremK : remK + 1 ≤ nh) (hc : cCur ≤ 1) (hsV : sCur ≤ V) :
    ∀ (span d rkL : Nat) (_hspan : d + span = w)
      (_hrk : rkL < dpExactSeg w (w - 2) remK cCur sCur d w) (s : MachineState),
      Dp0InMem s tblBase nh w V →
      s.pc = base + BitVec.ofNat 64 (4 * 136) →
      s.getReg .x5  = tblBase + BitVec.ofNat 64 (8192 * remK + 512 + 8 * (sCur - d)) →
      (1 ≤ remK → s.getReg .x6 = tblBase + BitVec.ofNat 64 (8192 * (remK - 1) + 512 + 8 * (sCur - d)) - BitVec.ofNat 64 (8 * (w - 2))) →
      s.getReg .x11 = BitVec.ofNat 64 cCur →
      s.getReg .x13 = BitVec.ofNat 64 remK →
      s.getReg .x14 = BitVec.ofNat 64 d →
      s.getReg .x22 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x25 = BitVec.ofNat 64 rkL →
      let res := unrankExactFind w (w - 2) remK cCur sCur rkL d
      let nc := if res.1 = w - 2 then cCur - 1 else cCur
      ∃ t : MachineState, ∃ st cyc : Nat,
        st ≤ 11 * (res.1 - d) + 6 ∧ cyc ≤ 14 * (res.1 - d) + 9 ∧
        Steps image s st cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 156) ∧
        d ≤ res.1 ∧ res.1 < w ∧ res.1 ≤ sCur ∧ res.2 < dpCnt w (w - 2) remK nc (sCur - res.1) ∧
        t.getReg .x11 = BitVec.ofNat 64 nc ∧
        t.getReg .x14 = BitVec.ofNat 64 res.1 ∧
        t.getReg .x25 = BitVec.ofNat 64 res.2 ∧
        RegsPreserved [.x5, .x6, .x11, .x14, .x25, .x28] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro span
  induction span with
  | zero =>
    intro d rkL hspan hrk _ _ _ _ _ _ _ _ _ _
    have hdw : d = w := by omega
    subst hdw; unfold dpExactSeg at hrk; simp at hrk
  | succ span ih =>
    intro d rkL hspan hrk s hdp hpc hx5 hx6 hx11 hx13 hx14 hx22 hx25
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
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
        · exact lt_of_le_of_lt (dpCnt_zero_succ_le_pow w (w - 2) remK sCur)
            (lt_of_le_of_lt (Nat.pow_le_pow_left hw _) (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : remK ≤ 10)) (by decide)))
        · rw [dpCnt_one_eq_mul_zero w (w - 2) (by omega) (remK + 1) sCur (by omega), Nat.add_sub_cancel]
          split_ifs
          · have hle : dpCnt w (w - 2) remK 0 (sCur - (w - 2)) ≤ 65 ^ 10 := by
              cases remK with
              | zero => unfold dpCnt; split_ifs <;> decide
              | succ r' =>
                exact le_trans (dpCnt_zero_succ_le_pow w (w - 2) r' _)
                  (le_trans (Nat.pow_le_pow_left hw _) (Nat.pow_le_pow_right (by decide) (by omega)))
            exact lt_of_le_of_lt (Nat.mul_le_mul (by omega : remK + 1 ≤ 12) hle) (by decide)
          · decide
      omega
    obtain ⟨u, st1, cyc1, hbd1, hst1, hupc, hu11, hu14, hu25, huPtr, hreg1, hmem1⟩ :=
      uwm_L_d_step hcode htbl8 htblHi hnh hw2 hw hV hremK hc hsV hdw hds hrk64 s hdp hpc hx5 hx6 hx11 hx13 hx14 hx22 hx25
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
      obtain ⟨hu5, hu6⟩ := huPtr hlt hd1s
      have hdpU : Dp0InMem u tblBase nh w V := fun k hk =>
        ⟨fun j hj => by rw [hmem1]; exact (hdp k hk).1 j hj,
         fun sv hsv => by rw [hmem1]; exact (hdp k hk).2 sv hsv⟩
      obtain ⟨t, stT, cycT, hstT_le, hcycT_le, hstT, htpc, hres1_ge, hres1_lt, hres1_le, hres2,
              ht11, ht14, ht25, hregT, hmemT⟩ :=
        ih (d + 1) (rkL - cnt) (by omega) hrk' u hdpU hupc hu5 hu6 hu11
          (by rw [hreg1 .x13 (by decide), hx13]) hu14 (by rw [hreg1 .x22 (by decide), hx22]) hu25
      refine ⟨t, st1 + stT, cyc1 + cycT,
        by simp only [hfind_unfold]; omega, by simp only [hfind_unfold]; omega,
        hst1.trans hstT, htpc,
        by simp only [hfind_unfold]; omega, by simpa only [hfind_unfold] using hres1_lt,
        by simpa only [hfind_unfold] using hres1_le, by simpa only [hfind_unfold] using hres2,
        by simpa only [hfind_unfold] using ht11, by simpa only [hfind_unfold] using ht14,
        by simpa only [hfind_unfold] using ht25,
        hreg1.trans hregT (fun _ h => h) (fun _ h => h),
        fun a => by rw [hmemT, hmem1]⟩

/-- Left half outer loop `uwm_L_i` (`[132..169]`): stores `unrankExact` into `ADDR_WOTS_DIGS[i..l0-1]`
    with sharp cycle bound `≤ 14 * sCur + 27 * (l0 - i)`. -/
theorem uwm_L_loop_spec {image : Image} {base tblBase : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm)
    (htbl8 : tblBase.toNat % 8 = 0) (htblHi : tblBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    (htblLo : 0x1320 ≤ tblBase.toNat)
    {nh w V l0 : Nat} (hnh : nh ≤ 11) (hl0 : l0 ≤ nh) (hw2 : 2 ≤ w) (hw : w ≤ 65) (hV : V ≤ 560) :
    ∀ (rem i cCur sCur rkL : Nat) (_hi : i + rem + 1 = l0) (_hc : cCur ≤ 1) (_hsV : sCur ≤ V)
      (_hrk : rkL < dpCnt w (w - 2) (rem + 1) cCur sCur) (s : MachineState),
      Dp0InMem s tblBase nh w V →
      s.pc = base + BitVec.ofNat 64 (4 * 124) →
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
        st ≤ 11 * sCur + 24 * (rem + 1) ∧ cyc ≤ 14 * sCur + 27 * (rem + 1) ∧
        Steps image s st cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 162) ∧
        (∀ j < rem + 1, t.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (i + j))) =
          BitVec.ofNat 64 (out.getD j 0)) ∧
        RegsPreserved uwmLClob s t ∧
        MemEqOutside [(0x1260 + 8 * i, 0x1260 + 8 * l0)] s t := by
  intro rem
  induction rem with
  | zero =>
    intro i cCur sCur rkL hi hc hsV hrk s hdp hpc hx10 hx11 hx12 hx19 hx20 hx22 hx25 hx27
    have hsubI : CodeAt image (base + BitVec.ofNat 64 (4 * 124)) uwmLInit := by
      simpa [uwmLInit] using CodeAt.sub hcode 124 12 (by decide)
    have hstI := symRun_reloc uwmSymLInit uwmIndepLInit hsubI s hpc
      (by simp [Result.obligs, uwmSymLInit.res, Oblig.all])
    set u1 := uwmSymLInit.res.st.toState s _ with hu1
    have hregI : RegsPreserved [.x5, .x6, .x7, .x13, .x14] s u1 := SymState.regsPreserved (by decide) s _
    have hmemI : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemLInit s _
    have hrem0 : BitVec.ofNat 64 l0 - BitVec.ofNat 64 i + (18446744073709551615#64 : Word) = 0#64 := by
      rw [bv_ofNat_sub (by omega) (by omega), show l0 - i = 1 by omega]; rfl
    have hu1_13 : u1.getReg .x13 = 0#64 := by
      simp only [hu1, SymState.toState_getReg, uwmSymLInit.res, RegFile.get, E.eval, BinOp.eval, hx12, hx20, hrem0]
    have hu1_5 : u1.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * 0 + 512 + 8 * (sCur - 0)) := by
      simp only [hu1, SymState.toState_getReg, uwmSymLInit.res, RegFile.get, E.eval, BinOp.eval,
        hx10, hx12, hx19, hx20, hrem0, show (13#64 : Word).toNat % 64 = 13 from rfl,
        show (3#64 : Word).toNat % 64 = 3 from rfl, BitVec.zero_shiftLeft, BitVec.add_zero, Nat.mul_zero,
        Nat.zero_add, Nat.sub_zero]
      rw [bv_shl_ofNat_eq sCur 3 (by decide) (by omega), show sCur * 2 ^ 3 = 8 * sCur by omega,
        show (512#64 : Word) = BitVec.ofNat 64 512 from rfl, BitVec.add_assoc, bv_ofNat_add]
    have hdp1 : Dp0InMem u1 tblBase nh w V := fun k hk =>
      ⟨fun j hj => by rw [hmemI]; exact (hdp k hk).1 j hj,
       fun sv hsv => by rw [hmemI]; exact (hdp k hk).2 sv hsv⟩
    have hrkSeg : rkL < dpExactSeg w (w - 2) 0 cCur sCur 0 w := by rw [dpExactSeg_full']; exact hrk
    obtain ⟨u2, stD, cycD, hstD_le, hcycD_le, hstD, hu2pc, _, hdLt, hdLe, hres2, hu2_11, hu2_14, hu2_25, hregD, hmemD⟩ :=
      uwm_L_d_loop hcode htbl8 htblHi hnh hw2 hw hV (by omega) hc hsV w 0 rkL (by omega) hrkSeg u1 hdp1
        (by simp only [hu1, SymState.toState_pc, uwmSymLInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        hu1_5 (fun h => by omega) (by rw [hregI .x11 (by decide), hx11]) hu1_13
        (by simp [hu1, uwmSymLInit.res, RegFile.get, E.eval])
        (by rw [hregI .x22 (by decide), hx22]) (by rw [hregI .x25 (by decide), hx25])
    set res := unrankExactFind w (w - 2) 0 cCur sCur rkL 0
    have hreg_s2 : RegsPreserved uwmLClob s u2 :=
      (hregI.mono (by decide)).trans (hregD.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 i := by rw [hregD .x12 (by decide), hregI .x12 (by decide), hx12]
    have hu2_20 : u2.getReg .x20 = BitVec.ofNat 64 l0 := by rw [hreg_s2 .x20 (by decide), hx20]
    have hu2_27 : u2.getReg .x27 = ADDR_WOTS_DIGS := by rw [hreg_s2 .x27 (by decide), hx27]
    have hi8 : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
      rw [bv_shl_ofNat_eq i 3 (by decide) (by omega), show i * 2 ^ 3 = 8 * i by omega]
    have haddr_toNat : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1260 + 8 * i := by
      rw [BitVec.toNat_add, show ADDR_WOTS_DIGS.toNat = 0x1260 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsubP : CodeAt image (base + BitVec.ofNat 64 (4 * 156)) uwmLPicked := by
      simpa [uwmLPicked] using CodeAt.sub hcode 156 6 (by decide)
    have hoblP : uwmSymLPicked.res.obligs u2 := by
      simp only [Result.obligs, uwmSymLPicked.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu2_12, hu2_27, show (3#64 : Word).toNat % 64 = 3 from rfl, hi8, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [haddr_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddr_toNat]; omega)
    have hstP := symRun_reloc uwmSymLPicked uwmIndepLPicked hsubP u2 hu2pc hoblP
    set t := uwmSymLPicked.res.st.toState u2 _ with ht
    have hregP : RegsPreserved [.x10, .x12, .x29] u2 t := SymState.regsPreserved (by decide) u2 _
    have hultF : (BitVec.ofNat 64 i + 1#64).ult (BitVec.ofNat 64 l0) = false := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, show i + 1 = l0 by omega, BitVec.ult]; simp
    refine ⟨t, 12 + stD + 6, 12 + cycD + 6, by omega, by omega,
      Steps.of_eq (hstI.trans (hstD.trans hstP))
        (by simp [uwmSymLInit.res, uwmSymLPicked.res]; omega)
        (by simp [uwmSymLInit.res, uwmSymLPicked.res]; omega),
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
    intro i cCur sCur rkL hi hc hsV hrk s hdp hpc hx10 hx11 hx12 hx19 hx20 hx22 hx25 hx27
    have hsubI : CodeAt image (base + BitVec.ofNat 64 (4 * 124)) uwmLInit := by
      simpa [uwmLInit] using CodeAt.sub hcode 124 12 (by decide)
    have hstI := symRun_reloc uwmSymLInit uwmIndepLInit hsubI s hpc
      (by simp [Result.obligs, uwmSymLInit.res, Oblig.all])
    set u1 := uwmSymLInit.res.st.toState s _ with hu1
    have hregI : RegsPreserved [.x5, .x6, .x7, .x13, .x14] s u1 := SymState.regsPreserved (by decide) s _
    have hmemI : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemLInit s _
    have hremEq : BitVec.ofNat 64 l0 - BitVec.ofNat 64 i + (18446744073709551615#64 : Word) = BitVec.ofNat 64 (rem + 1) := by
      rw [bv_ofNat_sub (by omega) (by omega), show l0 - i = rem + 2 by omega,
        show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
        bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)]
      rfl
    have hu1_13 : u1.getReg .x13 = BitVec.ofNat 64 (rem + 1) := by
      simp only [hu1, SymState.toState_getReg, uwmSymLInit.res, RegFile.get, E.eval, BinOp.eval, hx12, hx20, hremEq]
    have hsh13 : BitVec.ofNat 64 (rem + 1) <<< 13 = BitVec.ofNat 64 (8192 * (rem + 1)) := by
      rw [bv_shl_ofNat_eq (rem + 1) 13 (by decide) (by omega), show (rem + 1) * 2 ^ 13 = 8192 * (rem + 1) by omega]
    have hsh3s : BitVec.ofNat 64 sCur <<< 3 = BitVec.ofNat 64 (8 * sCur) := by
      rw [bv_shl_ofNat_eq sCur 3 (by decide) (by omega), show sCur * 2 ^ 3 = 8 * sCur by omega]
    have hsh3b : BitVec.ofNat 64 (w - 2) <<< 3 = BitVec.ofNat 64 (8 * (w - 2)) := by
      rw [bv_shl_ofNat_eq (w - 2) 3 (by decide) (by omega), show (w - 2) * 2 ^ 3 = 8 * (w - 2) by omega]
    have hu1_5 : u1.getReg .x5 = tblBase + BitVec.ofNat 64 (8192 * (rem + 1) + 512 + 8 * (sCur - 0)) := by
      simp only [hu1, SymState.toState_getReg, uwmSymLInit.res, RegFile.get, E.eval, BinOp.eval,
        hx10, hx12, hx19, hx20, hremEq, show (13#64 : Word).toNat % 64 = 13 from rfl,
        show (3#64 : Word).toNat % 64 = 3 from rfl, hsh13, hsh3s, Nat.sub_zero]
      rw [show (512#64 : Word) = BitVec.ofNat 64 512 from rfl, BitVec.add_assoc tblBase, bv_ofNat_add,
        BitVec.add_assoc tblBase, bv_ofNat_add]
    have hu1_6 : 1 ≤ rem + 1 → u1.getReg .x6 =
        tblBase + BitVec.ofNat 64 (8192 * (rem + 1 - 1) + 512 + 8 * (sCur - 0)) - BitVec.ofNat 64 (8 * (w - 2)) := fun _ => by
      simp only [hu1, SymState.toState_getReg, uwmSymLInit.res, RegFile.get, E.eval, BinOp.eval,
        hx10, hx12, hx19, hx20, hx22, hremEq, show (13#64 : Word).toNat % 64 = 13 from rfl,
        show (3#64 : Word).toNat % 64 = 3 from rfl, hsh13, hsh3s, hsh3b, Nat.add_sub_cancel, Nat.sub_zero]
      rw [show (512#64 : Word) = BitVec.ofNat 64 512 from rfl, BitVec.add_assoc tblBase, bv_ofNat_add,
        BitVec.add_assoc tblBase, bv_ofNat_add, BitVec.add_assoc tblBase,
        show (18446744073709543424#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 8192) from rfl,
        bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega),
        show 8192 * (rem + 1) + 512 + 8 * sCur - 8192 = 8192 * rem + 512 + 8 * sCur by omega]
    have hdp1 : Dp0InMem u1 tblBase nh w V := fun k hk =>
      ⟨fun j hj => by rw [hmemI]; exact (hdp k hk).1 j hj,
       fun sv hsv => by rw [hmemI]; exact (hdp k hk).2 sv hsv⟩
    have hrkSeg : rkL < dpExactSeg w (w - 2) (rem + 1) cCur sCur 0 w := by rw [dpExactSeg_full']; exact hrk
    obtain ⟨u2, stD, cycD, hstD_le, hcycD_le, hstD, hu2pc, _, hdLt, hdLe, hres2, hu2_11, hu2_14, hu2_25, hregD, hmemD⟩ :=
      uwm_L_d_loop hcode htbl8 htblHi hnh hw2 hw hV (by omega) hc hsV w 0 rkL (by omega) hrkSeg u1 hdp1
        (by simp only [hu1, SymState.toState_pc, uwmSymLInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        hu1_5 hu1_6 (by rw [hregI .x11 (by decide), hx11]) hu1_13
        (by simp [hu1, uwmSymLInit.res, RegFile.get, E.eval])
        (by rw [hregI .x22 (by decide), hx22]) (by rw [hregI .x25 (by decide), hx25])
    set res := unrankExactFind w (w - 2) (rem + 1) cCur sCur rkL 0
    set nc := if res.1 = w - 2 then cCur - 1 else cCur
    have hreg_s2 : RegsPreserved uwmLClob s u2 :=
      (hregI.mono (by decide)).trans (hregD.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hu2_10 : u2.getReg .x10 = BitVec.ofNat 64 sCur := by rw [hregD .x10 (by decide), hregI .x10 (by decide), hx10]
    have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 i := by rw [hregD .x12 (by decide), hregI .x12 (by decide), hx12]
    have hu2_19 : u2.getReg .x19 = tblBase := by rw [hreg_s2 .x19 (by decide), hx19]
    have hu2_20 : u2.getReg .x20 = BitVec.ofNat 64 l0 := by rw [hreg_s2 .x20 (by decide), hx20]
    have hu2_22 : u2.getReg .x22 = BitVec.ofNat 64 (w - 2) := by rw [hreg_s2 .x22 (by decide), hx22]
    have hu2_27 : u2.getReg .x27 = ADDR_WOTS_DIGS := by rw [hreg_s2 .x27 (by decide), hx27]
    have hi8 : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
      rw [bv_shl_ofNat_eq i 3 (by decide) (by omega), show i * 2 ^ 3 = 8 * i by omega]
    have haddr_toNat : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1260 + 8 * i := by
      rw [BitVec.toNat_add, show ADDR_WOTS_DIGS.toNat = 0x1260 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsubP : CodeAt image (base + BitVec.ofNat 64 (4 * 156)) uwmLPicked := by
      simpa [uwmLPicked] using CodeAt.sub hcode 156 6 (by decide)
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
    have hnc_le : nc ≤ 1 := by dsimp only [nc]; split_ifs <;> omega
    obtain ⟨t, stT, cycT, hstT_le, hcycT_le, hstT, htpc, htMem, hregT, hmemT⟩ :=
      ih (i + 1) nc (sCur - res.1) res.2 (by omega) hnc_le (by omega) hres2 u3 hdp3
        (by simp only [hu3, SymState.toState_pc, uwmSymLPicked.res, E.eval, BinOp.eval, CmpOp.eval,
              hu2_12, hu2_20, hultT, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl)
        (by simp only [hu3, SymState.toState_getReg, uwmSymLPicked.res, RegFile.get, E.eval, BinOp.eval,
              hu2_10, hu2_14]; exact bv_ofNat_sub hdLe (by omega))
        (by rw [hregP .x11 (by decide), hu2_11])
        (by simp only [hu3, SymState.toState_getReg, uwmSymLPicked.res, RegFile.get, E.eval, BinOp.eval,
              hu2_12, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add])
        (by rw [hregP .x19 (by decide), hu2_19]) (by rw [hregP .x20 (by decide), hu2_20])
        (by rw [hregP .x22 (by decide), hu2_22]) (by rw [hregP .x25 (by decide), hu2_25])
        (by rw [hregP .x27 (by decide), hu2_27])
    refine ⟨t, 12 + stD + 6 + stT, 12 + cycD + 6 + cycT,
      by omega, by omega,
      Steps.of_eq (hstI.trans (hstD.trans (hstP.trans hstT)))
        (by simp [uwmSymLInit.res, uwmSymLPicked.res]; omega)
        (by simp [uwmSymLInit.res, uwmSymLPicked.res]; omega),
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
