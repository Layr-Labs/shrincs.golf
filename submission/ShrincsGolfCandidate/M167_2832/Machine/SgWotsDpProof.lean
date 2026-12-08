import ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
import ShrincsGolfCandidate.M167_2832.Machine.VfWotsMath

/-!
# `M167_2832` `build_dp0_only` Specification (`SgWotsDpProof.lean`)

Proves `buildDp0Only_spec` (`CODE_build_dp0_only_SG`, 33 insns) building `Dp0TableAt` at
`ADDR_DP0_A` (`11, 43, 402`) or `ADDR_DP0_B` (`11, 65, 523`).
With `w = 65` row `k` also reads the dword just below it (`Dp0Pad`); each row `k` fills
`0..min (k * (w - 1)) V`, leaving `min (k * (w - 1)) V + 1..V` pre-zeroed.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
open scoped BigOperators

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

def buildDp0Clob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

theorem buildDp0Clob_sub_callerClob : ∀ r, r ∈ buildDp0Clob → r ∈ callerClob := by decide

private abbrev sliceCode (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len

private def dp0Init  : List (BitVec 32) := sliceCode CODE_build_dp0_only_SG 0 6
private def dp0K0    : List (BitVec 32) := sliceCode CODE_build_dp0_only_SG 6 4
private def dp0KCl   : List (BitVec 32) := sliceCode CODE_build_dp0_only_SG 10 1
private def dp0K1    : List (BitVec 32) := sliceCode CODE_build_dp0_only_SG 11 7
private def dp0SLoop : List (BitVec 32) := sliceCode CODE_build_dp0_only_SG 18 11
private def dp0KEnd  : List (BitVec 32) := sliceCode CODE_build_dp0_only_SG 29 3

shrincs_block dp0SymInit  := symRun {} dp0Init  0x1000#64 10
shrincs_block dp0SymK0    := symRun {} dp0K0    0x1000#64 10
shrincs_block dp0SymKCl   := symRun {} dp0KCl   0x1000#64 4
shrincs_block dp0SymK1    := symRun {} dp0K1    0x1000#64 12
shrincs_block dp0SymSLoop := symRun {} dp0SLoop 0x1000#64 15
shrincs_block dp0SymKEnd  := symRun {} dp0KEnd  0x1000#64 6

private theorem dp0IndepInit  : allPcIndep dp0Init  = true := rfl
private theorem dp0IndepK0    : allPcIndep dp0K0    = true := rfl
private theorem dp0IndepKCl   : allPcIndep dp0KCl   = true := rfl
private theorem dp0IndepK1    : allPcIndep dp0K1    = true := rfl
private theorem dp0IndepSLoop : allPcIndep dp0SLoop = true := rfl
private theorem dp0IndepKEnd  : allPcIndep dp0KEnd  = true := rfl

private theorem dp0MemK0   : dp0SymK0.res.st.mem   = [] := rfl
private theorem dp0MemKCl  : dp0SymKCl.res.st.mem  = [] := rfl
private theorem dp0MemK1   : dp0SymK1.res.st.mem   = [] := rfl
private theorem dp0MemKEnd : dp0SymKEnd.res.st.mem = [] := rfl

private theorem dp0_win_arith {w k sv : Nat} (hw2 : 2 ≤ w) (hw : w ≤ 65) (hk : k ≤ 10)
    (prevWin : Nat) (hprev : if sv = 0 then prevWin = 0 else prevWin = VfWotsMath.dpWin w (w - 2) k (sv - 1)) :
    let curVal := dpCnt w (w - 2) k 0 sv
    let dropVal := if w ≤ sv then dpCnt w (w - 2) k 0 (sv - w) else 0
    let bVal := if w - 2 ≤ sv then dpCnt w (w - 2) k 0 (sv - (w - 2)) else 0
    BitVec.ofNat 64 prevWin + BitVec.ofNat 64 curVal - BitVec.ofNat 64 dropVal =
      BitVec.ofNat 64 (VfWotsMath.dpWin w (w - 2) k sv) ∧
    BitVec.ofNat 64 (VfWotsMath.dpWin w (w - 2) k sv) - BitVec.ofNat 64 bVal =
      BitVec.ofNat 64 (dpCnt w (w - 2) (k + 1) 0 sv) := by
  intro curVal dropVal bVal
  have hwin_eq : prevWin + curVal = VfWotsMath.dpWin w (w - 2) k sv + dropVal := by
    cases sv with
    | zero =>
      simp only [↓reduceIte] at hprev
      have hdrop0 : dropVal = 0 := by simp [dropVal]; omega
      rw [hprev, Nat.zero_add, hdrop0, Nat.add_zero, VfWotsMath.dpWin_zero w (w - 2) k (by omega)]
    | succ sv' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hprev
      dsimp only [curVal, dropVal]
      rw [hprev, ← VfWotsMath.dpWin_succ w (w - 2) k sv' (by omega)]
  have hwin_lt : VfWotsMath.dpWin w (w - 2) k sv < 2 ^ 61 := VfWotsMath.dpWin_le_pow w (w - 2) k sv hk hw
  have hcur_lt : curVal < 2 ^ 63 := VfWotsMath.dpCnt_zero_lt_2p63 w k sv hw2 hw (by omega)
  have hdrop_lt : dropVal < 2 ^ 63 := by
    dsimp only [dropVal]; split_ifs
    · exact VfWotsMath.dpCnt_zero_lt_2p63 w k (sv - w) hw2 hw (by omega)
    · decide
  have hprev_lt : prevWin < 2 ^ 61 := by
    cases sv with
    | zero => simp at hprev; omega
    | succ sv' => simp at hprev; rw [hprev]; exact VfWotsMath.dpWin_le_pow w (w - 2) k sv' hk hw
  have hsum_lt : prevWin + curVal < 2 ^ 64 := by omega
  have hdp_eq := VfWotsMath.dpCnt_zero_succ_eq_win_sub w (w - 2) k sv (by omega)
  refine ⟨?_, ?_⟩
  · rw [bv_ofNat_add, bv_ofNat_sub (by omega) hsum_lt]; congr 1; omega
  · rw [bv_ofNat_sub (by omega) (by omega)]; congr 1; omega

/-- The dword just below row `r` is zero (needed below row `0` only if `64 < w`; `r = 12` is the last dword). -/
private def Dp0Pad (s : MachineState) (dpBase : Word) (w r : Nat) : Prop :=
  (r = 0 → 64 < w) → 8 ≤ dpBase.toNat + 8192 * r ∧ s.getMem (dpBase + BitVec.ofNat 64 (8192 * r) - 8#64) = 0#64

private theorem Dp0Pad.of_memEq {s t : MachineState} {dpBase : Word} {w r lo hi : Nat}
    (h : Dp0Pad s dpBase w r) (hdpHi : dpBase.toNat + 12 * 8192 ≤ MEMORY_BYTES) (hr : r ≤ 12)
    (hm : MemEqOutside [(dpBase.toNat + lo, dpBase.toNat + hi)] s t)
    (hd : 8192 * r ≤ lo ∨ hi + 8 ≤ 8192 * r) : Dp0Pad t dpBase w r := fun hw => by
  obtain ⟨h8, h0⟩ := h hw
  refine ⟨h8, ?_⟩
  have hnat : (dpBase + BitVec.ofNat 64 (8192 * r) - 8#64).toNat = dpBase.toNat + 8192 * r - 8 := by
    unfold MEMORY_BYTES at hdpHi
    have h1 : (dpBase + BitVec.ofNat 64 (8192 * r)).toNat = dpBase.toNat + 8192 * r := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub, h1, show (8#64 : Word).toNat = 8 from rfl]; omega
  rw [hm _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; rw [hnat]
               dsimp only; omega), h0]

private theorem dp0_row_le (b : Nat) {k r : Nat} (h : k + 1 ≤ r) : b + (8192 * k + 8184) ≤ b + 8192 * r := by omega

private theorem dp0_read_prev_row {s : MachineState} {dpBase : Word} {w V k : Nat}
    (_hdp8 : dpBase.toNat % 8 = 0) (hdpHi : dpBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    (_hw2 : 2 ≤ w) (_hw : w ≤ 65) (hV : V ≤ 560) (_hk : k ≤ 10)
    (hprevZ : Dp0Pad s dpBase w k ∧ ∀ j < 64, s.getMem (dpBase + BitVec.ofNat 64 (8192 * k + 8 * j)) = 0#64)
    (hprevR : ∀ sv < V + 1, s.getMem (dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv)) =
      BitVec.ofNat 64 (dpCnt w (w - 2) k 0 sv))
    (sv lag : Nat) (hlag : lag ≤ w) (hsv : sv < V + 1) :
    let addr := dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * lag)
    accessValid addr 8 = true ∧
    s.getMem addr = BitVec.ofNat 64 (if lag ≤ sv then dpCnt w (w - 2) k 0 (sv - lag) else 0) := by
  intro addr
  by_cases hlow : 64 + sv < lag
  · obtain ⟨h8, h0⟩ := hprevZ.1 (fun _ => by omega)
    have hlag65 : lag = 65 := by omega
    have hsv0 : sv = 0 := by omega
    have haddr : addr = dpBase + BitVec.ofNat 64 (8192 * k) - 8#64 := by
      dsimp only [addr]; rw [hlag65, hsv0, Nat.mul_zero, Nat.add_zero, ← bv_ofNat_add (8192 * k) 512]
      rw [show BitVec.ofNat 64 (8 * 65) = BitVec.ofNat 64 512 + 8#64 from rfl]; abel
    have hnat : addr.toNat = dpBase.toNat + 8192 * k - 8 := by
      unfold MEMORY_BYTES at hdpHi
      have h1 : (dpBase + BitVec.ofNat 64 (8192 * k)).toNat = dpBase.toNat + 8192 * k := by
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [haddr, BitVec.toNat_sub, h1, show (8#64 : Word).toNat = 8 from rfl]; omega
    refine ⟨accessValid_of_nat _ 8 (by rw [hnat]; unfold MEMORY_BYTES at *; omega) (by rw [hnat]; omega), ?_⟩
    rw [haddr, h0, if_neg (by omega)]
  have haddr_eq : addr = dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv - 8 * lag) := by
    dsimp only [addr]; rw [add_sub_assoc]; congr 1; exact bv_ofNat_sub (by omega) (by omega)
  have haddr_toNat : addr.toNat = dpBase.toNat + (8192 * k + 512 + 8 * sv - 8 * lag) := by
    rw [haddr_eq, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hdpHi; omega)
  refine ⟨accessValid_of_nat _ 8 (by rw [haddr_toNat]; unfold MEMORY_BYTES at *; omega) (by rw [haddr_toNat]; omega), ?_⟩
  rw [haddr_eq]
  by_cases hls : lag ≤ sv
  · rw [if_pos hls, show 8192 * k + 512 + 8 * sv - 8 * lag = 8192 * k + 512 + 8 * (sv - lag) by omega]
    exact hprevR (sv - lag) (by omega)
  · rw [if_neg hls, show 8192 * k + 512 + 8 * sv - 8 * lag = 8192 * k + 8 * (64 + sv - lag) by omega]
    exact hprevZ.2 (64 + sv - lag) (by omega)

/-- Inner `sv` loop (`[18..28]`, 11 steps / 11 cycles per element) over `sv .. endS - 1`. -/
private theorem dp0_s_loop_spec {image : Image} {base dpBase : Word}
    (hcode : CodeAt image base CODE_build_dp0_only_SG)
    (hdp8 : dpBase.toNat % 8 = 0) (hdpHi : dpBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    (w V k endS : Nat) (hw2 : 2 ≤ w) (hw : w ≤ 65) (hV : V ≤ 560) (hk : k ≤ 10)
    (hend : endS ≤ V + 1) :
    ∀ (rem sv : Nat) (_hsv : sv + (rem + 1) = endS) (prevWin : Nat)
      (_hprev : if sv = 0 then prevWin = 0 else prevWin = VfWotsMath.dpWin w (w - 2) k (sv - 1))
      (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 18) →
      (Dp0Pad s dpBase w k ∧ ∀ j < 64, s.getMem (dpBase + BitVec.ofNat 64 (8192 * k + 8 * j)) = 0#64) →
      (∀ x < V + 1, s.getMem (dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * x)) =
        BitVec.ofNat 64 (dpCnt w (w - 2) k 0 x)) →
      s.getReg .x7  = BitVec.ofNat 64 prevWin →
      s.getReg .x10 = dpBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * sv) →
      s.getReg .x28 = dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) →
      s.getReg .x30 = dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * w) →
      s.getReg .x31 = dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * endS) →
      ∃ t : MachineState,
        Steps image s (11 * (rem + 1)) (11 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 29) ∧
        (∀ x, sv ≤ x → x < endS → t.getMem (dpBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * x)) =
          BitVec.ofNat 64 (dpCnt w (w - 2) (k + 1) 0 x)) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x30] s t ∧
        MemEqOutside [(dpBase.toNat + 8192 * (k + 1) + 512 + 8 * sv,
                       dpBase.toNat + 8192 * (k + 1) + 512 + 8 * endS)] s t := by
  intro rem
  induction rem with
  | zero =>
    intro sv hsv prevWin hprev s hpc hprevZ hprevR hx7 hx10 hx28 hx30 hx31
    have hr_c := dp0_read_prev_row hdp8 hdpHi hw2 hw hV hk hprevZ hprevR sv 0 (by omega) (by omega)
    have hr_c1 : accessValid (dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv)) 8 = true := by
      simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] using hr_c.1
    have hr_c2 : s.getMem (dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv)) =
        BitVec.ofNat 64 (dpCnt w (w - 2) k 0 sv) := by
      simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero,
        Nat.zero_le, ↓reduceIte, Nat.sub_zero] using hr_c.2
    have hr_w := dp0_read_prev_row hdp8 hdpHi hw2 hw hV hk hprevZ hprevR sv w (by omega) (by omega)
    have hr_b := dp0_read_prev_row hdp8 hdpHi hw2 hw hV hk hprevZ hprevR sv (w - 2) (by omega) (by omega)
    have hlag_b : dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * w) + 16#64 =
        dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * (w - 2)) := by
      have h1 : BitVec.ofNat 64 (8 * w) = BitVec.ofNat 64 (8 * (w - 2)) + 16#64 := by
        rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      rw [h1]; abel
    have hdst_toNat : (dpBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * sv)).toNat =
        dpBase.toNat + 8192 * (k + 1) + 512 + 8 * sv := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hdpHi; omega)]; omega
    have hdst_valid : accessValid (dpBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * sv)) 8 = true :=
      accessValid_of_nat _ 8 (by rw [hdst_toNat]; unfold MEMORY_BYTES at *; omega) (by rw [hdst_toNat]; omega)
    have harith := dp0_win_arith hw2 hw hk prevWin hprev
    have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) dp0SLoop := by
      simpa [dp0SLoop] using CodeAt.sub hcode 18 11 (by decide)
    have hobl : dp0SymSLoop.res.obligs s := by
      simp only [Result.obligs, dp0SymSLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx10, hx28, hx30, BitVec.add_zero, and_true]
      exact ⟨hdst_valid, by rw [hlag_b]; exact hr_b.1, hr_w.1, hr_c1⟩
    have hst := symRun_reloc dp0SymSLoop dp0IndepSLoop hsub s hpc hobl
    set t := dp0SymSLoop.res.st.toState s _ with ht
    have hnxt28 : dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) + 8#64 =
        dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * endS) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add]
      congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
    have hultF : (dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * endS)).ult
        (dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * endS)) = false := by simp [BitVec.ult]
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * 29) := by
      simp only [ht, SymState.toState_pc, dp0SymSLoop.res, E.eval, BinOp.eval, CmpOp.eval,
        hx28, hx31, hnxt28, hultF, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    refine ⟨t, Steps.of_eq hst (by simp [dp0SymSLoop.res]) (by simp [dp0SymSLoop.res]), htpc, ?_,
      SymState.regsPreserved (by decide) s _, ?_⟩
    · intro x hx1 hx2
      have hxeq : x = sv := by omega
      subst hxeq
      simp only [ht, SymState.toState_getMem, dp0SymSLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx7, hx10, hx28, hx30, BitVec.add_zero, ↓reduceIte, hlag_b, hr_c2, hr_w.2, hr_b.2]
      rw [harith.1, harith.2]
    · intro a ha; have h0 := ha _ List.mem_cons_self
      rw [ht, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
        intro kv hkv; simp only [dp0SymSLoop.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hx10, BitVec.add_zero, hdst_toNat] at h1
        omega)]
  | succ rem ih =>
    intro sv hsv prevWin hprev s hpc hprevZ hprevR hx7 hx10 hx28 hx30 hx31
    have hr_c := dp0_read_prev_row hdp8 hdpHi hw2 hw hV hk hprevZ hprevR sv 0 (by omega) (by omega)
    have hr_c1 : accessValid (dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv)) 8 = true := by
      simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] using hr_c.1
    have hr_c2 : s.getMem (dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv)) =
        BitVec.ofNat 64 (dpCnt w (w - 2) k 0 sv) := by
      simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero,
        Nat.zero_le, ↓reduceIte, Nat.sub_zero] using hr_c.2
    have hr_w := dp0_read_prev_row hdp8 hdpHi hw2 hw hV hk hprevZ hprevR sv w (by omega) (by omega)
    have hr_b := dp0_read_prev_row hdp8 hdpHi hw2 hw hV hk hprevZ hprevR sv (w - 2) (by omega) (by omega)
    have hlag_b : dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * w) + 16#64 =
        dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * (w - 2)) := by
      have h1 : BitVec.ofNat 64 (8 * w) = BitVec.ofNat 64 (8 * (w - 2)) + 16#64 := by
        rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      rw [h1]; abel
    have hdst_toNat : (dpBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * sv)).toNat =
        dpBase.toNat + 8192 * (k + 1) + 512 + 8 * sv := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hdpHi; omega)]; omega
    have hdst_valid : accessValid (dpBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * sv)) 8 = true :=
      accessValid_of_nat _ 8 (by rw [hdst_toNat]; unfold MEMORY_BYTES at *; omega) (by rw [hdst_toNat]; omega)
    have harith := dp0_win_arith hw2 hw hk prevWin hprev
    have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) dp0SLoop := by
      simpa [dp0SLoop] using CodeAt.sub hcode 18 11 (by decide)
    have hobl : dp0SymSLoop.res.obligs s := by
      simp only [Result.obligs, dp0SymSLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx10, hx28, hx30, BitVec.add_zero, and_true]
      exact ⟨hdst_valid, by rw [hlag_b]; exact hr_b.1, hr_w.1, hr_c1⟩
    have hst1 := symRun_reloc dp0SymSLoop dp0IndepSLoop hsub s hpc hobl
    set u1 := dp0SymSLoop.res.st.toState s _ with hu1
    have hnxt28 : dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) + 8#64 =
        dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (sv + 1)) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add,
        show 8192 * k + 512 + 8 * sv + 8 = 8192 * k + 512 + 8 * (sv + 1) by omega]
    have hnxt10 : dpBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * sv) + 8#64 =
        dpBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * (sv + 1)) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add,
        show 8192 * (k + 1) + 512 + 8 * sv + 8 = 8192 * (k + 1) + 512 + 8 * (sv + 1) by omega]
    have hnxt30 : dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * w) + 8#64 =
        dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (sv + 1)) - BitVec.ofNat 64 (8 * w) := by
      rw [BitVec.sub_add_comm, hnxt28]
    have hnxt_toNat : (dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (sv + 1))).toNat =
        dpBase.toNat + 8192 * k + 512 + 8 * (sv + 1) := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hdpHi; omega)]; omega
    have hend_toNat : (dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * endS)).toNat =
        dpBase.toNat + 8192 * k + 512 + 8 * endS := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hdpHi; omega)]; omega
    have hultT : (dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (sv + 1))).ult
        (dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * endS)) = true := by
      rw [VfCommonHelpers.bv_ult_eq, hnxt_toNat, hend_toNat, decide_eq_true (by omega)]
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 18) := by
      simp only [hu1, SymState.toState_pc, dp0SymSLoop.res, E.eval, BinOp.eval, CmpOp.eval,
        hx28, hx31, hnxt28, hultT, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hreg1 : RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x30] s u1 := SymState.regsPreserved (by decide) s _
    have hmem1 : MemEqOutside [(dpBase.toNat + 8192 * (k + 1) + 512 + 8 * sv,
                                dpBase.toNat + 8192 * (k + 1) + 512 + 8 * (sv + 1))] s u1 := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu1, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
        intro kv hkv; simp only [dp0SymSLoop.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hx10, BitVec.add_zero, hdst_toNat] at h1
        omega)]
    have hu1_slot : u1.getMem (dpBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * sv)) =
        BitVec.ofNat 64 (dpCnt w (w - 2) (k + 1) 0 sv) := by
      simp only [hu1, SymState.toState_getMem, dp0SymSLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx7, hx10, hx28, hx30, BitVec.add_zero, ↓reduceIte, hlag_b, hr_c2, hr_w.2, hr_b.2]
      rw [harith.1, harith.2]
    have hprevZ1 : Dp0Pad u1 dpBase w k ∧ ∀ j < 64, u1.getMem (dpBase + BitVec.ofNat 64 (8192 * k + 8 * j)) = 0#64 := by
      refine ⟨hprevZ.1.of_memEq (lo := 8192 * (k + 1) + 512 + 8 * sv) (hi := 8192 * (k + 1) + 512 + 8 * (sv + 1))
        hdpHi (by omega) (by simpa only [Nat.add_assoc] using hmem1) (by omega), fun j hj => ?_⟩
      rw [hmem1 _ (by intro r hr; simp at hr; subst hr; left
                      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
                        Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hdpHi; omega)]; omega)]
      exact hprevZ.2 j hj
    have hprevR1 : ∀ x < V + 1, u1.getMem (dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * x)) =
        BitVec.ofNat 64 (dpCnt w (w - 2) k 0 x) := fun x hx => by
      rw [hmem1 _ (by intro r hr; simp at hr; subst hr; left
                      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
                        Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hdpHi; omega)]; omega)]
      exact hprevR x hx
    have hu1_7 : u1.getReg .x7 = BitVec.ofNat 64 (VfWotsMath.dpWin w (w - 2) k sv) := by
      simp only [hu1, SymState.toState_getReg, dp0SymSLoop.res, RegFile.get, E.eval, BinOp.eval,
        hx7, hx28, hx30, BitVec.add_zero, hr_c2, hr_w.2]
      exact harith.1
    have hu1_10 : u1.getReg .x10 = dpBase + BitVec.ofNat 64 (8192 * (k + 1) + 512 + 8 * (sv + 1)) := by
      simp only [hu1, SymState.toState_getReg, dp0SymSLoop.res, RegFile.get, E.eval, BinOp.eval, hx10, hnxt10]
    have hu1_28 : u1.getReg .x28 = dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (sv + 1)) := by
      simp only [hu1, SymState.toState_getReg, dp0SymSLoop.res, RegFile.get, E.eval, BinOp.eval, hx28, hnxt28]
    have hu1_30 : u1.getReg .x30 = dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (sv + 1)) - BitVec.ofNat 64 (8 * w) := by
      simp only [hu1, SymState.toState_getReg, dp0SymSLoop.res, RegFile.get, E.eval, BinOp.eval, hx30, hnxt30]
    obtain ⟨t, hstT, htpc, htMem, hregT, hmemT⟩ :=
      ih (sv + 1) (by omega) (VfWotsMath.dpWin w (w - 2) k sv) (by simp) u1 hu1pc hprevZ1 hprevR1
        hu1_7 hu1_10 hu1_28 hu1_30 (by rw [hreg1 .x31 (by decide), hx31])
    refine ⟨t, Steps.of_eq (hst1.trans hstT)
        (by simp [dp0SymSLoop.res]; omega) (by simp [dp0SymSLoop.res]; omega),
      htpc, ?_, hreg1.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
    · intro x hx1 hx2
      by_cases heq : x = sv
      · subst heq
        rw [hmemT _ (by intro r hr; simp at hr; subst hr; left; rw [hdst_toNat]; omega)]
        exact hu1_slot
      · exact htMem x (by omega) hx2
    · intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hmemT a (by intro r hr; simp at hr; subst hr; omega),
        hmem1 a (by intro r hr; simp at hr; subst hr; omega)]

/-- Exact per-row step/cycle bound of `CODE_build_dp0_only_SG` for row `k` (clamped at `min (k*(w-1)) V`). -/
def dp0RowCostSG (c0 w V k : Nat) : Nat :=
  c0 + 11 * (min (k * (w - 1)) V + 1)

/-- Cumulative step/cycle bound over `rem + 1` rows starting from `k`. -/
def dp0RowsCostSG (c0 w V : Nat) : Nat → Nat → Nat
  | 0, k => dp0RowCostSG c0 w V k
  | rem + 1, k => dp0RowCostSG c0 w V k + dp0RowsCostSG c0 w V rem (k + 1)

private theorem dp0RowsCostSG_le (w V : Nat) (hw : w ≤ 65) (hV : V ≤ 560) :
    ∀ rem k, dp0RowsCostSG 18 w V rem k ≤ dp0RowsCostSG 18 65 560 rem k := by
  have hrow : ∀ k, dp0RowCostSG 18 w V k ≤ dp0RowCostSG 18 65 560 k := fun k => by
    unfold dp0RowCostSG
    have hmul : k * (w - 1) ≤ k * 64 := Nat.mul_le_mul_left k (by omega)
    omega
  intro rem
  induction rem with
  | zero => exact hrow
  | succ rem ih =>
    intro k
    have h1 := hrow k
    have h2 := ih (k + 1)
    unfold dp0RowsCostSG; omega

private theorem dp0RowsCostSG_nh_le (nh : Nat) (hnh : 1 ≤ nh) (hnh11 : nh ≤ 11) :
    dp0RowsCostSG 18 65 560 (nh - 1) 1 ≤ dp0RowsCostSG 18 65 560 10 1 := by
  rcases (show nh = 1 ∨ nh = 2 ∨ nh = 3 ∨ nh = 4 ∨ nh = 5 ∨ nh = 6 ∨
      nh = 7 ∨ nh = 8 ∨ nh = 9 ∨ nh = 10 ∨ nh = 11 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Single outer `k`-iteration (`[6..31]`) computing row `k` from row `k - 1`. -/
private theorem dp0_k_iter_spec {image : Image} {base dpBase : Word}
    (hcode : CodeAt image base CODE_build_dp0_only_SG)
    (hdp8 : dpBase.toNat % 8 = 0) (hdpHi : dpBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    (nh w V k : Nat) (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 65) (hV : V ≤ 560)
    (hk1 : 1 ≤ k) (hknh : k ≤ nh) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 6))
    (hpad : Dp0Pad s dpBase w (k - 1))
    (hprevZ : ∀ j < 64, s.getMem (dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 8 * j)) = 0#64)
    (hprevR : ∀ x < V + 1, s.getMem (dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * x)) =
      BitVec.ofNat 64 (dpCnt w (w - 2) (k - 1) 0 x))
    (hcurZ : ∀ j < 64, s.getMem (dpBase + BitVec.ofNat 64 (8192 * k + 8 * j)) = 0#64)
    (hcurR : ∀ x < V + 1, s.getMem (dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * x)) = 0#64)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 nh)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 V)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 (w - 1))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (8 * w))
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 k)
    (hx17 : s.getReg .x17 = dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512)) :
    ∃ t : MachineState, ∃ steps cyc : Nat,
      steps ≤ dp0RowCostSG 15 w V k ∧
      cyc ≤ dp0RowCostSG 18 w V k ∧
      Steps image s steps cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if k < nh then 6 else 32)) ∧
      t.getReg .x16 = BitVec.ofNat 64 (k + 1) ∧
      t.getReg .x17 = dpBase + BitVec.ofNat 64 (8192 * k + 512) ∧
      (∀ j < 64, t.getMem (dpBase + BitVec.ofNat 64 (8192 * k + 8 * j)) = 0#64) ∧
      (∀ x < V + 1, t.getMem (dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * x)) =
        BitVec.ofNat 64 (dpCnt w (w - 2) k 0 x)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x16, .x17, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(dpBase.toNat + 8192 * k, dpBase.toNat + (8192 * k + 8184))] s t := by
  set kPrev := k - 1
  have hkPrev : kPrev + 1 = k := by omega
  have hsubK0 : CodeAt image (base + BitVec.ofNat 64 (4 * 6)) dp0K0 := by
    simpa [dp0K0] using CodeAt.sub hcode 6 4 (by decide)
  have hstK0 := symRun_reloc dp0SymK0 dp0IndepK0 hsubK0 s hpc
    (by simp [Result.obligs, dp0SymK0.res, Oblig.all])
  set u1 := dp0SymK0.res.st.toState s _ with hu1
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil dp0MemK0 s _
  have hreg1 : RegsPreserved [.x5, .x29, .x30] s u1 := SymState.regsPreserved (by decide) s _
  have hu1_29 : u1.getReg .x29 = dpBase + BitVec.ofNat 64 (8192 * k + 512) := by
    simp only [hu1, SymState.toState_getReg, dp0SymK0.res, RegFile.get, E.eval, BinOp.eval, hx17]
    rw [show (8192#64 : Word) = BitVec.ofNat 64 8192 from rfl, BitVec.add_assoc, bv_ofNat_add,
      show 8192 * (k - 1) + 512 + 8192 = 8192 * k + 512 by omega]
  have hprod_eq : BitVec.ofNat 64 k * BitVec.ofNat 64 (w - 1) = BitVec.ofNat 64 (k * (w - 1)) := by
    rw [VfCommonHelpers.bv_ofNat_mul]
  set maxS := min (k * (w - 1)) V
  have hmax_step : ∃ u2 : MachineState, ∃ kCl : Nat, kCl ≤ 1 ∧ Steps image u1 kCl kCl u2 ∧
      u2.pc = base + BitVec.ofNat 64 (4 * 11) ∧ u2.getReg .x5 = BitVec.ofNat 64 maxS ∧
      RegsPreserved [.x5] u1 u2 ∧ (∀ a, u2.getMem a = s.getMem a) := by
    have hkw_lt : k * (w - 1) < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.mul_le_mul (by omega : k ≤ 11) (by omega : w - 1 ≤ 64)) (by decide)
    have hult : (BitVec.ofNat 64 (k * (w - 1))).ult (BitVec.ofNat 64 V) = decide (k * (w - 1) < V) := by
      rw [VfCommonHelpers.bv_ult_eq, bv_ofNat_toNat_of_lt hkw_lt, bv_ofNat_toNat_of_lt (by omega)]
    by_cases hlt : k * (w - 1) < V
    · refine ⟨u1, 0, by omega, Steps.refl u1, ?_, ?_, fun _ _ => rfl, hmem1⟩
      · simp only [hu1, SymState.toState_pc, dp0SymK0.res, E.eval, BinOp.eval, CmpOp.eval,
          hx16, hx14, hx13, hprod_eq, hult, decide_eq_true hlt, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      · simp only [hu1, SymState.toState_getReg, dp0SymK0.res, RegFile.get, E.eval, BinOp.eval,
          hx16, hx14, hprod_eq, show maxS = k * (w - 1) by omega]
    · have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 10) := by
        simp only [hu1, SymState.toState_pc, dp0SymK0.res, E.eval, BinOp.eval, CmpOp.eval,
          hx16, hx14, hx13, hprod_eq, hult, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubCl : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) dp0KCl := by
        simpa [dp0KCl] using CodeAt.sub hcode 10 1 (by decide)
      have hstCl := symRun_reloc dp0SymKCl dp0IndepKCl hsubCl u1 hu1pc
        (by simp [Result.obligs, dp0SymKCl.res, Oblig.all])
      set v := dp0SymKCl.res.st.toState u1 _ with hv
      refine ⟨v, 1, le_rfl, Steps.of_eq hstCl (by simp [dp0SymKCl.res]) (by simp [dp0SymKCl.res]),
        by simp only [hv, SymState.toState_pc, dp0SymKCl.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by simp only [hv, SymState.toState_getReg, dp0SymKCl.res, RegFile.get, E.eval, BinOp.eval,
             hreg1 .x13 (by decide), hx13, BitVec.add_zero, show maxS = V by omega],
        SymState.regsPreserved (by decide) u1 _,
        fun a => by rw [SymState.memEq_of_nil dp0MemKCl, hmem1]⟩
  obtain ⟨u2, kCl, hkCl, hstCl, hu2pc, hu2_5, hregCl, hmem2⟩ := hmax_step
  have hsubK1 : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) dp0K1 := by
    simpa [dp0K1] using CodeAt.sub hcode 11 7 (by decide)
  have hstK1 := symRun_reloc dp0SymK1 dp0IndepK1 hsubK1 u2 hu2pc
    (by simp [Result.obligs, dp0SymK1.res, Oblig.all])
  set u3 := dp0SymK1.res.st.toState u2 _ with hu3
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 18) := by
    simp only [hu3, SymState.toState_pc, dp0SymK1.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil dp0MemK1, hmem2]
  have hregK1 : RegsPreserved [.x5, .x7, .x10, .x28, .x30, .x31] u2 u3 := SymState.regsPreserved (by decide) u2 _
  have hreg_s3 : RegsPreserved [.x5, .x7, .x10, .x28, .x29, .x30, .x31] s u3 :=
    (hreg1.mono (by decide)).trans ((hregCl.mono (by decide)).trans (hregK1.mono (by decide))
      (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
  set endS := maxS + 1
  have hu2_15 : u2.getReg .x15 = BitVec.ofNat 64 (8 * w) := by rw [hregCl .x15 (by decide), hreg1 .x15 (by decide), hx15]
  have hu2_17 : u2.getReg .x17 = dpBase + BitVec.ofNat 64 (8192 * kPrev + 512) := by
    rw [hregCl .x17 (by decide), hreg1 .x17 (by decide), hx17]
  have hu2_29 : u2.getReg .x29 = dpBase + BitVec.ofNat 64 (8192 * (kPrev + 1) + 512) := by
    rw [hregCl .x29 (by decide), hu1_29, hkPrev]
  have hu3_31 : u3.getReg .x31 = dpBase + BitVec.ofNat 64 (8192 * kPrev + 512 + 8 * endS) := by
    simp only [hu3, SymState.toState_getReg, dp0SymK1.res, RegFile.get, E.eval, BinOp.eval,
      hu2_5, hu2_17, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add,
      show (3#64 : Word).toNat % 64 = 3 from rfl]
    rw [VfCommonHelpers.bv_shl_ofNat_eq endS 3 (by decide) (by omega), show endS * 2 ^ 3 = 8 * endS by omega,
      BitVec.add_assoc, bv_ofNat_add]
  obtain ⟨u4, hstS, hu4pc, hu4Mem, hregS, hmemS⟩ :=
    dp0_s_loop_spec hcode hdp8 hdpHi w V kPrev endS hw2 hw hV (by omega) (by omega)
      maxS 0 (by omega) 0 rfl u3 hu3pc
      ⟨fun h => by rw [hmem3]; exact hpad h, fun j hj => by rw [hmem3]; exact hprevZ j hj⟩
      (fun x hx => by rw [hmem3]; exact hprevR x hx)
      (by simp [hu3, dp0SymK1.res, RegFile.get, E.eval])
      (by simp only [hu3, SymState.toState_getReg, dp0SymK1.res, RegFile.get, E.eval, BinOp.eval,
            hu2_29, BitVec.add_zero, Nat.mul_zero, Nat.add_zero])
      (by simp only [hu3, SymState.toState_getReg, dp0SymK1.res, RegFile.get, E.eval, BinOp.eval,
            hu2_17, BitVec.add_zero, Nat.mul_zero, Nat.add_zero])
      (by simp only [hu3, SymState.toState_getReg, dp0SymK1.res, RegFile.get, E.eval, BinOp.eval,
            hu2_17, hu2_15, Nat.mul_zero, Nat.add_zero])
      hu3_31
  have hreg_s4 : RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29, .x30, .x31] s u4 :=
    (hreg_s3.mono (by decide)).trans (hregS.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hsubEnd : CodeAt image (base + BitVec.ofNat 64 (4 * 29)) dp0KEnd := by
    simpa [dp0KEnd] using CodeAt.sub hcode 29 3 (by decide)
  have hstEnd := symRun_reloc dp0SymKEnd dp0IndepKEnd hsubEnd u4 hu4pc
    (by simp [Result.obligs, dp0SymKEnd.res, Oblig.all])
  set t := dp0SymKEnd.res.st.toState u4 _ with ht
  have hmemEnd : ∀ a, t.getMem a = u4.getMem a := SymState.memEq_of_nil dp0MemKEnd u4 _
  have hregEnd : RegsPreserved [.x16, .x17] u4 t := SymState.regsPreserved (by decide) u4 _
  have hu4_11 : u4.getReg .x11 = BitVec.ofNat 64 nh := by rw [hreg_s4 .x11 (by decide), hx11]
  have hu4_16 : u4.getReg .x16 = BitVec.ofNat 64 k := by rw [hreg_s4 .x16 (by decide), hx16]
  have hu4_29 : u4.getReg .x29 = dpBase + BitVec.ofNat 64 (8192 * k + 512) := by
    rw [hregS .x29 (by decide), hregK1 .x29 (by decide), hu2_29, hkPrev]
  have hk1_add : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hge_eq : (!(BitVec.ofNat 64 nh).ult (BitVec.ofNat 64 (k + 1))) = decide (k < nh) := by
    rw [VfCommonHelpers.bv_uge_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases h : k < nh <;> simp [h, show k + 1 ≤ nh ↔ k < nh by omega]
  have htpc : t.pc = base + BitVec.ofNat 64 (4 * (if k < nh then 6 else 32)) := by
    simp only [ht, SymState.toState_pc, dp0SymKEnd.res, E.eval, BinOp.eval, CmpOp.eval,
      hu4_11, hu4_16, hk1_add, hge_eq]
    by_cases h : k < nh
    · simp only [h, decide_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
  refine ⟨t, 4 + kCl + 7 + 11 * endS + 3, 7 + kCl + 7 + 11 * endS + 3,
    by dsimp only [dp0RowCostSG, endS, maxS]; omega,
    by dsimp only [dp0RowCostSG, endS, maxS]; omega,
    Steps.of_eq (hstK0.trans (hstCl.trans (hstK1.trans (hstS.trans hstEnd))))
      (by simp [dp0SymK0.res, dp0SymK1.res, dp0SymKEnd.res]; omega)
      (by simp [dp0SymK0.res, dp0SymK1.res, dp0SymKEnd.res]; omega),
    htpc,
    by simp only [ht, SymState.toState_getReg, dp0SymKEnd.res, RegFile.get, E.eval, BinOp.eval, hu4_16, hk1_add],
    by simp only [ht, SymState.toState_getReg, dp0SymKEnd.res, RegFile.get, E.eval, BinOp.eval, hu4_29, BitVec.add_zero],
    fun j hj => by
      rw [hmemEnd, hmemS _ (by intro rng hrng; simp at hrng; subst hrng; left
                               rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
                                 Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hdpHi; omega)]; omega), hmem3]
      exact hcurZ j hj,
    fun x hx => by
      by_cases hxe : x < endS
      · rw [hmemEnd]; simpa only [hkPrev] using hu4Mem x (Nat.zero_le _) hxe
      · rw [hmemEnd, hmemS _ (by intro rng hrng; simp at hrng; subst hrng; right
                                 rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
                                   Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hdpHi; omega)]; omega),
          hmem3, hcurR x hx, dpCnt_zero_above w (w - 2) k x (by omega)],
    (hreg_s4.mono (by decide)).trans (hregEnd.mono (by decide)) (fun _ h => h) (fun _ h => h),
    fun a ha => by
      have h0 := ha _ List.mem_cons_self
      rw [hmemEnd, hmemS a (by intro r hr; simp at hr; subst hr; omega), hmem3]⟩

private theorem dp0_k_loop_spec {image : Image} {base dpBase : Word}
    (hcode : CodeAt image base CODE_build_dp0_only_SG)
    (hdp8 : dpBase.toNat % 8 = 0) (hdpHi : dpBase.toNat + 12 * 8192 ≤ MEMORY_BYTES)
    (nh w V : Nat) (_hnh1 : 1 ≤ nh) (hnh : nh ≤ 11) (hw2 : 2 ≤ w) (hw : w ≤ 65) (hV : V ≤ 560) :
    ∀ (rem k : Nat) (_hk : k + rem = nh) (_hk1 : 1 ≤ k) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 6) →
      (∀ r ≤ 12, Dp0Pad s dpBase w r) →
      (∀ r < k,
        (∀ j < 64, s.getMem (dpBase + BitVec.ofNat 64 (8192 * r + 8 * j)) = 0#64) ∧
        (∀ x < V + 1, s.getMem (dpBase + BitVec.ofNat 64 (8192 * r + 512 + 8 * x)) =
          BitVec.ofNat 64 (dpCnt w (w - 2) r 0 x))) →
      (∀ r, k ≤ r → r ≤ nh →
        (∀ j < 64, s.getMem (dpBase + BitVec.ofNat 64 (8192 * r + 8 * j)) = 0#64) ∧
        (∀ x < V + 1, s.getMem (dpBase + BitVec.ofNat 64 (8192 * r + 512 + 8 * x)) = 0#64)) →
      s.getReg .x11 = BitVec.ofNat 64 nh →
      s.getReg .x13 = BitVec.ofNat 64 V →
      s.getReg .x14 = BitVec.ofNat 64 (w - 1) →
      s.getReg .x15 = BitVec.ofNat 64 (8 * w) →
      s.getReg .x16 = BitVec.ofNat 64 k →
      s.getReg .x17 = dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512) →
      ∃ t : MachineState, ∃ steps cyc : Nat,
        steps ≤ dp0RowsCostSG 15 w V rem k ∧
        cyc ≤ dp0RowsCostSG 18 w V rem k ∧
        Steps image s steps cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 32) ∧
        Dp0TableAt t dpBase nh w V ∧
        RegsPreserved buildDp0Clob s t ∧
        MemEqOutside [(dpBase.toNat + 8192 * k, dpBase.toNat + 8192 * (nh + 1))] s t ∧
        Dp0Pad t dpBase w 12 := by
  intro rem
  induction rem with
  | zero =>
    intro k hk hk1 s hpc hpad hdone hzero hx11 hx13 hx14 hx15 hx16 hx17
    obtain ⟨t, st, cyc, hstLe, hcycLe, hst, htpc, _, _, htZ, htR, hreg, hmem⟩ :=
      dp0_k_iter_spec hcode hdp8 hdpHi nh w V k hnh hw2 hw hV hk1 (by omega) s hpc
        (hpad (k - 1) (by omega)) (hdone (k - 1) (by omega)).1 (hdone (k - 1) (by omega)).2
        (hzero k le_rfl (by omega)).1 (hzero k le_rfl (by omega)).2
        hx11 hx13 hx14 hx15 hx16 hx17
    rw [if_neg (by omega : ¬ k < nh)] at htpc
    have hkeq : k = nh := by omega
    refine ⟨t, st, cyc, hstLe, hcycLe, hst, htpc, ?_, hreg.mono (by decide),
      fun a ha => hmem a (by have h0 := ha _ List.mem_cons_self; intro r hr; simp at hr; subst hr
                             exact h0.imp id (fun h => le_trans (dp0_row_le _ (by omega)) h)),
      (hpad 12 le_rfl).of_memEq hdpHi le_rfl hmem (by omega)⟩
    intro r hr
    by_cases hrk : r < k
    · refine ⟨fun j hj => ?_, fun x hx => ?_⟩
      · rw [hmem _ (by intro rng hrng; simp at hrng; subst hrng; left
                       rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
                         Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hdpHi; omega)]; omega)]
        exact (hdone r hrk).1 j hj
      · rw [hmem _ (by dsimp only [dp0RowLen] at hx
                       intro rng hrng; simp at hrng; subst hrng; left
                       rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
                         Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hdpHi; omega)]; omega)]
        exact (hdone r hrk).2 x hx
    · have heq : r = k := by omega
      subst heq; exact ⟨htZ, htR⟩
  | succ rem ih =>
    intro k hk hk1 s hpc hpad hdone hzero hx11 hx13 hx14 hx15 hx16 hx17
    obtain ⟨u1, st1, cyc1, hst1Le, hcyc1Le, hst1, hu1pc, hu1_16, hu1_17, hu1Z, hu1R, hreg1, hmem1⟩ :=
      dp0_k_iter_spec hcode hdp8 hdpHi nh w V k hnh hw2 hw hV hk1 (by omega) s hpc
        (hpad (k - 1) (by omega)) (hdone (k - 1) (by omega)).1 (hdone (k - 1) (by omega)).2
        (hzero k le_rfl (by omega)).1 (hzero k le_rfl (by omega)).2
        hx11 hx13 hx14 hx15 hx16 hx17
    rw [if_pos (by omega : k < nh)] at hu1pc
    have hdone1 : ∀ r < k + 1,
        (∀ j < 64, u1.getMem (dpBase + BitVec.ofNat 64 (8192 * r + 8 * j)) = 0#64) ∧
        (∀ x < V + 1, u1.getMem (dpBase + BitVec.ofNat 64 (8192 * r + 512 + 8 * x)) =
          BitVec.ofNat 64 (dpCnt w (w - 2) r 0 x)) := by
      intro r hr
      by_cases hrk : r < k
      · refine ⟨fun j hj => ?_, fun x hx => ?_⟩
        · rw [hmem1 _ (by intro rng hrng; simp at hrng; subst hrng; left
                          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
                            Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hdpHi; omega)]; omega)]
          exact (hdone r hrk).1 j hj
        · rw [hmem1 _ (by intro rng hrng; simp at hrng; subst hrng; left
                          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
                            Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hdpHi; omega)]; omega)]
          exact (hdone r hrk).2 x hx
      · have heq : r = k := by omega
        subst heq; exact ⟨hu1Z, hu1R⟩
    have hrow_toNat : ∀ r ≤ nh, ∀ off < 8192,
        (dpBase + BitVec.ofNat 64 (8192 * r + off)).toNat = dpBase.toNat + 8192 * r + off := fun r hr off hoff => by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
      have hlt : dpBase.toNat + (8192 * r + off) < 2 ^ 64 := by unfold MEMORY_BYTES at hdpHi; omega
      rw [Nat.mod_eq_of_lt hlt]; omega
    have hzero1 : ∀ r, k + 1 ≤ r → r ≤ nh →
        (∀ j < 64, u1.getMem (dpBase + BitVec.ofNat 64 (8192 * r + 8 * j)) = 0#64) ∧
        (∀ x < V + 1, u1.getMem (dpBase + BitVec.ofNat 64 (8192 * r + 512 + 8 * x)) = 0#64) := by
      intro r hr1 hr2
      refine ⟨fun j hj => ?_, fun x hx => ?_⟩
      · rw [hmem1 _ (by intro rng hrng; simp at hrng; subst hrng; right
                        rw [hrow_toNat r hr2 (8 * j) (by omega)]
                        exact le_trans (dp0_row_le _ hr1) (Nat.le_add_right _ _))]
        exact (hzero r (by omega) hr2).1 j hj
      · rw [hmem1 _ (by intro rng hrng; simp at hrng; subst hrng; right
                        rw [show 8192 * r + 512 + 8 * x = 8192 * r + (512 + 8 * x) by omega,
                          hrow_toNat r hr2 (512 + 8 * x) (by omega)]
                        exact le_trans (dp0_row_le _ hr1) (Nat.le_add_right _ _))]
        exact (hzero r (by omega) hr2).2 x hx
    obtain ⟨t, stT, cycT, hstTLe, hcycTLe, hstT, htpc, hdpT, hregT, hmemT, hpadT⟩ :=
      ih (k + 1) (by omega) (by omega) u1 hu1pc (fun r hr => (hpad r hr).of_memEq hdpHi hr hmem1 (by omega)) hdone1 hzero1
        (by rw [hreg1 .x11 (by decide), hx11]) (by rw [hreg1 .x13 (by decide), hx13])
        (by rw [hreg1 .x14 (by decide), hx14]) (by rw [hreg1 .x15 (by decide), hx15])
        hu1_16 (by simpa only [Nat.add_sub_cancel] using hu1_17)
    refine ⟨t, st1 + stT, cyc1 + cycT,
      Nat.add_le_add hst1Le hstTLe,
      Nat.add_le_add hcyc1Le hcycTLe,
      hst1.trans hstT, htpc, hdpT,
      (hreg1.mono (by decide)).trans hregT (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        have hlo : dpBase.toNat + 8192 * k ≤ dpBase.toNat + 8192 * (k + 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 8192 (Nat.le_succ k)) _
        have hhi : dpBase.toNat + 8192 * (k + 1) ≤ dpBase.toNat + 8192 * (nh + 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 8192 (by omega)) _
        rw [hmemT a (by intro r hr; simp at hr; subst hr; exact h0.imp (fun h => lt_of_lt_of_le h hlo) id),
          hmem1 a (by intro r hr; simp at hr; subst hr; exact h0.imp id (fun h => le_trans (dp0_row_le _ (by omega)) h))], hpadT⟩

/-- Full specification of `build_dp0_only` (`CODE_build_dp0_only_SG`, 33 insns). -/
theorem buildDp0Only_spec {image : Image} {base dpBase : Word}
    (hcode : CodeAt image base CODE_build_dp0_only_SG)
    (nh w V : Nat) (hnh1 : 1 ≤ nh) (hnh11 : nh ≤ 11) (hw2 : 2 ≤ w) (hw65 : w ≤ 65) (hV : V ≤ 560)
    (hdp8 : dpBase.toNat % 8 = 0) (hdpHi : dpBase.toNat + 0x18000 ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = base) (hzero0 : Dp0Zeroed s dpBase)
    (hpad : 64 < w → 8 ≤ dpBase.toNat ∧ s.getMem (dpBase - 8#64) = 0#64)
    (ha0 : s.getReg .x10 = dpBase)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 nh)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 w)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 V) :
    ∃ st cyc t, Steps image s st cyc t ∧
      cyc ≤ 56000 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved buildDp0Clob s t ∧
      MemEqOutside [dp0Range dpBase] s t ∧
      Dp0TableAt t dpBase nh w V ∧
      t.getMem (dpBase + BitVec.ofNat 64 (12 * 8192) - 8#64) = 0#64 := by
  have hzero : ∀ a : Word, a.toNat % 8 = 0 → dpBase.toNat ≤ a.toNat → a.toNat < dpBase.toNat + 12 * 8192 →
      s.getMem a = 0#64 := fun a h8 h1 h2 => by
    have h := hzero0 ((a.toNat - dpBase.toNat) / 8) (by omega)
    rwa [show dpBase + BitVec.ofNat 64 (8 * ((a.toNat - dpBase.toNat) / 8)) = a by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega] at h
  have h512_toNat : (dpBase + 512#64).toNat = dpBase.toNat + 512 := by
    rw [BitVec.toNat_add, show (512#64 : Word).toNat = 512 from rfl]
    exact Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hdpHi; omega)
  have hsubInit : CodeAt image base dp0Init := by simpa [dp0Init, sliceCode] using CodeAt.sub hcode 0 6 (by decide)
  have hoblInit : dp0SymInit.res.obligs s := by
    simp only [Result.obligs, dp0SymInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ha0, and_true]
    exact accessValid_of_nat _ 8 (by rw [h512_toNat]; unfold MEMORY_BYTES at *; omega) (by rw [h512_toNat]; omega)
  have hstInit := symRun_reloc dp0SymInit dp0IndepInit hsubInit s hpc hoblInit
  set u1 := dp0SymInit.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 6) := by
    simp only [hu1, SymState.toState_pc, dp0SymInit.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregInit : RegsPreserved [.x5, .x14, .x15, .x16, .x17] s u1 := SymState.regsPreserved (by decide) s _
  have hmemInit : MemEqOutside [(dpBase.toNat + 512, dpBase.toNat + 520)] s u1 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu1, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
      intro kv hkv; simp only [dp0SymInit.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, BinOp.eval, ha0, h512_toNat] at h1; omega)]
  have hpad1 : ∀ r ≤ 12, Dp0Pad u1 dpBase w r := fun r hr => by
    refine Dp0Pad.of_memEq (s := s) (fun hw' => ?_) hdpHi hr hmemInit (by omega)
    by_cases hr0 : r = 0
    · subst hr0; simpa using hpad (hw' rfl)
    · have hnat : (dpBase + BitVec.ofNat 64 (8192 * r) - 8#64).toNat = dpBase.toNat + 8192 * r - 8 := by
        unfold MEMORY_BYTES at hdpHi
        have h1 : (dpBase + BitVec.ofNat 64 (8192 * r)).toNat = dpBase.toNat + 8192 * r := by
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [BitVec.toNat_sub, h1, show (8#64 : Word).toNat = 8 from rfl]; omega
      exact ⟨by omega, hzero _ (by omega) (by omega) (by omega)⟩
  have hdone1 : ∀ r < 1,
      (∀ j < 64, u1.getMem (dpBase + BitVec.ofNat 64 (8192 * r + 8 * j)) = 0#64) ∧
      (∀ x < V + 1, u1.getMem (dpBase + BitVec.ofNat 64 (8192 * r + 512 + 8 * x)) =
        BitVec.ofNat 64 (dpCnt w (w - 2) r 0 x)) := by
    intro r hr
    have hr0 : r = 0 := by omega
    subst hr0
    refine ⟨fun j hj => ?_, fun x hx => ?_⟩
    · have htoNat : (dpBase + BitVec.ofNat 64 (8192 * 0 + 8 * j)).toNat = dpBase.toNat + 8 * j := by
        rw [Nat.mul_zero, Nat.zero_add, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
        exact Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hdpHi; omega)
      rw [hmemInit _ (by intro rng hrng; simp at hrng; subst hrng; left; omega)]
      exact hzero _ (by omega) (by omega) (by omega)
    · cases x with
      | zero =>
        simp only [hu1, SymState.toState_getMem, dp0SymInit.res, memEval, Addr.eval, E.eval, BinOp.eval,
          ha0, Nat.mul_zero, Nat.zero_add, Nat.add_zero, show BitVec.ofNat 64 512 = 512#64 from rfl, ↓reduceIte]
        rfl
      | succ x' =>
        have htoNat : (dpBase + BitVec.ofNat 64 (8192 * 0 + 512 + 8 * (x' + 1))).toNat =
            dpBase.toNat + 512 + 8 * (x' + 1) := by
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
          rw [Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hdpHi; omega)]; omega
        rw [hmemInit _ (by intro rng hrng; simp at hrng; subst hrng; right; omega),
          hzero _ (by omega) (by omega) (by omega)]
        simp [dpCnt]
  have hzero1 : ∀ r, 1 ≤ r → r ≤ nh →
      (∀ j < 64, u1.getMem (dpBase + BitVec.ofNat 64 (8192 * r + 8 * j)) = 0#64) ∧
      (∀ x < V + 1, u1.getMem (dpBase + BitVec.ofNat 64 (8192 * r + 512 + 8 * x)) = 0#64) := by
    intro r hr1 hr2
    refine ⟨fun j hj => ?_, fun x hx => ?_⟩
    · have htoNat : (dpBase + BitVec.ofNat 64 (8192 * r + 8 * j)).toNat = dpBase.toNat + 8192 * r + 8 * j := by
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hdpHi; omega)]; omega
      rw [hmemInit _ (by intro rng hrng; simp at hrng; subst hrng; right; omega)]
      exact hzero _ (by omega) (by omega) (by omega)
    · have htoNat : (dpBase + BitVec.ofNat 64 (8192 * r + 512 + 8 * x)).toNat =
          dpBase.toNat + 8192 * r + 512 + 8 * x := by
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hdpHi; omega)]; omega
      rw [hmemInit _ (by intro rng hrng; simp at hrng; subst hrng; right; omega)]
      exact hzero _ (by omega) (by omega) (by omega)
  have hu1_14 : u1.getReg .x14 = BitVec.ofNat 64 (w - 1) := by
    simp only [hu1, SymState.toState_getReg, dp0SymInit.res, RegFile.get, E.eval, BinOp.eval, ha2]
    rw [show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
      VfCommonHelpers.bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      bv_ofNat_toNat_of_lt (by omega)]
  have hu1_15 : u1.getReg .x15 = BitVec.ofNat 64 (8 * w) := by
    simp only [hu1, SymState.toState_getReg, dp0SymInit.res, RegFile.get, E.eval, BinOp.eval, ha2,
      show (3#64 : Word).toNat % 64 = 3 from rfl]
    rw [VfCommonHelpers.bv_shl_ofNat_eq w 3 (by decide) (by omega), show w * 2 ^ 3 = 8 * w by omega]
  obtain ⟨u2, stL, cycL, _, hcycL_le, hstL, hu2pc, hdp2, hregL, hmemL, hpadL⟩ :=
    dp0_k_loop_spec hcode hdp8 hdpHi nh w V hnh1 hnh11 hw2 hw65 hV (nh - 1) 1 (by omega) le_rfl u1 hu1pc
      hpad1 hdone1 hzero1 (by rw [hregInit .x11 (by decide), ha1]) (by rw [hregInit .x13 (by decide), ha3])
      hu1_14 hu1_15
      (by simp [hu1, dp0SymInit.res, RegFile.get, E.eval])
      (by simp only [hu1, SymState.toState_getReg, dp0SymInit.res, RegFile.get, E.eval, BinOp.eval,
            ha0, Nat.sub_self, Nat.mul_zero, Nat.zero_add])
  have hret := Steps.of_ret hcode 32 rfl u2 hu2pc
  have hregAll : RegsPreserved buildDp0Clob s u2 :=
    (hregInit.mono (by decide)).trans hregL (fun _ h => h) (fun _ h => h)
  have hcyc_bound : 6 + cycL + 1 ≤ 56000 := by
    have h1 := dp0RowsCostSG_le w V hw65 hV (nh - 1) 1
    have h2 := dp0RowsCostSG_nh_le nh hnh1 hnh11
    have h3 : 7 + dp0RowsCostSG 18 65 560 10 1 = 44150 := by decide
    omega
  refine ⟨6 + stL + 1, 6 + cycL + 1, u2.setPC (u2.getReg .x1 &&& ~~~1#64),
    Steps.of_eq (hstInit.trans (hstL.trans hret))
      (by simp [dp0SymInit.res]; omega) (by simp [dp0SymInit.res]; omega),
    hcyc_bound,
    by change u2.getReg .x1 &&& ~~~1#64 = _; rw [hregAll .x1 (by decide)],
    fun r hr => by rw [MachineState.getReg_setPC]; exact hregAll r hr,
    fun a ha => by
      have h0 := ha _ List.mem_cons_self
      rw [MachineState.getMem_setPC,
        hmemL a (by intro r hr; simp at hr; subst hr; dsimp only [dp0Range] at h0; omega),
        hmemInit a (by intro r hr; simp at hr; subst hr; dsimp only [dp0Range] at h0; omega)],
    fun k hk => ⟨fun j hj => by rw [MachineState.getMem_setPC]; exact (hdp2 k hk).1 j hj,
                 fun sv hsv => by rw [MachineState.getMem_setPC]; exact (hdp2 k hk).2 sv hsv⟩,
    by rw [MachineState.getMem_setPC]; exact (hpadL (fun h => absurd h (by decide))).2⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpProof
