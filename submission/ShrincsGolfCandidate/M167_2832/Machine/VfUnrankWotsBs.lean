import ShrincsGolfCandidate.M167_2832.Machine.VfCumAProof
import ShrincsGolfCandidate.M167_2832.Machine.MemPreds

/-!
# `M167_2832` WOTS+C MitM Unranking: Shape-A Binary Search & `step1Idx`/`step1Idx2` Scan (`VfUnrankWotsBs.lean`)

Proves two components of `CODE_unrank_wots_mitm` (`0x17ec`) and its S=2802 extensions:
1. `uwm_shape_a_spec` (`CODE_VF_uwm_shape_a_c2` at `base + 0x1408`, 80 insns, `≤ 188` st / `≤ 209` cyc,
   zero mem writes): 9-step binary search on `CumAInMem` (`400` entries, `C = 2, V = 398`), then
   computes `R0, R0+R1, R0+R1+R2`, `L0, L1`, picks `c0 ∈ {0, 1, 2}`, `rem'`, and
   `rCnt = dpAtMost 43 41 11 (2 - c0) (398 - s0)`, jumping back to `base + 4 * 124`.
2. `uwm_s1i_spec` (`CODE_unrank_wots_mitm[213..216]` + `CODE_VF_uwm_s1i_c2` at `base + 0x1790`, 29 insns):
   zero-pads slot 21 (for `L < 22`) and scans for BOTH `WotsCode.step1Idx` (`+176`) and
   `WotsCode.step1Idx2` (`+184`), jumping back to `base + 4 * 227`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsBs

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
open ShrincsGolfCandidate.M167_2832.Machine.VfCumAProof

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

private abbrev sliceCode (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len

def uwmBsClob  : List Reg := [.x5, .x6, .x28, .x29, .x30, .x31]
def uwmSaClob  : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23, .x24, .x28, .x29, .x30, .x31]
def uwmS1iClob : List Reg := [.x5, .x6, .x7, .x28, .x29, .x30, .x31]

theorem mitmPref_succ (w b l0 l1 maxC V n : Nat) :
    mitmPref w b l0 l1 maxC V (n + 1) = mitmPref w b l0 l1 maxC V n + mitmCnt w b l0 l1 maxC V n := rfl

private theorem mitmPref_mono (w b l0 l1 maxC V : Nat) :
    ∀ a c, a ≤ c → mitmPref w b l0 l1 maxC V a ≤ mitmPref w b l0 l1 maxC V c := by
  intro a c hac
  induction hac with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (by rw [mitmPref_succ]; exact Nat.le_add_right _ _)

/-- Exact characterization of `mitmFindS0` when `mitmPref s0 ≤ rk < mitmPref (s0 + 1)`. -/
theorem mitmFindS0_of_bracket (w b l0 l1 maxC V : Nat) :
    ∀ (cur s0 rk : Nat), cur ≤ s0 → s0 ≤ V →
      mitmPref w b l0 l1 maxC V s0 ≤ mitmPref w b l0 l1 maxC V cur + rk →
      mitmPref w b l0 l1 maxC V cur + rk < mitmPref w b l0 l1 maxC V (s0 + 1) →
      mitmFindS0 w b l0 l1 maxC V rk cur = (s0, mitmPref w b l0 l1 maxC V cur + rk - mitmPref w b l0 l1 maxC V s0) := by
  intro cur s0
  induction hdiff : s0 - cur generalizing cur with
  | zero =>
    intro rk hle hs0 hlo hhi
    have heq : cur = s0 := by omega
    subst heq
    rw [mitmFindS0, if_pos hs0]
    have hlt : rk < mitmCnt w b l0 l1 maxC V cur := by
      rw [mitmPref_succ] at hhi; omega
    rw [if_pos hlt]; congr 1; omega
  | succ m ih =>
    intro rk hle hs0 hlo hhi
    have hltS : cur < s0 := by omega
    have hleV : cur ≤ V := by omega
    rw [mitmFindS0, if_pos hleV]
    have hmono := mitmPref_mono w b l0 l1 maxC V (cur + 1) s0 (by omega)
    have hge : mitmCnt w b l0 l1 maxC V cur ≤ rk := by
      have h1 := mitmPref_succ w b l0 l1 maxC V cur; omega
    rw [if_neg (by omega : ¬ rk < mitmCnt w b l0 l1 maxC V cur)]
    have hpr : mitmPref w b l0 l1 maxC V (cur + 1) + (rk - mitmCnt w b l0 l1 maxC V cur) =
        mitmPref w b l0 l1 maxC V cur + rk := by rw [mitmPref_succ]; omega
    rw [ih (cur + 1) (by omega) (rk - mitmCnt w b l0 l1 maxC V cur) (by omega) hs0 (by omega) (by omega), hpr]

theorem cumAVal_399_eq : cumAVal 399 = N_HTX 0 := by
  unfold cumAVal
  have htot := mitmPref_total 0
  simpa [htW, htHalfL0, htHalfL1, htC, htV] using htot

/-! ### Part 1: Shape A Binary Search & `cL ∈ {0, 1, 2}` Selection (`CODE_VF_uwm_shape_a_c2`) -/

private def uwmSaInit : List (BitVec 32) := sliceCode CODE_VF_uwm_shape_a_c2 0 3
private def uwmBsHead : List (BitVec 32) := sliceCode CODE_VF_uwm_shape_a_c2 3 3
private def uwmBsCmp0 : List (BitVec 32) := sliceCode CODE_VF_uwm_shape_a_c2 6 7
private def uwmBsCmp1 : List (BitVec 32) := sliceCode CODE_VF_uwm_shape_a_c2 13 1
private def uwmBsCmp2 : List (BitVec 32) := sliceCode CODE_VF_uwm_shape_a_c2 14 1
private def uwmBsLo   : List (BitVec 32) := sliceCode CODE_VF_uwm_shape_a_c2 15 2
private def uwmBsHi   : List (BitVec 32) := sliceCode CODE_VF_uwm_shape_a_c2 17 2
private def uwmSaSub  : List (BitVec 32) := sliceCode CODE_VF_uwm_shape_a_c2 19 12
private def uwmSaDp0  : List (BitVec 32) := sliceCode CODE_VF_uwm_shape_a_c2 31 6
private def uwmSaDp1  : List (BitVec 32) := sliceCode CODE_VF_uwm_shape_a_c2 37 10
private def uwmSaDp2  : List (BitVec 32) := sliceCode CODE_VF_uwm_shape_a_c2 47 7
private def uwmSaC0M  : List (BitVec 32) := sliceCode CODE_VF_uwm_shape_a_c2 54 3
private def uwmSaC0B1 : List (BitVec 32) := sliceCode CODE_VF_uwm_shape_a_c2 57 1
private def uwmSaC0B2 : List (BitVec 32) := sliceCode CODE_VF_uwm_shape_a_c2 58 1
private def uwmSaC1M  : List (BitVec 32) := sliceCode CODE_VF_uwm_shape_a_c2 59 7
private def uwmSaC1B1 : List (BitVec 32) := sliceCode CODE_VF_uwm_shape_a_c2 66 1
private def uwmSaC1B2 : List (BitVec 32) := sliceCode CODE_VF_uwm_shape_a_c2 67 1
private def uwmSaHit2 : List (BitVec 32) := sliceCode CODE_VF_uwm_shape_a_c2 68 7
private def uwmSaHit0 : List (BitVec 32) := sliceCode CODE_VF_uwm_shape_a_c2 75 2
private def uwmSaHit1 : List (BitVec 32) := sliceCode CODE_VF_uwm_shape_a_c2 77 3

shrincs_block uwmSymSaInit := symRun {} uwmSaInit 0x1000#64 6
shrincs_block uwmSymBsHead := symRun {} uwmBsHead 0x1000#64 6
shrincs_block uwmSymBsCmp0 := symRun {} uwmBsCmp0 0x1000#64 10
shrincs_block uwmSymBsCmp1 := symRun {} uwmBsCmp1 0x1000#64 4
shrincs_block uwmSymBsCmp2 := symRun {} uwmBsCmp2 0x1000#64 4
shrincs_block uwmSymBsLo   := symRun {} uwmBsLo   0x1000#64 4
shrincs_block uwmSymBsHi   := symRun {} uwmBsHi   0x1000#64 4
shrincs_block uwmSymSaSub  := symRun {} uwmSaSub  0x1000#64 16
shrincs_block uwmSymSaDp0  := symRun {} uwmSaDp0  0x1000#64 10
shrincs_block uwmSymSaDp1  := symRun {} uwmSaDp1  0x1000#64 14
shrincs_block uwmSymSaDp2  := symRun {} uwmSaDp2  0x1000#64 10
shrincs_block uwmSymSaC0M  := symRun {} uwmSaC0M  0x1000#64 6
shrincs_block uwmSymSaC0B1 := symRun {} uwmSaC0B1 0x1000#64 4
shrincs_block uwmSymSaC0B2 := symRun {} uwmSaC0B2 0x1000#64 4
shrincs_block uwmSymSaC1M  := symRun {} uwmSaC1M  0x1000#64 10
shrincs_block uwmSymSaC1B1 := symRun {} uwmSaC1B1 0x1000#64 4
shrincs_block uwmSymSaC1B2 := symRun {} uwmSaC1B2 0x1000#64 4
shrincs_block uwmSymSaHit2 := symRun {} uwmSaHit2 0x1000#64 10
shrincs_block uwmSymSaHit0 := symRun {} uwmSaHit0 0x1000#64 4
shrincs_block uwmSymSaHit1 := symRun {} uwmSaHit1 0x1000#64 6

private theorem uwmIndepSaInit : allPcIndep uwmSaInit = true := rfl
private theorem uwmIndepBsHead : allPcIndep uwmBsHead = true := rfl
private theorem uwmIndepBsCmp0 : allPcIndep uwmBsCmp0 = true := rfl
private theorem uwmIndepBsCmp1 : allPcIndep uwmBsCmp1 = true := rfl
private theorem uwmIndepBsCmp2 : allPcIndep uwmBsCmp2 = true := rfl
private theorem uwmIndepBsLo   : allPcIndep uwmBsLo   = true := rfl
private theorem uwmIndepBsHi   : allPcIndep uwmBsHi   = true := rfl
private theorem uwmIndepSaSub  : allPcIndep uwmSaSub  = true := rfl
private theorem uwmIndepSaDp0  : allPcIndep uwmSaDp0  = true := rfl
private theorem uwmIndepSaDp1  : allPcIndep uwmSaDp1  = true := rfl
private theorem uwmIndepSaDp2  : allPcIndep uwmSaDp2  = true := rfl
private theorem uwmIndepSaC0M  : allPcIndep uwmSaC0M  = true := rfl
private theorem uwmIndepSaC0B1 : allPcIndep uwmSaC0B1 = true := rfl
private theorem uwmIndepSaC0B2 : allPcIndep uwmSaC0B2 = true := rfl
private theorem uwmIndepSaC1M  : allPcIndep uwmSaC1M  = true := rfl
private theorem uwmIndepSaC1B1 : allPcIndep uwmSaC1B1 = true := rfl
private theorem uwmIndepSaC1B2 : allPcIndep uwmSaC1B2 = true := rfl
private theorem uwmIndepSaHit2 : allPcIndep uwmSaHit2 = true := rfl
private theorem uwmIndepSaHit0 : allPcIndep uwmSaHit0 = true := rfl
private theorem uwmIndepSaHit1 : allPcIndep uwmSaHit1 = true := rfl

private theorem uwmMemSaInit : uwmSymSaInit.res.st.mem = [] := rfl
private theorem uwmMemBsHead : uwmSymBsHead.res.st.mem = [] := rfl
private theorem uwmMemBsCmp0 : uwmSymBsCmp0.res.st.mem = [] := rfl
private theorem uwmMemBsCmp1 : uwmSymBsCmp1.res.st.mem = [] := rfl
private theorem uwmMemBsCmp2 : uwmSymBsCmp2.res.st.mem = [] := rfl
private theorem uwmMemBsLo   : uwmSymBsLo.res.st.mem   = [] := rfl
private theorem uwmMemBsHi   : uwmSymBsHi.res.st.mem   = [] := rfl
private theorem uwmMemSaSub  : uwmSymSaSub.res.st.mem  = [] := rfl
private theorem uwmMemSaDp0  : uwmSymSaDp0.res.st.mem  = [] := rfl
private theorem uwmMemSaDp1  : uwmSymSaDp1.res.st.mem  = [] := rfl
private theorem uwmMemSaDp2  : uwmSymSaDp2.res.st.mem  = [] := rfl
private theorem uwmMemSaC0M  : uwmSymSaC0M.res.st.mem  = [] := rfl
private theorem uwmMemSaC0B1 : uwmSymSaC0B1.res.st.mem = [] := rfl
private theorem uwmMemSaC0B2 : uwmSymSaC0B2.res.st.mem = [] := rfl
private theorem uwmMemSaC1M  : uwmSymSaC1M.res.st.mem  = [] := rfl
private theorem uwmMemSaC1B1 : uwmSymSaC1B1.res.st.mem = [] := rfl
private theorem uwmMemSaC1B2 : uwmSymSaC1B2.res.st.mem = [] := rfl
private theorem uwmMemSaHit2 : uwmSymSaHit2.res.st.mem = [] := rfl
private theorem uwmMemSaHit0 : uwmSymSaHit0.res.st.mem = [] := rfl
private theorem uwmMemSaHit1 : uwmSymSaHit1.res.st.mem = [] := rfl

/-- Binary search loop `uwm2_bs` (`[3..18]`): finds `s0 < 399` with `cumAVal s0 ≤ rk < cumAVal (s0 + 1)`. -/
theorem uwm_bsearch_spec {image : Image} {baseSa : Word}
    (hcode : CodeAt image baseSa CODE_VF_uwm_shape_a_c2) (rk : Nat) (hrk128 : rk < 2 ^ 128) :
    ∀ (k lo hi : Nat) (_hlo : lo < hi) (_hhi : hi ≤ 399) (_hspan : hi - lo ≤ 2 ^ k)
      (_hbrLo : cumAVal lo ≤ rk) (_hbrHi : rk < cumAVal hi) (s : MachineState),
      CumAInMem s →
      s.pc = baseSa + BitVec.ofNat 64 (4 * 3) →
      s.getReg .x5 = BitVec.ofNat 64 lo →
      s.getReg .x6 = BitVec.ofNat 64 hi →
      s.getReg .x7 = ADDR_CUM_A →
      s.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64) →
      s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64) →
      ∃ t : MachineState, ∃ idx st cyc : Nat,
        st ≤ 14 * k + 3 ∧ cyc ≤ 14 * k + 3 ∧
        Steps image s st cyc t ∧
        t.pc = baseSa + BitVec.ofNat 64 (4 * 19) ∧
        idx < 399 ∧ cumAVal idx ≤ rk ∧ rk < cumAVal (idx + 1) ∧
        t.getReg .x5 = BitVec.ofNat 64 idx ∧
        RegsPreserved uwmBsClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro k
  induction k with
  | zero =>
    intro lo hi hlo hhi hspan hbrLo hbrHi s hcum hpc hx5 hx6 hx7 hx11 hx12
    have hdiff1 : hi - lo = 1 := by omega
    have hsubH : CodeAt image (baseSa + BitVec.ofNat 64 (4 * 3)) uwmBsHead := by
      simpa [uwmBsHead] using CodeAt.sub hcode 3 3 (by decide)
    have hstH := symRun_reloc uwmSymBsHead uwmIndepBsHead hsubH s hpc
      (by simp [Result.obligs, uwmSymBsHead.res, Oblig.all])
    set t := uwmSymBsHead.res.st.toState s _ with ht
    have hregH : RegsPreserved [.x28, .x29] s t := SymState.regsPreserved (by decide) s _
    have hsub_eq : BitVec.ofNat 64 hi - BitVec.ofNat 64 lo = 1#64 := by
      rw [bv_ofNat_sub (by omega) (by omega), hdiff1]
    refine ⟨t, lo, 3, 3, by omega, by omega,
      Steps.of_eq hstH (by simp [uwmSymBsHead.res]) (by simp [uwmSymBsHead.res]),
      by simp only [ht, SymState.toState_pc, uwmSymBsHead.res, E.eval, BinOp.eval, CmpOp.eval,
           hx5, hx6, hsub_eq, beq_self_eq_true, ↓reduceIte]; exact bv_reloc_off baseSa _ _ _ rfl,
      by omega, hbrLo, by rwa [show lo + 1 = hi by omega],
      by rw [hregH .x5 (by decide), hx5],
      hregH.mono (by decide), SymState.memEq_of_nil uwmMemBsHead s _⟩
  | succ k ih =>
    intro lo hi hlo hhi hspan hbrLo hbrHi s hcum hpc hx5 hx6 hx7 hx11 hx12
    have hsubH : CodeAt image (baseSa + BitVec.ofNat 64 (4 * 3)) uwmBsHead := by
      simpa [uwmBsHead] using CodeAt.sub hcode 3 3 (by decide)
    have hstH := symRun_reloc uwmSymBsHead uwmIndepBsHead hsubH s hpc
      (by simp [Result.obligs, uwmSymBsHead.res, Oblig.all])
    set u1 := uwmSymBsHead.res.st.toState s _ with hu1
    have hreg1 : RegsPreserved [.x28, .x29] s u1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemBsHead s _
    have hsub_eq : BitVec.ofNat 64 hi - BitVec.ofNat 64 lo = BitVec.ofNat 64 (hi - lo) :=
      bv_ofNat_sub (by omega) (by omega)
    by_cases h1 : hi - lo = 1
    · refine ⟨u1, lo, 3, 3, by omega, by omega,
        Steps.of_eq hstH (by simp [uwmSymBsHead.res]) (by simp [uwmSymBsHead.res]),
        by simp only [hu1, SymState.toState_pc, uwmSymBsHead.res, E.eval, BinOp.eval, CmpOp.eval,
             hx5, hx6, hsub_eq, h1, show BitVec.ofNat 64 1 = 1#64 from rfl, beq_self_eq_true, ↓reduceIte]
           exact bv_reloc_off baseSa _ _ _ rfl,
        by omega, hbrLo, by rwa [show lo + 1 = hi by omega],
        by rw [hreg1 .x5 (by decide), hx5], hreg1.mono (by decide), hmem1⟩
    · have hne1 : (BitVec.ofNat 64 (hi - lo) == 1#64) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h; have h2 := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at h2; simp at h2; omega
      have hu1pc : u1.pc = baseSa + BitVec.ofNat 64 (4 * 6) := by
        simp only [hu1, SymState.toState_pc, uwmSymBsHead.res, E.eval, BinOp.eval, CmpOp.eval,
          hx5, hx6, hsub_eq, hne1, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off baseSa _ _ _ rfl
      have hu1_5  : u1.getReg .x5  = BitVec.ofNat 64 lo := by rw [hreg1 .x5  (by decide), hx5]
      have hu1_6  : u1.getReg .x6  = BitVec.ofNat 64 hi := by rw [hreg1 .x6  (by decide), hx6]
      have hu1_7  : u1.getReg .x7  = ADDR_CUM_A := by rw [hreg1 .x7  (by decide), hx7]
      have hu1_11 : u1.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64) := by rw [hreg1 .x11 (by decide), hx11]
      have hu1_12 : u1.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64) := by rw [hreg1 .x12 (by decide), hx12]
      set mid := (lo + hi) / 2
      have hmid_eq : (BitVec.ofNat 64 lo + BitVec.ofNat 64 hi) >>> 1 = BitVec.ofNat 64 mid := by
        rw [bv_ofNat_add, bv_shr_ofNat_eq _ 1 (by omega)]; rfl
      have hmid16 : BitVec.ofNat 64 mid <<< 4 = BitVec.ofNat 64 (16 * mid) := by
        rw [bv_shl_ofNat_eq mid 4 (by decide) (by omega), show mid * 2 ^ 4 = 16 * mid by omega]
      have haddr_toNat : (ADDR_CUM_A + BitVec.ofNat 64 (16 * mid)).toNat = 0x40000 + 16 * mid := by
        rw [BitVec.toNat_add, show ADDR_CUM_A.toNat = 0x40000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      have haddr8 : ADDR_CUM_A + BitVec.ofNat 64 (16 * mid) + 8#64 = ADDR_CUM_A + BitVec.ofNat 64 (16 * mid + 8) := by
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add]
      have haddr8_toNat : (ADDR_CUM_A + BitVec.ofNat 64 (16 * mid + 8)).toNat = 0x40000 + 16 * mid + 8 := by
        rw [BitVec.toNat_add, show ADDR_CUM_A.toNat = 0x40000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      have hsubC0 : CodeAt image (baseSa + BitVec.ofNat 64 (4 * 6)) uwmBsCmp0 := by
        simpa [uwmBsCmp0] using CodeAt.sub hcode 6 7 (by decide)
      have hoblC0 : uwmSymBsCmp0.res.obligs u1 := by
        simp only [Result.obligs, uwmSymBsCmp0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu1_5, hu1_6, hu1_7, show (1#64 : Word).toNat % 64 = 1 from rfl,
          show (4#64 : Word).toNat % 64 = 4 from rfl, hmid_eq, hmid16, BitVec.add_zero, haddr8, and_true]
        exact ⟨accessValid_of_nat _ 8 (by rw [haddr8_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddr8_toNat]; omega),
          accessValid_of_nat _ 8 (by rw [haddr_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddr_toNat]; omega)⟩
      have hstC0 := symRun_reloc uwmSymBsCmp0 uwmIndepBsCmp0 hsubC0 u1 hu1pc hoblC0
      set u2 := uwmSymBsCmp0.res.st.toState u1 _ with hu2
      have hreg2 : RegsPreserved [.x28, .x29, .x30, .x31] u1 u2 := SymState.regsPreserved (by decide) u1 _
      have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemBsCmp0, hmem1]
      have hcm := hcum mid (by omega)
      have hu2_28 : u2.getReg .x28 = BitVec.ofNat 64 mid := by
        simp only [hu2, SymState.toState_getReg, uwmSymBsCmp0.res, RegFile.get, E.eval, BinOp.eval,
          hu1_5, hu1_6, show (1#64 : Word).toNat % 64 = 1 from rfl, hmid_eq]
      have hu2_30 : u2.getReg .x30 = BitVec.ofNat 64 (cumAVal mid % 2 ^ 64) := by
        simp only [hu2, SymState.toState_getReg, uwmSymBsCmp0.res, RegFile.get, E.eval, BinOp.eval,
          hu1_5, hu1_6, hu1_7, show (1#64 : Word).toNat % 64 = 1 from rfl,
          show (4#64 : Word).toNat % 64 = 4 from rfl, hmid_eq, hmid16, BitVec.add_zero, hmem1, hcm.1]
      have hu2_31 : u2.getReg .x31 = BitVec.ofNat 64 (cumAVal mid / 2 ^ 64) := by
        simp only [hu2, SymState.toState_getReg, uwmSymBsCmp0.res, RegFile.get, E.eval, BinOp.eval,
          hu1_5, hu1_6, hu1_7, show (1#64 : Word).toNat % 64 = 1 from rfl,
          show (4#64 : Word).toNat % 64 = 4 from rfl, hmid_eq, hmid16, haddr8, hmem1, hcm.2]
      have hmid128 : cumAVal mid < 2 ^ 128 := cumAVal_lt_2p128 mid (by omega)
      have hlt_iff := u128_lt_iff hrk128 hmid128
      have hcmp_step : ∃ u3 : MachineState, ∃ sc : Nat, sc ≤ 2 ∧ Steps image u2 sc sc u3 ∧
          u3.pc = baseSa + BitVec.ofNat 64 (4 * (if rk < cumAVal mid then 17 else 15)) ∧
          (∀ r, u3.getReg r = u2.getReg r) ∧ (∀ a, u3.getMem a = s.getMem a) := by
        by_cases hhiLt : (BitVec.ofNat 64 (rk / 2 ^ 64)).ult (BitVec.ofNat 64 (cumAVal mid / 2 ^ 64)) = true
        · have hrkLt : rk < cumAVal mid := hlt_iff.mp (Or.inl hhiLt)
          refine ⟨u2, 0, by omega, Steps.refl u2, ?_, fun _ => rfl, hmem2⟩
          simp only [hu2, SymState.toState_pc, uwmSymBsCmp0.res, E.eval, BinOp.eval, CmpOp.eval,
            hu1_5, hu1_6, hu1_7, hu1_12, show (1#64 : Word).toNat % 64 = 1 from rfl,
            show (4#64 : Word).toNat % 64 = 4 from rfl, hmid_eq, hmid16, haddr8, hmem1, hcm.2,
            hhiLt, hrkLt, ↓reduceIte]
          exact bv_reloc_off baseSa _ _ _ rfl
        · have hhiF : (BitVec.ofNat 64 (rk / 2 ^ 64)).ult (BitVec.ofNat 64 (cumAVal mid / 2 ^ 64)) = false :=
            Bool.eq_false_iff.mpr hhiLt
          have hu2pc : u2.pc = baseSa + BitVec.ofNat 64 (4 * 13) := by
            simp only [hu2, SymState.toState_pc, uwmSymBsCmp0.res, E.eval, BinOp.eval, CmpOp.eval,
              hu1_5, hu1_6, hu1_7, hu1_12, show (1#64 : Word).toNat % 64 = 1 from rfl,
              show (4#64 : Word).toNat % 64 = 4 from rfl, hmid_eq, hmid16, haddr8, hmem1, hcm.2,
              hhiF, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_off baseSa _ _ _ rfl
          have hsubC1 : CodeAt image (baseSa + BitVec.ofNat 64 (4 * 13)) uwmBsCmp1 := by
            simpa [uwmBsCmp1] using CodeAt.sub hcode 13 1 (by decide)
          have hstC1 := symRun_reloc uwmSymBsCmp1 uwmIndepBsCmp1 hsubC1 u2 hu2pc
            (by simp [Result.obligs, uwmSymBsCmp1.res, Oblig.all])
          set v1 := uwmSymBsCmp1.res.st.toState u2 _ with hv1
          have hv1_regs : ∀ r, v1.getReg r = u2.getReg r := fun r =>
            SymState.regsPreserved (clob := []) (by decide) u2 _ r (by simp)
          have hv1_mem : ∀ a, v1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemBsCmp1, hmem2]
          by_cases hhiEq : BitVec.ofNat 64 (rk / 2 ^ 64) = BitVec.ofNat 64 (cumAVal mid / 2 ^ 64)
          · have hv1pc : v1.pc = baseSa + BitVec.ofNat 64 (4 * 14) := by
              simp only [hv1, SymState.toState_pc, uwmSymBsCmp1.res, E.eval, CmpOp.eval,
                hreg2 .x12 (by decide), hu1_12, hu2_31, hhiEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              exact bv_reloc_off baseSa _ _ _ rfl
            have hsubC2 : CodeAt image (baseSa + BitVec.ofNat 64 (4 * 14)) uwmBsCmp2 := by
              simpa [uwmBsCmp2] using CodeAt.sub hcode 14 1 (by decide)
            have hstC2 := symRun_reloc uwmSymBsCmp2 uwmIndepBsCmp2 hsubC2 v1 hv1pc
              (by simp [Result.obligs, uwmSymBsCmp2.res, Oblig.all])
            set v2 := uwmSymBsCmp2.res.st.toState v1 _ with hv2
            have hv2_regs : ∀ r, v2.getReg r = u2.getReg r := fun r =>
              (SymState.regsPreserved (clob := []) (by decide) v1 _ r (by simp)).trans (hv1_regs r)
            have hv2_mem : ∀ a, v2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemBsCmp2, hv1_mem]
            refine ⟨v2, 2, le_rfl, Steps.of_eq (hstC1.trans hstC2)
                (by simp [uwmSymBsCmp1.res, uwmSymBsCmp2.res]) (by simp [uwmSymBsCmp1.res, uwmSymBsCmp2.res]),
              ?_, hv2_regs, hv2_mem⟩
            by_cases hloLt : (BitVec.ofNat 64 (rk % 2 ^ 64)).ult (BitVec.ofNat 64 (cumAVal mid % 2 ^ 64)) = true
            · have hrkLt : rk < cumAVal mid := hlt_iff.mp (Or.inr ⟨hhiEq, hloLt⟩)
              simp only [hv2, SymState.toState_pc, uwmSymBsCmp2.res, E.eval, CmpOp.eval,
                hv1_regs, hreg2 .x11 (by decide), hu1_11, hu2_30, hloLt, hrkLt, ↓reduceIte]
              exact bv_reloc_off baseSa _ _ _ rfl
            · have hloF : (BitVec.ofNat 64 (rk % 2 ^ 64)).ult (BitVec.ofNat 64 (cumAVal mid % 2 ^ 64)) = false :=
                Bool.eq_false_iff.mpr hloLt
              have hnotLt : ¬ rk < cumAVal mid := fun h => by
                rcases hlt_iff.mpr h with h' | ⟨_, h'⟩
                · exact hhiLt h'
                · exact hloLt h'
              simp only [hv2, SymState.toState_pc, uwmSymBsCmp2.res, E.eval, CmpOp.eval,
                hv1_regs, hreg2 .x11 (by decide), hu1_11, hu2_30, hloF, hnotLt, Bool.false_eq_true, ↓reduceIte]
              exact bv_reloc_off baseSa _ _ _ rfl
          · have hnotLt : ¬ rk < cumAVal mid := fun h => by
              rcases hlt_iff.mpr h with h' | ⟨h', _⟩
              · exact hhiLt h'
              · exact hhiEq h'
            refine ⟨v1, 1, by omega, Steps.of_eq hstC1 (by simp [uwmSymBsCmp1.res]) (by simp [uwmSymBsCmp1.res]),
              ?_, hv1_regs, hv1_mem⟩
            simp only [hv1, SymState.toState_pc, uwmSymBsCmp1.res, E.eval, CmpOp.eval,
              hreg2 .x12 (by decide), hu1_12, hu2_31, bne_iff_ne, if_pos hhiEq, hnotLt, ↓reduceIte]
            exact bv_reloc_off baseSa _ _ _ rfl
      obtain ⟨u3, sc, hsc, hstC, hu3pc, hu3_regs, hu3_mem⟩ := hcmp_step
      have hreg_s3 : RegsPreserved uwmBsClob s u3 :=
        fun r hr => (hu3_regs r).trans ((hreg2.mono (by decide) r hr).trans (hreg1.mono (by decide) r hr))
      by_cases hrkLt : rk < cumAVal mid
      · rw [if_pos hrkLt] at hu3pc
        have hsubHi : CodeAt image (baseSa + BitVec.ofNat 64 (4 * 17)) uwmBsHi := by
          simpa [uwmBsHi] using CodeAt.sub hcode 17 2 (by decide)
        have hstHi := symRun_reloc uwmSymBsHi uwmIndepBsHi hsubHi u3 hu3pc
          (by simp [Result.obligs, uwmSymBsHi.res, Oblig.all])
        set u4 := uwmSymBsHi.res.st.toState u3 _ with hu4
        have hreg4 : RegsPreserved [.x6] u3 u4 := SymState.regsPreserved (by decide) u3 _
        have hmem4 : ∀ a, u4.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemBsHi, hu3_mem]
        have hu4pc : u4.pc = baseSa + BitVec.ofNat 64 (4 * 3) := by
          simp only [hu4, SymState.toState_pc, uwmSymBsHi.res, E.eval]; exact bv_reloc_off baseSa _ _ _ rfl
        have hspan' : mid - lo ≤ 2 ^ k := by rw [pow_succ] at hspan; omega
        obtain ⟨t, idx, stT, cycT, hstT_le, hcycT_le, hstT, htpc, hidx, hlo', hhi', ht5, hregT, hmemT⟩ :=
          ih lo mid (by omega) (by omega) hspan' hbrLo hrkLt u4
            (fun i hi => by rw [hmem4, hmem4]; exact hcum i hi) hu4pc
            (by rw [hreg4 .x5 (by decide), hu3_regs, hreg2 .x5 (by decide), hu1_5])
            (by simp only [hu4, SymState.toState_getReg, uwmSymBsHi.res, RegFile.get, E.eval, BinOp.eval,
                  hu3_regs, hu2_28, BitVec.add_zero])
            (by rw [hreg4 .x7 (by decide), hu3_regs, hreg2 .x7 (by decide), hu1_7])
            (by rw [hreg4 .x11 (by decide), hu3_regs, hreg2 .x11 (by decide), hu1_11])
            (by rw [hreg4 .x12 (by decide), hu3_regs, hreg2 .x12 (by decide), hu1_12])
        exact ⟨t, idx, 3 + 7 + sc + 2 + stT, 3 + 7 + sc + 2 + cycT, by omega, by omega,
          Steps.of_eq (hstH.trans (hstC0.trans (hstC.trans (hstHi.trans hstT))))
            (by simp [uwmSymBsHead.res, uwmSymBsCmp0.res, uwmSymBsHi.res]; omega)
            (by simp [uwmSymBsHead.res, uwmSymBsCmp0.res, uwmSymBsHi.res]; omega),
          htpc, hidx, hlo', hhi', ht5,
          (hreg_s3.trans (hreg4.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans hregT (fun _ h => h) (fun _ h => h),
          fun a => by rw [hmemT, hmem4]⟩
      · rw [if_neg hrkLt] at hu3pc
        have hsubLo : CodeAt image (baseSa + BitVec.ofNat 64 (4 * 15)) uwmBsLo := by
          simpa [uwmBsLo] using CodeAt.sub hcode 15 2 (by decide)
        have hstLo := symRun_reloc uwmSymBsLo uwmIndepBsLo hsubLo u3 hu3pc
          (by simp [Result.obligs, uwmSymBsLo.res, Oblig.all])
        set u4 := uwmSymBsLo.res.st.toState u3 _ with hu4
        have hreg4 : RegsPreserved [.x5] u3 u4 := SymState.regsPreserved (by decide) u3 _
        have hmem4 : ∀ a, u4.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemBsLo, hu3_mem]
        have hu4pc : u4.pc = baseSa + BitVec.ofNat 64 (4 * 3) := by
          simp only [hu4, SymState.toState_pc, uwmSymBsLo.res, E.eval]; exact bv_reloc_off baseSa _ _ _ rfl
        have hspan' : hi - mid ≤ 2 ^ k := by rw [pow_succ] at hspan; omega
        obtain ⟨t, idx, stT, cycT, hstT_le, hcycT_le, hstT, htpc, hidx, hlo', hhi', ht5, hregT, hmemT⟩ :=
          ih mid hi (by omega) hhi hspan' (by omega) hbrHi u4
            (fun i hi => by rw [hmem4, hmem4]; exact hcum i hi) hu4pc
            (by simp only [hu4, SymState.toState_getReg, uwmSymBsLo.res, RegFile.get, E.eval, BinOp.eval,
                  hu3_regs, hu2_28, BitVec.add_zero])
            (by rw [hreg4 .x6 (by decide), hu3_regs, hreg2 .x6 (by decide), hu1_6])
            (by rw [hreg4 .x7 (by decide), hu3_regs, hreg2 .x7 (by decide), hu1_7])
            (by rw [hreg4 .x11 (by decide), hu3_regs, hreg2 .x11 (by decide), hu1_11])
            (by rw [hreg4 .x12 (by decide), hu3_regs, hreg2 .x12 (by decide), hu1_12])
        exact ⟨t, idx, 3 + 7 + sc + 2 + stT, 3 + 7 + sc + 2 + cycT, by omega, by omega,
          Steps.of_eq (hstH.trans (hstC0.trans (hstC.trans (hstLo.trans hstT))))
            (by simp [uwmSymBsHead.res, uwmSymBsCmp0.res, uwmSymBsLo.res]; omega)
            (by simp [uwmSymBsHead.res, uwmSymBsCmp0.res, uwmSymBsLo.res]; omega),
          htpc, hidx, hlo', hhi', ht5,
          (hreg_s3.trans (hreg4.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans hregT (fun _ h => h) (fun _ h => h),
          fun a => by rw [hmemT, hmem4]⟩

private theorem u128_mul_parts {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 x * BitVec.ofNat 64 y = BitVec.ofNat 64 ((x * y) % 2 ^ 64) ∧
    rv64_mulhu (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 ((x * y) / 2 ^ 64) ∧
    x * y < 2 ^ 128 := by
  have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
  have hxy : x * y < 2 ^ 128 := by rw [h128]; exact Nat.mul_lt_mul'' hx hy
  refine ⟨?_, ?_, hxy⟩
  · rw [bv_ofNat_mul]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  · apply BitVec.eq_of_toNat_eq
    rw [rv64_mulhu_toNat, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy,
      bv_ofNat_toNat_of_lt (Nat.div_lt_of_lt_mul (by omega))]

/-- Helper for 128-bit comparison `(a0, a1) < (t4, t5)` (`bltu a1, t5; bne a1, t5; bltu a0, t4`). -/
private theorem u128_sa_branch {image : Image} {baseSa : Word}
    {idxB0 idxHit idxFall : Nat} {blk1 blk2 : List (BitVec 32)} {res1 res2 : Result}
    (hsym1 : symRun {} blk1 0x1000#64 4 = some res1) (indep1 : allPcIndep blk1 = true) (hmem1 : res1.st.mem = [])
    (hsym2 : symRun {} blk2 0x1000#64 4 = some res2) (indep2 : allPcIndep blk2 = true) (hmem2 : res2.st.mem = [])
    (hcode1 : CodeAt image (baseSa + BitVec.ofNat 64 (4 * (idxB0 + 1))) blk1)
    (hcode2 : CodeAt image (baseSa + BitVec.ofNat 64 (4 * (idxB0 + 2))) blk2)
    (h1pc : ∀ u : MachineState, res1.obligs u ∧
      (res1.st.toState u (E.eval u res1.pc + (baseSa + BitVec.ofNat 64 (4 * (idxB0 + 1)) - 4096#64))).pc =
        baseSa + BitVec.ofNat 64 (4 * (if u.getReg .x11 != u.getReg .x30 then idxFall else idxB0 + 2)) ∧
      (∀ r, (res1.st.toState u (E.eval u res1.pc + (baseSa + BitVec.ofNat 64 (4 * (idxB0 + 1)) - 4096#64))).getReg r = u.getReg r) ∧
      res1.steps = 1 ∧ res1.cycles = 1)
    (h2pc : ∀ u : MachineState, res2.obligs u ∧
      (res2.st.toState u (E.eval u res2.pc + (baseSa + BitVec.ofNat 64 (4 * (idxB0 + 2)) - 4096#64))).pc =
        baseSa + BitVec.ofNat 64 (4 * (if (u.getReg .x10).ult (u.getReg .x29) then idxHit else idxFall)) ∧
      (∀ r, (res2.st.toState u (E.eval u res2.pc + (baseSa + BitVec.ofNat 64 (4 * (idxB0 + 2)) - 4096#64))).getReg r = u.getReg r) ∧
      res2.steps = 1 ∧ res2.cycles = 1)
    {A B : Nat} (hA : A < 2 ^ 128) (hB : B < 2 ^ 128) (u : MachineState)
    (hupc : u.pc = baseSa + BitVec.ofNat 64 (4 * (if (BitVec.ofNat 64 (A / 2 ^ 64)).ult (BitVec.ofNat 64 (B / 2 ^ 64))
      then idxHit else idxB0 + 1)))
    (hx10 : u.getReg .x10 = BitVec.ofNat 64 (A % 2 ^ 64))
    (hx11 : u.getReg .x11 = BitVec.ofNat 64 (A / 2 ^ 64))
    (hx29 : u.getReg .x29 = BitVec.ofNat 64 (B % 2 ^ 64))
    (hx30 : u.getReg .x30 = BitVec.ofNat 64 (B / 2 ^ 64)) :
    ∃ v : MachineState, ∃ sc : Nat, sc ≤ 2 ∧ Steps image u sc sc v ∧
      v.pc = baseSa + BitVec.ofNat 64 (4 * (if A < B then idxHit else idxFall)) ∧
      (∀ r, v.getReg r = u.getReg r) ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hlt := u128_lt_iff hA hB
  by_cases hhiLt : (BitVec.ofNat 64 (A / 2 ^ 64)).ult (BitVec.ofNat 64 (B / 2 ^ 64)) = true
  · have hAB : A < B := hlt.mp (Or.inl hhiLt)
    rw [if_pos hhiLt] at hupc
    exact ⟨u, 0, by omega, Steps.refl u, by rw [if_pos hAB]; exact hupc, fun _ => rfl, fun _ => rfl⟩
  · have hhiF : (BitVec.ofNat 64 (A / 2 ^ 64)).ult (BitVec.ofNat 64 (B / 2 ^ 64)) = false :=
      Bool.eq_false_iff.mpr hhiLt
    rw [if_neg hhiLt] at hupc
    obtain ⟨hobl1, hpc1, hreg1, hst1Eq, hcyc1Eq⟩ := h1pc u
    have hst1 := symRun_reloc hsym1 indep1 hcode1 u hupc hobl1
    set v1 := res1.st.toState u _ with hv1
    have hv1_mem : ∀ a, v1.getMem a = u.getMem a := SymState.memEq_of_nil hmem1 u _
    by_cases hhiEq : BitVec.ofNat 64 (A / 2 ^ 64) = BitVec.ofNat 64 (B / 2 ^ 64)
    · have hv1pc : v1.pc = baseSa + BitVec.ofNat 64 (4 * (idxB0 + 2)) := by
        simpa only [hx11, hx30, hhiEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] using hpc1
      obtain ⟨hobl2, hpc2, hreg2, hst2Eq, hcyc2Eq⟩ := h2pc v1
      have hst2 := symRun_reloc hsym2 indep2 hcode2 v1 hv1pc hobl2
      set v2 := res2.st.toState v1 _ with hv2
      have hv2_regs : ∀ r, v2.getReg r = u.getReg r := fun r => (hreg2 r).trans (hreg1 r)
      have hv2_mem : ∀ a, v2.getMem a = u.getMem a := fun a => by rw [SymState.memEq_of_nil hmem2, hv1_mem]
      refine ⟨v2, 2, le_rfl, Steps.of_eq (hst1.trans hst2) (by omega) (by omega), ?_, hv2_regs, hv2_mem⟩
      by_cases hloLt : (BitVec.ofNat 64 (A % 2 ^ 64)).ult (BitVec.ofNat 64 (B % 2 ^ 64)) = true
      · have hAB : A < B := hlt.mp (Or.inr ⟨hhiEq, hloLt⟩)
        simpa only [hreg1, hx10, hx29, hloLt, hAB, ↓reduceIte] using hpc2
      · have hloF : (BitVec.ofNat 64 (A % 2 ^ 64)).ult (BitVec.ofNat 64 (B % 2 ^ 64)) = false :=
          Bool.eq_false_iff.mpr hloLt
        have hnotAB : ¬ A < B := fun h => by
          rcases hlt.mpr h with h' | ⟨_, h'⟩
          · exact hhiLt h'
          · exact hloLt h'
        simpa only [hreg1, hx10, hx29, hloF, hnotAB, Bool.false_eq_true, ↓reduceIte] using hpc2
    · have hnotAB : ¬ A < B := fun h => by
        rcases hlt.mpr h with h' | ⟨h', _⟩
        · exact hhiLt h'
        · exact hhiEq h'
      refine ⟨v1, 1, by omega, Steps.of_eq hst1 (by omega) (by omega), ?_, hreg1, hv1_mem⟩
      simpa only [hx11, hx30, bne_iff_ne, if_pos hhiEq, hnotAB, ↓reduceIte] using hpc1

private theorem bv_reloc_off2 (base off0 off1 x d : Word) (h : off0 + off1 + (x - 0x1000#64) = d) :
    x + ((base + off0 + off1) - 0x1000#64) = base + d := by
  rw [BitVec.add_assoc base off0 off1]; exact bv_reloc_off base (off0 + off1) x d h

private theorem list_range'_zero_eq_range (n : Nat) : List.range' 0 n = List.range n := by
  have h : ∀ k m, List.range' k m = (List.range m).map (k + ·) := by
    intro k m; induction m generalizing k with
    | zero => rfl
    | succ m ih =>
      rw [List.range'_succ, List.range_succ_eq_map, List.map_cons, List.map_map, ih (k + 1)]
      exact congrArg (k :: ·) (List.map_congr_left fun x _ => by dsimp; omega)
  rw [h]; simp

/-- Shape-A post-bsearch DP load (`CODE_VF_uwm_shape_a_c2[19..53]`, 35 steps / 44 cycles). -/
private theorem uwm_sa_dp_spec {image : Image} {base : Word}
    (hcodeSa : CodeAt image (base + 0x1408#64) CODE_VF_uwm_shape_a_c2)
    {rk idx : Nat} (hrk128 : rk < 2 ^ 128) (hidx399 : idx < 399) (hbrLo : cumAVal idx ≤ rk)
    (v2 : MachineState) (hdpA : Dp0InMem v2 ADDR_DP0_A 11 43 398) (hcum : CumAInMem v2)
    (hv2pc : v2.pc = base + 0x1408#64 + BitVec.ofNat 64 (4 * 19))
    (hv2_5  : v2.getReg .x5  = BitVec.ofNat 64 idx)
    (hv2_7  : v2.getReg .x7  = ADDR_CUM_A)
    (hv2_11 : v2.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64))
    (hv2_12 : v2.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64))
    (hv2_18 : v2.getReg .x18 = BitVec.ofNat 64 398) :
    let rem := rk - cumAVal idx
    ∃ v6 : MachineState,
      Steps image v2 35 44 v6 ∧
      v6.pc = base + 0x1408#64 + BitVec.ofNat 64 (4 * 54) ∧
      v6.getReg .x10 = BitVec.ofNat 64 (rem % 2 ^ 64) ∧
      v6.getReg .x11 = BitVec.ofNat 64 (rem / 2 ^ 64) ∧
      v6.getReg .x12 = BitVec.ofNat 64 (dpAtMost 43 41 11 2 (398 - idx)) ∧
      v6.getReg .x13 = BitVec.ofNat 64 (dpCnt 43 41 11 0 (398 - idx)) ∧
      v6.getReg .x14 = BitVec.ofNat 64 (dpAtMost 43 41 11 1 (398 - idx)) ∧
      v6.getReg .x16 = BitVec.ofNat 64 (dpCnt 43 41 11 0 idx) ∧
      v6.getReg .x17 = BitVec.ofNat 64 (dpCnt 43 41 11 1 idx) ∧
      v6.getReg .x23 = BitVec.ofNat 64 idx ∧
      RegsPreserved uwmSaClob v2 v6 ∧
      (∀ a, v6.getMem a = v2.getMem a) := by
  intro rem
  set baseSa := base + 0x1408#64
  have hidx16 : BitVec.ofNat 64 idx <<< 4 = BitVec.ofNat 64 (16 * idx) := by
    rw [bv_shl_ofNat_eq idx 4 (by decide) (by omega), show idx * 2 ^ 4 = 16 * idx by omega]
  have hcum_addr : (ADDR_CUM_A + BitVec.ofNat 64 (16 * idx)).toNat = 0x40000 + 16 * idx := by
    rw [BitVec.toNat_add, show ADDR_CUM_A.toNat = 0x40000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  have hcum_addr8 : ADDR_CUM_A + BitVec.ofNat 64 (16 * idx) + 8#64 = ADDR_CUM_A + BitVec.ofNat 64 (16 * idx + 8) := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add]
  have hcum_addr8_toNat : (ADDR_CUM_A + BitVec.ofNat 64 (16 * idx + 8)).toNat = 0x40000 + 16 * idx + 8 := by
    rw [BitVec.toNat_add, show ADDR_CUM_A.toNat = 0x40000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  have hs1_bv : BitVec.ofNat 64 398 - BitVec.ofNat 64 idx = BitVec.ofNat 64 (398 - idx) := bv_ofNat_sub (by omega) (by decide)
  have hs1_8 : BitVec.ofNat 64 (398 - idx) <<< 3 = BitVec.ofNat 64 (8 * (398 - idx)) := by
    rw [bv_shl_ofNat_eq _ 3 (by decide) (by omega), show (398 - idx) * 2 ^ 3 = 8 * (398 - idx) by omega]
  have hs0_8 : BitVec.ofNat 64 idx <<< 3 = BitVec.ofNat 64 (8 * idx) := by
    rw [bv_shl_ofNat_eq _ 3 (by decide) (by omega), show idx * 2 ^ 3 = 8 * idx by omega]
  have hsubSub : CodeAt image (baseSa + BitVec.ofNat 64 (4 * 19)) uwmSaSub := by
    simpa [uwmSaSub] using CodeAt.sub hcodeSa 19 12 (by decide)
  have hoblSub : uwmSymSaSub.res.obligs v2 := by
    simp only [Result.obligs, uwmSymSaSub.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hv2_5, hv2_7, show (4#64 : Word).toNat % 64 = 4 from rfl, hidx16, hcum_addr8, BitVec.add_zero, and_true]
    exact ⟨accessValid_of_nat _ 8 (by rw [hcum_addr8_toNat]; unfold MEMORY_BYTES; omega) (by rw [hcum_addr8_toNat]; omega),
      accessValid_of_nat _ 8 (by rw [hcum_addr]; unfold MEMORY_BYTES; omega) (by rw [hcum_addr]; omega)⟩
  have hstSub := symRun_reloc uwmSymSaSub uwmIndepSaSub hsubSub v2 hv2pc hoblSub
  set v3 := uwmSymSaSub.res.st.toState v2 _ with hv3
  have hv3pc : v3.pc = baseSa + BitVec.ofNat 64 (4 * 31) := by
    simp only [hv3, SymState.toState_pc, uwmSymSaSub.res, E.eval]; exact bv_reloc_off baseSa _ _ _ rfl
  have hregSub : RegsPreserved [.x5, .x7, .x10, .x11, .x15, .x23, .x28, .x29, .x30, .x31] v2 v3 :=
    SymState.regsPreserved (by decide) v2 _
  have hmemv3 : ∀ a, v3.getMem a = v2.getMem a := SymState.memEq_of_nil uwmMemSaSub v2 _
  have hcm := hcum idx (by omega)
  have hsub_rk := u128_sub_eq hbrLo hrk128
  have hv3_23 : v3.getReg .x23 = BitVec.ofNat 64 idx := by
    simp only [hv3, SymState.toState_getReg, uwmSymSaSub.res, RegFile.get, E.eval, BinOp.eval, hv2_5, BitVec.add_zero]
  have hv3_10 : v3.getReg .x10 = BitVec.ofNat 64 (rem % 2 ^ 64) := by
    simp only [hv3, SymState.toState_getReg, uwmSymSaSub.res, RegFile.get, E.eval, BinOp.eval,
      hv2_5, hv2_7, hv2_11, show (4#64 : Word).toNat % 64 = 4 from rfl, hidx16, BitVec.add_zero,
      hcm.1]; exact hsub_rk.1
  have hv3_11 : v3.getReg .x11 = BitVec.ofNat 64 (rem / 2 ^ 64) := by
    simp only [hv3, SymState.toState_getReg, uwmSymSaSub.res, RegFile.get, E.eval, BinOp.eval,
      hv2_5, hv2_7, hv2_11, hv2_12, show (4#64 : Word).toNat % 64 = 4 from rfl, hidx16, hcum_addr8,
      BitVec.add_zero, hcm.1, hcm.2]; exact hsub_rk.2
  have hv3_7 : v3.getReg .x7 = BitVec.ofNat 64 (8 * (398 - idx)) := by
    simp only [hv3, SymState.toState_getReg, uwmSymSaSub.res, RegFile.get, E.eval, BinOp.eval,
      hv2_5, hv2_18, BitVec.add_zero, show (3#64 : Word).toNat % 64 = 3 from rfl, hs1_bv, hs1_8]
  have hv3_15 : v3.getReg .x15 = BitVec.ofNat 64 (8 * idx) := by
    simp only [hv3, SymState.toState_getReg, uwmSymSaSub.res, RegFile.get, E.eval, BinOp.eval,
      hv2_5, BitVec.add_zero, show (3#64 : Word).toNat % 64 = 3 from rfl, hs0_8]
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
  have hdp11_lit : (155648#64 : Word) + 512#64 = 156160#64 := rfl
  have hdp10_lit : (147456#64 : Word) + 184#64 = 147640#64 := rfl
  have hdp9_lit  : (139264#64 : Word) + 18446744073709551472#64 = 139120#64 := rfl
  have hdp11_fold : ∀ sv, BitVec.ofNat 64 (8 * sv) + (156160#64 : Word) =
      ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * sv) := fun sv => by
    rw [BitVec.add_comm, show (156160#64 : Word) = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 11 + 512) from rfl, BitVec.add_assoc, bv_ofNat_add]
  have hdp10_fold : ∀ sv, BitVec.ofNat 64 (8 * sv) + (147640#64 : Word) =
      ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * sv) - BitVec.ofNat 64 (8 * 41) := fun sv => by
    rw [BitVec.add_comm, show (147640#64 : Word) = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512) - BitVec.ofNat 64 (8 * 41) from rfl,
      BitVec.sub_add_comm, BitVec.add_assoc, bv_ofNat_add]
  have hdp9_fold : ∀ sv, BitVec.ofNat 64 (8 * sv) + (139120#64 : Word) =
      ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * sv) - BitVec.ofNat 64 (8 * 82) := fun sv => by
    rw [BitVec.add_comm, show (139120#64 : Word) = ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9 + 512) - BitVec.ofNat 64 (8 * 82) from rfl,
      BitVec.sub_add_comm, BitVec.add_assoc, bv_ofNat_add]
  have hsubD0 : CodeAt image (baseSa + BitVec.ofNat 64 (4 * 31)) uwmSaDp0 := by
    simpa [uwmSaDp0] using CodeAt.sub hcodeSa 31 6 (by decide)
  have hoblD0 : uwmSymSaDp0.res.obligs v3 := by
    simp only [Result.obligs, uwmSymSaDp0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hv3_7, hv3_15, hdp11_lit, hdp11_fold, BitVec.add_zero, and_true]
    exact ⟨hdp_valid0 11 idx (by decide) le_rfl (by omega), hdp_valid0 11 (398 - idx) (by decide) le_rfl (by omega)⟩
  have hstD0 := symRun_reloc uwmSymSaDp0 uwmIndepSaDp0 hsubD0 v3 hv3pc hoblD0
  set v4 := uwmSymSaDp0.res.st.toState v3 _ with hv4
  have hv4pc : v4.pc = baseSa + BitVec.ofNat 64 (4 * 37) := by
    simp only [hv4, SymState.toState_pc, uwmSymSaDp0.res, E.eval]; exact bv_reloc_off baseSa _ _ _ rfl
  have hregD0 : RegsPreserved [.x6, .x13, .x16, .x28] v3 v4 := SymState.regsPreserved (by decide) v3 _
  have hmemv4 : ∀ a, v4.getMem a = v2.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemSaDp0, hmemv3]
  have hv4_13 : v4.getReg .x13 = BitVec.ofNat 64 (dpCnt 43 41 11 0 (398 - idx)) := by
    simp only [hv4, SymState.toState_getReg, uwmSymSaDp0.res, RegFile.get, E.eval, BinOp.eval,
      hv3_7, hdp11_lit, hdp11_fold, BitVec.add_zero, hmemv3]
    simpa only [show 43 - 2 = 41 from rfl] using (hdpA 11 le_rfl).2.1 (398 - idx) (by omega)
  have hv4_16 : v4.getReg .x16 = BitVec.ofNat 64 (dpCnt 43 41 11 0 idx) := by
    simp only [hv4, SymState.toState_getReg, uwmSymSaDp0.res, RegFile.get, E.eval, BinOp.eval,
      hv3_15, hdp11_lit, hdp11_fold, BitVec.add_zero, hmemv3]
    simpa only [show 43 - 2 = 41 from rfl] using (hdpA 11 le_rfl).2.1 idx (by omega)
  have hsubD1 : CodeAt image (baseSa + BitVec.ofNat 64 (4 * 37)) uwmSaDp1 := by
    simpa [uwmSaDp1] using CodeAt.sub hcodeSa 37 10 (by decide)
  have hoblD1 : uwmSymSaDp1.res.obligs v4 := by
    simp only [Result.obligs, uwmSymSaDp1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hregD0 .x7 (by decide), hregD0 .x15 (by decide), hv3_7, hv3_15, hdp10_lit, hdp10_fold, BitVec.add_zero, and_true]
    exact ⟨hdp_valid 10 idx 41 (by decide) (by decide) (by omega) (by decide),
      hdp_valid 10 (398 - idx) 41 (by decide) (by decide) (by omega) (by decide)⟩
  have hstD1 := symRun_reloc uwmSymSaDp1 uwmIndepSaDp1 hsubD1 v4 hv4pc hoblD1
  set v5 := uwmSymSaDp1.res.st.toState v4 _ with hv5
  have hv5pc : v5.pc = baseSa + BitVec.ofNat 64 (4 * 47) := by
    simp only [hv5, SymState.toState_pc, uwmSymSaDp1.res, E.eval]; exact bv_reloc_off baseSa _ _ _ rfl
  have hregD1 : RegsPreserved [.x6, .x14, .x17, .x28, .x29, .x31] v4 v5 := SymState.regsPreserved (by decide) v4 _
  have hmemv5 : ∀ a, v5.getMem a = v2.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemSaDp1, hmemv4]
  have hr1_eq : v2.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (398 - idx)) - BitVec.ofNat 64 (8 * 41)) * 11#64 =
      BitVec.ofNat 64 (dpCnt 43 41 11 1 (398 - idx)) := by
    rw [show v2.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (398 - idx)) - BitVec.ofNat 64 (8 * 41)) =
        if 41 ≤ 398 - idx then BitVec.ofNat 64 (dpCnt 43 41 10 0 (398 - idx - 41)) else 0#64 by
      simpa only [show 43 - 2 = 41 from rfl] using
        Dp0InMem.getMem_sub hdpA (k := 10) (sv := 398 - idx) (d := 41) (by decide) (by decide) (by omega)]
    rw [dpCnt_one_eq_mul_zero 43 41 (by decide) 11 (398 - idx) (by decide), show (11 - 1 : Nat) = 10 from rfl]
    split_ifs
    · rw [show (11#64 : Word) = BitVec.ofNat 64 11 from rfl, bv_ofNat_mul, Nat.mul_comm]
    · rfl
  have hl1_eq : v2.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * idx) - BitVec.ofNat 64 (8 * 41)) * 11#64 =
      BitVec.ofNat 64 (dpCnt 43 41 11 1 idx) := by
    rw [show v2.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * idx) - BitVec.ofNat 64 (8 * 41)) =
        if 41 ≤ idx then BitVec.ofNat 64 (dpCnt 43 41 10 0 (idx - 41)) else 0#64 by
      simpa only [show 43 - 2 = 41 from rfl] using
        Dp0InMem.getMem_sub hdpA (k := 10) (sv := idx) (d := 41) (by decide) (by decide) (by omega)]
    rw [dpCnt_one_eq_mul_zero 43 41 (by decide) 11 idx (by decide), show (11 - 1 : Nat) = 10 from rfl]
    split_ifs
    · rw [show (11#64 : Word) = BitVec.ofNat 64 11 from rfl, bv_ofNat_mul, Nat.mul_comm]
    · rfl
  have hv5_14 : v5.getReg .x14 = BitVec.ofNat 64 (dpAtMost 43 41 11 1 (398 - idx)) := by
    simp only [hv5, SymState.toState_getReg, uwmSymSaDp1.res, RegFile.get, E.eval, BinOp.eval,
      hregD0 .x7 (by decide), hv3_7, hv4_13, hdp10_lit, hdp10_fold, BitVec.add_zero, hmemv4, hr1_eq]
    rw [bv_ofNat_add]; unfold dpAtMost; simp only [Nat.one_ne_zero, ↓reduceIte]
  have hv5_17 : v5.getReg .x17 = BitVec.ofNat 64 (dpCnt 43 41 11 1 idx) := by
    simp only [hv5, SymState.toState_getReg, uwmSymSaDp1.res, RegFile.get, E.eval, BinOp.eval,
      hregD0 .x15 (by decide), hv3_15, hdp10_lit, hdp10_fold, BitVec.add_zero, hmemv4, hl1_eq]
  have hsubD2 : CodeAt image (baseSa + BitVec.ofNat 64 (4 * 47)) uwmSaDp2 := by
    simpa [uwmSaDp2] using CodeAt.sub hcodeSa 47 7 (by decide)
  have hoblD2 : uwmSymSaDp2.res.obligs v5 := by
    simp only [Result.obligs, uwmSymSaDp2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hregD1 .x7 (by decide), hregD0 .x7 (by decide), hv3_7, hdp9_lit, hdp9_fold, BitVec.add_zero, and_true]
    exact hdp_valid 9 (398 - idx) 82 (by decide) (by decide) (by omega) le_rfl
  have hstD2 := symRun_reloc uwmSymSaDp2 uwmIndepSaDp2 hsubD2 v5 hv5pc hoblD2
  set v6 := uwmSymSaDp2.res.st.toState v5 _ with hv6
  have hregD2 : RegsPreserved [.x6, .x12, .x28, .x29, .x31] v5 v6 := SymState.regsPreserved (by decide) v5 _
  have hr2_eq : v2.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * (398 - idx)) - BitVec.ofNat 64 (8 * 82)) * 55#64 =
      BitVec.ofNat 64 (dpCnt 43 41 11 2 (398 - idx)) := by
    rw [show v2.getMem (ADDR_DP0_A + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * (398 - idx)) - BitVec.ofNat 64 (8 * 82)) =
        if 82 ≤ 398 - idx then BitVec.ofNat 64 (dpCnt 43 41 9 0 (398 - idx - 82)) else 0#64 by
      simpa only [show 43 - 2 = 41 from rfl] using
        Dp0InMem.getMem_sub2 hdpA (by decide) (k := 9) (sv := 398 - idx) (d := 82) (by decide) (by decide) (by decide) (by omega)]
    rw [dpCnt_two_eq_mul_zero 43 41 (by decide) 11 (398 - idx),
      show 2 * 41 = 82 from rfl, show 11 * (11 - 1) / 2 = 55 from rfl, show (11 - 2 : Nat) = 9 from rfl]
    split_ifs
    · rw [show (55#64 : Word) = BitVec.ofNat 64 55 from rfl, bv_ofNat_mul, Nat.mul_comm]
    · rfl
  refine ⟨v6,
    Steps.of_eq (hstSub.trans (hstD0.trans (hstD1.trans hstD2)))
      (by rw [show uwmSymSaSub.res.steps = 12 from rfl, show uwmSymSaDp0.res.steps = 6 from rfl,
              show uwmSymSaDp1.res.steps = 10 from rfl, show uwmSymSaDp2.res.steps = 7 from rfl])
      (by rw [show uwmSymSaSub.res.cycles = 12 from rfl, show uwmSymSaDp0.res.cycles = 6 from rfl,
              show uwmSymSaDp1.res.cycles = 16 from rfl, show uwmSymSaDp2.res.cycles = 10 from rfl]),
    by simp only [hv6, SymState.toState_pc, uwmSymSaDp2.res, E.eval]; exact bv_reloc_off baseSa _ _ _ rfl,
    by rw [hregD2 .x10 (by decide), hregD1 .x10 (by decide), hregD0 .x10 (by decide), hv3_10],
    by rw [hregD2 .x11 (by decide), hregD1 .x11 (by decide), hregD0 .x11 (by decide), hv3_11],
    by simp only [hv6, SymState.toState_getReg, uwmSymSaDp2.res, RegFile.get, E.eval, BinOp.eval,
         hregD1 .x7 (by decide), hregD0 .x7 (by decide), hv3_7, hv5_14, hdp9_lit, hdp9_fold, BitVec.add_zero, hmemv5, hr2_eq]
       rw [bv_ofNat_add]; unfold dpAtMost; simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte],
    by rw [hregD2 .x13 (by decide), hregD1 .x13 (by decide), hv4_13],
    by rw [hregD2 .x14 (by decide), hv5_14],
    by rw [hregD2 .x16 (by decide), hregD1 .x16 (by decide), hv4_16],
    by rw [hregD2 .x17 (by decide), hv5_17],
    by rw [hregD2 .x23 (by decide), hregD1 .x23 (by decide), hregD0 .x23 (by decide), hv3_23],
    (((hregSub.mono (by decide)).trans (hregD0.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregD1.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans (hregD2.mono (by decide)) (fun _ h => h) (fun _ h => h),
    fun a => by rw [SymState.memEq_of_nil uwmMemSaDp2, hmemv5]⟩

/-- Shape-A `c0 ∈ {0, 1, 2}` selection (`CODE_VF_uwm_shape_a_c2[54..79]`, `≤ 21` steps / `≤ 33` cycles). -/
private theorem uwm_sa_pick_spec {image : Image} {base : Word}
    (hcodeSa : CodeAt image (base + 0x1408#64) CODE_VF_uwm_shape_a_c2)
    {idx rem : Nat} (_hidx399 : idx < 399) (hrem128 : rem < 2 ^ 128)
    (hrem_lt_tot : rem < mitmCnt 43 41 11 11 2 398 idx)
    (v6 : MachineState)
    (hv6pc  : v6.pc = base + 0x1408#64 + BitVec.ofNat 64 (4 * 54))
    (hv6_10 : v6.getReg .x10 = BitVec.ofNat 64 (rem % 2 ^ 64))
    (hv6_11 : v6.getReg .x11 = BitVec.ofNat 64 (rem / 2 ^ 64))
    (hv6_12 : v6.getReg .x12 = BitVec.ofNat 64 (dpAtMost 43 41 11 2 (398 - idx)))
    (hv6_13 : v6.getReg .x13 = BitVec.ofNat 64 (dpCnt 43 41 11 0 (398 - idx)))
    (hv6_14 : v6.getReg .x14 = BitVec.ofNat 64 (dpAtMost 43 41 11 1 (398 - idx)))
    (hv6_16 : v6.getReg .x16 = BitVec.ofNat 64 (dpCnt 43 41 11 0 idx))
    (hv6_17 : v6.getReg .x17 = BitVec.ofNat 64 (dpCnt 43 41 11 1 idx))
    (hv6_23 : v6.getReg .x23 = BitVec.ofNat 64 idx) :
    let cnt0 := mitmCnt0 43 41 11 11 2 398 idx
    let cnt1 := mitmCnt1 43 41 11 11 2 398 idx
    let c0   := if rem < cnt0 then 0 else if rem - cnt0 < cnt1 then 1 else 2
    let rem' := if rem < cnt0 then rem else if rem - cnt0 < cnt1 then rem - cnt0 else rem - cnt0 - cnt1
    let rCnt := dpAtMost 43 41 11 (2 - c0) (398 - idx)
    ∃ t : MachineState, ∃ st cyc : Nat,
      st ≤ 21 ∧ cyc ≤ 33 ∧
      Steps image v6 st cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 124) ∧
      rem' < 2 ^ 128 ∧ 0 < rCnt ∧
      rem' / rCnt < dpCnt 43 41 11 c0 idx ∧
      t.getReg .x23 = BitVec.ofNat 64 idx ∧
      t.getReg .x24 = BitVec.ofNat 64 c0 ∧
      t.getReg .x10 = BitVec.ofNat 64 (rem' % 2 ^ 64) ∧
      t.getReg .x11 = BitVec.ofNat 64 (rem' / 2 ^ 64) ∧
      t.getReg .x12 = BitVec.ofNat 64 rCnt ∧
      RegsPreserved uwmSaClob v6 t ∧
      (∀ a, t.getMem a = v6.getMem a) := by
  intro cnt0 cnt1 c0 rem' rCnt
  set baseSa := base + 0x1408#64 with hbaseSa
  have hmul0 := u128_mul_parts
    (lt_trans (dpCnt_zero_lt_2p63 43 11 idx (by decide) (by decide) le_rfl) (by decide))
    (lt_trans (dpAtMost_lt_2p63 43 11 2 (398 - idx) (by decide) (by decide) le_rfl) (by decide))
  have hcnt0_eq : dpCnt 43 41 11 0 idx * dpAtMost 43 41 11 2 (398 - idx) = cnt0 := rfl
  rw [hcnt0_eq] at hmul0
  have hsubC0M : CodeAt image (baseSa + BitVec.ofNat 64 (4 * 54)) uwmSaC0M := by
    simpa [uwmSaC0M] using CodeAt.sub hcodeSa 54 3 (by decide)
  have hstC0M := symRun_reloc uwmSymSaC0M uwmIndepSaC0M hsubC0M v6 hv6pc
    (by simp [Result.obligs, uwmSymSaC0M.res, Oblig.all])
  set v7 := uwmSymSaC0M.res.st.toState v6 _ with hv7
  have hregC0M : RegsPreserved [.x29, .x30] v6 v7 := SymState.regsPreserved (by decide) v6 _
  have hmemv7 : ∀ a, v7.getMem a = v6.getMem a := SymState.memEq_of_nil uwmMemSaC0M v6 _
  have hv7_29 : v7.getReg .x29 = BitVec.ofNat 64 (cnt0 % 2 ^ 64) := by
    simp only [hv7, SymState.toState_getReg, uwmSymSaC0M.res, RegFile.get, E.eval, BinOp.eval, hv6_12, hv6_16, hmul0.1]
  have hv7_30 : v7.getReg .x30 = BitVec.ofNat 64 (cnt0 / 2 ^ 64) := by
    simp only [hv7, SymState.toState_getReg, uwmSymSaC0M.res, RegFile.get, E.eval, BinOp.eval, hv6_12, hv6_16, hmul0.2.1]
  have hv7pc : v7.pc = baseSa + BitVec.ofNat 64 (4 *
      (if (BitVec.ofNat 64 (rem / 2 ^ 64)).ult (BitVec.ofNat 64 (cnt0 / 2 ^ 64)) then 75 else 57)) := by
    simp only [hv7, SymState.toState_pc, uwmSymSaC0M.res, E.eval, BinOp.eval, CmpOp.eval, hv6_11, hv6_12, hv6_16, hmul0.2.1]
    split_ifs <;> exact bv_reloc_off baseSa _ _ _ rfl
  obtain ⟨v8, sc0, hsc0, hstB0, hv8pc, hv8_regs, hv8_mem⟩ :=
    u128_sa_branch (baseSa := baseSa) (idxB0 := 56) (idxHit := 75) (idxFall := 59)
      uwmSymSaC0B1 uwmIndepSaC0B1 uwmMemSaC0B1 uwmSymSaC0B2 uwmIndepSaC0B2 uwmMemSaC0B2
      (by simpa [uwmSaC0B1] using CodeAt.sub hcodeSa 57 1 (by decide))
      (by simpa [uwmSaC0B2] using CodeAt.sub hcodeSa 58 1 (by decide))
      (fun u => ⟨by simp [Result.obligs, uwmSymSaC0B1.res, Oblig.all],
        by simp only [SymState.toState_pc, uwmSymSaC0B1.res, E.eval, CmpOp.eval]
           by_cases hc : (u.getReg .x11 != u.getReg .x30) = true <;>
             simp only [hc, ↓reduceIte] <;> exact bv_reloc_off baseSa _ _ _ rfl,
        fun r => SymState.regsPreserved (clob := []) (by decide) u _ r (by simp), rfl, rfl⟩)
      (fun u => ⟨by simp [Result.obligs, uwmSymSaC0B2.res, Oblig.all],
        by simp only [SymState.toState_pc, uwmSymSaC0B2.res, E.eval, CmpOp.eval]
           by_cases hc : ((u.getReg .x10).ult (u.getReg .x29)) = true <;>
             simp only [hc, ↓reduceIte] <;> exact bv_reloc_off baseSa _ _ _ rfl,
        fun r => SymState.regsPreserved (clob := []) (by decide) u _ r (by simp), rfl, rfl⟩)
      hrem128 hmul0.2.2 v7 hv7pc
      (by rw [hregC0M .x10 (by decide), hv6_10]) (by rw [hregC0M .x11 (by decide), hv6_11]) hv7_29 hv7_30
  have hreg_v6v8 : RegsPreserved uwmSaClob v6 v8 := fun r hr =>
    (hv8_regs r).trans (hregC0M.mono (by decide) r hr)
  have hmemv8 : ∀ a, v8.getMem a = v6.getMem a := fun a => by rw [hv8_mem, hmemv7]
  by_cases hlt0 : rem < cnt0
  · rw [if_pos hlt0] at hv8pc
    have hc0_0 : c0 = 0 := by simp [c0, hlt0]
    have hrem'_0 : rem' = rem := by simp [rem', hlt0]
    have hrCnt_0 : rCnt = dpAtMost 43 41 11 2 (398 - idx) := by simp [rCnt, hc0_0]
    have hrPos : 0 < rCnt := by
      rw [hrCnt_0]; by_contra h0; push Not at h0
      have h1 : dpAtMost 43 41 11 2 (398 - idx) = 0 := by omega
      have : cnt0 = 0 := by rw [← hcnt0_eq, h1, mul_zero]
      omega
    have hqLt : rem' / rCnt < dpCnt 43 41 11 c0 idx := by
      rw [hc0_0, hrem'_0]; apply (Nat.div_lt_iff_lt_mul hrPos).mpr; rw [hrCnt_0, hcnt0_eq]; exact hlt0
    have hsubH0 : CodeAt image (baseSa + BitVec.ofNat 64 (4 * 75)) uwmSaHit0 := by
      simpa [uwmSaHit0] using CodeAt.sub hcodeSa 75 2 (by decide)
    have hstH0 := symRun_reloc uwmSymSaHit0 uwmIndepSaHit0 hsubH0 v8 hv8pc
      (by simp [Result.obligs, uwmSymSaHit0.res, Oblig.all])
    set t := uwmSymSaHit0.res.st.toState v8 _ with ht
    have hregH0 : RegsPreserved [.x24] v8 t := SymState.regsPreserved (by decide) v8 _
    refine ⟨t, 3 + sc0 + 2, 9 + sc0 + 2, by omega, by omega,
      Steps.of_eq (hstC0M.trans (hstB0.trans hstH0))
        (by rw [show uwmSymSaC0M.res.steps = 3 from rfl, show uwmSymSaHit0.res.steps = 2 from rfl]; omega)
        (by rw [show uwmSymSaC0M.res.cycles = 9 from rfl, show uwmSymSaHit0.res.cycles = 2 from rfl]; omega),
      by simp only [ht, SymState.toState_pc, uwmSymSaHit0.res, E.eval, hbaseSa]; exact bv_reloc_off2 base _ _ _ _ (by decide),
      by rw [hrem'_0]; exact hrem128, hrPos, hqLt,
      by rw [hregH0 .x23 (by decide), hv8_regs, hregC0M .x23 (by decide), hv6_23],
      by rw [hc0_0]; simp [ht, uwmSymSaHit0.res, RegFile.get, E.eval],
      by rw [hrem'_0, hregH0 .x10 (by decide), hv8_regs, hregC0M .x10 (by decide), hv6_10],
      by rw [hrem'_0, hregH0 .x11 (by decide), hv8_regs, hregC0M .x11 (by decide), hv6_11],
      by rw [hrCnt_0, hregH0 .x12 (by decide), hv8_regs, hregC0M .x12 (by decide), hv6_12],
      hreg_v6v8.trans (hregH0.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [SymState.memEq_of_nil uwmMemSaHit0, hmemv8]⟩
  · rw [if_neg hlt0] at hv8pc
    set rem1 := rem - cnt0
    have hsub0 := u128_sub_eq (A := rem) (B := cnt0) (by omega) hrem128
    have hmul1 := u128_mul_parts
      (lt_trans (dpCnt_one_lt_2p63 43 11 idx (by decide) (by decide) le_rfl) (by decide))
      (lt_trans (dpAtMost_lt_2p63 43 11 1 (398 - idx) (by decide) (by decide) le_rfl) (by decide))
    have hcnt1_eq : dpCnt 43 41 11 1 idx * dpAtMost 43 41 11 1 (398 - idx) = cnt1 := by
      dsimp only [cnt1]; unfold mitmCnt1; rfl
    rw [hcnt1_eq] at hmul1
    have hsubC1M : CodeAt image (baseSa + BitVec.ofNat 64 (4 * 59)) uwmSaC1M := by
      simpa [uwmSaC1M] using CodeAt.sub hcodeSa 59 7 (by decide)
    have hstC1M := symRun_reloc uwmSymSaC1M uwmIndepSaC1M hsubC1M v8 hv8pc
      (by simp [Result.obligs, uwmSymSaC1M.res, Oblig.all])
    set v9 := uwmSymSaC1M.res.st.toState v8 _ with hv9
    have hregC1M : RegsPreserved [.x10, .x11, .x28, .x29, .x30] v8 v9 := SymState.regsPreserved (by decide) v8 _
    have hmemv9 : ∀ a, v9.getMem a = v6.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemSaC1M, hmemv8]
    have hv9_10 : v9.getReg .x10 = BitVec.ofNat 64 (rem1 % 2 ^ 64) := by
      simp only [hv9, SymState.toState_getReg, uwmSymSaC1M.res, RegFile.get, E.eval, BinOp.eval,
        hv8_regs, hregC0M .x10 (by decide), hv6_10, hv7_29]; exact hsub0.1
    have hv9_11 : v9.getReg .x11 = BitVec.ofNat 64 (rem1 / 2 ^ 64) := by
      simp only [hv9, SymState.toState_getReg, uwmSymSaC1M.res, RegFile.get, E.eval, BinOp.eval,
        hv8_regs, hregC0M .x10 (by decide), hregC0M .x11 (by decide), hv6_10, hv6_11, hv7_29, hv7_30]; exact hsub0.2
    have hv9_29 : v9.getReg .x29 = BitVec.ofNat 64 (cnt1 % 2 ^ 64) := by
      simp only [hv9, SymState.toState_getReg, uwmSymSaC1M.res, RegFile.get, E.eval, BinOp.eval,
        hv8_regs, hregC0M .x14 (by decide), hregC0M .x17 (by decide), hv6_14, hv6_17, hmul1.1]
    have hv9_30 : v9.getReg .x30 = BitVec.ofNat 64 (cnt1 / 2 ^ 64) := by
      simp only [hv9, SymState.toState_getReg, uwmSymSaC1M.res, RegFile.get, E.eval, BinOp.eval,
        hv8_regs, hregC0M .x14 (by decide), hregC0M .x17 (by decide), hv6_14, hv6_17, hmul1.2.1]
    have hv9pc : v9.pc = baseSa + BitVec.ofNat 64 (4 *
        (if (BitVec.ofNat 64 (rem1 / 2 ^ 64)).ult (BitVec.ofNat 64 (cnt1 / 2 ^ 64)) then 77 else 66)) := by
      simp only [hv9, SymState.toState_pc, uwmSymSaC1M.res, E.eval, BinOp.eval, CmpOp.eval,
        hv8_regs, hregC0M .x10 (by decide), hregC0M .x11 (by decide), hregC0M .x14 (by decide), hregC0M .x17 (by decide),
        hv6_10, hv6_11, hv6_14, hv6_17, hv7_29, hv7_30, hsub0.2, hmul1.2.1]
      split_ifs <;> exact bv_reloc_off baseSa _ _ _ rfl
    obtain ⟨v10, sc1, hsc1, hstB1, hv10pc, hv10_regs, hv10_mem⟩ :=
      u128_sa_branch (baseSa := baseSa) (idxB0 := 65) (idxHit := 77) (idxFall := 68)
        uwmSymSaC1B1 uwmIndepSaC1B1 uwmMemSaC1B1 uwmSymSaC1B2 uwmIndepSaC1B2 uwmMemSaC1B2
        (by simpa [uwmSaC1B1] using CodeAt.sub hcodeSa 66 1 (by decide))
        (by simpa [uwmSaC1B2] using CodeAt.sub hcodeSa 67 1 (by decide))
        (fun u => ⟨by simp [Result.obligs, uwmSymSaC1B1.res, Oblig.all],
          by simp only [SymState.toState_pc, uwmSymSaC1B1.res, E.eval, CmpOp.eval]
             by_cases hc : (u.getReg .x11 != u.getReg .x30) = true <;>
               simp only [hc, ↓reduceIte] <;> exact bv_reloc_off baseSa _ _ _ rfl,
          fun r => SymState.regsPreserved (clob := []) (by decide) u _ r (by simp), rfl, rfl⟩)
        (fun u => ⟨by simp [Result.obligs, uwmSymSaC1B2.res, Oblig.all],
          by simp only [SymState.toState_pc, uwmSymSaC1B2.res, E.eval, CmpOp.eval]
             by_cases hc : ((u.getReg .x10).ult (u.getReg .x29)) = true <;>
               simp only [hc, ↓reduceIte] <;> exact bv_reloc_off baseSa _ _ _ rfl,
          fun r => SymState.regsPreserved (clob := []) (by decide) u _ r (by simp), rfl, rfl⟩)
        (by omega) hmul1.2.2 v9 hv9pc hv9_10 hv9_11 hv9_29 hv9_30
    have hreg_v6v10 : RegsPreserved uwmSaClob v6 v10 := fun r hr =>
      (hv10_regs r).trans ((hregC1M.mono (by decide) r hr).trans (hreg_v6v8 r hr))
    have hmemv10 : ∀ a, v10.getMem a = v6.getMem a := fun a => by rw [hv10_mem, hmemv9]
    by_cases hlt1 : rem1 < cnt1
    · rw [if_pos hlt1] at hv10pc
      have hc0_1 : c0 = 1 := by simp [c0, hlt0, hlt1, rem1]
      have hrem'_1 : rem' = rem1 := by simp [rem', hlt0, hlt1, rem1]
      have hrCnt_1 : rCnt = dpAtMost 43 41 11 1 (398 - idx) := by simp [rCnt, hc0_1]
      have hrPos : 0 < rCnt := by
        rw [hrCnt_1]; by_contra h0; push Not at h0
        have h1 : dpAtMost 43 41 11 1 (398 - idx) = 0 := by omega
        have : cnt1 = 0 := by rw [← hcnt1_eq, h1, mul_zero]
        omega
      have hqLt : rem' / rCnt < dpCnt 43 41 11 c0 idx := by
        rw [hc0_1, hrem'_1]; apply (Nat.div_lt_iff_lt_mul hrPos).mpr; rw [hrCnt_1, hcnt1_eq]; exact hlt1
      have hsubH1 : CodeAt image (baseSa + BitVec.ofNat 64 (4 * 77)) uwmSaHit1 := by
        simpa [uwmSaHit1] using CodeAt.sub hcodeSa 77 3 (by decide)
      have hstH1 := symRun_reloc uwmSymSaHit1 uwmIndepSaHit1 hsubH1 v10 hv10pc
        (by simp [Result.obligs, uwmSymSaHit1.res, Oblig.all])
      set t := uwmSymSaHit1.res.st.toState v10 _ with ht
      have hregH1 : RegsPreserved [.x12, .x24] v10 t := SymState.regsPreserved (by decide) v10 _
      refine ⟨t, 3 + sc0 + 7 + sc1 + 3, 9 + sc0 + 13 + sc1 + 3, by omega, by omega,
        Steps.of_eq (hstC0M.trans (hstB0.trans (hstC1M.trans (hstB1.trans hstH1))))
          (by rw [show uwmSymSaC0M.res.steps = 3 from rfl, show uwmSymSaC1M.res.steps = 7 from rfl,
                  show uwmSymSaHit1.res.steps = 3 from rfl]; omega)
          (by rw [show uwmSymSaC0M.res.cycles = 9 from rfl, show uwmSymSaC1M.res.cycles = 13 from rfl,
                  show uwmSymSaHit1.res.cycles = 3 from rfl]; omega),
        by simp only [ht, SymState.toState_pc, uwmSymSaHit1.res, E.eval, hbaseSa]; exact bv_reloc_off2 base _ _ _ _ (by decide),
        by rw [hrem'_1]; omega, hrPos, hqLt,
        by rw [hregH1 .x23 (by decide), hv10_regs, hregC1M .x23 (by decide), hv8_regs, hregC0M .x23 (by decide), hv6_23],
        by rw [hc0_1]; simp [ht, uwmSymSaHit1.res, RegFile.get, E.eval],
        by rw [hrem'_1, hregH1 .x10 (by decide), hv10_regs, hv9_10],
        by rw [hrem'_1, hregH1 .x11 (by decide), hv10_regs, hv9_11],
        by rw [hrCnt_1]; simp only [ht, SymState.toState_getReg, uwmSymSaHit1.res, RegFile.get, E.eval, BinOp.eval,
             hv10_regs, hregC1M .x14 (by decide), hv8_regs, hregC0M .x14 (by decide), hv6_14, BitVec.add_zero],
        hreg_v6v10.trans (hregH1.mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil uwmMemSaHit1, hmemv10]⟩
    · rw [if_neg hlt1] at hv10pc
      have hc0_2 : c0 = 2 := by simp [c0, hlt0, hlt1, rem1]
      have hrem'_2 : rem' = rem1 - cnt1 := by simp [rem', hlt0, hlt1, rem1]
      have hrCnt_2 : rCnt = dpCnt 43 41 11 0 (398 - idx) := by simp [rCnt, hc0_2, dpAtMost]
      have hrem2_lt : rem1 - cnt1 < mitmCnt2 43 41 11 11 2 398 idx := by
        have htot : mitmCnt 43 41 11 11 2 398 idx = cnt0 + cnt1 + mitmCnt2 43 41 11 11 2 398 idx := rfl
        omega
      have hrPos : 0 < rCnt := by
        rw [hrCnt_2]; by_contra h0; push Not at h0
        have h1 : dpCnt 43 41 11 0 (398 - idx) = 0 := by omega
        have : mitmCnt2 43 41 11 11 2 398 idx = 0 := by unfold mitmCnt2 dpAtMost; simp [h1]
        omega
      have hqLt : rem' / rCnt < dpCnt 43 41 11 c0 idx := by
        rw [hc0_2, hrem'_2]; apply (Nat.div_lt_iff_lt_mul hrPos).mpr; rw [hrCnt_2]
        simpa [mitmCnt2, dpAtMost] using hrem2_lt
      have hsub1 := u128_sub_eq (A := rem1) (B := cnt1) (by omega) (by omega)
      have hsubH2 : CodeAt image (baseSa + BitVec.ofNat 64 (4 * 68)) uwmSaHit2 := by
        simpa [uwmSaHit2] using CodeAt.sub hcodeSa 68 7 (by decide)
      have hstH2 := symRun_reloc uwmSymSaHit2 uwmIndepSaHit2 hsubH2 v10 hv10pc
        (by simp [Result.obligs, uwmSymSaHit2.res, Oblig.all])
      set t := uwmSymSaHit2.res.st.toState v10 _ with ht
      have hregH2 : RegsPreserved [.x10, .x11, .x12, .x24, .x28] v10 t := SymState.regsPreserved (by decide) v10 _
      refine ⟨t, 3 + sc0 + 7 + sc1 + 7, 9 + sc0 + 13 + sc1 + 7, by omega, by omega,
        Steps.of_eq (hstC0M.trans (hstB0.trans (hstC1M.trans (hstB1.trans hstH2))))
          (by rw [show uwmSymSaC0M.res.steps = 3 from rfl, show uwmSymSaC1M.res.steps = 7 from rfl,
                  show uwmSymSaHit2.res.steps = 7 from rfl]; omega)
          (by rw [show uwmSymSaC0M.res.cycles = 9 from rfl, show uwmSymSaC1M.res.cycles = 13 from rfl,
                  show uwmSymSaHit2.res.cycles = 7 from rfl]; omega),
        by simp only [ht, SymState.toState_pc, uwmSymSaHit2.res, E.eval, hbaseSa]; exact bv_reloc_off2 base _ _ _ _ (by decide),
        by rw [hrem'_2]; omega, hrPos, hqLt,
        by rw [hregH2 .x23 (by decide), hv10_regs, hregC1M .x23 (by decide), hv8_regs, hregC0M .x23 (by decide), hv6_23],
        by rw [hc0_2]; simp [ht, uwmSymSaHit2.res, RegFile.get, E.eval],
        by rw [hrem'_2]; simp only [ht, SymState.toState_getReg, uwmSymSaHit2.res, RegFile.get, E.eval, BinOp.eval,
             hv10_regs, hv9_10, hv9_29]; exact hsub1.1,
        by rw [hrem'_2]; simp only [ht, SymState.toState_getReg, uwmSymSaHit2.res, RegFile.get, E.eval, BinOp.eval,
             hv10_regs, hv9_10, hv9_11, hv9_29, hv9_30]; exact hsub1.2,
        by rw [hrCnt_2]; simp only [ht, SymState.toState_getReg, uwmSymSaHit2.res, RegFile.get, E.eval, BinOp.eval,
             hv10_regs, hregC1M .x13 (by decide), hv8_regs, hregC0M .x13 (by decide), hv6_13, BitVec.add_zero],
        hreg_v6v10.trans (hregH2.mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil uwmMemSaHit2, hmemv10]⟩

/-- Complete Shape-A split search (`CODE_VF_uwm_shape_a_c2` at `base + 0x1408#64`), returning to `base + 4 * 124`. -/
theorem uwm_shape_a_spec {image : Image} {base : Word}
    (hcodeSa : CodeAt image (base + 0x1408#64) CODE_VF_uwm_shape_a_c2)
    (rk : Nat) (hrk : rk < N_HTX 0)
    (s0 rem : Nat) (hfind : mitmFindS0 43 41 11 11 2 398 rk 0 = (s0, rem))
    (s : MachineState)
    (hdpA : Dp0InMem s ADDR_DP0_A 11 43 398)
    (hcum : CumAInMem s)
    (hpc  : s.pc = base + 0x1408#64)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 398) :
    let cnt0 := mitmCnt0 43 41 11 11 2 398 s0
    let cnt1 := mitmCnt1 43 41 11 11 2 398 s0
    let c0   := if rem < cnt0 then 0 else if rem - cnt0 < cnt1 then 1 else 2
    let rem' := if rem < cnt0 then rem else if rem - cnt0 < cnt1 then rem - cnt0 else rem - cnt0 - cnt1
    let rCnt := dpAtMost 43 41 11 (2 - c0) (398 - s0)
    ∃ t : MachineState, ∃ st cyc : Nat,
      st ≤ 188 ∧ cyc ≤ 209 ∧
      Steps image s st cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 124) ∧
      s0 ≤ 398 ∧ rem' < 2 ^ 128 ∧ 0 < rCnt ∧
      rem' / rCnt < dpCnt 43 41 11 c0 s0 ∧
      t.getReg .x23 = BitVec.ofNat 64 s0 ∧
      t.getReg .x24 = BitVec.ofNat 64 c0 ∧
      t.getReg .x10 = BitVec.ofNat 64 (rem' % 2 ^ 64) ∧
      t.getReg .x11 = BitVec.ofNat 64 (rem' / 2 ^ 64) ∧
      t.getReg .x12 = BitVec.ofNat 64 rCnt ∧
      RegsPreserved uwmSaClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro cnt0 cnt1 c0 rem' rCnt
  set baseSa := base + 0x1408#64
  have hN0_128 : N_HTX 0 < 2 ^ 128 := by decide
  have hrk128 : rk < 2 ^ 128 := lt_trans hrk hN0_128
  have hsubI : CodeAt image baseSa uwmSaInit := by simpa [uwmSaInit, sliceCode] using CodeAt.sub hcodeSa 0 3 (by decide)
  have hstI := symRun_reloc uwmSymSaInit uwmIndepSaInit hsubI s hpc (by simp [Result.obligs, uwmSymSaInit.res, Oblig.all])
  set v1 := uwmSymSaInit.res.st.toState s _ with hv1
  have hregI : RegsPreserved [.x5, .x6, .x7] s v1 := SymState.regsPreserved (by decide) s _
  have hmemI : ∀ a, v1.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemSaInit s _
  obtain ⟨v2, idx, stBs, cycBs, hstBs_le, hcycBs_le, hstBs, hv2pc, hidx399, hbrLo, hbrHi, hv2_5, hregBs, hmemBs⟩ :=
    uwm_bsearch_spec hcodeSa rk hrk128 9 0 399 (by decide) le_rfl (by decide)
      (by unfold cumAVal mitmPref; simp) (by rw [cumAVal_399_eq]; exact hrk) v1
      (fun i hi => by rw [hmemI, hmemI]; exact hcum i hi)
      (by simp only [hv1, SymState.toState_pc, uwmSymSaInit.res, E.eval]; exact bv_reloc_eq baseSa _ _ rfl)
      (by simp [hv1, uwmSymSaInit.res, RegFile.get, E.eval])
      (by simp [hv1, uwmSymSaInit.res, RegFile.get, E.eval])
      (by simp [hv1, uwmSymSaInit.res, RegFile.get, E.eval])
      (by rw [hregI .x11 (by decide), hx11])
      (by rw [hregI .x12 (by decide), hx12])
  have hpref0 : mitmPref 43 41 11 11 2 398 0 = 0 := rfl
  have hfind_eq : mitmFindS0 43 41 11 11 2 398 rk 0 = (idx, rk - cumAVal idx) := by
    have h := mitmFindS0_of_bracket 43 41 11 11 2 398 0 idx rk (Nat.zero_le _) (by omega)
      (by rw [hpref0, Nat.zero_add]; exact hbrLo)
      (by rw [hpref0, Nat.zero_add]; exact hbrHi)
    rw [hpref0, Nat.zero_add] at h
    exact h
  have hpair : (s0, rem) = (idx, rk - cumAVal idx) := hfind.symm.trans hfind_eq
  have hs0_eq : s0 = idx := (Prod.mk.inj hpair).1
  have hrem_eq : rem = rk - cumAVal idx := (Prod.mk.inj hpair).2
  have hrem_lt_tot : rk - cumAVal idx < mitmCnt 43 41 11 11 2 398 idx := by
    unfold cumAVal at hbrLo hbrHi ⊢; rw [mitmPref_succ] at hbrHi; omega
  have hreg_sv2 : RegsPreserved uwmSaClob s v2 :=
    (hregI.mono (by decide)).trans (hregBs.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hmemv2 : ∀ a, v2.getMem a = s.getMem a := fun a => by rw [hmemBs, hmemI]
  have hdpAv2 : Dp0InMem v2 ADDR_DP0_A 11 43 398 := fun k hk =>
    ⟨fun j hj => by rw [hmemv2]; exact (hdpA k hk).1 j hj,
     fun sv hsv => by rw [hmemv2]; exact (hdpA k hk).2.1 sv hsv,
     fun sv hlo hhi => by rw [hmemv2]; exact (hdpA k hk).2.2 sv hlo hhi⟩
  have hcumv2 : CumAInMem v2 := fun i hi => by rw [hmemv2, hmemv2]; exact hcum i hi
  obtain ⟨v6, hstDp, hv6pc, hv6_10, hv6_11, hv6_12, hv6_13, hv6_14, hv6_16, hv6_17, hv6_23, hregDp, hmemDp⟩ :=
    uwm_sa_dp_spec hcodeSa hrk128 hidx399 hbrLo v2 hdpAv2 hcumv2 hv2pc hv2_5
      (by rw [hregBs .x7 (by decide)]; simp [hv1, uwmSymSaInit.res, RegFile.get, E.eval])
      (by rw [hregBs .x11 (by decide), hregI .x11 (by decide), hx11])
      (by rw [hregBs .x12 (by decide), hregI .x12 (by decide), hx12])
      (by rw [hreg_sv2 .x18 (by decide), hx18])
  obtain ⟨t, stPk, cycPk, hstPk, hcycPk, hstPk_s, htpc, hrem128', hrPos, hqLt,
          ht23, ht24, ht10, ht11, ht12, hregPk, hmemPk⟩ :=
    uwm_sa_pick_spec hcodeSa hidx399 (by omega) hrem_lt_tot v6 hv6pc
      hv6_10 hv6_11 hv6_12 hv6_13 hv6_14 hv6_16 hv6_17 hv6_23
  refine ⟨t, 3 + stBs + 35 + stPk, 3 + cycBs + 44 + cycPk, by omega, by omega,
    Steps.of_eq (hstI.trans (hstBs.trans (hstDp.trans hstPk_s)))
      (by rw [show uwmSymSaInit.res.steps = 3 from rfl]; omega)
      (by rw [show uwmSymSaInit.res.cycles = 3 from rfl]; omega),
    htpc, by omega,
    by simpa only [c0, rem', rCnt, cnt0, cnt1, hs0_eq, hrem_eq] using hrem128',
    by simpa only [c0, rem', rCnt, cnt0, cnt1, hs0_eq, hrem_eq] using hrPos,
    by simpa only [c0, rem', rCnt, cnt0, cnt1, hs0_eq, hrem_eq] using hqLt,
    by simpa only [hs0_eq] using ht23,
    by simpa only [c0, rem', rCnt, cnt0, cnt1, hs0_eq, hrem_eq] using ht24,
    by simpa only [c0, rem', rCnt, cnt0, cnt1, hs0_eq, hrem_eq] using ht10,
    by simpa only [c0, rem', rCnt, cnt0, cnt1, hs0_eq, hrem_eq] using ht11,
    by simpa only [c0, rem', rCnt, cnt0, cnt1, hs0_eq, hrem_eq] using ht12,
    (hreg_sv2.trans hregDp (fun _ h => h) (fun _ h => h)).trans hregPk (fun _ h => h) (fun _ h => h),
    fun a => by rw [hmemPk, hmemDp, hmemv2]⟩

/-! ### Part 2: Zero-Pad Slot 21 and `step1Idx`/`step1Idx2` Scan (`[213..216]` + `CODE_VF_uwm_s1i_c2`) -/

private def uwmPadChk   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 213 2
private def uwmPadStore : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 215 1

private def uwmS1iInit  : List (BitVec 32) := sliceCode CODE_VF_uwm_s1i_c2 0 4
private def uwmS1iHead  : List (BitVec 32) := sliceCode CODE_VF_uwm_s1i_c2 4 4
private def uwmS1iChk0  : List (BitVec 32) := sliceCode CODE_VF_uwm_s1i_c2 8 1
private def uwmS1iSet1  : List (BitVec 32) := sliceCode CODE_VF_uwm_s1i_c2 9 3
private def uwmS1iChk1  : List (BitVec 32) := sliceCode CODE_VF_uwm_s1i_c2 12 2
private def uwmS1iSet2  : List (BitVec 32) := sliceCode CODE_VF_uwm_s1i_c2 14 2
private def uwmS1iNext  : List (BitVec 32) := sliceCode CODE_VF_uwm_s1i_c2 16 2
private def uwmS1iPost0 : List (BitVec 32) := sliceCode CODE_VF_uwm_s1i_c2 18 2
private def uwmS1iPostB : List (BitVec 32) := sliceCode CODE_VF_uwm_s1i_c2 20 2
private def uwmS1iPostA : List (BitVec 32) := sliceCode CODE_VF_uwm_s1i_c2 22 2
private def uwmS1iPost1 : List (BitVec 32) := sliceCode CODE_VF_uwm_s1i_c2 24 1
private def uwmS1iPostZ : List (BitVec 32) := sliceCode CODE_VF_uwm_s1i_c2 25 1
private def uwmS1iStore : List (BitVec 32) := sliceCode CODE_VF_uwm_s1i_c2 26 3

shrincs_block uwmSymPadChk   := symRun {} uwmPadChk   0x1000#64 4
shrincs_block uwmSymPadStore := symRun {} uwmPadStore 0x1000#64 4
shrincs_block uwmSymS1iInit  := symRun {} uwmS1iInit  0x1000#64 6
shrincs_block uwmSymS1iHead  := symRun {} uwmS1iHead  0x1000#64 6
shrincs_block uwmSymS1iChk0  := symRun {} uwmS1iChk0  0x1000#64 4
shrincs_block uwmSymS1iSet1  := symRun {} uwmS1iSet1  0x1000#64 6
shrincs_block uwmSymS1iChk1  := symRun {} uwmS1iChk1  0x1000#64 4
shrincs_block uwmSymS1iSet2  := symRun {} uwmS1iSet2  0x1000#64 4
shrincs_block uwmSymS1iNext  := symRun {} uwmS1iNext  0x1000#64 4
shrincs_block uwmSymS1iPost0 := symRun {} uwmS1iPost0 0x1000#64 4
shrincs_block uwmSymS1iPostB := symRun {} uwmS1iPostB 0x1000#64 4
shrincs_block uwmSymS1iPostA := symRun {} uwmS1iPostA 0x1000#64 4
shrincs_block uwmSymS1iPost1 := symRun {} uwmS1iPost1 0x1000#64 4
shrincs_block uwmSymS1iPostZ := symRun {} uwmS1iPostZ 0x1000#64 4
shrincs_block uwmSymS1iStore := symRun {} uwmS1iStore 0x1000#64 6

private theorem uwmIndepPadChk   : allPcIndep uwmPadChk   = true := rfl
private theorem uwmIndepPadStore : allPcIndep uwmPadStore = true := rfl
private theorem uwmIndepS1iInit  : allPcIndep uwmS1iInit  = true := rfl
private theorem uwmIndepS1iHead  : allPcIndep uwmS1iHead  = true := rfl
private theorem uwmIndepS1iChk0  : allPcIndep uwmS1iChk0  = true := rfl
private theorem uwmIndepS1iSet1  : allPcIndep uwmS1iSet1  = true := rfl
private theorem uwmIndepS1iChk1  : allPcIndep uwmS1iChk1  = true := rfl
private theorem uwmIndepS1iSet2  : allPcIndep uwmS1iSet2  = true := rfl
private theorem uwmIndepS1iNext  : allPcIndep uwmS1iNext  = true := rfl
private theorem uwmIndepS1iPost0 : allPcIndep uwmS1iPost0 = true := rfl
private theorem uwmIndepS1iPostB : allPcIndep uwmS1iPostB = true := rfl
private theorem uwmIndepS1iPostA : allPcIndep uwmS1iPostA = true := rfl
private theorem uwmIndepS1iPost1 : allPcIndep uwmS1iPost1 = true := rfl
private theorem uwmIndepS1iPostZ : allPcIndep uwmS1iPostZ = true := rfl
private theorem uwmIndepS1iStore : allPcIndep uwmS1iStore = true := rfl

private theorem uwmMemPadChk   : uwmSymPadChk.res.st.mem   = [] := rfl
private theorem uwmMemS1iInit  : uwmSymS1iInit.res.st.mem  = [] := rfl
private theorem uwmMemS1iHead  : uwmSymS1iHead.res.st.mem  = [] := rfl
private theorem uwmMemS1iChk0  : uwmSymS1iChk0.res.st.mem  = [] := rfl
private theorem uwmMemS1iSet1  : uwmSymS1iSet1.res.st.mem  = [] := rfl
private theorem uwmMemS1iChk1  : uwmSymS1iChk1.res.st.mem  = [] := rfl
private theorem uwmMemS1iSet2  : uwmSymS1iSet2.res.st.mem  = [] := rfl
private theorem uwmMemS1iNext  : uwmSymS1iNext.res.st.mem  = [] := rfl
private theorem uwmMemS1iPost0 : uwmSymS1iPost0.res.st.mem = [] := rfl
private theorem uwmMemS1iPostB : uwmSymS1iPostB.res.st.mem = [] := rfl
private theorem uwmMemS1iPostA : uwmSymS1iPostA.res.st.mem = [] := rfl
private theorem uwmMemS1iPost1 : uwmSymS1iPost1.res.st.mem = [] := rfl
private theorem uwmMemS1iPostZ : uwmSymS1iPostZ.res.st.mem = [] := rfl

private theorem uwm_s1i_jmp_insn : CODE_unrank_wots_mitm[216]? = some (0x4300106f#32) := by decide
private theorem decode_s1i_jmp : decodeInstruction (0x4300106f#32) = some (.base (.JAL .x0 0x1430#21)) := rfl

private theorem steps_of_jal_x0 {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x0 off))) :
    Steps image s 1 1 (s.setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]
  exact Steps.step hf hs (Steps.refl _)

private def s1iS1a (hits : List Nat) : Nat := hits.head?.getD 0
private def s1iS1b (hits : List Nat) : Nat := match hits with | _ :: b :: _ => b | _ => 1
private def s1iFound (hits : List Nat) : Nat := min hits.length 2

private theorem s1i_append_hit (hits : List Nat) (i : Nat) :
    s1iS1a (hits ++ [i]) = (if s1iFound hits = 0 then i else s1iS1a hits) ∧
    s1iS1b (hits ++ [i]) = (if s1iFound hits = 1 then i else s1iS1b hits) ∧
    s1iFound (hits ++ [i]) = (if s1iFound hits = 0 then 1 else if s1iFound hits = 1 then 2 else 2) := by
  cases hits with
  | nil => simp [s1iS1a, s1iS1b, s1iFound]
  | cons a tl =>
    cases tl with
    | nil => simp [s1iS1a, s1iS1b, s1iFound]
    | cons b rest => simp [s1iS1a, s1iS1b, s1iFound]

private theorem s1i_loop_spec {image : Image} {baseS1i : Word}
    (hcodeS1i : CodeAt image baseS1i CODE_VF_uwm_s1i_c2) (ly : Nat) (digs : WotsDigits)
    (hdLt : ∀ c < htL ly, wotsNat digs c < 128) :
    ∀ (rem i : Nat) (_hi : i + rem + 1 = htL ly) (s : MachineState),
      let hits := (List.range i).filter (fun j => wotsNat digs j == htW ly - 2)
      let hitsFull := (List.range (htL ly)).filter (fun j => wotsNat digs j == htW ly - 2)
      WotsDigsInMem s digs (htL ly) →
      s.pc = baseS1i + BitVec.ofNat 64 (4 * 4) →
      s.getReg .x5  = BitVec.ofNat 64 i →
      s.getReg .x6  = BitVec.ofNat 64 (s1iS1a hits) →
      s.getReg .x29 = BitVec.ofNat 64 (s1iFound hits) →
      s.getReg .x30 = BitVec.ofNat 64 (s1iS1b hits) →
      s.getReg .x8  = BitVec.ofNat 64 (htL ly) →
      s.getReg .x22 = BitVec.ofNat 64 (htW ly - 2) →
      s.getReg .x27 = ADDR_WOTS_DIGS →
      ∃ t : MachineState, ∃ st : Nat,
        st ≤ 6 * (rem + 1) + 5 * ((List.range' i (rem + 1)).filter (fun j => wotsNat digs j == htW ly - 2)).length ∧
        Steps image s st st t ∧
        t.pc = baseS1i + BitVec.ofNat 64 (4 * 18) ∧
        t.getReg .x6  = BitVec.ofNat 64 (s1iS1a hitsFull) ∧
        t.getReg .x29 = BitVec.ofNat 64 (s1iFound hitsFull) ∧
        t.getReg .x30 = BitVec.ofNat 64 (s1iS1b hitsFull) ∧
        RegsPreserved uwmS1iClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  have hL22 : htL ly ≤ 22 := htL_le_22 ly
  have hW64 : htW ly ≤ 128 := htW_le_128 ly
  intro rem
  induction rem with
  | zero =>
    intro i hi s hits hitsFull hdigs hpc hx5 hx6 hx29 hx30 hx8 hx22 hx27
    have hi8 : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
      rw [bv_shl_ofNat_eq i 3 (by decide) (by omega), show i * 2 ^ 3 = 8 * i by omega]
    have haddr_toNat : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1260 + 8 * i := by
      rw [BitVec.toNat_add, show ADDR_WOTS_DIGS.toNat = 0x1260 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsubH : CodeAt image (baseS1i + BitVec.ofNat 64 (4 * 4)) uwmS1iHead := by
      simpa [uwmS1iHead] using CodeAt.sub hcodeS1i 4 4 (by decide)
    have hoblH : uwmSymS1iHead.res.obligs s := by
      simp only [Result.obligs, uwmSymS1iHead.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx5, hx27, show (3#64 : Word).toNat % 64 = 3 from rfl, hi8, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [haddr_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddr_toNat]; omega)
    have hstH := symRun_reloc uwmSymS1iHead uwmIndepS1iHead hsubH s hpc hoblH
    set u1 := uwmSymS1iHead.res.st.toState s _ with hu1
    have hregH : RegsPreserved [.x7, .x28] s u1 := SymState.regsPreserved (by decide) s _
    have hmemH : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemS1iHead s _
    have hslot := hdigs i (by omega)
    have hdi_lt : wotsNat digs i < 128 := hdLt i (by omega)
    have hne_iff : (BitVec.ofNat 64 (wotsNat digs i) != BitVec.ofNat 64 (htW ly - 2)) =
        !(wotsNat digs i == htW ly - 2) := by
      by_cases h : wotsNat digs i = htW ly - 2
      · simp [h]
      · have hne : BitVec.ofNat 64 (wotsNat digs i) ≠ BitVec.ofNat 64 (htW ly - 2) := by
          intro heq; have h1 := congrArg BitVec.toNat heq
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1; exact h h1
        rw [bne_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr h]; rfl
    -- Helper to finish `[16..17]` (`uwmS1iNext`) since `i + 1 = htL ly`
    have doNext : ∀ (u : MachineState) (stPre : Nat) (s1a' found' s1b' : Nat),
        Steps image s stPre stPre u →
        u.pc = baseS1i + BitVec.ofNat 64 (4 * 16) →
        u.getReg .x5  = BitVec.ofNat 64 i →
        u.getReg .x6  = BitVec.ofNat 64 s1a' →
        u.getReg .x29 = BitVec.ofNat 64 found' →
        u.getReg .x30 = BitVec.ofNat 64 s1b' →
        u.getReg .x8  = BitVec.ofNat 64 (htL ly) →
        RegsPreserved uwmS1iClob s u → (∀ a, u.getMem a = s.getMem a) →
        ∃ t : MachineState, Steps image s (stPre + 2) (stPre + 2) t ∧
          t.pc = baseS1i + BitVec.ofNat 64 (4 * 18) ∧
          t.getReg .x6  = BitVec.ofNat 64 s1a' ∧
          t.getReg .x29 = BitVec.ofNat 64 found' ∧
          t.getReg .x30 = BitVec.ofNat 64 s1b' ∧
          RegsPreserved uwmS1iClob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
      intro u stPre s1a' found' s1b' hstU hupc hu5 hu6 hu29 hu30 hu8 hregU hmemU
      have hsubN : CodeAt image (baseS1i + BitVec.ofNat 64 (4 * 16)) uwmS1iNext := by
        simpa [uwmS1iNext] using CodeAt.sub hcodeS1i 16 2 (by decide)
      have hstN := symRun_reloc uwmSymS1iNext uwmIndepS1iNext hsubN u hupc
        (by simp [Result.obligs, uwmSymS1iNext.res, Oblig.all])
      set t := uwmSymS1iNext.res.st.toState u _ with ht
      have hregN : RegsPreserved [.x5] u t := SymState.regsPreserved (by decide) u _
      have hultF : (BitVec.ofNat 64 i + 1#64).ult (BitVec.ofNat 64 (htL ly)) = false := by
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, show i + 1 = htL ly by omega, BitVec.ult]; simp
      exact ⟨t, Steps.of_eq (hstU.trans hstN) (by simp [uwmSymS1iNext.res]) (by simp [uwmSymS1iNext.res]),
        by simp only [ht, SymState.toState_pc, uwmSymS1iNext.res, E.eval, BinOp.eval, CmpOp.eval, hu5, hu8, hultF,
             Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off baseS1i _ _ _ rfl,
        by rw [hregN .x6 (by decide), hu6], by rw [hregN .x29 (by decide), hu29], by rw [hregN .x30 (by decide), hu30],
        hregU.trans (hregN.mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil uwmMemS1iNext, hmemU]⟩
    have hhits_step : hitsFull = hits ++ (if wotsNat digs i == htW ly - 2 then [i] else []) := by
      dsimp only [hitsFull, hits]; rw [show htL ly = i + 1 by omega, List.range_succ, List.filter_append]
      congr 1; simp only [List.filter_cons, List.filter_nil]
    by_cases hhit : wotsNat digs i = htW ly - 2
    · have hhitsF : hitsFull = hits ++ [i] := by rw [hhits_step, beq_iff_eq.mpr hhit]; rfl
      have hlen1 : ((List.range' i 1).filter (fun j => wotsNat digs j == htW ly - 2)).length = 1 := by
        simp [List.range'_succ, hhit]
      have hu1pc : u1.pc = baseS1i + BitVec.ofNat 64 (4 * 8) := by
        simp only [hu1, SymState.toState_pc, uwmSymS1iHead.res, E.eval, BinOp.eval, CmpOp.eval,
          hx5, hx22, hx27, show (3#64 : Word).toNat % 64 = 3 from rfl, hi8, BitVec.add_zero, hslot,
          hne_iff, beq_iff_eq.mpr hhit, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off baseS1i _ _ _ rfl
      have hsubC0 : CodeAt image (baseS1i + BitVec.ofNat 64 (4 * 8)) uwmS1iChk0 := by
        simpa [uwmS1iChk0] using CodeAt.sub hcodeS1i 8 1 (by decide)
      have hstC0 := symRun_reloc uwmSymS1iChk0 uwmIndepS1iChk0 hsubC0 u1 hu1pc
        (by simp [Result.obligs, uwmSymS1iChk0.res, Oblig.all])
      set u2 := uwmSymS1iChk0.res.st.toState u1 _ with hu2
      have hu2_regs : ∀ r, u2.getReg r = u1.getReg r := fun r =>
        SymState.regsPreserved (clob := []) (by decide) u1 _ r (by simp)
      have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemS1iChk0, hmemH]
      have hreg2 : RegsPreserved uwmS1iClob s u2 := fun r hr => (hu2_regs r).trans (hregH.mono (by decide) r hr)
      have happ := s1i_append_hit hits i
      rw [← hhitsF] at happ
      have hfLe : s1iFound hits ≤ 2 := Nat.min_le_right _ _
      rcases (show s1iFound hits = 0 ∨ s1iFound hits = 1 ∨ s1iFound hits = 2 by omega) with hf0 | hf1 | hf2
      · have hu2pc : u2.pc = baseS1i + BitVec.ofNat 64 (4 * 9) := by
          simp only [hu2, SymState.toState_pc, uwmSymS1iChk0.res, E.eval, CmpOp.eval,
            hregH .x29 (by decide), hx29, hf0, show BitVec.ofNat 64 0 = 0#64 from rfl, bne_self_eq_false,
            Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off baseS1i _ _ _ rfl
        have hsubS1 : CodeAt image (baseS1i + BitVec.ofNat 64 (4 * 9)) uwmS1iSet1 := by
          simpa [uwmS1iSet1] using CodeAt.sub hcodeS1i 9 3 (by decide)
        have hstS1 := symRun_reloc uwmSymS1iSet1 uwmIndepS1iSet1 hsubS1 u2 hu2pc
          (by simp [Result.obligs, uwmSymS1iSet1.res, Oblig.all])
        set u3 := uwmSymS1iSet1.res.st.toState u2 _ with hu3
        have hregS1 : RegsPreserved [.x6, .x29] u2 u3 := SymState.regsPreserved (by decide) u2 _
        obtain ⟨t, hstT, htpc, ht6, ht29, ht30, hregT, hmemT⟩ := doNext u3 8 i 1 (s1iS1b hits)
          (Steps.of_eq (hstH.trans (hstC0.trans hstS1)) (by simp [uwmSymS1iHead.res, uwmSymS1iChk0.res, uwmSymS1iSet1.res])
            (by simp [uwmSymS1iHead.res, uwmSymS1iChk0.res, uwmSymS1iSet1.res]))
          (by simp only [hu3, SymState.toState_pc, uwmSymS1iSet1.res, E.eval]; exact bv_reloc_off baseS1i _ _ _ rfl)
          (by rw [hregS1 .x5 (by decide), hu2_regs, hregH .x5 (by decide), hx5])
          (by simp only [hu3, SymState.toState_getReg, uwmSymS1iSet1.res, RegFile.get, E.eval, BinOp.eval,
                hu2_regs, hregH .x5 (by decide), hx5, BitVec.add_zero])
          (by simp [hu3, uwmSymS1iSet1.res, RegFile.get, E.eval])
          (by rw [hregS1 .x30 (by decide), hu2_regs, hregH .x30 (by decide), hx30])
          (by rw [hregS1 .x8 (by decide), hu2_regs, hregH .x8 (by decide), hx8])
          (hreg2.trans (hregS1.mono (by decide)) (fun _ h => h) (fun _ h => h))
          (fun a => by rw [SymState.memEq_of_nil uwmMemS1iSet1, hmem2])
        exact ⟨t, 10, by rw [hlen1]; omega, hstT, htpc, by rw [happ.1, if_pos hf0]; exact ht6,
          by rw [happ.2.2, if_pos hf0]; exact ht29, by rw [happ.2.1, if_neg (by omega)]; exact ht30, hregT, hmemT⟩
      · have hu2pc : u2.pc = baseS1i + BitVec.ofNat 64 (4 * 12) := by
          simp only [hu2, SymState.toState_pc, uwmSymS1iChk0.res, E.eval, CmpOp.eval,
            hregH .x29 (by decide), hx29, hf1, show (BitVec.ofNat 64 1 != 0#64) = true from rfl, ↓reduceIte]
          exact bv_reloc_off baseS1i _ _ _ rfl
        have hsubC1 : CodeAt image (baseS1i + BitVec.ofNat 64 (4 * 12)) uwmS1iChk1 := by
          simpa [uwmS1iChk1] using CodeAt.sub hcodeS1i 12 2 (by decide)
        have hstC1 := symRun_reloc uwmSymS1iChk1 uwmIndepS1iChk1 hsubC1 u2 hu2pc
          (by simp [Result.obligs, uwmSymS1iChk1.res, Oblig.all])
        set u3 := uwmSymS1iChk1.res.st.toState u2 _ with hu3
        have hregC1 : RegsPreserved [.x31] u2 u3 := SymState.regsPreserved (by decide) u2 _
        have hu3pc : u3.pc = baseS1i + BitVec.ofNat 64 (4 * 14) := by
          simp only [hu3, SymState.toState_pc, uwmSymS1iChk1.res, E.eval, CmpOp.eval,
            hu2_regs, hregH .x29 (by decide), hx29, hf1, show BitVec.ofNat 64 1 = 1#64 from rfl,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off baseS1i _ _ _ rfl
        have hsubS2 : CodeAt image (baseS1i + BitVec.ofNat 64 (4 * 14)) uwmS1iSet2 := by
          simpa [uwmS1iSet2] using CodeAt.sub hcodeS1i 14 2 (by decide)
        have hstS2 := symRun_reloc uwmSymS1iSet2 uwmIndepS1iSet2 hsubS2 u3 hu3pc
          (by simp [Result.obligs, uwmSymS1iSet2.res, Oblig.all])
        set u4 := uwmSymS1iSet2.res.st.toState u3 _ with hu4
        have hregS2 : RegsPreserved [.x29, .x30] u3 u4 := SymState.regsPreserved (by decide) u3 _
        obtain ⟨t, hstT, htpc, ht6, ht29, ht30, hregT, hmemT⟩ := doNext u4 9 (s1iS1a hits) 2 i
          (Steps.of_eq (hstH.trans (hstC0.trans (hstC1.trans hstS2)))
            (by simp [uwmSymS1iHead.res, uwmSymS1iChk0.res, uwmSymS1iChk1.res, uwmSymS1iSet2.res])
            (by simp [uwmSymS1iHead.res, uwmSymS1iChk0.res, uwmSymS1iChk1.res, uwmSymS1iSet2.res]))
          (by simp only [hu4, SymState.toState_pc, uwmSymS1iSet2.res, E.eval]; exact bv_reloc_off baseS1i _ _ _ rfl)
          (by rw [hregS2 .x5 (by decide), hregC1 .x5 (by decide), hu2_regs, hregH .x5 (by decide), hx5])
          (by rw [hregS2 .x6 (by decide), hregC1 .x6 (by decide), hu2_regs, hregH .x6 (by decide), hx6])
          (by simp [hu4, uwmSymS1iSet2.res, RegFile.get, E.eval])
          (by simp only [hu4, SymState.toState_getReg, uwmSymS1iSet2.res, RegFile.get, E.eval, BinOp.eval,
                hregC1 .x5 (by decide), hu2_regs, hregH .x5 (by decide), hx5, BitVec.add_zero])
          (by rw [hregS2 .x8 (by decide), hregC1 .x8 (by decide), hu2_regs, hregH .x8 (by decide), hx8])
          ((hreg2.trans (hregC1.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans (hregS2.mono (by decide)) (fun _ h => h) (fun _ h => h))
          (fun a => by rw [SymState.memEq_of_nil uwmMemS1iSet2, SymState.memEq_of_nil uwmMemS1iChk1, hmem2])
        exact ⟨t, 11, by rw [hlen1], hstT, htpc, by rw [happ.1, if_neg (by omega)]; exact ht6,
          by rw [happ.2.2, if_neg (by omega), if_pos hf1]; exact ht29,
          by rw [happ.2.1, if_pos hf1]; exact ht30, hregT, hmemT⟩
      · have hu2pc : u2.pc = baseS1i + BitVec.ofNat 64 (4 * 12) := by
          simp only [hu2, SymState.toState_pc, uwmSymS1iChk0.res, E.eval, CmpOp.eval,
            hregH .x29 (by decide), hx29, hf2, show (BitVec.ofNat 64 2 != 0#64) = true from rfl, ↓reduceIte]
          exact bv_reloc_off baseS1i _ _ _ rfl
        have hsubC1 : CodeAt image (baseS1i + BitVec.ofNat 64 (4 * 12)) uwmS1iChk1 := by
          simpa [uwmS1iChk1] using CodeAt.sub hcodeS1i 12 2 (by decide)
        have hstC1 := symRun_reloc uwmSymS1iChk1 uwmIndepS1iChk1 hsubC1 u2 hu2pc
          (by simp [Result.obligs, uwmSymS1iChk1.res, Oblig.all])
        set u3 := uwmSymS1iChk1.res.st.toState u2 _ with hu3
        have hregC1 : RegsPreserved [.x31] u2 u3 := SymState.regsPreserved (by decide) u2 _
        obtain ⟨t, hstT, htpc, ht6, ht29, ht30, hregT, hmemT⟩ := doNext u3 7 (s1iS1a hits) 2 (s1iS1b hits)
          (Steps.of_eq (hstH.trans (hstC0.trans hstC1))
            (by simp [uwmSymS1iHead.res, uwmSymS1iChk0.res, uwmSymS1iChk1.res])
            (by simp [uwmSymS1iHead.res, uwmSymS1iChk0.res, uwmSymS1iChk1.res]))
          (by simp only [hu3, SymState.toState_pc, uwmSymS1iChk1.res, E.eval, CmpOp.eval,
                hu2_regs, hregH .x29 (by decide), hx29, hf2, show (BitVec.ofNat 64 2 != 1#64) = true from rfl, ↓reduceIte]
              exact bv_reloc_off baseS1i _ _ _ rfl)
          (by rw [hregC1 .x5 (by decide), hu2_regs, hregH .x5 (by decide), hx5])
          (by rw [hregC1 .x6 (by decide), hu2_regs, hregH .x6 (by decide), hx6])
          (by rw [hregC1 .x29 (by decide), hu2_regs, hregH .x29 (by decide), hx29, hf2])
          (by rw [hregC1 .x30 (by decide), hu2_regs, hregH .x30 (by decide), hx30])
          (by rw [hregC1 .x8 (by decide), hu2_regs, hregH .x8 (by decide), hx8])
          (hreg2.trans (hregC1.mono (by decide)) (fun _ h => h) (fun _ h => h))
          (fun a => by rw [SymState.memEq_of_nil uwmMemS1iChk1, hmem2])
        exact ⟨t, 9, by rw [hlen1]; omega, hstT, htpc, by rw [happ.1, if_neg (by omega)]; exact ht6,
          by rw [happ.2.2, if_neg (by omega), if_neg (by omega)]; exact ht29,
          by rw [happ.2.1, if_neg (by omega)]; exact ht30, hregT, hmemT⟩
    · have hhitsF : hitsFull = hits := by rw [hhits_step, beq_eq_false_iff_ne.mpr hhit]; simp
      have hu1pc : u1.pc = baseS1i + BitVec.ofNat 64 (4 * 16) := by
        simp only [hu1, SymState.toState_pc, uwmSymS1iHead.res, E.eval, BinOp.eval, CmpOp.eval,
          hx5, hx22, hx27, show (3#64 : Word).toNat % 64 = 3 from rfl, hi8, BitVec.add_zero, hslot,
          hne_iff, beq_eq_false_iff_ne.mpr hhit, Bool.not_false, ↓reduceIte]
        exact bv_reloc_off baseS1i _ _ _ rfl
      obtain ⟨t, hstT, htpc, ht6, ht29, ht30, hregT, hmemT⟩ := doNext u1 4 (s1iS1a hits) (s1iFound hits) (s1iS1b hits)
        (Steps.of_eq hstH (by simp [uwmSymS1iHead.res]) (by simp [uwmSymS1iHead.res])) hu1pc
        (by rw [hregH .x5 (by decide), hx5]) (by rw [hregH .x6 (by decide), hx6])
        (by rw [hregH .x29 (by decide), hx29]) (by rw [hregH .x30 (by decide), hx30])
        (by rw [hregH .x8 (by decide), hx8]) (hregH.mono (by decide)) hmemH
      exact ⟨t, 6, by omega, hstT, htpc, by rw [hhitsF]; exact ht6, by rw [hhitsF]; exact ht29,
        by rw [hhitsF]; exact ht30, hregT, hmemT⟩
  | succ rem ih =>
    intro i hi s hits hitsFull hdigs hpc hx5 hx6 hx29 hx30 hx8 hx22 hx27
    have hi8 : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
      rw [bv_shl_ofNat_eq i 3 (by decide) (by omega), show i * 2 ^ 3 = 8 * i by omega]
    have haddr_toNat : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1260 + 8 * i := by
      rw [BitVec.toNat_add, show ADDR_WOTS_DIGS.toNat = 0x1260 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsubH : CodeAt image (baseS1i + BitVec.ofNat 64 (4 * 4)) uwmS1iHead := by
      simpa [uwmS1iHead] using CodeAt.sub hcodeS1i 4 4 (by decide)
    have hoblH : uwmSymS1iHead.res.obligs s := by
      simp only [Result.obligs, uwmSymS1iHead.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx5, hx27, show (3#64 : Word).toNat % 64 = 3 from rfl, hi8, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [haddr_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddr_toNat]; omega)
    have hstH := symRun_reloc uwmSymS1iHead uwmIndepS1iHead hsubH s hpc hoblH
    set u1 := uwmSymS1iHead.res.st.toState s _ with hu1
    have hregH : RegsPreserved [.x7, .x28] s u1 := SymState.regsPreserved (by decide) s _
    have hmemH : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemS1iHead s _
    have hslot := hdigs i (by omega)
    have hdi_lt : wotsNat digs i < 128 := hdLt i (by omega)
    have hne_iff : (BitVec.ofNat 64 (wotsNat digs i) != BitVec.ofNat 64 (htW ly - 2)) =
        !(wotsNat digs i == htW ly - 2) := by
      by_cases h : wotsNat digs i = htW ly - 2
      · simp [h]
      · have hne : BitVec.ofNat 64 (wotsNat digs i) ≠ BitVec.ofNat 64 (htW ly - 2) := by
          intro heq; have h1 := congrArg BitVec.toNat heq
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1; exact h h1
        rw [bne_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr h]; rfl
    set hits' := (List.range (i + 1)).filter (fun j => wotsNat digs j == htW ly - 2)
    have hhits_step : hits' = hits ++ (if wotsNat digs i == htW ly - 2 then [i] else []) := by
      dsimp only [hits', hits]; rw [List.range_succ, List.filter_append]
      congr 1; simp only [List.filter_cons, List.filter_nil]
    have doCont : ∀ (u : MachineState) (stPre : Nat),
        Steps image s stPre stPre u →
        u.pc = baseS1i + BitVec.ofNat 64 (4 * 16) →
        u.getReg .x5  = BitVec.ofNat 64 i →
        u.getReg .x6  = BitVec.ofNat 64 (s1iS1a hits') →
        u.getReg .x29 = BitVec.ofNat 64 (s1iFound hits') →
        u.getReg .x30 = BitVec.ofNat 64 (s1iS1b hits') →
        u.getReg .x8  = BitVec.ofNat 64 (htL ly) →
        u.getReg .x22 = BitVec.ofNat 64 (htW ly - 2) →
        u.getReg .x27 = ADDR_WOTS_DIGS →
        RegsPreserved uwmS1iClob s u → (∀ a, u.getMem a = s.getMem a) →
        ∃ t : MachineState, ∃ st : Nat,
          st ≤ stPre + 2 + (6 * (rem + 1) + 5 * ((List.range' (i + 1) (rem + 1)).filter (fun j => wotsNat digs j == htW ly - 2)).length) ∧
          Steps image s st st t ∧
          t.pc = baseS1i + BitVec.ofNat 64 (4 * 18) ∧
          t.getReg .x6  = BitVec.ofNat 64 (s1iS1a hitsFull) ∧
          t.getReg .x29 = BitVec.ofNat 64 (s1iFound hitsFull) ∧
          t.getReg .x30 = BitVec.ofNat 64 (s1iS1b hitsFull) ∧
          RegsPreserved uwmS1iClob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
      intro u stPre hstU hupc hu5 hu6 hu29 hu30 hu8 hu22 hu27 hregU hmemU
      have hsubN : CodeAt image (baseS1i + BitVec.ofNat 64 (4 * 16)) uwmS1iNext := by
        simpa [uwmS1iNext] using CodeAt.sub hcodeS1i 16 2 (by decide)
      have hstN := symRun_reloc uwmSymS1iNext uwmIndepS1iNext hsubN u hupc
        (by simp [Result.obligs, uwmSymS1iNext.res, Oblig.all])
      set v := uwmSymS1iNext.res.st.toState u _ with hv
      have hregN : RegsPreserved [.x5] u v := SymState.regsPreserved (by decide) u _
      have hmemN : ∀ a, v.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemS1iNext, hmemU]
      have hultT : (BitVec.ofNat 64 i + 1#64).ult (BitVec.ofNat 64 (htL ly)) = true := by
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ult_eq,
          bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), decide_eq_true (by omega)]
      obtain ⟨t, stT, hstT_le, hstT, htpc, ht6, ht29, ht30, hregT, hmemT⟩ :=
        ih (i + 1) (by omega) v (fun c hc => by rw [hmemN]; exact hdigs c hc)
          (by simp only [hv, SymState.toState_pc, uwmSymS1iNext.res, E.eval, BinOp.eval, CmpOp.eval, hu5, hu8, hultT, ↓reduceIte]
              exact bv_reloc_off baseS1i _ _ _ rfl)
          (by simp only [hv, SymState.toState_getReg, uwmSymS1iNext.res, RegFile.get, E.eval, BinOp.eval, hu5,
                show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add])
          (by rw [hregN .x6 (by decide), hu6]) (by rw [hregN .x29 (by decide), hu29])
          (by rw [hregN .x30 (by decide), hu30]) (by rw [hregN .x8 (by decide), hu8])
          (by rw [hregN .x22 (by decide), hu22]) (by rw [hregN .x27 (by decide), hu27])
      exact ⟨t, stPre + 2 + stT, by omega,
        Steps.of_eq (hstU.trans (hstN.trans hstT)) (by simp [uwmSymS1iNext.res]; omega) (by simp [uwmSymS1iNext.res]; omega),
        htpc, ht6, ht29, ht30,
        (hregU.trans (hregN.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans hregT (fun _ h => h) (fun _ h => h),
        fun a => by rw [hmemT, hmemN]⟩
    have hrange_split : ((List.range' i (rem + 2)).filter (fun j => wotsNat digs j == htW ly - 2)).length =
        (if wotsNat digs i == htW ly - 2 then 1 else 0) +
        ((List.range' (i + 1) (rem + 1)).filter (fun j => wotsNat digs j == htW ly - 2)).length := by
      rw [List.range'_succ, List.filter_cons]
      cases (wotsNat digs i == htW ly - 2) <;> simp [Nat.add_comm]
    by_cases hhit : wotsNat digs i = htW ly - 2
    · have hhitsF : hits' = hits ++ [i] := by rw [hhits_step, beq_iff_eq.mpr hhit]; rfl
      have hlenSplit : ((List.range' i (rem + 2)).filter (fun j => wotsNat digs j == htW ly - 2)).length =
          1 + ((List.range' (i + 1) (rem + 1)).filter (fun j => wotsNat digs j == htW ly - 2)).length := by
        rw [hrange_split, beq_iff_eq.mpr hhit]; rfl
      have hu1pc : u1.pc = baseS1i + BitVec.ofNat 64 (4 * 8) := by
        simp only [hu1, SymState.toState_pc, uwmSymS1iHead.res, E.eval, BinOp.eval, CmpOp.eval,
          hx5, hx22, hx27, show (3#64 : Word).toNat % 64 = 3 from rfl, hi8, BitVec.add_zero, hslot,
          hne_iff, beq_iff_eq.mpr hhit, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off baseS1i _ _ _ rfl
      have hsubC0 : CodeAt image (baseS1i + BitVec.ofNat 64 (4 * 8)) uwmS1iChk0 := by
        simpa [uwmS1iChk0] using CodeAt.sub hcodeS1i 8 1 (by decide)
      have hstC0 := symRun_reloc uwmSymS1iChk0 uwmIndepS1iChk0 hsubC0 u1 hu1pc
        (by simp [Result.obligs, uwmSymS1iChk0.res, Oblig.all])
      set u2 := uwmSymS1iChk0.res.st.toState u1 _ with hu2
      have hu2_regs : ∀ r, u2.getReg r = u1.getReg r := fun r =>
        SymState.regsPreserved (clob := []) (by decide) u1 _ r (by simp)
      have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemS1iChk0, hmemH]
      have hreg2 : RegsPreserved uwmS1iClob s u2 := fun r hr => (hu2_regs r).trans (hregH.mono (by decide) r hr)
      have happ := s1i_append_hit hits i
      rw [← hhitsF] at happ
      have hfLe : s1iFound hits ≤ 2 := Nat.min_le_right _ _
      rcases (show s1iFound hits = 0 ∨ s1iFound hits = 1 ∨ s1iFound hits = 2 by omega) with hf0 | hf1 | hf2
      · have hu2pc : u2.pc = baseS1i + BitVec.ofNat 64 (4 * 9) := by
          simp only [hu2, SymState.toState_pc, uwmSymS1iChk0.res, E.eval, CmpOp.eval,
            hregH .x29 (by decide), hx29, hf0, show BitVec.ofNat 64 0 = 0#64 from rfl, bne_self_eq_false,
            Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off baseS1i _ _ _ rfl
        have hsubS1 : CodeAt image (baseS1i + BitVec.ofNat 64 (4 * 9)) uwmS1iSet1 := by
          simpa [uwmS1iSet1] using CodeAt.sub hcodeS1i 9 3 (by decide)
        have hstS1 := symRun_reloc uwmSymS1iSet1 uwmIndepS1iSet1 hsubS1 u2 hu2pc
          (by simp [Result.obligs, uwmSymS1iSet1.res, Oblig.all])
        set u3 := uwmSymS1iSet1.res.st.toState u2 _ with hu3
        have hregS1 : RegsPreserved [.x6, .x29] u2 u3 := SymState.regsPreserved (by decide) u2 _
        obtain ⟨t, st, hst_le, hstT, htpc, ht6, ht29, ht30, hregT, hmemT⟩ := doCont u3 8
          (Steps.of_eq (hstH.trans (hstC0.trans hstS1)) (by simp [uwmSymS1iHead.res, uwmSymS1iChk0.res, uwmSymS1iSet1.res])
            (by simp [uwmSymS1iHead.res, uwmSymS1iChk0.res, uwmSymS1iSet1.res]))
          (by simp only [hu3, SymState.toState_pc, uwmSymS1iSet1.res, E.eval]; exact bv_reloc_off baseS1i _ _ _ rfl)
          (by rw [hregS1 .x5 (by decide), hu2_regs, hregH .x5 (by decide), hx5])
          (by rw [happ.1, if_pos hf0]; simp only [hu3, SymState.toState_getReg, uwmSymS1iSet1.res, RegFile.get, E.eval, BinOp.eval,
                hu2_regs, hregH .x5 (by decide), hx5, BitVec.add_zero])
          (by rw [happ.2.2, if_pos hf0]; simp [hu3, uwmSymS1iSet1.res, RegFile.get, E.eval])
          (by rw [happ.2.1, if_neg (by omega), hregS1 .x30 (by decide), hu2_regs, hregH .x30 (by decide), hx30])
          (by rw [hregS1 .x8 (by decide), hu2_regs, hregH .x8 (by decide), hx8])
          (by rw [hregS1 .x22 (by decide), hu2_regs, hregH .x22 (by decide), hx22])
          (by rw [hregS1 .x27 (by decide), hu2_regs, hregH .x27 (by decide), hx27])
          (hreg2.trans (hregS1.mono (by decide)) (fun _ h => h) (fun _ h => h))
          (fun a => by rw [SymState.memEq_of_nil uwmMemS1iSet1, hmem2])
        exact ⟨t, st, by rw [hlenSplit]; omega, hstT, htpc, ht6, ht29, ht30, hregT, hmemT⟩
      · have hu2pc : u2.pc = baseS1i + BitVec.ofNat 64 (4 * 12) := by
          simp only [hu2, SymState.toState_pc, uwmSymS1iChk0.res, E.eval, CmpOp.eval,
            hregH .x29 (by decide), hx29, hf1, show (BitVec.ofNat 64 1 != 0#64) = true from rfl, ↓reduceIte]
          exact bv_reloc_off baseS1i _ _ _ rfl
        have hsubC1 : CodeAt image (baseS1i + BitVec.ofNat 64 (4 * 12)) uwmS1iChk1 := by
          simpa [uwmS1iChk1] using CodeAt.sub hcodeS1i 12 2 (by decide)
        have hstC1 := symRun_reloc uwmSymS1iChk1 uwmIndepS1iChk1 hsubC1 u2 hu2pc
          (by simp [Result.obligs, uwmSymS1iChk1.res, Oblig.all])
        set u3 := uwmSymS1iChk1.res.st.toState u2 _ with hu3
        have hregC1 : RegsPreserved [.x31] u2 u3 := SymState.regsPreserved (by decide) u2 _
        have hu3pc : u3.pc = baseS1i + BitVec.ofNat 64 (4 * 14) := by
          simp only [hu3, SymState.toState_pc, uwmSymS1iChk1.res, E.eval, CmpOp.eval,
            hu2_regs, hregH .x29 (by decide), hx29, hf1, show BitVec.ofNat 64 1 = 1#64 from rfl,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off baseS1i _ _ _ rfl
        have hsubS2 : CodeAt image (baseS1i + BitVec.ofNat 64 (4 * 14)) uwmS1iSet2 := by
          simpa [uwmS1iSet2] using CodeAt.sub hcodeS1i 14 2 (by decide)
        have hstS2 := symRun_reloc uwmSymS1iSet2 uwmIndepS1iSet2 hsubS2 u3 hu3pc
          (by simp [Result.obligs, uwmSymS1iSet2.res, Oblig.all])
        set u4 := uwmSymS1iSet2.res.st.toState u3 _ with hu4
        have hregS2 : RegsPreserved [.x29, .x30] u3 u4 := SymState.regsPreserved (by decide) u3 _
        obtain ⟨t, st, hst_le, hstT, htpc, ht6, ht29, ht30, hregT, hmemT⟩ := doCont u4 9
          (Steps.of_eq (hstH.trans (hstC0.trans (hstC1.trans hstS2)))
            (by simp [uwmSymS1iHead.res, uwmSymS1iChk0.res, uwmSymS1iChk1.res, uwmSymS1iSet2.res])
            (by simp [uwmSymS1iHead.res, uwmSymS1iChk0.res, uwmSymS1iChk1.res, uwmSymS1iSet2.res]))
          (by simp only [hu4, SymState.toState_pc, uwmSymS1iSet2.res, E.eval]; exact bv_reloc_off baseS1i _ _ _ rfl)
          (by rw [hregS2 .x5 (by decide), hregC1 .x5 (by decide), hu2_regs, hregH .x5 (by decide), hx5])
          (by rw [happ.1, if_neg (by omega), hregS2 .x6 (by decide), hregC1 .x6 (by decide), hu2_regs, hregH .x6 (by decide), hx6])
          (by rw [happ.2.2, if_neg (by omega), if_pos hf1]; simp [hu4, uwmSymS1iSet2.res, RegFile.get, E.eval])
          (by rw [happ.2.1, if_pos hf1]; simp only [hu4, SymState.toState_getReg, uwmSymS1iSet2.res, RegFile.get, E.eval, BinOp.eval,
                hregC1 .x5 (by decide), hu2_regs, hregH .x5 (by decide), hx5, BitVec.add_zero])
          (by rw [hregS2 .x8 (by decide), hregC1 .x8 (by decide), hu2_regs, hregH .x8 (by decide), hx8])
          (by rw [hregS2 .x22 (by decide), hregC1 .x22 (by decide), hu2_regs, hregH .x22 (by decide), hx22])
          (by rw [hregS2 .x27 (by decide), hregC1 .x27 (by decide), hu2_regs, hregH .x27 (by decide), hx27])
          ((hreg2.trans (hregC1.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans (hregS2.mono (by decide)) (fun _ h => h) (fun _ h => h))
          (fun a => by rw [SymState.memEq_of_nil uwmMemS1iSet2, SymState.memEq_of_nil uwmMemS1iChk1, hmem2])
        exact ⟨t, st, by rw [hlenSplit]; omega, hstT, htpc, ht6, ht29, ht30, hregT, hmemT⟩
      · have hu2pc : u2.pc = baseS1i + BitVec.ofNat 64 (4 * 12) := by
          simp only [hu2, SymState.toState_pc, uwmSymS1iChk0.res, E.eval, CmpOp.eval,
            hregH .x29 (by decide), hx29, hf2, show (BitVec.ofNat 64 2 != 0#64) = true from rfl, ↓reduceIte]
          exact bv_reloc_off baseS1i _ _ _ rfl
        have hsubC1 : CodeAt image (baseS1i + BitVec.ofNat 64 (4 * 12)) uwmS1iChk1 := by
          simpa [uwmS1iChk1] using CodeAt.sub hcodeS1i 12 2 (by decide)
        have hstC1 := symRun_reloc uwmSymS1iChk1 uwmIndepS1iChk1 hsubC1 u2 hu2pc
          (by simp [Result.obligs, uwmSymS1iChk1.res, Oblig.all])
        set u3 := uwmSymS1iChk1.res.st.toState u2 _ with hu3
        have hregC1 : RegsPreserved [.x31] u2 u3 := SymState.regsPreserved (by decide) u2 _
        obtain ⟨t, st, hst_le, hstT, htpc, ht6, ht29, ht30, hregT, hmemT⟩ := doCont u3 7
          (Steps.of_eq (hstH.trans (hstC0.trans hstC1))
            (by simp [uwmSymS1iHead.res, uwmSymS1iChk0.res, uwmSymS1iChk1.res])
            (by simp [uwmSymS1iHead.res, uwmSymS1iChk0.res, uwmSymS1iChk1.res]))
          (by simp only [hu3, SymState.toState_pc, uwmSymS1iChk1.res, E.eval, CmpOp.eval,
                hu2_regs, hregH .x29 (by decide), hx29, hf2, show (BitVec.ofNat 64 2 != 1#64) = true from rfl, ↓reduceIte]
              exact bv_reloc_off baseS1i _ _ _ rfl)
          (by rw [hregC1 .x5 (by decide), hu2_regs, hregH .x5 (by decide), hx5])
          (by rw [happ.1, if_neg (by omega), hregC1 .x6 (by decide), hu2_regs, hregH .x6 (by decide), hx6])
          (by rw [happ.2.2, if_neg (by omega), if_neg (by omega), hregC1 .x29 (by decide), hu2_regs, hregH .x29 (by decide), hx29, hf2])
          (by rw [happ.2.1, if_neg (by omega), hregC1 .x30 (by decide), hu2_regs, hregH .x30 (by decide), hx30])
          (by rw [hregC1 .x8 (by decide), hu2_regs, hregH .x8 (by decide), hx8])
          (by rw [hregC1 .x22 (by decide), hu2_regs, hregH .x22 (by decide), hx22])
          (by rw [hregC1 .x27 (by decide), hu2_regs, hregH .x27 (by decide), hx27])
          (hreg2.trans (hregC1.mono (by decide)) (fun _ h => h) (fun _ h => h))
          (fun a => by rw [SymState.memEq_of_nil uwmMemS1iChk1, hmem2])
        exact ⟨t, st, by rw [hlenSplit]; omega, hstT, htpc, ht6, ht29, ht30, hregT, hmemT⟩
    · have hhitsF : hits' = hits := by rw [hhits_step, beq_eq_false_iff_ne.mpr hhit]; simp
      have hlenSplit : ((List.range' i (rem + 2)).filter (fun j => wotsNat digs j == htW ly - 2)).length =
          ((List.range' (i + 1) (rem + 1)).filter (fun j => wotsNat digs j == htW ly - 2)).length := by
        rw [hrange_split, beq_eq_false_iff_ne.mpr hhit]; simp
      have hu1pc : u1.pc = baseS1i + BitVec.ofNat 64 (4 * 16) := by
        simp only [hu1, SymState.toState_pc, uwmSymS1iHead.res, E.eval, BinOp.eval, CmpOp.eval,
          hx5, hx22, hx27, show (3#64 : Word).toNat % 64 = 3 from rfl, hi8, BitVec.add_zero, hslot,
          hne_iff, beq_eq_false_iff_ne.mpr hhit, Bool.not_false, ↓reduceIte]
        exact bv_reloc_off baseS1i _ _ _ rfl
      obtain ⟨t, st, hst_le, hstT, htpc, ht6, ht29, ht30, hregT, hmemT⟩ := doCont u1 4
        (Steps.of_eq hstH (by simp [uwmSymS1iHead.res]) (by simp [uwmSymS1iHead.res])) hu1pc
        (by rw [hregH .x5 (by decide), hx5]) (by rw [hhitsF, hregH .x6 (by decide), hx6])
        (by rw [hhitsF, hregH .x29 (by decide), hx29]) (by rw [hhitsF, hregH .x30 (by decide), hx30])
        (by rw [hregH .x8 (by decide), hx8]) (by rw [hregH .x22 (by decide), hx22])
        (by rw [hregH .x27 (by decide), hx27]) (hregH.mono (by decide)) hmemH
      exact ⟨t, st, by rw [hlenSplit]; omega, hstT, htpc, ht6, ht29, ht30, hregT, hmemT⟩

private theorem find?_eq_filter_head?' {α : Type*} (p : α → Bool) (xs : List α) :
    xs.find? p = (xs.filter p).head? := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.find?_cons, List.filter_cons]
    cases p x
    · simpa only [cond_false, Bool.false_eq_true, ↓reduceIte] using ih
    · simp only [↓reduceIte, List.head?_cons]

private theorem length_filter_step1_le_count (ly : Nat) (digs : WotsDigits) :
    ((List.range (htL ly)).filter (fun j => wotsNat digs j == htW ly - 2)).length = wotsStep1Count ly digs := by
  have hL22 := htL_le_22 ly
  have hrf : ∀ n (p : Nat → Bool), ((List.range n).filter p).length = ∑ i ∈ Finset.range n, if p i then 1 else 0 := by
    intro n p; induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]; cases hp : p n <;> simp [hp]
  rw [hrf]; unfold wotsStep1Count
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin 22 => i.val < htL ly) (Finset.subset_univ _)]
  · refine Finset.sum_bij (fun i hi => ⟨i, by have := Finset.mem_range.mp hi; omega⟩)
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩)
      (fun _ _ _ _ h => Fin.mk.inj_iff.mp h)
      (fun j hj => ⟨j.val, Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩)
      (fun i hi => ?_)
    have hiL : i < htL ly := Finset.mem_range.mp hi
    have hi22 : i < 22 := by omega
    simp only [wotsNat, hi22, ↓reduceDIte, hiL, true_and]
    by_cases h : (digs ⟨i, hi22⟩).val = htW ly - 2 <;> simp [h]
  · intro i _ hi; simp at hi; simp [show ¬ i.val < htL ly by omega]

/-- Zero-pad slot 21 (when `htL ly < 22`) and compute/store BOTH `step1Idx ly digs` (`+176`) and
    `step1Idx2 ly digs` (`+184`), returning to `base + 4 * 227`. -/
theorem uwm_s1i_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm)
    (hcodeS1i : CodeAt image (base + 0x1790#64) CODE_VF_uwm_s1i_c2)
    (ly : Nat) (hly : ly < 4) (digs : WotsDigits)
    (hdLt : ∀ c < htL ly, wotsNat digs c < 128)
    (s : MachineState) (hdigs : WotsDigsInMem s digs (htL ly))
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 213))
    (hx8  : s.getReg .x8  = BitVec.ofNat 64 (htL ly))
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (htW ly - 2))
    (hx27 : s.getReg .x27 = ADDR_WOTS_DIGS) :
    ∃ t : MachineState, ∃ st : Nat,
      st ≤ 6 * htL ly + 5 * wotsStep1Count ly digs + 17 ∧
      Steps image s st st t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 227) ∧
      WotsDigsInMem t digs (htL ly) ∧
      t.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly digs) ∧
      t.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 (step1Idx2 ly digs) ∧
      RegsPreserved uwmS1iClob s t ∧
      MemEqOutside [(0x1308, 0x1320)] s t := by
  have hLpos : 1 ≤ htL ly := by rcases ly with _ | _ | _ | _ | k <;> simp [htL]
  set baseS1i := base + 0x1790#64 with hbaseS1i
  -- `[213..215]` zero-pad check
  have hsubChk : CodeAt image (base + BitVec.ofNat 64 (4 * 213)) uwmPadChk := by
    simpa [uwmPadChk] using CodeAt.sub hcode 213 2 (by decide)
  have hstChk := symRun_reloc uwmSymPadChk uwmIndepPadChk hsubChk s hpc
    (by simp [Result.obligs, uwmSymPadChk.res, Oblig.all])
  set u0 := uwmSymPadChk.res.st.toState s _ with hu0
  have hregChk : RegsPreserved [.x5] s u0 := SymState.regsPreserved (by decide) s _
  have hmemChk : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemPadChk s _
  have hpad : ∃ u1 : MachineState, ∃ kp : Nat, kp ≤ 1 ∧ Steps image u0 kp kp u1 ∧
      u1.pc = base + BitVec.ofNat 64 (4 * 216) ∧
      WotsDigsInMem u1 digs (htL ly) ∧
      (∀ r, u1.getReg r = u0.getReg r) ∧
      MemEqOutside [(0x1308, 0x1310)] s u1 := by
    by_cases h22 : htL ly = 22
    · refine ⟨u0, 0, by omega, Steps.refl u0,
        by simp only [hu0, SymState.toState_pc, uwmSymPadChk.res, E.eval, BinOp.eval, CmpOp.eval,
             hx8, h22, show BitVec.ofNat 64 22 = 22#64 from rfl, beq_self_eq_true, ↓reduceIte]
           exact bv_reloc_off base _ _ _ rfl,
        fun c hc => by rw [hmemChk]; exact hdigs c hc, fun _ => rfl, fun a _ => hmemChk a⟩
    · have h20 : htL ly = 20 := by rcases ly with _ | _ | _ | _ | k <;> simp [htL] at h22 hly ⊢
      have hne22 : (BitVec.ofNat 64 (htL ly) == 22#64) = false := by rw [h20]; decide
      have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 215) := by
        simp only [hu0, SymState.toState_pc, uwmSymPadChk.res, E.eval, BinOp.eval, CmpOp.eval,
          hx8, hne22, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
      have hsubSt : CodeAt image (base + BitVec.ofNat 64 (4 * 215)) uwmPadStore := by
        simpa [uwmPadStore] using CodeAt.sub hcode 215 1 (by decide)
      have hstSt := symRun_reloc uwmSymPadStore uwmIndepPadStore hsubSt u0 hu0pc
        (by simp [Result.obligs, uwmSymPadStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hregChk .x27 (by decide), hx27]; decide)
      set u1 := uwmSymPadStore.res.st.toState u0 _ with hu1
      have hmem1 : MemEqOutside [(0x1308, 0x1310)] s u1 := by
        intro a ha; have h0 := ha _ List.mem_cons_self
        rw [hu1, SymState.toState_getMem, memEval_eq_of_ne u0 _ a (by
          intro kv hkv; simp only [uwmSymPadStore.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
          simp only [Addr.eval, E.eval, BinOp.eval, hregChk .x27 (by decide), hx27] at h1
          change a.toNat = 0x1308 at h1; omega), hmemChk]
      refine ⟨u1, 1, le_rfl, Steps.of_eq hstSt (by simp [uwmSymPadStore.res]) (by simp [uwmSymPadStore.res]),
        by simp only [hu1, SymState.toState_pc, uwmSymPadStore.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        fun c hc => by
          rw [hmem1 _ (by intro r hr; simp at hr; subst hr; left
                          rw [BitVec.toNat_add, show ADDR_WOTS_DIGS.toNat = 0x1260 from rfl,
                            bv_ofNat_toNat_of_lt (by omega)]; omega)]
          exact hdigs c hc,
        fun r => SymState.regsPreserved (clob := []) (by decide) u0 _ r (by simp), hmem1⟩
  obtain ⟨u1, kp, hkp, hstPad, hu1pc, hdigs1, hu1_regs, hmem1⟩ := hpad
  -- `[216]` `jal zero, uwm_s1i_c2`
  have hfJmp : fetch image u1 = some (.base (.JAL .x0 0x1430#21)) := by
    rw [CodeAt.fetch_at hcode 216 _ uwm_s1i_jmp_insn u1 hu1pc, decode_s1i_jmp]
  have hstJmp := steps_of_jal_x0 hfJmp
  set u1j := u1.setPC (u1.pc + signExtend21 0x1430#21) with hu1j
  have hu1j_pc : u1j.pc = baseS1i := by
    change u1.pc + signExtend21 0x1430#21 = base + 0x1790#64
    rw [hu1pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 216) + signExtend21 0x1430#21 = 0x1790#64 by decide]
  have hu1j_reg : ∀ r, u1j.getReg r = u1.getReg r := fun _ => rfl
  have hu1j_mem : ∀ a, u1j.getMem a = u1.getMem a := fun _ => rfl
  -- `[0..3]` `uwmS1iInit`
  have hsubI : CodeAt image baseS1i uwmS1iInit := by simpa [uwmS1iInit, sliceCode] using CodeAt.sub hcodeS1i 0 4 (by decide)
  have hstI := symRun_reloc uwmSymS1iInit uwmIndepS1iInit hsubI u1j hu1j_pc
    (by simp [Result.obligs, uwmSymS1iInit.res, Oblig.all])
  set u2 := uwmSymS1iInit.res.st.toState u1j _ with hu2
  have hregI : RegsPreserved [.x5, .x6, .x29, .x30] u1j u2 := SymState.regsPreserved (by decide) u1j _
  have hmemI : ∀ a, u2.getMem a = u1.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemS1iInit, hu1j_mem]
  -- `[4..17]` `s1i_loop_spec`
  obtain ⟨u3, stL, hstL_le, hstL, hu3pc, hu3_6, hu3_29, hu3_30, hregL, hmemL⟩ :=
    s1i_loop_spec hcodeS1i ly digs hdLt (htL ly - 1) 0 (by omega) u2
      (fun c hc => by rw [hmemI]; exact hdigs1 c hc)
      (by simp only [hu2, SymState.toState_pc, uwmSymS1iInit.res, E.eval]; exact bv_reloc_eq baseS1i _ _ rfl)
      (by simp [hu2, uwmSymS1iInit.res, RegFile.get, E.eval])
      (by simp [hu2, uwmSymS1iInit.res, RegFile.get, E.eval, s1iS1a])
      (by simp [hu2, uwmSymS1iInit.res, RegFile.get, E.eval, s1iFound])
      (by simp [hu2, uwmSymS1iInit.res, RegFile.get, E.eval, s1iS1b])
      (by rw [hregI .x8 (by decide), hu1j_reg, hu1_regs, hregChk .x8 (by decide), hx8])
      (by rw [hregI .x22 (by decide), hu1j_reg, hu1_regs, hregChk .x22 (by decide), hx22])
      (by rw [hregI .x27 (by decide), hu1j_reg, hu1_regs, hregChk .x27 (by decide), hx27])
  set hitsFull := (List.range (htL ly)).filter (fun j => wotsNat digs j == htW ly - 2)
  have hlenEq : ((List.range' 0 (htL ly - 1 + 1)).filter (fun j => wotsNat digs j == htW ly - 2)).length =
      wotsStep1Count ly digs := by
    rw [show htL ly - 1 + 1 = htL ly by omega, list_range'_zero_eq_range]
    exact length_filter_step1_le_count ly digs
  have hreg_su3 : RegsPreserved uwmS1iClob s u3 := fun r hr =>
    (hregL r hr).trans ((hregI.mono (by decide) r hr).trans ((hu1j_reg r).trans ((hu1_regs r).trans (hregChk.mono (by decide) r hr))))
  have hmem_u1u3 : ∀ a, u3.getMem a = u1.getMem a := fun a => by rw [hmemL, hmemI]
  -- `[18..25]` post-loop `s1b` adjustment -> reaches `[26]` with `t1 = step1Idx`, `t5 = step1Idx2`
  have hs1a_eq : s1iS1a hitsFull = step1Idx ly digs := by
    unfold s1iS1a step1Idx; dsimp only; rw [find?_eq_filter_head?']
  have hpost : ∃ u4 : MachineState, ∃ stP : Nat, stP ≤ 6 ∧ Steps image u3 stP stP u4 ∧
      u4.pc = baseS1i + BitVec.ofNat 64 (4 * 26) ∧
      u4.getReg .x6  = BitVec.ofNat 64 (step1Idx ly digs) ∧
      u4.getReg .x30 = BitVec.ofNat 64 (step1Idx2 ly digs) ∧
      RegsPreserved uwmS1iClob u3 u4 ∧ (∀ a, u4.getMem a = u3.getMem a) := by
    have hsubP0 : CodeAt image (baseS1i + BitVec.ofNat 64 (4 * 18)) uwmS1iPost0 := by
      simpa [uwmS1iPost0] using CodeAt.sub hcodeS1i 18 2 (by decide)
    have hstP0 := symRun_reloc uwmSymS1iPost0 uwmIndepS1iPost0 hsubP0 u3 hu3pc
      (by simp [Result.obligs, uwmSymS1iPost0.res, Oblig.all])
    set p0 := uwmSymS1iPost0.res.st.toState u3 _ with hp0
    have hregP0 : RegsPreserved [.x31] u3 p0 := SymState.regsPreserved (by decide) u3 _
    have hmemP0 : ∀ a, p0.getMem a = u3.getMem a := SymState.memEq_of_nil uwmMemS1iPost0 u3 _
    by_cases hly2 : ly = 2
    · subst hly2
      have hp0pc : p0.pc = baseS1i + BitVec.ofNat 64 (4 * 20) := by
        simp only [hp0, SymState.toState_pc, uwmSymS1iPost0.res, E.eval, CmpOp.eval,
          hreg_su3 .x8 (by decide), hx8, show htL 2 = 20 from rfl,
          show (BitVec.ofNat 64 20 != 20#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off baseS1i _ _ _ rfl
      have hsubPB : CodeAt image (baseS1i + BitVec.ofNat 64 (4 * 20)) uwmS1iPostB := by
        simpa [uwmS1iPostB] using CodeAt.sub hcodeS1i 20 2 (by decide)
      have hstPB := symRun_reloc uwmSymS1iPostB uwmIndepS1iPostB hsubPB p0 hp0pc
        (by simp [Result.obligs, uwmSymS1iPostB.res, Oblig.all])
      set p1 := uwmSymS1iPostB.res.st.toState p0 _ with hp1
      have hregPB : RegsPreserved [.x30] p0 p1 := SymState.regsPreserved (by decide) p0 _
      exact ⟨p1, 4, by omega,
        Steps.of_eq (hstP0.trans hstPB) (by simp [uwmSymS1iPost0.res, uwmSymS1iPostB.res])
          (by simp [uwmSymS1iPost0.res, uwmSymS1iPostB.res]),
        by simp only [hp1, SymState.toState_pc, uwmSymS1iPostB.res, E.eval]; exact bv_reloc_off baseS1i _ _ _ rfl,
        by rw [hregPB .x6 (by decide), hregP0 .x6 (by decide), hu3_6, hs1a_eq],
        by rw [step1Idx2_eq_htL 2 digs (by decide), show htL 2 = 20 from rfl]
           simp [hp1, uwmSymS1iPostB.res, RegFile.get, E.eval],
        (hregP0.mono (by decide)).trans (hregPB.mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil uwmMemS1iPostB, hmemP0]⟩
    · have hL22 : htL ly = 22 := by rcases ly with _ | _ | _ | _ | k <;> simp [htL] at hly hly2 ⊢
      have hC2  : htC ly = 2  := by rcases ly with _ | _ | _ | _ | k <;> simp [htC] at hly hly2 ⊢
      have hp0pc : p0.pc = baseS1i + BitVec.ofNat 64 (4 * 22) := by
        simp only [hp0, SymState.toState_pc, uwmSymS1iPost0.res, E.eval, CmpOp.eval,
          hreg_su3 .x8 (by decide), hx8, hL22, show (BitVec.ofNat 64 22 != 20#64) = true from rfl, ↓reduceIte]
        exact bv_reloc_off baseS1i _ _ _ rfl
      have hsubPA : CodeAt image (baseS1i + BitVec.ofNat 64 (4 * 22)) uwmS1iPostA := by
        simpa [uwmS1iPostA] using CodeAt.sub hcodeS1i 22 2 (by decide)
      have hstPA := symRun_reloc uwmSymS1iPostA uwmIndepS1iPostA hsubPA p0 hp0pc
        (by simp [Result.obligs, uwmSymS1iPostA.res, Oblig.all])
      set p1 := uwmSymS1iPostA.res.st.toState p0 _ with hp1
      have hregPA : RegsPreserved [.x31] p0 p1 := SymState.regsPreserved (by decide) p0 _
      have hmemPA : ∀ a, p1.getMem a = u3.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemS1iPostA, hmemP0]
      have hreg_u3p1 : RegsPreserved uwmS1iClob u3 p1 :=
        (hregP0.mono (by decide)).trans (hregPA.mono (by decide)) (fun _ h => h) (fun _ h => h)
      cases hh : hitsFull with
      | nil =>
        have hs2 : step1Idx2 ly digs = 1 := by
          unfold step1Idx2; rw [if_pos hC2]; dsimp only
          change (match hitsFull with | _ :: b :: _ => b | [a] => if a = 1 then 0 else 1 | [] => 1) = 1
          rw [hh]
        exact ⟨p1, 4, by omega,
          Steps.of_eq (hstP0.trans hstPA) (by simp [uwmSymS1iPost0.res, uwmSymS1iPostA.res])
            (by simp [uwmSymS1iPost0.res, uwmSymS1iPostA.res]),
          by simp only [hp1, SymState.toState_pc, uwmSymS1iPostA.res, E.eval, CmpOp.eval,
               hregP0 .x29 (by decide), hu3_29, hh, s1iFound, List.length_nil, Nat.min_eq_left (Nat.zero_le 2),
               show (BitVec.ofNat 64 0 != 1#64) = true from rfl, ↓reduceIte]
             exact bv_reloc_off baseS1i _ _ _ rfl,
          by rw [hregPA .x6 (by decide), hregP0 .x6 (by decide), hu3_6, hs1a_eq],
          by rw [hregPA .x30 (by decide), hregP0 .x30 (by decide), hu3_30, hh, hs2]; rfl,
          hreg_u3p1, hmemPA⟩
      | cons a tl =>
        cases tl with
        | nil =>
          have ha_lt : a < htL ly := by
            have hmem : a ∈ hitsFull := by rw [hh]; simp
            exact List.mem_range.mp (List.mem_filter.mp hmem).1
          have hs2 : step1Idx2 ly digs = if a = 1 then 0 else 1 := by
            unfold step1Idx2; rw [if_pos hC2]; dsimp only
            change (match hitsFull with | _ :: b :: _ => b | [a] => if a = 1 then 0 else 1 | [] => 1) = _
            rw [hh]
          have hp1pc : p1.pc = baseS1i + BitVec.ofNat 64 (4 * 24) := by
            simp only [hp1, SymState.toState_pc, uwmSymS1iPostA.res, E.eval, CmpOp.eval,
              hregP0 .x29 (by decide), hu3_29, hh, s1iFound, List.length_singleton,
              show min 1 2 = 1 from rfl, show (BitVec.ofNat 64 1 != 1#64) = false from rfl,
              Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off baseS1i _ _ _ rfl
          have hsubP1 : CodeAt image (baseS1i + BitVec.ofNat 64 (4 * 24)) uwmS1iPost1 := by
            simpa [uwmS1iPost1] using CodeAt.sub hcodeS1i 24 1 (by decide)
          have hstP1 := symRun_reloc uwmSymS1iPost1 uwmIndepS1iPost1 hsubP1 p1 hp1pc
            (by simp [Result.obligs, uwmSymS1iPost1.res, Oblig.all])
          set p2 := uwmSymS1iPost1.res.st.toState p1 _ with hp2
          have hp2_regs : ∀ r, p2.getReg r = p1.getReg r := fun r =>
            SymState.regsPreserved (clob := []) (by decide) p1 _ r (by simp)
          have hmemP2 : ∀ a, p2.getMem a = u3.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemS1iPost1, hmemPA]
          have hp1_31 : p1.getReg .x31 = 1#64 := by simp [hp1, uwmSymS1iPostA.res, RegFile.get, E.eval]
          by_cases ha1 : a = 1
          · have hp2pc : p2.pc = baseS1i + BitVec.ofNat 64 (4 * 25) := by
              simp only [hp2, SymState.toState_pc, uwmSymS1iPost1.res, E.eval, CmpOp.eval,
                hregPA .x6 (by decide), hregP0 .x6 (by decide), hu3_6, hh, s1iS1a, List.head?_cons,
                Option.getD_some, ha1, hp1_31, show (BitVec.ofNat 64 1 != 1#64) = false from rfl,
                Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off baseS1i _ _ _ rfl
            have hsubPZ : CodeAt image (baseS1i + BitVec.ofNat 64 (4 * 25)) uwmS1iPostZ := by
              simpa [uwmS1iPostZ] using CodeAt.sub hcodeS1i 25 1 (by decide)
            have hstPZ := symRun_reloc uwmSymS1iPostZ uwmIndepS1iPostZ hsubPZ p2 hp2pc
              (by simp [Result.obligs, uwmSymS1iPostZ.res, Oblig.all])
            set p3 := uwmSymS1iPostZ.res.st.toState p2 _ with hp3
            have hregPZ : RegsPreserved [.x30] p2 p3 := SymState.regsPreserved (by decide) p2 _
            exact ⟨p3, 6, le_rfl,
              Steps.of_eq (hstP0.trans (hstPA.trans (hstP1.trans hstPZ)))
                (by simp [uwmSymS1iPost0.res, uwmSymS1iPostA.res, uwmSymS1iPost1.res, uwmSymS1iPostZ.res])
                (by simp [uwmSymS1iPost0.res, uwmSymS1iPostA.res, uwmSymS1iPost1.res, uwmSymS1iPostZ.res]),
              by simp only [hp3, SymState.toState_pc, uwmSymS1iPostZ.res, E.eval]; exact bv_reloc_off baseS1i _ _ _ rfl,
              by rw [hregPZ .x6 (by decide), hp2_regs, hregPA .x6 (by decide), hregP0 .x6 (by decide), hu3_6, hs1a_eq],
              by rw [hs2, if_pos ha1]; simp [hp3, uwmSymS1iPostZ.res, RegFile.get, E.eval],
              fun r hr => (hregPZ.mono (by decide) r hr).trans ((hp2_regs r).trans (hreg_u3p1 r hr)),
              fun a => by rw [SymState.memEq_of_nil uwmMemS1iPostZ, hmemP2]⟩
          · have hne1 : (BitVec.ofNat 64 a != 1#64) = true := by
              simp only [bne_iff_ne, ne_eq]; intro h; have h1 := congrArg BitVec.toNat h
              rw [bv_ofNat_toNat_of_lt (by omega)] at h1; simp at h1; exact ha1 h1
            exact ⟨p2, 5, by omega,
              Steps.of_eq (hstP0.trans (hstPA.trans hstP1))
                (by simp [uwmSymS1iPost0.res, uwmSymS1iPostA.res, uwmSymS1iPost1.res])
                (by simp [uwmSymS1iPost0.res, uwmSymS1iPostA.res, uwmSymS1iPost1.res]),
              by simp only [hp2, SymState.toState_pc, uwmSymS1iPost1.res, E.eval, CmpOp.eval,
                   hregPA .x6 (by decide), hregP0 .x6 (by decide), hu3_6, hh, s1iS1a, List.head?_cons,
                   Option.getD_some, hp1_31, hne1, ↓reduceIte]; exact bv_reloc_off baseS1i _ _ _ rfl,
              by rw [hp2_regs, hregPA .x6 (by decide), hregP0 .x6 (by decide), hu3_6, hs1a_eq],
              by rw [hp2_regs, hregPA .x30 (by decide), hregP0 .x30 (by decide), hu3_30, hh, hs2, if_neg ha1]; rfl,
              fun r hr => (hp2_regs r).trans (hreg_u3p1 r hr), hmemP2⟩
        | cons b rest =>
          have hs2 : step1Idx2 ly digs = b := by
            unfold step1Idx2; rw [if_pos hC2]; dsimp only
            rw [show (List.range (htL ly)).filter (fun i => wotsNat digs i == htW ly - 2) = a :: b :: rest from hh]
          have hmin2 : s1iFound (a :: b :: rest) = 2 := by unfold s1iFound; simp
          exact ⟨p1, 4, by omega,
            Steps.of_eq (hstP0.trans hstPA) (by simp [uwmSymS1iPost0.res, uwmSymS1iPostA.res])
              (by simp [uwmSymS1iPost0.res, uwmSymS1iPostA.res]),
            by simp only [hp1, SymState.toState_pc, uwmSymS1iPostA.res, E.eval, CmpOp.eval,
                 hregP0 .x29 (by decide), hu3_29, hh, hmin2, show (BitVec.ofNat 64 2 != 1#64) = true from rfl, ↓reduceIte]
               exact bv_reloc_off baseS1i _ _ _ rfl,
            by rw [hregPA .x6 (by decide), hregP0 .x6 (by decide), hu3_6, hs1a_eq],
            by rw [hregPA .x30 (by decide), hregP0 .x30 (by decide), hu3_30, hh, hs2]; rfl,
            hreg_u3p1, hmemPA⟩
  obtain ⟨u4, stP, hstP_le, hstP, hu4pc, hu4_6, hu4_30, hregP, hmemP⟩ := hpost
  -- `[26..28]` `uwmS1iStore`: stores t1 at `+176`, t5 at `+184`, jumps to `base + 4 * 227`
  have hu4_27 : u4.getReg .x27 = ADDR_WOTS_DIGS := by
    rw [hregP .x27 (by decide), hreg_su3 .x27 (by decide), hx27]
  have hsubSt : CodeAt image (baseS1i + BitVec.ofNat 64 (4 * 26)) uwmS1iStore := by
    simpa [uwmS1iStore] using CodeAt.sub hcodeS1i 26 3 (by decide)
  have hstSt := symRun_reloc uwmSymS1iStore uwmIndepS1iStore hsubSt u4 hu4pc
    (by simp [Result.obligs, uwmSymS1iStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu4_27]; decide)
  set t := uwmSymS1iStore.res.st.toState u4 _ with ht
  have hregSt : RegsPreserved [] u4 t := SymState.regsPreserved (by decide) u4 _
  have hmemSt : MemEqOutside [(0x1310, 0x1320)] u4 t := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [ht, SymState.toState_getMem, memEval_eq_of_ne u4 _ a (by
      intro kv hkv; simp only [uwmSymS1iStore.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;> (
        intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hu4_27] at h1
        first | (change a.toNat = 0x1310 at h1; omega) | (change a.toNat = 0x1318 at h1; omega)))]
  have hmemAll : MemEqOutside [(0x1308, 0x1320)] s t := fun a ha => by
    have h0 := ha _ List.mem_cons_self
    rw [hmemSt a (by intro r hr; simp at hr; subst hr; omega), hmemP, hmem_u1u3,
      hmem1 a (by intro r hr; simp at hr; subst hr; omega)]
  refine ⟨t, 2 + kp + 1 + 4 + stL + stP + 3, by rw [hlenEq] at hstL_le; omega,
    Steps.of_eq (hstChk.trans (hstPad.trans (hstJmp.trans (hstI.trans (hstL.trans (hstP.trans hstSt))))))
      (by rw [show uwmSymPadChk.res.steps = 2 from rfl, show uwmSymS1iInit.res.steps = 4 from rfl,
              show uwmSymS1iStore.res.steps = 3 from rfl]; omega)
      (by rw [show uwmSymPadChk.res.cycles = 2 from rfl, show uwmSymS1iInit.res.cycles = 4 from rfl,
              show uwmSymS1iStore.res.cycles = 3 from rfl]; omega),
    by simp only [ht, SymState.toState_pc, uwmSymS1iStore.res, E.eval, hbaseS1i]; exact bv_reloc_off2 base _ _ _ _ (by decide),
    fun c hc => by
      have hL22 := htL_le_22 ly
      rw [hmemSt _ (by intro r hr; simp at hr; subst hr; left
                       rw [BitVec.toNat_add, show ADDR_WOTS_DIGS.toNat = 0x1260 from rfl,
                         bv_ofNat_toNat_of_lt (by omega)]; omega),
          hmemP, hmem_u1u3]
      exact hdigs1 c hc,
    by simp only [ht, SymState.toState_getMem, uwmSymS1iStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
         hu4_6, hu4_27, show ADDR_WOTS_DIGS + 176#64 ≠ ADDR_WOTS_DIGS + 184#64 by decide, ↓reduceIte],
    by simp only [ht, SymState.toState_getMem, uwmSymS1iStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
         hu4_30, hu4_27, ↓reduceIte],
    (hreg_su3.trans hregP (fun _ h => h) (fun _ h => h)).trans (hregSt.mono (by decide)) (fun _ h => h) (fun _ h => h),
    hmemAll⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsBs
