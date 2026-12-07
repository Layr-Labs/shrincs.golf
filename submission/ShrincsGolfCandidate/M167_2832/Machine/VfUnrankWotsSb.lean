import ShrincsGolfCandidate.M167_2832.Machine.Rodata
import ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsBs

/-!
# `M167_2832` WOTS+C MitM Unranking: Polymorphic Linear Split Search (`VfUnrankWotsSb.lean`)

Proves `uwm_sb_loop_spec` (`CODE_unrank_wots_mitm[86..123]`):
scans `s0 = 0..htV ly` over `Dp0InMem s (htDp0Base ly) 11 (htW ly) (htV ly)` for `ly ∈ {2, 3}`
in `≤ 49 * (htV ly - s0) + 44` cycles with zero memory writes, computing
`(s0*, rem*) = mitmFindS0 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) r s0`
and selecting `c0 ∈ {0, 1}`, `rem''`, and `rCnt = dpAtMost (htW ly) (htW ly - 2) (htHalfL1 ly) (1 - c0) (htV ly - s0*)`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsSb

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
open ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsBs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false

private abbrev sliceCode (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len

def uwmSbClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23, .x24, .x28, .x29]

private def uwmSbA0   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 86 8
private def uwmSbA1   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 94 1
private def uwmSbA2   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 95 1
private def uwmSbB0   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 96 9
private def uwmSbB1   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 105 1
private def uwmSbB2   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 106 1
private def uwmSbNext : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 107 10
private def uwmSbHit0 : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 117 2
private def uwmSbHitC : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 121 3
private def uwmSbHit1 : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 119 5

shrincs_block uwmSymSbA0   := symRun {} uwmSbA0   0x1000#64 12
shrincs_block uwmSymSbA1   := symRun {} uwmSbA1   0x1000#64 4
shrincs_block uwmSymSbA2   := symRun {} uwmSbA2   0x1000#64 4
shrincs_block uwmSymSbB0   := symRun {} uwmSbB0   0x1000#64 14
shrincs_block uwmSymSbB1   := symRun {} uwmSbB1   0x1000#64 4
shrincs_block uwmSymSbB2   := symRun {} uwmSbB2   0x1000#64 4
shrincs_block uwmSymSbNext := symRun {} uwmSbNext 0x1000#64 14
shrincs_block uwmSymSbHit0 := symRun {} uwmSbHit0 0x1000#64 6
shrincs_block uwmSymSbHitC := symRun {} uwmSbHitC 0x1000#64 6
shrincs_block uwmSymSbHit1 := symRun {} uwmSbHit1 0x1000#64 8

private theorem uwmIndepSbA0   : allPcIndep uwmSbA0   = true := rfl
private theorem uwmIndepSbA1   : allPcIndep uwmSbA1   = true := rfl
private theorem uwmIndepSbA2   : allPcIndep uwmSbA2   = true := rfl
private theorem uwmIndepSbB0   : allPcIndep uwmSbB0   = true := rfl
private theorem uwmIndepSbB1   : allPcIndep uwmSbB1   = true := rfl
private theorem uwmIndepSbB2   : allPcIndep uwmSbB2   = true := rfl
private theorem uwmIndepSbNext : allPcIndep uwmSbNext = true := rfl
private theorem uwmIndepSbHit0 : allPcIndep uwmSbHit0 = true := rfl
private theorem uwmIndepSbHitC : allPcIndep uwmSbHitC = true := rfl
private theorem uwmIndepSbHit1 : allPcIndep uwmSbHit1 = true := rfl

private theorem uwmMemSbA0   : uwmSymSbA0.res.st.mem   = [] := rfl
private theorem uwmMemSbA1   : uwmSymSbA1.res.st.mem   = [] := rfl
private theorem uwmMemSbA2   : uwmSymSbA2.res.st.mem   = [] := rfl
private theorem uwmMemSbB0   : uwmSymSbB0.res.st.mem   = [] := rfl
private theorem uwmMemSbB1   : uwmSymSbB1.res.st.mem   = [] := rfl
private theorem uwmMemSbB2   : uwmSymSbB2.res.st.mem   = [] := rfl
private theorem uwmMemSbNext : uwmSymSbNext.res.st.mem = [] := rfl
private theorem uwmMemSbHit0 : uwmSymSbHit0.res.st.mem = [] := rfl
private theorem uwmMemSbHitC : uwmSymSbHitC.res.st.mem = [] := rfl
private theorem uwmMemSbHit1 : uwmSymSbHit1.res.st.mem = [] := rfl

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

/-- Helper: 3-instruction 128-bit unsigned `<` branch (`bltu hi; bne hi; bltu lo`). -/
private theorem u128_branch3_spec {image : Image} {base : Word}
    {idxB0 idxHit idxFall : Nat} {blk1 blk2 : List (BitVec 32)}
    {res1 res2 : Result}
    (hsym1 : symRun {} blk1 0x1000#64 4 = some res1) (indep1 : allPcIndep blk1 = true) (hmem1 : res1.st.mem = [])
    (hsym2 : symRun {} blk2 0x1000#64 4 = some res2) (indep2 : allPcIndep blk2 = true) (hmem2 : res2.st.mem = [])
    (hcode1 : CodeAt image (base + BitVec.ofNat 64 (4 * (idxB0 + 1))) blk1)
    (hcode2 : CodeAt image (base + BitVec.ofNat 64 (4 * (idxB0 + 2))) blk2)
    (h1pc : ∀ u : MachineState, res1.obligs u ∧
      (res1.st.toState u (E.eval u res1.pc + (base + BitVec.ofNat 64 (4 * (idxB0 + 1)) - 4096#64))).pc =
        base + BitVec.ofNat 64 (4 * (if u.getReg .x12 != u.getReg .x17 then idxFall else idxB0 + 2)) ∧
      (∀ r, (res1.st.toState u (E.eval u res1.pc + (base + BitVec.ofNat 64 (4 * (idxB0 + 1)) - 4096#64))).getReg r = u.getReg r) ∧
      res1.steps = 1 ∧ res1.cycles = 1)
    (h2pc : ∀ u : MachineState, res2.obligs u ∧
      (res2.st.toState u (E.eval u res2.pc + (base + BitVec.ofNat 64 (4 * (idxB0 + 2)) - 4096#64))).pc =
        base + BitVec.ofNat 64 (4 * (if (u.getReg .x11).ult (u.getReg .x16) then idxHit else idxFall)) ∧
      (∀ r, (res2.st.toState u (E.eval u res2.pc + (base + BitVec.ofNat 64 (4 * (idxB0 + 2)) - 4096#64))).getReg r = u.getReg r) ∧
      res2.steps = 1 ∧ res2.cycles = 1)
    {A B : Nat} (hA : A < 2 ^ 128) (hB : B < 2 ^ 128) (u : MachineState)
    (hupc : u.pc = base + BitVec.ofNat 64 (4 * (if (BitVec.ofNat 64 (A / 2 ^ 64)).ult (BitVec.ofNat 64 (B / 2 ^ 64))
      then idxHit else idxB0 + 1)))
    (hx11 : u.getReg .x11 = BitVec.ofNat 64 (A % 2 ^ 64))
    (hx12 : u.getReg .x12 = BitVec.ofNat 64 (A / 2 ^ 64))
    (hx16 : u.getReg .x16 = BitVec.ofNat 64 (B % 2 ^ 64))
    (hx17 : u.getReg .x17 = BitVec.ofNat 64 (B / 2 ^ 64)) :
    ∃ v : MachineState, ∃ sc : Nat, sc ≤ 2 ∧ Steps image u sc sc v ∧
      v.pc = base + BitVec.ofNat 64 (4 * (if A < B then idxHit else idxFall)) ∧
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
    · have hv1pc : v1.pc = base + BitVec.ofNat 64 (4 * (idxB0 + 2)) := by
        simpa only [hx12, hx17, hhiEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] using hpc1
      obtain ⟨hobl2, hpc2, hreg2, hst2Eq, hcyc2Eq⟩ := h2pc v1
      have hst2 := symRun_reloc hsym2 indep2 hcode2 v1 hv1pc hobl2
      set v2 := res2.st.toState v1 _ with hv2
      have hv2_regs : ∀ r, v2.getReg r = u.getReg r := fun r => (hreg2 r).trans (hreg1 r)
      have hv2_mem : ∀ a, v2.getMem a = u.getMem a := fun a => by rw [SymState.memEq_of_nil hmem2, hv1_mem]
      refine ⟨v2, 2, le_rfl, Steps.of_eq (hst1.trans hst2) (by omega) (by omega), ?_, hv2_regs, hv2_mem⟩
      by_cases hloLt : (BitVec.ofNat 64 (A % 2 ^ 64)).ult (BitVec.ofNat 64 (B % 2 ^ 64)) = true
      · have hAB : A < B := hlt.mp (Or.inr ⟨hhiEq, hloLt⟩)
        simpa only [hreg1, hx11, hx16, hloLt, hAB, ↓reduceIte] using hpc2
      · have hloF : (BitVec.ofNat 64 (A % 2 ^ 64)).ult (BitVec.ofNat 64 (B % 2 ^ 64)) = false :=
          Bool.eq_false_iff.mpr hloLt
        have hnotAB : ¬ A < B := fun h => by
          rcases hlt.mpr h with h' | ⟨_, h'⟩
          · exact hhiLt h'
          · exact hloLt h'
        simpa only [hreg1, hx11, hx16, hloF, hnotAB, Bool.false_eq_true, ↓reduceIte] using hpc2
    · have hnotAB : ¬ A < B := fun h => by
        rcases hlt.mpr h with h' | ⟨h', _⟩
        · exact hhiLt h'
        · exact hhiEq h'
      refine ⟨v1, 1, by omega, Steps.of_eq hst1 (by omega) (by omega), ?_, hreg1, hv1_mem⟩
      simpa only [hx12, hx17, bne_iff_ne, if_pos hhiEq, hnotAB, ↓reduceIte] using hpc1

/-- Single iteration of `uwm_sb_loop` (`[86..123]`): either hits (`→ [124]`) or advances to `s0 + 1` (`→ [86]`). -/
private theorem uwm_sb_iter_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm)
    (ly : Nat) (hly : ly = 2 ∨ ly = 3)
    {s0 r : Nat} (hs0 : s0 ≤ htV ly) (hr128 : r < 2 ^ 128)
    (s : MachineState) (hdp : Dp0InMem s (htDp0Base ly) 11 (htW ly) (htV ly))
    (hpc  : s.pc = base + BitVec.ofNat 64 (4 * 86))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (htHalfL0 ly))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 (htHalfL1 ly))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 s0)
    (hx5  : s.getReg .x5  = htDp0Base ly + BitVec.ofNat 64 (8192 * htHalfL0 ly + 512 + 8 * s0))
    (hx6  : s.getReg .x6  = htDp0Base ly + BitVec.ofNat 64 (8192 * (htHalfL0 ly - 1) + 512 + 8 * s0) - BitVec.ofNat 64 (8 * (htW ly - 2)))
    (hx7  : s.getReg .x7  = htDp0Base ly + BitVec.ofNat 64 (8192 * htHalfL1 ly + 512 + 8 * (htV ly - s0)))
    (hx28 : s.getReg .x28 = htDp0Base ly + BitVec.ofNat 64 (8192 * (htHalfL1 ly - 1) + 512 + 8 * (htV ly - s0)) - BitVec.ofNat 64 (8 * (htW ly - 2)))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (r % 2 ^ 64))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64)) :
    let W := htW ly
    let d := htW ly - 2
    let L0 := htHalfL0 ly
    let L1 := htHalfL1 ly
    let V := htV ly
    let cnt0 := mitmCnt0 W d L0 L1 V s0
    let cnt  := mitmCnt  W d L0 L1 V s0
    let hit  := r < cnt
    ∃ t : MachineState, ∃ st cyc : Nat,
      (if hit then st ≤ 26 ∧ cyc ≤ 44 else st ≤ 31 ∧ cyc ≤ 49) ∧
      Steps image s st cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if hit then 124 else 86)) ∧
      (hit →
        let c0 := if r < cnt0 then 0 else 1
        let rem'' := if r < cnt0 then r else r - cnt0
        let rCnt := dpAtMost W d L1 (1 - c0) (V - s0)
        0 < rCnt ∧
        t.getReg .x23 = BitVec.ofNat 64 s0 ∧
        t.getReg .x24 = BitVec.ofNat 64 c0 ∧
        t.getReg .x10 = BitVec.ofNat 64 (rem'' % 2 ^ 64) ∧
        t.getReg .x11 = BitVec.ofNat 64 (rem'' / 2 ^ 64) ∧
        t.getReg .x12 = BitVec.ofNat 64 rCnt) ∧
      (¬ hit → s0 < V →
        t.getReg .x23 = BitVec.ofNat 64 (s0 + 1) ∧
        t.getReg .x5  = htDp0Base ly + BitVec.ofNat 64 (8192 * L0 + 512 + 8 * (s0 + 1)) ∧
        t.getReg .x6  = htDp0Base ly + BitVec.ofNat 64 (8192 * (L0 - 1) + 512 + 8 * (s0 + 1)) - BitVec.ofNat 64 (8 * d) ∧
        t.getReg .x7  = htDp0Base ly + BitVec.ofNat 64 (8192 * L1 + 512 + 8 * (V - (s0 + 1))) ∧
        t.getReg .x28 = htDp0Base ly + BitVec.ofNat 64 (8192 * (L1 - 1) + 512 + 8 * (V - (s0 + 1))) - BitVec.ofNat 64 (8 * d) ∧
        t.getReg .x11 = BitVec.ofNat 64 ((r - cnt) % 2 ^ 64) ∧
        t.getReg .x12 = BitVec.ofNat 64 ((r - cnt) / 2 ^ 64)) ∧
      RegsPreserved uwmSbClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro W d L0 L1 V cnt0 cnt hit
  change s.getReg .x20 = BitVec.ofNat 64 L0 at hx20
  change s.getReg .x21 = BitVec.ofNat 64 L1 at hx21
  change s.getReg .x5  = htDp0Base ly + BitVec.ofNat 64 (8192 * L0 + 512 + 8 * s0) at hx5
  change s.getReg .x6  = htDp0Base ly + BitVec.ofNat 64 (8192 * (L0 - 1) + 512 + 8 * s0) - BitVec.ofNat 64 (8 * d) at hx6
  change s.getReg .x7  = htDp0Base ly + BitVec.ofNat 64 (8192 * L1 + 512 + 8 * (V - s0)) at hx7
  change s.getReg .x28 = htDp0Base ly + BitVec.ofNat 64 (8192 * (L1 - 1) + 512 + 8 * (V - s0)) - BitVec.ofNat 64 (8 * d) at hx28
  have hW2 : 2 ≤ W := by rcases hly with rfl | rfl <;> decide
  have hW54 : W ≤ 54 := by rcases hly with rfl | rfl <;> decide
  have hd_lt : d < W := by rcases hly with rfl | rfl <;> decide
  have hd64 : d ≤ 64 := by rcases hly with rfl | rfl <;> decide
  have hL0_pos : 1 ≤ L0 := by rcases hly with rfl | rfl <;> decide
  have hL0_le : L0 ≤ 11 := by rcases hly with rfl | rfl <;> decide
  have hL1_pos : 1 ≤ L1 := by rcases hly with rfl | rfl <;> decide
  have hL1_le : L1 ≤ 11 := by rcases hly with rfl | rfl <;> decide
  have hV_le : V ≤ 471 := by rcases hly with rfl | rfl <;> decide
  have htbl_le : (htDp0Base ly).toNat ≤ 0x28000 := by
    rcases hly with rfl | rfl <;> (simp only [htDp0Base]; decide)
  have htbl_8 : (htDp0Base ly).toNat % 8 = 0 := by
    rcases hly with rfl | rfl <;> (simp only [htDp0Base]; decide)
  have hdp_toNat : ∀ k' sv' d', k' ≤ 11 → sv' ≤ V → d' ≤ d →
      (htDp0Base ly + BitVec.ofNat 64 (8192 * k' + 512 + 8 * sv') - BitVec.ofNat 64 (8 * d')).toNat =
        (htDp0Base ly).toNat + (8192 * k' + 512 + 8 * sv' - 8 * d') := fun k' sv' d' hk' hsv' hd' => by
    rw [add_sub_assoc, bv_ofNat_sub (by omega) (by omega), BitVec.toNat_add,
      bv_ofNat_toNat_of_lt (by omega)]; omega
  have hsub8 : ∀ n, 8 ≤ n → n < 2 ^ 64 →
      BitVec.ofNat 64 n + (18446744073709551608#64 : Word) = BitVec.ofNat 64 (n - 8) := fun n h1 h2 => by
    rw [show (18446744073709551608#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 8) from rfl,
      bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt h2]; omega), bv_ofNat_toNat_of_lt h2]
  have hdp_l0 : s.getMem (htDp0Base ly + BitVec.ofNat 64 (8192 * L0 + 512 + 8 * s0)) =
      BitVec.ofNat 64 (dpCnt W d L0 0 s0) :=
    (hdp L0 hL0_le).2 s0 (by omega)
  have hdp_r0 : s.getMem (htDp0Base ly + BitVec.ofNat 64 (8192 * L1 + 512 + 8 * (V - s0))) =
      BitVec.ofNat 64 (dpCnt W d L1 0 (V - s0)) :=
    (hdp L1 hL1_le).2 (V - s0) (by omega)
  have hdp_r1 : s.getMem (htDp0Base ly + BitVec.ofNat 64 (8192 * (L1 - 1) + 512 + 8 * (V - s0)) - BitVec.ofNat 64 (8 * d)) =
      if d ≤ V - s0 then BitVec.ofNat 64 (dpCnt W d (L1 - 1) 0 (V - s0 - d)) else 0#64 :=
    Dp0InMem.getMem_sub hdp (k := L1 - 1) (sv := V - s0) (d := d) (by omega) hd64 (by omega)
  have hdp_l1 : s.getMem (htDp0Base ly + BitVec.ofNat 64 (8192 * (L0 - 1) + 512 + 8 * s0) - BitVec.ofNat 64 (8 * d)) =
      if d ≤ s0 then BitVec.ofNat 64 (dpCnt W d (L0 - 1) 0 (s0 - d)) else 0#64 :=
    Dp0InMem.getMem_sub hdp (k := L0 - 1) (sv := s0) (d := d) (by omega) hd64 (by omega)
  have hr1_mul : (if d ≤ V - s0 then BitVec.ofNat 64 (dpCnt W d (L1 - 1) 0 (V - s0 - d)) else 0#64) * BitVec.ofNat 64 L1 =
      BitVec.ofNat 64 (dpCnt W d L1 1 (V - s0)) := by
    rw [dpCnt_one_eq_mul_zero W d hd_lt L1 (V - s0) hL1_pos]
    split_ifs with h
    · rw [bv_ofNat_mul, Nat.mul_comm]
    · simp
  have hl1_mul : (if d ≤ s0 then BitVec.ofNat 64 (dpCnt W d (L0 - 1) 0 (s0 - d)) else 0#64) * BitVec.ofNat 64 L0 =
      BitVec.ofNat 64 (dpCnt W d L0 1 s0) := by
    rw [dpCnt_one_eq_mul_zero W d hd_lt L0 s0 hL0_pos]
    split_ifs with h
    · rw [bv_ofNat_mul, Nat.mul_comm]
    · simp
  have hrAtMost : BitVec.ofNat 64 (dpCnt W d L1 0 (V - s0)) + BitVec.ofNat 64 (dpCnt W d L1 1 (V - s0)) =
      BitVec.ofNat 64 (dpAtMost W d L1 1 (V - s0)) := by
    rw [bv_ofNat_add]; unfold dpAtMost; simp only [Nat.one_ne_zero, ↓reduceIte]
  have hmul0 : BitVec.ofNat 64 (dpCnt W d L0 0 s0) * BitVec.ofNat 64 (dpAtMost W d L1 1 (V - s0)) =
      BitVec.ofNat 64 (cnt0 % 2 ^ 64) ∧
      rv64_mulhu (BitVec.ofNat 64 (dpCnt W d L0 0 s0)) (BitVec.ofNat 64 (dpAtMost W d L1 1 (V - s0))) =
      BitVec.ofNat 64 (cnt0 / 2 ^ 64) ∧ cnt0 < 2 ^ 128 := by
    simpa only [show dpCnt W (W - 2) L0 0 s0 * dpAtMost W (W - 2) L1 1 (V - s0) = cnt0 from rfl] using
      u128_mul_parts
        (lt_trans (dpCnt_zero_lt_2p63 W L0 s0 hW2 hW54 hL0_le) (by decide))
        (lt_trans (dpAtMost_lt_2p63 W L1 1 (V - s0) hW2 hW54 hL1_le) (by decide))
  -- `[86..93]` uwmSbA0
  have hsubA0 : CodeAt image (base + BitVec.ofNat 64 (4 * 86)) uwmSbA0 := by
    simpa [uwmSbA0] using CodeAt.sub hcode 86 8 (by decide)
  have hoblA0 : uwmSymSbA0.res.obligs s := by
    simp only [Result.obligs, uwmSymSbA0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hx5, hx7, hx28, BitVec.add_zero, and_true]
    exact ⟨accessValid_of_nat _ 8 (by rw [hdp_toNat (L1 - 1) (V - s0) d (by omega) (by omega) le_rfl]; unfold MEMORY_BYTES; omega)
        (by rw [hdp_toNat (L1 - 1) (V - s0) d (by omega) (by omega) le_rfl]; omega),
      accessValid_of_nat _ 8 (by have h := hdp_toNat L1 (V - s0) 0 hL1_le (by omega) (Nat.zero_le _)
                                 simp only [Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at h
                                 rw [h]; unfold MEMORY_BYTES; omega)
        (by have h := hdp_toNat L1 (V - s0) 0 hL1_le (by omega) (Nat.zero_le _)
            simp only [Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at h; rw [h]; omega),
      accessValid_of_nat _ 8 (by have h := hdp_toNat L0 s0 0 hL0_le (by omega) (Nat.zero_le _)
                                 simp only [Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at h
                                 rw [h]; unfold MEMORY_BYTES; omega)
        (by have h := hdp_toNat L0 s0 0 hL0_le (by omega) (Nat.zero_le _)
            simp only [Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at h; rw [h]; omega)⟩
  have hstA0 := symRun_reloc uwmSymSbA0 uwmIndepSbA0 hsubA0 s hpc hoblA0
  set u1 := uwmSymSbA0.res.st.toState s _ with hu1
  have hregA0 : RegsPreserved [.x13, .x14, .x15, .x16, .x17] s u1 := SymState.regsPreserved (by decide) s _
  have hmemA0 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemSbA0 s _
  have hu1_14 : u1.getReg .x14 = BitVec.ofNat 64 (dpCnt W d L1 0 (V - s0)) := by
    simp only [hu1, SymState.toState_getReg, uwmSymSbA0.res, RegFile.get, E.eval, BinOp.eval, hx7, BitVec.add_zero, hdp_r0]
  have hu1_15 : u1.getReg .x15 = BitVec.ofNat 64 (dpAtMost W d L1 1 (V - s0)) := by
    simp only [hu1, SymState.toState_getReg, uwmSymSbA0.res, RegFile.get, E.eval, BinOp.eval,
      hx7, hx21, hx28, BitVec.add_zero, hdp_r0, hdp_r1, hr1_mul, hrAtMost]
  have hu1_16 : u1.getReg .x16 = BitVec.ofNat 64 (cnt0 % 2 ^ 64) := by
    simp only [hu1, SymState.toState_getReg, uwmSymSbA0.res, RegFile.get, E.eval, BinOp.eval,
      hx5, hx7, hx21, hx28, BitVec.add_zero, hdp_l0, hdp_r0, hdp_r1, hr1_mul, hrAtMost, hmul0.1]
  have hu1_17 : u1.getReg .x17 = BitVec.ofNat 64 (cnt0 / 2 ^ 64) := by
    simp only [hu1, SymState.toState_getReg, uwmSymSbA0.res, RegFile.get, E.eval, BinOp.eval,
      hx5, hx7, hx21, hx28, BitVec.add_zero, hdp_l0, hdp_r0, hdp_r1, hr1_mul, hrAtMost, hmul0.2.1]
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 *
      (if (BitVec.ofNat 64 (r / 2 ^ 64)).ult (BitVec.ofNat 64 (cnt0 / 2 ^ 64)) then 117 else 94)) := by
    simp only [hu1, SymState.toState_pc, uwmSymSbA0.res, E.eval, BinOp.eval, CmpOp.eval,
      hx5, hx7, hx12, hx21, hx28, BitVec.add_zero, hdp_l0, hdp_r0, hdp_r1, hr1_mul, hrAtMost, hmul0.2.1]
    split_ifs <;> exact bv_reloc_off base _ _ _ rfl
  obtain ⟨u2, scA, hscA, hstCA, hu2pc, hu2_regs, hu2_mem⟩ :=
    u128_branch3_spec (base := base) (idxB0 := 93) (idxHit := 117) (idxFall := 96)
      uwmSymSbA1 uwmIndepSbA1 uwmMemSbA1 uwmSymSbA2 uwmIndepSbA2 uwmMemSbA2
      (by simpa [uwmSbA1] using CodeAt.sub hcode 94 1 (by decide))
      (by simpa [uwmSbA2] using CodeAt.sub hcode 95 1 (by decide))
      (fun u => ⟨by simp [Result.obligs, uwmSymSbA1.res, Oblig.all],
        by simp only [SymState.toState_pc, uwmSymSbA1.res, E.eval, CmpOp.eval]
           by_cases hc : (u.getReg .x12 != u.getReg .x17) = true <;>
             simp only [hc, ↓reduceIte] <;> exact bv_reloc_off base _ _ _ rfl,
        fun r => SymState.regsPreserved (clob := []) (by decide) u _ r (by simp), rfl, rfl⟩)
      (fun u => ⟨by simp [Result.obligs, uwmSymSbA2.res, Oblig.all],
        by simp only [SymState.toState_pc, uwmSymSbA2.res, E.eval, CmpOp.eval]
           by_cases hc : ((u.getReg .x11).ult (u.getReg .x16)) = true <;>
             simp only [hc, ↓reduceIte] <;> exact bv_reloc_off base _ _ _ rfl,
        fun r => SymState.regsPreserved (clob := []) (by decide) u _ r (by simp), rfl, rfl⟩)
      hr128 hmul0.2.2 u1 hu1pc (by rw [hregA0 .x11 (by decide), hx11]) (by rw [hregA0 .x12 (by decide), hx12]) hu1_16 hu1_17
  have hreg_s2 : RegsPreserved uwmSbClob s u2 := fun r hr => (hu2_regs r).trans (hregA0.mono (by decide) r hr)
  by_cases hlt0 : r < cnt0
  · have hhit : hit := by dsimp only [hit, cnt, cnt0]; unfold mitmCnt; omega
    rw [if_pos hlt0] at hu2pc
    have hsubH0 : CodeAt image (base + BitVec.ofNat 64 (4 * 117)) uwmSbHit0 := by
      simpa [uwmSbHit0] using CodeAt.sub hcode 117 2 (by decide)
    have hstH0 := symRun_reloc uwmSymSbHit0 uwmIndepSbHit0 hsubH0 u2 hu2pc
      (by simp [Result.obligs, uwmSymSbHit0.res, Oblig.all])
    set u2h := uwmSymSbHit0.res.st.toState u2 _ with hu2h
    have hu2hpc : u2h.pc = base + BitVec.ofNat 64 (4 * 121) := by
      simp only [hu2h, SymState.toState_pc, uwmSymSbHit0.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregH0 : RegsPreserved [.x24] u2 u2h := SymState.regsPreserved (by decide) u2 _
    have hsubHC : CodeAt image (base + BitVec.ofNat 64 (4 * 121)) uwmSbHitC := by
      simpa [uwmSbHitC] using CodeAt.sub hcode 121 3 (by decide)
    have hstHC := symRun_reloc uwmSymSbHitC uwmIndepSbHitC hsubHC u2h hu2hpc
      (by simp [Result.obligs, uwmSymSbHitC.res, Oblig.all])
    set t := uwmSymSbHitC.res.st.toState u2h _ with ht
    have hregHC : RegsPreserved [.x10, .x11, .x12] u2h t := SymState.regsPreserved (by decide) u2h _
    have hrPos : 0 < dpAtMost W d L1 1 (V - s0) := by
      by_contra h0; push Not at h0
      have h1 : dpAtMost W d L1 1 (V - s0) = 0 := by omega
      have : cnt0 = 0 := by unfold cnt0 mitmCnt0; rw [h1, mul_zero]
      omega
    refine ⟨t, 8 + scA + 5, 17 + scA + 5, by simp only [hhit, ↓reduceIte]; omega,
      Steps.of_eq (hstA0.trans (hstCA.trans (hstH0.trans hstHC)))
        (by simp [uwmSymSbA0.res, uwmSymSbHit0.res, uwmSymSbHitC.res]; omega)
        (by simp [uwmSymSbA0.res, uwmSymSbHit0.res, uwmSymSbHitC.res]; omega),
      by simp only [hhit, ↓reduceIte, ht, SymState.toState_pc, uwmSymSbHitC.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
      fun _ => ⟨by simp only [hlt0, ↓reduceIte, Nat.sub_zero]; exact hrPos,
        by rw [hregHC .x23 (by decide), hregH0 .x23 (by decide), hu2_regs, hregA0 .x23 (by decide), hx23],
        by rw [if_pos hlt0, hregHC .x24 (by decide)]
           simp only [hu2h, SymState.toState_getReg, uwmSymSbHit0.res, RegFile.get, E.eval],
        by simp only [hlt0, ↓reduceIte, ht, SymState.toState_getReg, uwmSymSbHitC.res, RegFile.get, E.eval,
             BinOp.eval, hregH0 .x11 (by decide), hu2_regs, hregA0 .x11 (by decide), hx11, BitVec.add_zero],
        by simp only [hlt0, ↓reduceIte, ht, SymState.toState_getReg, uwmSymSbHitC.res, RegFile.get, E.eval,
             BinOp.eval, hregH0 .x12 (by decide), hu2_regs, hregA0 .x12 (by decide), hx12, BitVec.add_zero],
        by simp only [hlt0, ↓reduceIte, Nat.sub_zero, ht, SymState.toState_getReg, uwmSymSbHitC.res, RegFile.get,
             E.eval, BinOp.eval, hregH0 .x15 (by decide), hu2_regs, hu1_15, BitVec.add_zero]⟩,
      fun h => absurd hhit h,
      (hreg_s2.trans (hregH0.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregHC.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [SymState.memEq_of_nil uwmMemSbHitC, SymState.memEq_of_nil uwmMemSbHit0, hu2_mem, hmemA0]⟩
  · rw [if_neg hlt0] at hu2pc
    set r1 := r - cnt0
    have hsub0 := u128_sub_eq (A := r) (B := cnt0) (by omega) hr128
    have hmul1 : BitVec.ofNat 64 (dpCnt W d L0 1 s0) * BitVec.ofNat 64 (dpCnt W d L1 0 (V - s0)) =
        BitVec.ofNat 64 (mitmCnt1 W d L0 L1 V s0 % 2 ^ 64) ∧
        rv64_mulhu (BitVec.ofNat 64 (dpCnt W d L0 1 s0)) (BitVec.ofNat 64 (dpCnt W d L1 0 (V - s0))) =
        BitVec.ofNat 64 (mitmCnt1 W d L0 L1 V s0 / 2 ^ 64) ∧ mitmCnt1 W d L0 L1 V s0 < 2 ^ 128 := by
      simpa only [show dpCnt W (W - 2) L0 1 s0 * dpCnt W (W - 2) L1 0 (V - s0) = mitmCnt1 W d L0 L1 V s0 from rfl] using
        u128_mul_parts
          (lt_trans (dpCnt_one_lt_2p63 W L0 s0 hW2 hW54 hL0_le) (by decide))
          (lt_trans (dpCnt_zero_lt_2p63 W L1 (V - s0) hW2 hW54 hL1_le) (by decide))
    have hsubB0 : CodeAt image (base + BitVec.ofNat 64 (4 * 96)) uwmSbB0 := by
      simpa [uwmSbB0] using CodeAt.sub hcode 96 9 (by decide)
    have hoblB0 : uwmSymSbB0.res.obligs u2 := by
      simp only [Result.obligs, uwmSymSbB0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu2_regs, hregA0 .x6 (by decide), hx6, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [hdp_toNat (L0 - 1) s0 d (by omega) (by omega) le_rfl]; unfold MEMORY_BYTES; omega)
        (by rw [hdp_toNat (L0 - 1) s0 d (by omega) (by omega) le_rfl]; omega)
    have hstB0 := symRun_reloc uwmSymSbB0 uwmIndepSbB0 hsubB0 u2 hu2pc hoblB0
    set u3 := uwmSymSbB0.res.st.toState u2 _ with hu3
    have hregB0 : RegsPreserved [.x11, .x12, .x13, .x16, .x17, .x29] u2 u3 := SymState.regsPreserved (by decide) u2 _
    have hmemB0 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemSbB0, hu2_mem, hmemA0]
    have hu3_11 : u3.getReg .x11 = BitVec.ofNat 64 (r1 % 2 ^ 64) := by
      simp only [hu3, SymState.toState_getReg, uwmSymSbB0.res, RegFile.get, E.eval, BinOp.eval,
        hu2_regs, hregA0 .x11 (by decide), hx11, hu1_16]; exact hsub0.1
    have hu3_12 : u3.getReg .x12 = BitVec.ofNat 64 (r1 / 2 ^ 64) := by
      simp only [hu3, SymState.toState_getReg, uwmSymSbB0.res, RegFile.get, E.eval, BinOp.eval,
        hu2_regs, hregA0 .x11 (by decide), hregA0 .x12 (by decide), hx11, hx12, hu1_16, hu1_17]; exact hsub0.2
    have hu3_16 : u3.getReg .x16 = BitVec.ofNat 64 (mitmCnt1 W d L0 L1 V s0 % 2 ^ 64) := by
      simp only [hu3, SymState.toState_getReg, uwmSymSbB0.res, RegFile.get, E.eval, BinOp.eval,
        hu2_regs, hregA0 .x6 (by decide), hregA0 .x20 (by decide), hx6, hx20, hu1_14,
        BitVec.add_zero, hu2_mem, hmemA0, hdp_l1, hl1_mul, hmul1.1]
    have hu3_17 : u3.getReg .x17 = BitVec.ofNat 64 (mitmCnt1 W d L0 L1 V s0 / 2 ^ 64) := by
      simp only [hu3, SymState.toState_getReg, uwmSymSbB0.res, RegFile.get, E.eval, BinOp.eval,
        hu2_regs, hregA0 .x6 (by decide), hregA0 .x20 (by decide), hx6, hx20, hu1_14,
        BitVec.add_zero, hu2_mem, hmemA0, hdp_l1, hl1_mul, hmul1.2.1]
    have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 *
        (if (BitVec.ofNat 64 (r1 / 2 ^ 64)).ult (BitVec.ofNat 64 (mitmCnt1 W d L0 L1 V s0 / 2 ^ 64))
         then 119 else 105)) := by
      simp only [hu3, SymState.toState_pc, uwmSymSbB0.res, E.eval, BinOp.eval, CmpOp.eval,
        hu2_regs, hregA0 .x6 (by decide), hregA0 .x11 (by decide), hregA0 .x12 (by decide), hregA0 .x20 (by decide),
        hx6, hx11, hx12, hx20, hu1_14, hu1_16, hu1_17, BitVec.add_zero, hu2_mem, hmemA0, hdp_l1, hl1_mul,
        hsub0.2, hmul1.2.1]
      split_ifs <;> exact bv_reloc_off base _ _ _ rfl
    obtain ⟨u4, scB, hscB, hstCB, hu4pc, hu4_regs, hu4_mem⟩ :=
      u128_branch3_spec (base := base) (idxB0 := 104) (idxHit := 119) (idxFall := 107)
        uwmSymSbB1 uwmIndepSbB1 uwmMemSbB1 uwmSymSbB2 uwmIndepSbB2 uwmMemSbB2
        (by simpa [uwmSbB1] using CodeAt.sub hcode 105 1 (by decide))
        (by simpa [uwmSbB2] using CodeAt.sub hcode 106 1 (by decide))
        (fun u => ⟨by simp [Result.obligs, uwmSymSbB1.res, Oblig.all],
          by simp only [SymState.toState_pc, uwmSymSbB1.res, E.eval, CmpOp.eval]
             by_cases hc : (u.getReg .x12 != u.getReg .x17) = true <;>
               simp only [hc, ↓reduceIte] <;> exact bv_reloc_off base _ _ _ rfl,
          fun r => SymState.regsPreserved (clob := []) (by decide) u _ r (by simp), rfl, rfl⟩)
        (fun u => ⟨by simp [Result.obligs, uwmSymSbB2.res, Oblig.all],
          by simp only [SymState.toState_pc, uwmSymSbB2.res, E.eval, CmpOp.eval]
             by_cases hc : ((u.getReg .x11).ult (u.getReg .x16)) = true <;>
               simp only [hc, ↓reduceIte] <;> exact bv_reloc_off base _ _ _ rfl,
          fun r => SymState.regsPreserved (clob := []) (by decide) u _ r (by simp), rfl, rfl⟩)
        (by omega) hmul1.2.2 u3 hu3pc hu3_11 hu3_12 hu3_16 hu3_17
    have hreg_s4 : RegsPreserved uwmSbClob s u4 := fun r hr =>
      (hu4_regs r).trans ((hregB0.mono (by decide) r hr).trans (hreg_s2 r hr))
    by_cases hlt1 : r1 < mitmCnt1 W d L0 L1 V s0
    · have hhit : hit := by dsimp only [hit, cnt, cnt0]; unfold mitmCnt; omega
      rw [if_pos hlt1] at hu4pc
      have hsubH1 : CodeAt image (base + BitVec.ofNat 64 (4 * 119)) uwmSbHit1 := by
        simpa [uwmSbHit1] using CodeAt.sub hcode 119 5 (by decide)
      have hstH1 := symRun_reloc uwmSymSbHit1 uwmIndepSbHit1 hsubH1 u4 hu4pc
        (by simp [Result.obligs, uwmSymSbHit1.res, Oblig.all])
      set t := uwmSymSbHit1.res.st.toState u4 _ with ht
      have hregH1 : RegsPreserved [.x10, .x11, .x12, .x15, .x24] u4 t := SymState.regsPreserved (by decide) u4 _
      have hrPos : 0 < dpAtMost W d L1 0 (V - s0) := by
        by_contra h0; push Not at h0
        have h1 : dpAtMost W d L1 0 (V - s0) = 0 := by omega
        have : mitmCnt1 W d L0 L1 V s0 = 0 := by unfold mitmCnt1; rw [h1, mul_zero]
        omega
      refine ⟨t, 8 + scA + 9 + scB + 5, 17 + scA + 18 + scB + 5, by simp only [hhit, ↓reduceIte]; omega,
        Steps.of_eq (hstA0.trans (hstCA.trans (hstB0.trans (hstCB.trans hstH1))))
          (by simp [uwmSymSbA0.res, uwmSymSbB0.res, uwmSymSbHit1.res]; omega)
          (by simp [uwmSymSbA0.res, uwmSymSbB0.res, uwmSymSbHit1.res]; omega),
        by simp only [hhit, ↓reduceIte, ht, SymState.toState_pc, uwmSymSbHit1.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        fun _ => ⟨by simp only [hlt0, ↓reduceIte, Nat.sub_self]; exact hrPos,
          by rw [hregH1 .x23 (by decide), hu4_regs, hregB0 .x23 (by decide), hu2_regs, hregA0 .x23 (by decide), hx23],
          by simp only [hlt0, ↓reduceIte, ht, SymState.toState_getReg, uwmSymSbHit1.res, RegFile.get, E.eval],
          by simp only [hlt0, ↓reduceIte, ht, SymState.toState_getReg, uwmSymSbHit1.res, RegFile.get, E.eval,
               BinOp.eval, hu4_regs, hu3_11, BitVec.add_zero],
          by simp only [hlt0, ↓reduceIte, ht, SymState.toState_getReg, uwmSymSbHit1.res, RegFile.get, E.eval,
               BinOp.eval, hu4_regs, hu3_12, BitVec.add_zero],
          by simp only [hlt0, ↓reduceIte, Nat.sub_self, ht, SymState.toState_getReg, uwmSymSbHit1.res, RegFile.get,
               E.eval, BinOp.eval, hu4_regs, hregB0 .x14 (by decide), hu2_regs, hu1_14, BitVec.add_zero]; unfold dpAtMost; rfl⟩,
        fun h => absurd hhit h,
        hreg_s4.trans (hregH1.mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil uwmMemSbHit1, hu4_mem, hmemB0]⟩
    · have hnhit : ¬ hit := by dsimp only [hit, cnt, cnt0]; unfold mitmCnt; omega
      rw [if_neg hlt1] at hu4pc
      have hr2_eq : r1 - mitmCnt1 W d L0 L1 V s0 = r - cnt := by dsimp only [r1, cnt, cnt0]; unfold mitmCnt; omega
      have hsub1 := u128_sub_eq (A := r1) (B := mitmCnt1 W d L0 L1 V s0) (by omega) (by omega)
      rw [hr2_eq] at hsub1
      have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 107)) uwmSbNext := by
        simpa [uwmSbNext] using CodeAt.sub hcode 107 10 (by decide)
      have hstN := symRun_reloc uwmSymSbNext uwmIndepSbNext hsubN u4 hu4pc
        (by simp [Result.obligs, uwmSymSbNext.res, Oblig.all])
      set t := uwmSymSbNext.res.st.toState u4 _ with ht
      have hregN : RegsPreserved [.x5, .x6, .x7, .x11, .x12, .x23, .x28, .x29] u4 t :=
        SymState.regsPreserved (by decide) u4 _
      refine ⟨t, 8 + scA + 9 + scB + 10, 17 + scA + 18 + scB + 10, by simp only [hnhit, ↓reduceIte]; omega,
        Steps.of_eq (hstA0.trans (hstCA.trans (hstB0.trans (hstCB.trans hstN))))
          (by simp [uwmSymSbA0.res, uwmSymSbB0.res, uwmSymSbNext.res]; omega)
          (by simp [uwmSymSbA0.res, uwmSymSbB0.res, uwmSymSbNext.res]; omega),
        by simp only [hnhit, ↓reduceIte, ht, SymState.toState_pc, uwmSymSbNext.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        fun h => absurd h hnhit,
        fun _ hs0Lt => ⟨
          by simp only [ht, SymState.toState_getReg, uwmSymSbNext.res, RegFile.get, E.eval, BinOp.eval,
               hu4_regs, hregB0 .x23 (by decide), hu2_regs, hregA0 .x23 (by decide), hx23,
               show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
          by simp only [ht, SymState.toState_getReg, uwmSymSbNext.res, RegFile.get, E.eval, BinOp.eval,
               hu4_regs, hregB0 .x5 (by decide), hu2_regs, hregA0 .x5 (by decide), hx5]
             rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add,
               show 8192 * L0 + 512 + 8 * s0 + 8 = 8192 * L0 + 512 + 8 * (s0 + 1) by omega],
          by simp only [ht, SymState.toState_getReg, uwmSymSbNext.res, RegFile.get, E.eval, BinOp.eval,
               hu4_regs, hregB0 .x6 (by decide), hu2_regs, hregA0 .x6 (by decide), hx6]
             rw [BitVec.sub_add_comm, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc,
               bv_ofNat_add, show 8192 * (L0 - 1) + 512 + 8 * s0 + 8 = 8192 * (L0 - 1) + 512 + 8 * (s0 + 1) by omega],
          by simp only [ht, SymState.toState_getReg, uwmSymSbNext.res, RegFile.get, E.eval, BinOp.eval,
               hu4_regs, hregB0 .x7 (by decide), hu2_regs, hregA0 .x7 (by decide), hx7]
             rw [BitVec.add_assoc, hsub8 _ (by omega) (by omega),
               show 8192 * L1 + 512 + 8 * (V - s0) - 8 = 8192 * L1 + 512 + 8 * (V - (s0 + 1)) by omega],
          by simp only [ht, SymState.toState_getReg, uwmSymSbNext.res, RegFile.get, E.eval, BinOp.eval,
               hu4_regs, hregB0 .x28 (by decide), hu2_regs, hregA0 .x28 (by decide), hx28]
             rw [BitVec.sub_add_comm, BitVec.add_assoc, hsub8 _ (by omega) (by omega),
               show 8192 * (L1 - 1) + 512 + 8 * (V - s0) - 8 = 8192 * (L1 - 1) + 512 + 8 * (V - (s0 + 1)) by omega],
          by simp only [ht, SymState.toState_getReg, uwmSymSbNext.res, RegFile.get, E.eval, BinOp.eval,
               hu4_regs, hu3_11, hu3_16]; exact hsub1.1,
          by simp only [ht, SymState.toState_getReg, uwmSymSbNext.res, RegFile.get, E.eval, BinOp.eval,
               hu4_regs, hu3_11, hu3_12, hu3_16, hu3_17]; exact hsub1.2⟩,
        hreg_s4.trans (hregN.mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil uwmMemSbNext, hu4_mem, hmemB0]⟩

/-- Polymorphic linear scan `uwm_sb_loop` (`[86..123]`): matches `mitmFindS0` for `ly ∈ {2, 3}`. -/
theorem uwm_sb_loop_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm)
    (ly : Nat) (hly : ly = 2 ∨ ly = 3) :
    ∀ (rem s0 r : Nat) (_hs0 : s0 + rem = htV ly)
      (_hr : mitmPref (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) s0 + r < N_HTX ly) (s : MachineState),
      Dp0InMem s (htDp0Base ly) 11 (htW ly) (htV ly) →
      s.pc = base + BitVec.ofNat 64 (4 * 86) →
      s.getReg .x20 = BitVec.ofNat 64 (htHalfL0 ly) →
      s.getReg .x21 = BitVec.ofNat 64 (htHalfL1 ly) →
      s.getReg .x23 = BitVec.ofNat 64 s0 →
      s.getReg .x5  = htDp0Base ly + BitVec.ofNat 64 (8192 * htHalfL0 ly + 512 + 8 * s0) →
      s.getReg .x6  = htDp0Base ly + BitVec.ofNat 64 (8192 * (htHalfL0 ly - 1) + 512 + 8 * s0) - BitVec.ofNat 64 (8 * (htW ly - 2)) →
      s.getReg .x7  = htDp0Base ly + BitVec.ofNat 64 (8192 * htHalfL1 ly + 512 + 8 * (htV ly - s0)) →
      s.getReg .x28 = htDp0Base ly + BitVec.ofNat 64 (8192 * (htHalfL1 ly - 1) + 512 + 8 * (htV ly - s0)) - BitVec.ofNat 64 (8 * (htW ly - 2)) →
      s.getReg .x11 = BitVec.ofNat 64 (r % 2 ^ 64) →
      s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64) →
      let W := htW ly
      let d := htW ly - 2
      let L0 := htHalfL0 ly
      let L1 := htHalfL1 ly
      let V := htV ly
      let res := mitmFindS0 W d L0 L1 V r s0
      let s0' := res.1
      let rem' := res.2
      let cnt0' := mitmCnt0 W d L0 L1 V s0'
      let c0' := if rem' < cnt0' then 0 else 1
      let rem'' := if rem' < cnt0' then rem' else rem' - cnt0'
      let rCnt' := dpAtMost W d L1 (1 - c0') (V - s0')
      ∃ t : MachineState, ∃ st cyc : Nat,
        st ≤ 31 * rem + 26 ∧ cyc ≤ 49 * rem + 44 ∧
        Steps image s st cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 124) ∧
        s0' ≤ V ∧ rem' < mitmCnt W d L0 L1 V s0' ∧ rem'' < 2 ^ 128 ∧ 0 < rCnt' ∧
        t.getReg .x23 = BitVec.ofNat 64 s0' ∧
        t.getReg .x24 = BitVec.ofNat 64 c0' ∧
        t.getReg .x10 = BitVec.ofNat 64 (rem'' % 2 ^ 64) ∧
        t.getReg .x11 = BitVec.ofNat 64 (rem'' / 2 ^ 64) ∧
        t.getReg .x12 = BitVec.ofNat 64 rCnt' ∧
        RegsPreserved uwmSbClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  have hN_128 : N_HTX ly < 2 ^ 128 := by rcases hly with rfl | rfl <;> (simp only [N_HTX]; decide)
  have htot : mitmPref (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) (htV ly + 1) = N_HTX ly :=
    mitmPref_total ly
  intro rem
  induction rem with
  | zero =>
    intro s0 r hs0 hr s hdp hpc hx20 hx21 hx23 hx5 hx6 hx7 hx28 hx11 hx12
    have hr128 : r < 2 ^ 128 := by omega
    have hhit : r < mitmCnt (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) s0 := by
      have hs0Eq : s0 = htV ly := by omega
      have hsucc : mitmPref (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) (htV ly + 1) =
          mitmPref (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) (htV ly) +
          mitmCnt (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) (htV ly) :=
        mitmPref_succ (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) (htV ly)
      rw [hs0Eq] at hr ⊢; omega
    have hfind : mitmFindS0 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) r s0 = (s0, r) := by
      rw [mitmFindS0, if_pos (by omega), if_pos hhit]
    obtain ⟨t, st, cyc, hbd, hst, htpc, hHitOut, _, hreg, hmem⟩ :=
      uwm_sb_iter_spec hcode ly hly (by omega) hr128 s hdp hpc hx20 hx21 hx23 hx5 hx6 hx7 hx28 hx11 hx12
    rw [if_pos hhit] at hbd htpc
    obtain ⟨hrPos, ht23, ht24, ht10, ht11, ht12⟩ := hHitOut hhit
    exact ⟨t, st, cyc, by omega, by omega, hst, htpc,
      by simp only [hfind]; omega, by simpa only [hfind] using hhit,
      by simp only [hfind]; split_ifs <;> omega,
      by simpa only [hfind] using hrPos,
      by simpa only [hfind] using ht23, by simpa only [hfind] using ht24,
      by simpa only [hfind] using ht10, by simpa only [hfind] using ht11,
      by simpa only [hfind] using ht12, hreg, hmem⟩
  | succ rem ih =>
    intro s0 r hs0 hr s hdp hpc hx20 hx21 hx23 hx5 hx6 hx7 hx28 hx11 hx12
    have hr128 : r < 2 ^ 128 := by omega
    obtain ⟨u, st1, cyc1, hbd1, hst1, hupc, hHitOut, hNextOut, hreg1, hmem1⟩ :=
      uwm_sb_iter_spec hcode ly hly (by omega) hr128 s hdp hpc hx20 hx21 hx23 hx5 hx6 hx7 hx28 hx11 hx12
    by_cases hhit : r < mitmCnt (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) s0
    · rw [if_pos hhit] at hbd1 hupc
      have hfind : mitmFindS0 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) r s0 = (s0, r) := by
        rw [mitmFindS0, if_pos (by omega), if_pos hhit]
      obtain ⟨hrPos, ht23, ht24, ht10, ht11, ht12⟩ := hHitOut hhit
      exact ⟨u, st1, cyc1, by omega, by omega, hst1, hupc,
        by simp only [hfind]; omega, by simpa only [hfind] using hhit,
        by simp only [hfind]; split_ifs <;> omega,
        by simpa only [hfind] using hrPos,
        by simpa only [hfind] using ht23, by simpa only [hfind] using ht24,
        by simpa only [hfind] using ht10, by simpa only [hfind] using ht11,
        by simpa only [hfind] using ht12, hreg1, hmem1⟩
    · rw [if_neg hhit] at hbd1 hupc
      have hfind : mitmFindS0 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) r s0 =
          mitmFindS0 (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly)
            (r - mitmCnt (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) s0) (s0 + 1) := by
        rw [mitmFindS0, if_pos (by omega), if_neg hhit]
      obtain ⟨hu23, hu5, hu6, hu7, hu28, hu11, hu12⟩ := hNextOut hhit (by omega)
      have hdpU : Dp0InMem u (htDp0Base ly) 11 (htW ly) (htV ly) := fun k hk =>
        ⟨fun j hj => by rw [hmem1]; exact (hdp k hk).1 j hj,
         fun sv hsv => by rw [hmem1]; exact (hdp k hk).2 sv hsv⟩
      have hr2 : mitmPref (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) (s0 + 1) +
          (r - mitmCnt (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) s0) < N_HTX ly := by
        rw [mitmPref_succ]; omega
      obtain ⟨t, stT, cycT, hstT_le, hcycT_le, hstT, htpc, hs0', hrem', hrem128, hrPos',
              ht23, ht24, ht10, ht11, ht12, hregT, hmemT⟩ :=
        ih (s0 + 1) (r - mitmCnt (htW ly) (htW ly - 2) (htHalfL0 ly) (htHalfL1 ly) (htV ly) s0) (by omega) hr2 u hdpU hupc
          (by rw [hreg1 .x20 (by decide), hx20]) (by rw [hreg1 .x21 (by decide), hx21])
          hu23 hu5 hu6 hu7 hu28 hu11 hu12
      exact ⟨t, st1 + stT, cyc1 + cycT, by omega, by omega, hst1.trans hstT, htpc,
        by simpa only [hfind] using hs0', by simpa only [hfind] using hrem',
        by simpa only [hfind] using hrem128, by simpa only [hfind] using hrPos',
        by simpa only [hfind] using ht23, by simpa only [hfind] using ht24,
        by simpa only [hfind] using ht10, by simpa only [hfind] using ht11,
        by simpa only [hfind] using ht12,
        hreg1.trans hregT (fun _ h => h) (fun _ h => h),
        fun a => by rw [hmemT, hmem1]⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsSb
