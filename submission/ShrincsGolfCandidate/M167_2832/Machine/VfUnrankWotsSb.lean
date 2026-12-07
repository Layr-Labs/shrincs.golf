import ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsBs

/-!
# `M167_2832` WOTS+C MitM Unranking: Shape-B Linear Split Search (`VfUnrankWotsSb.lean`)

Proves `uwm_sb_loop_spec` (`CODE_unrank_wots_mitm[82..123]`):
scans `s0 = 0..470` over `Dp0InMem s ADDR_DP0_B 11 53 470` in `≤ 51 * (470 - s0) + 45` cycles
with zero memory writes, computing `(s0*, rem*) = mitmFindS0 53 51 10 11 470 r s0` and
selecting `c0 ∈ {0, 1}`, `rem''`, and `rCnt = dpAtMost 53 51 11 (1 - c0) (470 - s0*)`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsSb

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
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

private def uwmSbA0   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 80 9
private def uwmSbA1   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 89 1
private def uwmSbA2   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 90 1
private def uwmSbB0   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 91 10
private def uwmSbB1   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 101 1
private def uwmSbB2   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 102 1
private def uwmSbNext : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 103 10
private def uwmSbHit0 : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 113 5
private def uwmSbHit1 : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 118 4

shrincs_block uwmSymSbA0   := symRun {} uwmSbA0   0x1000#64 12
shrincs_block uwmSymSbA1   := symRun {} uwmSbA1   0x1000#64 4
shrincs_block uwmSymSbA2   := symRun {} uwmSbA2   0x1000#64 4
shrincs_block uwmSymSbB0   := symRun {} uwmSbB0   0x1000#64 14
shrincs_block uwmSymSbB1   := symRun {} uwmSbB1   0x1000#64 4
shrincs_block uwmSymSbB2   := symRun {} uwmSbB2   0x1000#64 4
shrincs_block uwmSymSbNext := symRun {} uwmSbNext 0x1000#64 14
shrincs_block uwmSymSbHit0 := symRun {} uwmSbHit0 0x1000#64 8
shrincs_block uwmSymSbHit1 := symRun {} uwmSbHit1 0x1000#64 6

private theorem uwmIndepSbA0   : allPcIndep uwmSbA0   = true := rfl
private theorem uwmIndepSbA1   : allPcIndep uwmSbA1   = true := rfl
private theorem uwmIndepSbA2   : allPcIndep uwmSbA2   = true := rfl
private theorem uwmIndepSbB0   : allPcIndep uwmSbB0   = true := rfl
private theorem uwmIndepSbB1   : allPcIndep uwmSbB1   = true := rfl
private theorem uwmIndepSbB2   : allPcIndep uwmSbB2   = true := rfl
private theorem uwmIndepSbNext : allPcIndep uwmSbNext = true := rfl
private theorem uwmIndepSbHit0 : allPcIndep uwmSbHit0 = true := rfl
private theorem uwmIndepSbHit1 : allPcIndep uwmSbHit1 = true := rfl

private theorem uwmMemSbA0   : uwmSymSbA0.res.st.mem   = [] := rfl
private theorem uwmMemSbA1   : uwmSymSbA1.res.st.mem   = [] := rfl
private theorem uwmMemSbA2   : uwmSymSbA2.res.st.mem   = [] := rfl
private theorem uwmMemSbB0   : uwmSymSbB0.res.st.mem   = [] := rfl
private theorem uwmMemSbB1   : uwmSymSbB1.res.st.mem   = [] := rfl
private theorem uwmMemSbB2   : uwmSymSbB2.res.st.mem   = [] := rfl
private theorem uwmMemSbNext : uwmSymSbNext.res.st.mem = [] := rfl
private theorem uwmMemSbHit0 : uwmSymSbHit0.res.st.mem = [] := rfl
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

/-- Single iteration of `uwm_sb_loop` (`[82..123]`): either hits (`→ [124]`) or advances to `s0 + 1` (`→ [82]`). -/
private theorem uwm_sb_iter_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm)
    {s0 r : Nat} (hs0 : s0 ≤ 470) (hr128 : r < 2 ^ 128)
    (s : MachineState) (hdp : Dp0InMem s ADDR_DP0_B 11 53 470)
    (hpc  : s.pc = base + BitVec.ofNat 64 (4 * 80))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 s0)
    (hx5  : s.getReg .x5  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0))
    (hx6  : s.getReg .x6  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 51))
    (hx7  : s.getReg .x7  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (470 - s0)))
    (hx28 : s.getReg .x28 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (470 - s0)) - BitVec.ofNat 64 (8 * 51))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (r % 2 ^ 64))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64)) :
    let cnt0 := mitmCnt0 53 51 10 11 470 s0
    let cnt  := mitmCnt  53 51 10 11 470 s0
    let hit  := r < cnt
    ∃ t : MachineState, ∃ st cyc : Nat,
      (if hit then st ≤ 27 ∧ cyc ≤ 45 else st ≤ 33 ∧ cyc ≤ 51) ∧
      Steps image s st cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if hit then 122 else 80)) ∧
      (hit →
        let c0 := if r < cnt0 then 0 else 1
        let rem'' := if r < cnt0 then r else r - cnt0
        let rCnt := dpAtMost 53 51 11 (1 - c0) (470 - s0)
        0 < rCnt ∧
        t.getReg .x23 = BitVec.ofNat 64 s0 ∧
        t.getReg .x24 = BitVec.ofNat 64 c0 ∧
        t.getReg .x10 = BitVec.ofNat 64 (rem'' % 2 ^ 64) ∧
        t.getReg .x11 = BitVec.ofNat 64 (rem'' / 2 ^ 64) ∧
        t.getReg .x12 = BitVec.ofNat 64 rCnt) ∧
      (¬ hit → s0 < 470 →
        t.getReg .x23 = BitVec.ofNat 64 (s0 + 1) ∧
        t.getReg .x5  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (s0 + 1)) ∧
        t.getReg .x6  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * (s0 + 1)) - BitVec.ofNat 64 (8 * 51) ∧
        t.getReg .x7  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (470 - (s0 + 1))) ∧
        t.getReg .x28 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (470 - (s0 + 1))) - BitVec.ofNat 64 (8 * 51) ∧
        t.getReg .x11 = BitVec.ofNat 64 ((r - cnt) % 2 ^ 64) ∧
        t.getReg .x12 = BitVec.ofNat 64 ((r - cnt) / 2 ^ 64)) ∧
      RegsPreserved uwmSbClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro cnt0 cnt hit
  have hdpB_toNat : ∀ k' sv' d', k' ≤ 11 → sv' ≤ 470 → d' ≤ 51 →
      (ADDR_DP0_B + BitVec.ofNat 64 (8192 * k' + 512 + 8 * sv') - BitVec.ofNat 64 (8 * d')).toNat =
        0x28000 + (8192 * k' + 512 + 8 * sv' - 8 * d') := fun k' sv' d' hk' hsv' hd' => by
    rw [add_sub_assoc, bv_ofNat_sub (by omega) (by omega), BitVec.toNat_add,
      show ADDR_DP0_B.toNat = 0x28000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  have hsub8 : ∀ n, 8 ≤ n → n < 2 ^ 64 →
      BitVec.ofNat 64 n + (18446744073709551608#64 : Word) = BitVec.ofNat 64 (n - 8) := fun n h1 h2 => by
    rw [show (18446744073709551608#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 8) from rfl,
      bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt h2]; omega), bv_ofNat_toNat_of_lt h2]
  have hdp_l0 : s.getMem (ADDR_DP0_B + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0)) =
      BitVec.ofNat 64 (dpCnt 53 51 10 0 s0) := by
    simpa only [show 53 - 2 = 51 from rfl] using (hdp 10 (by decide)).2 s0 (by omega)
  have hdp_r0 : s.getMem (ADDR_DP0_B + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (470 - s0))) =
      BitVec.ofNat 64 (dpCnt 53 51 11 0 (470 - s0)) := by
    simpa only [show 53 - 2 = 51 from rfl] using (hdp 11 le_rfl).2 (470 - s0) (by omega)
  have hdp_r1 : s.getMem (ADDR_DP0_B + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (470 - s0)) - BitVec.ofNat 64 (8 * 51)) =
      if 51 ≤ 470 - s0 then BitVec.ofNat 64 (dpCnt 53 51 10 0 (470 - s0 - 51)) else 0#64 := by
    simpa only [show 53 - 2 = 51 from rfl] using
      Dp0InMem.getMem_sub hdp (k := 10) (sv := 470 - s0) (d := 51) (by decide) (by decide) (by omega)
  have hdp_l1 : s.getMem (ADDR_DP0_B + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 51)) =
      if 51 ≤ s0 then BitVec.ofNat 64 (dpCnt 53 51 9 0 (s0 - 51)) else 0#64 := by
    simpa only [show 53 - 2 = 51 from rfl] using
      Dp0InMem.getMem_sub hdp (k := 9) (sv := s0) (d := 51) (by decide) (by decide) (by omega)
  have hr1_mul : (if 51 ≤ 470 - s0 then BitVec.ofNat 64 (dpCnt 53 51 10 0 (470 - s0 - 51)) else 0#64) * 11#64 =
      BitVec.ofNat 64 (dpCnt 53 51 11 1 (470 - s0)) := by
    rw [dpCnt_one_eq_mul_zero 53 51 (by decide) 11 (470 - s0) (by decide), show (11 - 1 : Nat) = 10 from rfl]
    split_ifs with h
    · rw [show (11#64 : Word) = BitVec.ofNat 64 11 from rfl, bv_ofNat_mul, Nat.mul_comm]
    · rfl
  have hl1_mul : (if 51 ≤ s0 then BitVec.ofNat 64 (dpCnt 53 51 9 0 (s0 - 51)) else 0#64) * 10#64 =
      BitVec.ofNat 64 (dpCnt 53 51 10 1 s0) := by
    rw [dpCnt_one_eq_mul_zero 53 51 (by decide) 10 s0 (by decide), show (10 - 1 : Nat) = 9 from rfl]
    split_ifs with h
    · rw [show (10#64 : Word) = BitVec.ofNat 64 10 from rfl, bv_ofNat_mul, Nat.mul_comm]
    · rfl
  have hrAtMost : BitVec.ofNat 64 (dpCnt 53 51 11 0 (470 - s0)) + BitVec.ofNat 64 (dpCnt 53 51 11 1 (470 - s0)) =
      BitVec.ofNat 64 (dpAtMost 53 51 11 1 (470 - s0)) := by
    rw [bv_ofNat_add]; unfold dpAtMost; simp only [Nat.one_ne_zero, ↓reduceIte]
  have hmul0 := u128_mul_parts
    (lt_trans (dpCnt_zero_lt_2p63 53 10 s0 (by decide) (by decide) (by decide)) (by decide))
    (lt_trans (dpAtMost_lt_2p63 53 11 1 (470 - s0) (by decide) (by decide) le_rfl) (by decide))
  have hcnt0_eq : dpCnt 53 51 10 0 s0 * dpAtMost 53 51 11 1 (470 - s0) = cnt0 := rfl
  rw [hcnt0_eq] at hmul0
  -- `[82..90]` uwmSbA0
  have hsubA0 : CodeAt image (base + BitVec.ofNat 64 (4 * 80)) uwmSbA0 := by
    simpa [uwmSbA0] using CodeAt.sub hcode 80 9 (by decide)
  have hoblA0 : uwmSymSbA0.res.obligs s := by
    simp only [Result.obligs, uwmSymSbA0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hx5, hx7, hx28, BitVec.add_zero, and_true]
    exact ⟨accessValid_of_nat _ 8 (by rw [hdpB_toNat 10 (470 - s0) 51 (by decide) (by omega) le_rfl]; unfold MEMORY_BYTES; omega)
        (by rw [hdpB_toNat 10 (470 - s0) 51 (by decide) (by omega) le_rfl]; omega),
      accessValid_of_nat _ 8 (by have h := hdpB_toNat 11 (470 - s0) 0 (by decide) (by omega) (by decide)
                                 simp only [Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at h
                                 rw [h]; unfold MEMORY_BYTES; omega)
        (by have h := hdpB_toNat 11 (470 - s0) 0 (by decide) (by omega) (by decide)
            simp only [Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at h; rw [h]; omega),
      accessValid_of_nat _ 8 (by have h := hdpB_toNat 10 s0 0 (by decide) (by omega) (by decide)
                                 simp only [Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at h
                                 rw [h]; unfold MEMORY_BYTES; omega)
        (by have h := hdpB_toNat 10 s0 0 (by decide) (by omega) (by decide)
            simp only [Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at h; rw [h]; omega)⟩
  have hstA0 := symRun_reloc uwmSymSbA0 uwmIndepSbA0 hsubA0 s hpc hoblA0
  set u1 := uwmSymSbA0.res.st.toState s _ with hu1
  have hregA0 : RegsPreserved [.x13, .x14, .x15, .x16, .x17] s u1 := SymState.regsPreserved (by decide) s _
  have hmemA0 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemSbA0 s _
  have hu1_14 : u1.getReg .x14 = BitVec.ofNat 64 (dpCnt 53 51 11 0 (470 - s0)) := by
    simp only [hu1, SymState.toState_getReg, uwmSymSbA0.res, RegFile.get, E.eval, BinOp.eval, hx7, BitVec.add_zero, hdp_r0]
  have hu1_15 : u1.getReg .x15 = BitVec.ofNat 64 (dpAtMost 53 51 11 1 (470 - s0)) := by
    simp only [hu1, SymState.toState_getReg, uwmSymSbA0.res, RegFile.get, E.eval, BinOp.eval,
      hx7, hx28, BitVec.add_zero, hdp_r0, hdp_r1, hr1_mul, hrAtMost]
  have hu1_16 : u1.getReg .x16 = BitVec.ofNat 64 (cnt0 % 2 ^ 64) := by
    simp only [hu1, SymState.toState_getReg, uwmSymSbA0.res, RegFile.get, E.eval, BinOp.eval,
      hx5, hx7, hx28, BitVec.add_zero, hdp_l0, hdp_r0, hdp_r1, hr1_mul, hrAtMost, hmul0.1]
  have hu1_17 : u1.getReg .x17 = BitVec.ofNat 64 (cnt0 / 2 ^ 64) := by
    simp only [hu1, SymState.toState_getReg, uwmSymSbA0.res, RegFile.get, E.eval, BinOp.eval,
      hx5, hx7, hx28, BitVec.add_zero, hdp_l0, hdp_r0, hdp_r1, hr1_mul, hrAtMost, hmul0.2.1]
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 *
      (if (BitVec.ofNat 64 (r / 2 ^ 64)).ult (BitVec.ofNat 64 (cnt0 / 2 ^ 64)) then 113 else 89)) := by
    simp only [hu1, SymState.toState_pc, uwmSymSbA0.res, E.eval, BinOp.eval, CmpOp.eval,
      hx5, hx7, hx12, hx28, BitVec.add_zero, hdp_l0, hdp_r0, hdp_r1, hr1_mul, hrAtMost, hmul0.2.1]
    split_ifs <;> exact bv_reloc_off base _ _ _ rfl
  obtain ⟨u2, scA, hscA, hstCA, hu2pc, hu2_regs, hu2_mem⟩ :=
    u128_branch3_spec (base := base) (idxB0 := 88) (idxHit := 113) (idxFall := 91)
      uwmSymSbA1 uwmIndepSbA1 uwmMemSbA1 uwmSymSbA2 uwmIndepSbA2 uwmMemSbA2
      (by simpa [uwmSbA1] using CodeAt.sub hcode 89 1 (by decide))
      (by simpa [uwmSbA2] using CodeAt.sub hcode 90 1 (by decide))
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
    have hsubH0 : CodeAt image (base + BitVec.ofNat 64 (4 * 113)) uwmSbHit0 := by
      simpa [uwmSbHit0] using CodeAt.sub hcode 113 5 (by decide)
    have hstH0 := symRun_reloc uwmSymSbHit0 uwmIndepSbHit0 hsubH0 u2 hu2pc
      (by simp [Result.obligs, uwmSymSbHit0.res, Oblig.all])
    set t := uwmSymSbHit0.res.st.toState u2 _ with ht
    have hregH0 : RegsPreserved [.x10, .x11, .x12, .x24] u2 t := SymState.regsPreserved (by decide) u2 _
    have hrPos : 0 < dpAtMost 53 51 11 1 (470 - s0) := by
      by_contra h0; push Not at h0
      have h1 : dpAtMost 53 51 11 1 (470 - s0) = 0 := by omega
      have : cnt0 = 0 := by unfold cnt0 mitmCnt0; rw [h1, mul_zero]
      omega
    refine ⟨t, 9 + scA + 5, 18 + scA + 5, by simp only [hhit, ↓reduceIte]; omega,
      Steps.of_eq (hstA0.trans (hstCA.trans hstH0))
        (by simp [uwmSymSbA0.res, uwmSymSbHit0.res]; omega)
        (by simp [uwmSymSbA0.res, uwmSymSbHit0.res]; omega),
      by simp only [hhit, ↓reduceIte, ht, SymState.toState_pc, uwmSymSbHit0.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
      fun _ => ⟨by simp only [hlt0, ↓reduceIte, Nat.sub_zero]; exact hrPos,
        by rw [hregH0 .x23 (by decide), hu2_regs, hregA0 .x23 (by decide), hx23],
        by simp only [hlt0, ↓reduceIte, ht, SymState.toState_getReg, uwmSymSbHit0.res, RegFile.get, E.eval],
        by simp only [hlt0, ↓reduceIte, ht, SymState.toState_getReg, uwmSymSbHit0.res, RegFile.get, E.eval,
             BinOp.eval, hu2_regs, hregA0 .x11 (by decide), hx11, BitVec.add_zero],
        by simp only [hlt0, ↓reduceIte, ht, SymState.toState_getReg, uwmSymSbHit0.res, RegFile.get, E.eval,
             BinOp.eval, hu2_regs, hregA0 .x12 (by decide), hx12, BitVec.add_zero],
        by simp only [hlt0, ↓reduceIte, Nat.sub_zero, ht, SymState.toState_getReg, uwmSymSbHit0.res, RegFile.get,
             E.eval, BinOp.eval, hu2_regs, hu1_15, BitVec.add_zero]⟩,
      fun h => absurd hhit h,
      hreg_s2.trans (hregH0.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [SymState.memEq_of_nil uwmMemSbHit0, hu2_mem, hmemA0]⟩
  · rw [if_neg hlt0] at hu2pc
    set r1 := r - cnt0
    have hsub0 := u128_sub_eq (A := r) (B := cnt0) (by omega) hr128
    have hmul1 := u128_mul_parts
      (lt_trans (dpCnt_one_lt_2p63 53 10 s0 (by decide) (by decide) (by decide)) (by decide))
      (lt_trans (dpCnt_zero_lt_2p63 53 11 (470 - s0) (by decide) (by decide) le_rfl) (by decide))
    have hcnt1_eq : dpCnt 53 51 10 1 s0 * dpCnt 53 51 11 0 (470 - s0) = mitmCnt1 53 51 10 11 470 s0 := by
      unfold mitmCnt1 dpAtMost; rfl
    rw [hcnt1_eq] at hmul1
    have hsubB0 : CodeAt image (base + BitVec.ofNat 64 (4 * 91)) uwmSbB0 := by
      simpa [uwmSbB0] using CodeAt.sub hcode 91 10 (by decide)
    have hoblB0 : uwmSymSbB0.res.obligs u2 := by
      simp only [Result.obligs, uwmSymSbB0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu2_regs, hregA0 .x6 (by decide), hx6, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [hdpB_toNat 9 s0 51 (by decide) (by omega) le_rfl]; unfold MEMORY_BYTES; omega)
        (by rw [hdpB_toNat 9 s0 51 (by decide) (by omega) le_rfl]; omega)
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
    have hu3_16 : u3.getReg .x16 = BitVec.ofNat 64 (mitmCnt1 53 51 10 11 470 s0 % 2 ^ 64) := by
      simp only [hu3, SymState.toState_getReg, uwmSymSbB0.res, RegFile.get, E.eval, BinOp.eval,
        hu2_regs, hregA0 .x6 (by decide), hx6, hu1_14, BitVec.add_zero, hu2_mem, hmemA0, hdp_l1, hl1_mul, hmul1.1]
    have hu3_17 : u3.getReg .x17 = BitVec.ofNat 64 (mitmCnt1 53 51 10 11 470 s0 / 2 ^ 64) := by
      simp only [hu3, SymState.toState_getReg, uwmSymSbB0.res, RegFile.get, E.eval, BinOp.eval,
        hu2_regs, hregA0 .x6 (by decide), hx6, hu1_14, BitVec.add_zero, hu2_mem, hmemA0, hdp_l1, hl1_mul, hmul1.2.1]
    have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 *
        (if (BitVec.ofNat 64 (r1 / 2 ^ 64)).ult (BitVec.ofNat 64 (mitmCnt1 53 51 10 11 470 s0 / 2 ^ 64))
         then 118 else 101)) := by
      simp only [hu3, SymState.toState_pc, uwmSymSbB0.res, E.eval, BinOp.eval, CmpOp.eval,
        hu2_regs, hregA0 .x6 (by decide), hregA0 .x11 (by decide), hregA0 .x12 (by decide),
        hx6, hx11, hx12, hu1_14, hu1_16, hu1_17, BitVec.add_zero, hu2_mem, hmemA0, hdp_l1, hl1_mul,
        hsub0.2, hmul1.2.1]
      split_ifs <;> exact bv_reloc_off base _ _ _ rfl
    obtain ⟨u4, scB, hscB, hstCB, hu4pc, hu4_regs, hu4_mem⟩ :=
      u128_branch3_spec (base := base) (idxB0 := 100) (idxHit := 118) (idxFall := 103)
        uwmSymSbB1 uwmIndepSbB1 uwmMemSbB1 uwmSymSbB2 uwmIndepSbB2 uwmMemSbB2
        (by simpa [uwmSbB1] using CodeAt.sub hcode 101 1 (by decide))
        (by simpa [uwmSbB2] using CodeAt.sub hcode 102 1 (by decide))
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
    by_cases hlt1 : r1 < mitmCnt1 53 51 10 11 470 s0
    · have hhit : hit := by dsimp only [hit, cnt, cnt0]; unfold mitmCnt; omega
      rw [if_pos hlt1] at hu4pc
      have hsubH1 : CodeAt image (base + BitVec.ofNat 64 (4 * 118)) uwmSbHit1 := by
        simpa [uwmSbHit1] using CodeAt.sub hcode 118 4 (by decide)
      have hstH1 := symRun_reloc uwmSymSbHit1 uwmIndepSbHit1 hsubH1 u4 hu4pc
        (by simp [Result.obligs, uwmSymSbHit1.res, Oblig.all])
      set t := uwmSymSbHit1.res.st.toState u4 _ with ht
      have hregH1 : RegsPreserved [.x10, .x11, .x12, .x24] u4 t := SymState.regsPreserved (by decide) u4 _
      have hrPos : 0 < dpAtMost 53 51 11 0 (470 - s0) := by
        by_contra h0; push Not at h0
        have h1 : dpAtMost 53 51 11 0 (470 - s0) = 0 := by omega
        have : mitmCnt1 53 51 10 11 470 s0 = 0 := by unfold mitmCnt1; rw [h1, mul_zero]
        omega
      refine ⟨t, 9 + scA + 10 + scB + 4, 18 + scA + 19 + scB + 4, by simp only [hhit, ↓reduceIte]; omega,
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
      have hr2_eq : r1 - mitmCnt1 53 51 10 11 470 s0 = r - cnt := by dsimp only [r1, cnt, cnt0]; unfold mitmCnt; omega
      have hsub1 := u128_sub_eq (A := r1) (B := mitmCnt1 53 51 10 11 470 s0) (by omega) (by omega)
      rw [hr2_eq] at hsub1
      have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 103)) uwmSbNext := by
        simpa [uwmSbNext] using CodeAt.sub hcode 103 10 (by decide)
      have hstN := symRun_reloc uwmSymSbNext uwmIndepSbNext hsubN u4 hu4pc
        (by simp [Result.obligs, uwmSymSbNext.res, Oblig.all])
      set t := uwmSymSbNext.res.st.toState u4 _ with ht
      have hregN : RegsPreserved [.x5, .x6, .x7, .x11, .x12, .x23, .x28, .x29] u4 t :=
        SymState.regsPreserved (by decide) u4 _
      refine ⟨t, 9 + scA + 10 + scB + 10, 18 + scA + 19 + scB + 10, by simp only [hnhit, ↓reduceIte]; omega,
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
               show 8192 * 10 + 512 + 8 * s0 + 8 = 8192 * 10 + 512 + 8 * (s0 + 1) by omega],
          by simp only [ht, SymState.toState_getReg, uwmSymSbNext.res, RegFile.get, E.eval, BinOp.eval,
               hu4_regs, hregB0 .x6 (by decide), hu2_regs, hregA0 .x6 (by decide), hx6]
             rw [BitVec.sub_add_comm, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc,
               bv_ofNat_add, show 8192 * 9 + 512 + 8 * s0 + 8 = 8192 * 9 + 512 + 8 * (s0 + 1) by omega],
          by simp only [ht, SymState.toState_getReg, uwmSymSbNext.res, RegFile.get, E.eval, BinOp.eval,
               hu4_regs, hregB0 .x7 (by decide), hu2_regs, hregA0 .x7 (by decide), hx7]
             rw [BitVec.add_assoc, hsub8 _ (by omega) (by omega),
               show 8192 * 11 + 512 + 8 * (470 - s0) - 8 = 8192 * 11 + 512 + 8 * (470 - (s0 + 1)) by omega],
          by simp only [ht, SymState.toState_getReg, uwmSymSbNext.res, RegFile.get, E.eval, BinOp.eval,
               hu4_regs, hregB0 .x28 (by decide), hu2_regs, hregA0 .x28 (by decide), hx28]
             rw [BitVec.sub_add_comm, BitVec.add_assoc, hsub8 _ (by omega) (by omega),
               show 8192 * 10 + 512 + 8 * (470 - s0) - 8 = 8192 * 10 + 512 + 8 * (470 - (s0 + 1)) by omega],
          by simp only [ht, SymState.toState_getReg, uwmSymSbNext.res, RegFile.get, E.eval, BinOp.eval,
               hu4_regs, hu3_11, hu3_16]; exact hsub1.1,
          by simp only [ht, SymState.toState_getReg, uwmSymSbNext.res, RegFile.get, E.eval, BinOp.eval,
               hu4_regs, hu3_11, hu3_12, hu3_16, hu3_17]; exact hsub1.2⟩,
        hreg_s4.trans (hregN.mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil uwmMemSbNext, hu4_mem, hmemB0]⟩

/-- Shape B linear scan `uwm_sb_loop` (`[82..123]`): matches `mitmFindS0 53 51 10 11 470 r s0`. -/
theorem uwm_sb_loop_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm) :
    ∀ (rem s0 r : Nat) (_hs0 : s0 + rem = 470)
      (_hr : mitmPref 53 51 10 11 470 s0 + r < N_HTX 2) (s : MachineState),
      Dp0InMem s ADDR_DP0_B 11 53 470 →
      s.pc = base + BitVec.ofNat 64 (4 * 80) →
      s.getReg .x23 = BitVec.ofNat 64 s0 →
      s.getReg .x5  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0) →
      s.getReg .x6  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 51) →
      s.getReg .x7  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (470 - s0)) →
      s.getReg .x28 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (470 - s0)) - BitVec.ofNat 64 (8 * 51) →
      s.getReg .x11 = BitVec.ofNat 64 (r % 2 ^ 64) →
      s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64) →
      let res := mitmFindS0 53 51 10 11 470 r s0
      let s0' := res.1
      let rem' := res.2
      let cnt0' := mitmCnt0 53 51 10 11 470 s0'
      let c0' := if rem' < cnt0' then 0 else 1
      let rem'' := if rem' < cnt0' then rem' else rem' - cnt0'
      let rCnt' := dpAtMost 53 51 11 (1 - c0') (470 - s0')
      ∃ t : MachineState, ∃ st cyc : Nat,
        st ≤ 33 * rem + 27 ∧ cyc ≤ 51 * rem + 45 ∧
        Steps image s st cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 122) ∧
        s0' ≤ 470 ∧ rem' < mitmCnt 53 51 10 11 470 s0' ∧ rem'' < 2 ^ 128 ∧ 0 < rCnt' ∧
        t.getReg .x23 = BitVec.ofNat 64 s0' ∧
        t.getReg .x24 = BitVec.ofNat 64 c0' ∧
        t.getReg .x10 = BitVec.ofNat 64 (rem'' % 2 ^ 64) ∧
        t.getReg .x11 = BitVec.ofNat 64 (rem'' / 2 ^ 64) ∧
        t.getReg .x12 = BitVec.ofNat 64 rCnt' ∧
        RegsPreserved uwmSbClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  have hN2_128 : N_HTX 2 < 2 ^ 128 := by decide
  have htot2 : mitmPref 53 51 10 11 470 471 = N_HTX 2 := mitmPref_total 2
  intro rem
  induction rem with
  | zero =>
    intro s0 r hs0 hr s hdp hpc hx23 hx5 hx6 hx7 hx28 hx11 hx12
    have hr128 : r < 2 ^ 128 := by omega
    have hhit : r < mitmCnt 53 51 10 11 470 s0 := by
      have hs0Eq : s0 = 470 := by omega
      have hsucc : mitmPref 53 51 10 11 470 471 = mitmPref 53 51 10 11 470 470 + mitmCnt 53 51 10 11 470 470 :=
        mitmPref_succ 53 51 10 11 470 470
      rw [hs0Eq] at hr ⊢; omega
    have hfind : mitmFindS0 53 51 10 11 470 r s0 = (s0, r) := by
      rw [mitmFindS0, if_pos (by omega), if_pos hhit]
    obtain ⟨t, st, cyc, hbd, hst, htpc, hHitOut, _, hreg, hmem⟩ :=
      uwm_sb_iter_spec hcode (by omega) hr128 s hdp hpc hx23 hx5 hx6 hx7 hx28 hx11 hx12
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
    intro s0 r hs0 hr s hdp hpc hx23 hx5 hx6 hx7 hx28 hx11 hx12
    have hr128 : r < 2 ^ 128 := by omega
    obtain ⟨u, st1, cyc1, hbd1, hst1, hupc, hHitOut, hNextOut, hreg1, hmem1⟩ :=
      uwm_sb_iter_spec hcode (by omega) hr128 s hdp hpc hx23 hx5 hx6 hx7 hx28 hx11 hx12
    by_cases hhit : r < mitmCnt 53 51 10 11 470 s0
    · rw [if_pos hhit] at hbd1 hupc
      have hfind : mitmFindS0 53 51 10 11 470 r s0 = (s0, r) := by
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
      have hfind : mitmFindS0 53 51 10 11 470 r s0 =
          mitmFindS0 53 51 10 11 470 (r - mitmCnt 53 51 10 11 470 s0) (s0 + 1) := by
        rw [mitmFindS0, if_pos (by omega), if_neg hhit]
      obtain ⟨hu23, hu5, hu6, hu7, hu28, hu11, hu12⟩ := hNextOut hhit (by omega)
      have hdpU : Dp0InMem u ADDR_DP0_B 11 53 470 := fun k hk =>
        ⟨fun j hj => by rw [hmem1]; exact (hdp k hk).1 j hj,
         fun sv hsv => by rw [hmem1]; exact (hdp k hk).2 sv hsv⟩
      have hr2 : mitmPref 53 51 10 11 470 (s0 + 1) + (r - mitmCnt 53 51 10 11 470 s0) < N_HTX 2 := by
        rw [mitmPref_succ]; omega
      obtain ⟨t, stT, cycT, hstT_le, hcycT_le, hstT, htpc, hs0', hrem', hrem128, hrPos',
              ht23, ht24, ht10, ht11, ht12, hregT, hmemT⟩ :=
        ih (s0 + 1) (r - mitmCnt 53 51 10 11 470 s0) (by omega) hr2 u hdpU hupc hu23 hu5 hu6 hu7 hu28 hu11 hu12
      exact ⟨t, st1 + stT, cyc1 + cycT, by omega, by omega, hst1.trans hstT, htpc,
        by simpa only [hfind] using hs0', by simpa only [hfind] using hrem',
        by simpa only [hfind] using hrem128, by simpa only [hfind] using hrPos',
        by simpa only [hfind] using ht23, by simpa only [hfind] using ht24,
        by simpa only [hfind] using ht10, by simpa only [hfind] using ht11,
        by simpa only [hfind] using ht12,
        hreg1.trans hregT (fun _ h => h) (fun _ h => h),
        fun a => by rw [hmemT, hmem1]⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsSb
