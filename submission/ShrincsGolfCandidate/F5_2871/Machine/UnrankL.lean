import ShrincsGolfCandidate.F5_2871.Machine.UnrankLBuild
import ShrincsGolfCandidate.F5_2871.Machine.UnrankLHalf

/-!
# n2868 a1: `wots_unrank` (`Machine/UnrankL.lean`, mver)

`wotsUnrank_spec` (frozen_a1 §5): entry of `UNRANKL_CODE` (113 words, n2850: three parameter sets L2 `[4..12]`,
L01 `[13..21]`, L3 `[22..29]`, every layer in rank form). The linear split-sum scan `[37..51]` is `UnrankL.mitmFind`;
`divmod128_64` (word 79, `Divmod128.divmod128_64_spec`) splits the remainder; the two halves (word 94,
`unrankHalf_spec`) write `w - 1 - e` at `0x1500 + 8·rkA..` (half B, first) and `0x1500..` (half A).
The tables (`DpTablesAt`, rodata at `DpData.ADDR_DP`) and the layout are in `Machine/UnrankLBuild.lean`.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.UnrankL

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.UnrankL
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub
open ShrincsGolfCandidate.F5_2871.Machine.UnrankLCode
open ShrincsGolfCandidate.F5_2871.Machine.Divmod128

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ## §2 Pure facts: the split-sum scan, 128-bit words -/

/-- Block size of split sum `x` (half A sums to `x`, half B to `V - x`). -/
def blkL (l : Fin 4) (x : Nat) : Nat :=
  cnt (htW l) (rkA l) x * cnt (htW l) (rkB l) (htVerifyChains l - x)

/-- Remaining total from split sum `sA` on. -/
def tailSum (l : Fin 4) (sA : Nat) : Nat := ∑ x ∈ Finset.Ico sA (htVerifyChains l + 1), blkL l x

/-- The scan of layer `l` (the spec's `mitmFind` at the layer constants). -/
abbrev mfL (l : Fin 4) (sA rem : Nat) : Nat × Nat :=
  mitmFind (htW l) (rkA l) (rkB l) (htVerifyChains l) sA rem

theorem tailSum_zero (l : Fin 4) : tailSum l 0 = layerCount l := by
  rw [layerCount_eq_mitm l, tailSum, Finset.range_eq_Ico]; rfl

theorem tailSum_succ (l : Fin 4) (sA : Nat) (h : sA ≤ htVerifyChains l) :
    tailSum l sA = blkL l sA + tailSum l (sA + 1) := by
  unfold tailSum; rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]

theorem tailSum_gt (l : Fin 4) (sA : Nat) (h : htVerifyChains l < sA) : tailSum l sA = 0 := by
  unfold tailSum; rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]

theorem mfL_found (l : Fin 4) (sA rem : Nat) (h : sA ≤ htVerifyChains l) (hr : rem < blkL l sA) :
    mfL l sA rem = (sA, rem) := by
  unfold blkL at hr; unfold mfL; rw [mitmFind, if_pos h, if_pos hr]

theorem mfL_next (l : Fin 4) (sA rem : Nat) (h : sA ≤ htVerifyChains l) (hr : ¬ rem < blkL l sA) :
    mfL l sA rem = mfL l (sA + 1) (rem - blkL l sA) := by
  unfold blkL at hr ⊢; unfold mfL; rw [mitmFind, if_pos h, if_neg hr]

theorem rkA_le_rkB (l : Fin 4) : rkA l ≤ rkB l := by
  rcases layerC l with ⟨_, _, hA, hB, _⟩ | ⟨_, _, hA, hB, _⟩ | ⟨_, _, hA, hB, _⟩ <;> omega

theorem cnt_lt63 (l : Fin 4) (k s : Nat) (hk : k ≤ rkB l) : cnt (htW l) k s < 2 ^ 63 := by
  have hB1 : 1 ≤ rkB l := by
    rcases layerC l with ⟨_, _, _, hB, _⟩ | ⟨_, _, _, hB, _⟩ | ⟨_, _, _, hB, _⟩ <;> omega
  have h1 := cnt_le_pow_pred (htW l) (rkB l) k s (htW_pos l) hB1 hk
  have p3 : htW l ^ (rkB l - 1) < 2 ^ 63 := by
    rcases layerC l with ⟨_, hW, _, hB, _⟩ | ⟨_, hW, _, hB, _⟩ | ⟨_, hW, _, hB, _⟩ <;> rw [hW, hB] <;> norm_num
  omega

theorem rv64_mulhu_toNat (a b : Word) :
    (rv64_mulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  unfold rv64_mulhu; dsimp only
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
      BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (lt_trans a.isLt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide))),
      Nat.mod_eq_of_lt (lt_trans b.isLt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)))]
  have hprod : a.toNat * b.toNat < 2 ^ 128 := by
    have ha := a.isLt; have hb := b.isLt
    calc a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 128 := (pow_add 2 64 64).symm
  rw [Nat.mod_eq_of_lt hprod, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64)]

theorem rv64_mulhu_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    rv64_mulhu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 ((a * b) / 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [rv64_mulhu_toNat, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]
  have hq : a * b / 2 ^ 64 < 2 ^ 64 := by
    have : a * b < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
    omega
  rw [bv_ofNat_toNat_of_lt hq]

/-- 128-bit compare on the (hi, lo) words. -/
theorem lt128 (rem b : Nat) :
    rem < b ↔ rem / 2 ^ 64 < b / 2 ^ 64 ∨ (rem / 2 ^ 64 = b / 2 ^ 64 ∧ rem % 2 ^ 64 < b % 2 ^ 64) := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  rw [h64]; omega

/-- 128-bit subtraction with borrow on the (hi, lo) words. -/
theorem sub128 (rem b : Nat) (hb : b ≤ rem) (hrem : rem < 2 ^ 128) :
    BitVec.ofNat 64 (rem % 2 ^ 64) - BitVec.ofNat 64 (b % 2 ^ 64) = BitVec.ofNat 64 ((rem - b) % 2 ^ 64) ∧
    BitVec.ofNat 64 (rem / 2 ^ 64) - BitVec.ofNat 64 (b / 2 ^ 64) -
        (if (BitVec.ofNat 64 (rem % 2 ^ 64)).ult (BitVec.ofNat 64 (b % 2 ^ 64)) then 1 else 0) =
      BitVec.ofNat 64 ((rem - b) / 2 ^ 64) := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  have h128 : (2 : Nat) ^ 128 = 340282366920938463463374607431768211456 := by norm_num
  rw [h128] at hrem
  have hlt : ∀ x : Nat, x % 2 ^ 64 < 2 ^ 64 := fun x => Nat.mod_lt _ (by decide)
  have hhi : rem / 2 ^ 64 < 2 ^ 64 := by rw [h64]; omega
  have hbhi : b / 2 ^ 64 < 2 ^ 64 := by rw [h64]; omega
  rw [bv_ult_eq, bv_ofNat_toNat_of_lt (hlt _), bv_ofNat_toNat_of_lt (hlt _)]
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (hlt _), bv_ofNat_toNat_of_lt (hlt _), bv_ofNat_toNat_of_lt (hlt _)]
    rw [h64]; omega
  · have h1w : (1 : Word).toNat = 1 := rfl
    have h0w : (0 : Word).toNat = 0 := rfl
    by_cases hc : rem % 2 ^ 64 < b % 2 ^ 64
    · simp only [hc, decide_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h1w, h64] at hc ⊢
      omega
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h0w, h64] at hc ⊢
      omega

/-- Return-address alignment: `(base + 4k) &&& ~~~1 = base + 4k` for a code base (`base % 4 = 0`). -/
theorem bv_pc_align {base : Word} (h4 : base.toNat % 4 = 0) (k : Nat) (hk : 4 * k < 2 ^ 64) :
    (base + BitVec.ofNat 64 (4 * k)) &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat]
  cases i with
  | zero =>
    simp only [Nat.testBit_zero, Nat.one_mod, show (0 : Nat) < 64 by decide, decide_true,
      Bool.true_and, Bool.not_true, Bool.and_false]
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero,
      BitVec.toNat_add, bv_ofNat_toNat_of_lt hk]
    have h2 : (base.toNat + 4 * k) % 2 ^ 64 % 2 = 0 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]; omega
    simp [h2]; omega
  | succ i' =>
    have h1 : (1 : Nat).testBit (i' + 1) = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (by decide : 1 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ (Nat.zero_le i'))))
    simp [hi, h1]


/-! ## §3 `wots_unrank`: blocks and the split-sum scan `[37..51]` (n2850 word map, tt `a1_n50.lst`) -/

private def uBlk0   : List (BitVec 32) := (UNRANKL_CODE.drop 0).take 3
private def uBlk0b  : List (BitVec 32) := (UNRANKL_CODE.drop 3).take 1
private def uBlkP2  : List (BitVec 32) := (UNRANKL_CODE.drop 4).take 9
private def uBlkP01 : List (BitVec 32) := (UNRANKL_CODE.drop 13).take 9
private def uBlkP3  : List (BitVec 32) := (UNRANKL_CODE.drop 22).take 8
private def uBlkGo  : List (BitVec 32) := (UNRANKL_CODE.drop 30).take 7
private def uBlkF1  : List (BitVec 32) := (UNRANKL_CODE.drop 37).take 5
private def uBlkF2  : List (BitVec 32) := (UNRANKL_CODE.drop 42).take 1
private def uBlkF3  : List (BitVec 32) := (UNRANKL_CODE.drop 43).take 1
private def uBlkSub : List (BitVec 32) := (UNRANKL_CODE.drop 44).take 8
private def uBlkFd  : List (BitVec 32) := (UNRANKL_CODE.drop 52).take 3
private def uBlkA1  : List (BitVec 32) := (UNRANKL_CODE.drop 56).take 7
private def uBlkA2  : List (BitVec 32) := (UNRANKL_CODE.drop 63).take 3
private def uBlkA3  : List (BitVec 32) := (UNRANKL_CODE.drop 66).take 1
private def uBlkC1  : List (BitVec 32) := (UNRANKL_CODE.drop 67).take 4
private def uBlkC2  : List (BitVec 32) := (UNRANKL_CODE.drop 72).take 5

shrincs_block uSym0   := symRun {} uBlk0   0x1000#64 6
shrincs_block uSym0b  := symRun {} uBlk0b  0x1000#64 4
shrincs_block uSymP2  := symRun {} uBlkP2  0x1000#64 11
shrincs_block uSymP01 := symRun {} uBlkP01 0x1000#64 11
shrincs_block uSymP3  := symRun {} uBlkP3  0x1000#64 10
shrincs_block uSymGo  := symRun {} uBlkGo  0x1000#64 9
shrincs_block uSymF1  := symRun {} uBlkF1  0x1000#64 8
shrincs_block uSymF2  := symRun {} uBlkF2  0x1000#64 4
shrincs_block uSymF3  := symRun {} uBlkF3  0x1000#64 4
shrincs_block uSymSub := symRun {} uBlkSub 0x1000#64 10
shrincs_block uSymFd  := symRun {} uBlkFd  0x1000#64 6
shrincs_block uSymA1  := symRun {} uBlkA1  0x1000#64 9
shrincs_block uSymA2  := symRun {} uBlkA2  0x1000#64 6
shrincs_block uSymA3  := symRun {} uBlkA3  0x1000#64 4
shrincs_block uSymC1  := symRun {} uBlkC1  0x1000#64 6
shrincs_block uSymC2  := symRun {} uBlkC2  0x1000#64 8

private theorem uIndep0   : allPcIndep uBlk0   = true := by decide
private theorem uIndep0b  : allPcIndep uBlk0b  = true := by decide
private theorem uIndepP2  : allPcIndep uBlkP2  = true := by decide
private theorem uIndepP01 : allPcIndep uBlkP01 = true := by decide
private theorem uIndepP3  : allPcIndep uBlkP3  = true := by decide
private theorem uIndepGo  : allPcIndep uBlkGo  = true := by decide
private theorem uIndepF1  : allPcIndep uBlkF1  = true := by decide
private theorem uIndepF2  : allPcIndep uBlkF2  = true := by decide
private theorem uIndepF3  : allPcIndep uBlkF3  = true := by decide
private theorem uIndepSub : allPcIndep uBlkSub = true := by decide
private theorem uIndepFd  : allPcIndep uBlkFd  = true := by decide
private theorem uIndepA1  : allPcIndep uBlkA1  = true := by decide
private theorem uIndepA2  : allPcIndep uBlkA2  = true := by decide
private theorem uIndepA3  : allPcIndep uBlkA3  = true := by decide
private theorem uIndepC1  : allPcIndep uBlkC1  = true := by decide
private theorem uIndepC2  : allPcIndep uBlkC2  = true := by decide

private theorem uSub {image : Image} {base : Word} (hcode : CodeAt image base UNRANKL_CODE) (idx len : Nat)
    (blk : List (BitVec 32)) (h : (UNRANKL_CODE.drop idx).take len = blk) (hb : idx + len ≤ 113) :
    CodeAt image (base + BitVec.ofNat 64 (4 * idx)) blk := by
  rw [← h]; exact CodeAt.sub hcode idx len (by rw [UNRANKL_CODE_length]; exact hb)

theorem bv_ofNat_mod64 (n : Nat) : BitVec.ofNat 64 n = BitVec.ofNat 64 (n % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq; simp

theorem bv_ofNat_sub8 (P : Nat) (h : 8 ≤ P) (h2 : P < 2 ^ 64) :
    BitVec.ofNat 64 P + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (P - 8) := by
  rw [show (0xfffffffffffffff8#64 : Word) = -8#64 by decide, ← BitVec.sub_eq_add_neg]
  exact bv_ofNat_sub h h2

theorem RegsPreserved.mono {c c' : List Reg} {s t : MachineState} (h : RegsPreserved c s t)
    (hsub : ∀ r ∈ c, r ∈ c') : RegsPreserved c' s t := fun r hr => h r (fun hm => hr (hsub r hm))

theorem decode_jalr_t6 : decodeInstruction 0x000f8067#32 = some (.base (.JALR .x0 .x31 0#12)) := rfl

/-- `jalr x0, 0(t6)` (word `0x000f8067`): return through `t6`. -/
theorem Steps.of_jalr_t6 {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (hw : code[idx]? = some 0x000f8067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 (s.setPC (s.getReg .x31 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x31 0#12)) := by
    rw [CodeAt.fetch_at hcode idx _ hw s hpc, decode_jalr_t6]
  have hs : ordinaryStep s (.base (.JALR .x0 .x31 0#12)) = some (s.setPC (s.getReg .x31 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

/-- The split-sum scan: from `UFIND` (`[37]`) to `UFOUND` (`[52]`), computing `mitmFind`. -/
private theorem uf_loop {image : Image} {base : Word}
    (hF1 : CodeAt image (base + BitVec.ofNat 64 (4 * 37)) uBlkF1)
    (hF2 : CodeAt image (base + BitVec.ofNat 64 (4 * 42)) uBlkF2)
    (hF3 : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) uBlkF3)
    (hSb : CodeAt image (base + BitVec.ofNat 64 (4 * 44)) uBlkSub)
    (l : Fin 4) :
    ∀ (n sA rem : Nat) (s : MachineState), sA + n = htVerifyChains l + 1 → rem < tailSum l sA →
      rem < 2 ^ 128 →
      s.pc = base + BitVec.ofNat 64 (4 * 37) →
      s.getReg .x17 = BitVec.ofNat 64 sA →
      s.getReg .x13 = BitVec.ofNat 64 (dpEnt l (rkA l) sA) →
      s.getReg .x29 = BitVec.ofNat 64 (dpEnt l (rkB l) (htVerifyChains l - sA)) →
      s.getReg .x11 = BitVec.ofNat 64 (rem % 2 ^ 64) →
      s.getReg .x12 = BitVec.ofNat 64 (rem / 2 ^ 64) →
      DpTablesAt s →
      ∃ st cy t, st ≤ 15 * ((mfL l sA rem).1 - sA) + 7 ∧ cy ≤ 21 * ((mfL l sA rem).1 - sA) + 13 ∧
        Steps image s st cy t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 52) ∧
        t.getReg .x17 = BitVec.ofNat 64 (mfL l sA rem).1 ∧
        t.getReg .x11 = BitVec.ofNat 64 ((mfL l sA rem).2 % 2 ^ 64) ∧
        t.getReg .x12 = BitVec.ofNat 64 ((mfL l sA rem).2 / 2 ^ 64) ∧
        t.getReg .x6 = BitVec.ofNat 64 (cnt (htW l) (rkB l) (htVerifyChains l - (mfL l sA rem).1)) ∧
        sA ≤ (mfL l sA rem).1 ∧ (mfL l sA rem).1 ≤ htVerifyChains l ∧
        (mfL l sA rem).2 < blkL l (mfL l sA rem).1 ∧
        RegsPreserved [.x5, .x6, .x7, .x11, .x12, .x13, .x17, .x28, .x29] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero => intro sA rem s h0 hr; exfalso; rw [tailSum_gt l sA (by omega)] at hr; omega
  | succ m ih =>
    intro sA rem s hn hr hr128 hpc h17 h13 h29 h11 h12 hdp
    have hsA : sA ≤ htVerifyChains l := by
      by_contra h; rw [tailSum_gt l sA (by omega)] at hr; omega
    have hAB := rkA_le_rkB l
    set cA := cnt (htW l) (rkA l) sA with hcA
    set cB := cnt (htW l) (rkB l) (htVerifyChains l - sA) with hcB
    have hcA64 : cA < 2 ^ 64 := cnt_lt64 l _ _ hAB
    have hcB64 : cB < 2 ^ 64 := cnt_lt64 l _ _ le_rfl
    have hb : blkL l sA = cA * cB := rfl
    obtain ⟨ha1, ha2, ha3, _, _, ha6⟩ := dpEnt_bounds l (rkA l) sA hAB hsA
    obtain ⟨hb1, hb2, hb3, _, _, _⟩ := dpEnt_bounds l (rkB l) (htVerifyChains l - sA) le_rfl (by omega)
    unfold ADDR_DP_END at ha6
    have hmA : s.getMem (BitVec.ofNat 64 (dpEnt l (rkA l) sA)) = BitVec.ofNat 64 cA := hdp l (rkA l) sA hAB hsA
    have hmB : s.getMem (BitVec.ofNat 64 (dpEnt l (rkB l) (htVerifyChains l - sA))) = BitVec.ofNat 64 cB :=
      hdp l (rkB l) (htVerifyChains l - sA) le_rfl (by omega)
    -- [26..30]
    have hobl : uSymF1.res.obligs s := by
      simp only [Result.obligs, uSymF1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h13, h29,
        BitVec.add_zero, and_true, true_and]
      refine ⟨?_, ?_⟩ <;> first
        | exact accessValid_dp _ (by unfold ADDR_DP_END; omega) ha3
        | exact accessValid_dp _ (by unfold ADDR_DP_END; omega) hb3
    have hst1 := symRun_reloc uSymF1 uIndepF1 hF1 s hpc hobl
    set s1 := uSymF1.res.st.toState s (uSymF1.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 37) - 0x1000#64)) with hs1
    have hreg1 : RegsPreserved [.x5, .x6, .x7, .x28] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have hs1_6 : s1.getReg .x6 = BitVec.ofNat 64 cB := by
      rw [hs1, SymState.toState_getReg]; simp only [uSymF1.res, RegFile.get, E.eval, Addr.eval, h29, BitVec.add_zero, hmB]
    have hs1_7 : s1.getReg .x7 = BitVec.ofNat 64 (cA * cB % 2 ^ 64) := by
      rw [hs1, SymState.toState_getReg]
      simp only [uSymF1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h13, h29, BitVec.add_zero, hmA, hmB,
        bv_ofNat_mul]
      exact bv_ofNat_mod64 _
    have hs1_28 : s1.getReg .x28 = BitVec.ofNat 64 (cA * cB / 2 ^ 64) := by
      rw [hs1, SymState.toState_getReg]
      simp only [uSymF1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h13, h29, BitVec.add_zero, hmA, hmB]
      exact rv64_mulhu_ofNat _ _ hcA64 hcB64
    have hbhi : cA * cB / 2 ^ 64 < 2 ^ 64 := by
      have : cA * cB < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hcA64 hcB64
      omega
    have hhi : rem / 2 ^ 64 < 2 ^ 64 := by
      have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by norm_num
      rw [h128] at hr128; omega
    have hlo : rem % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
    have hblo : cA * cB % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
    have c1 : (BitVec.ofNat 64 (rem / 2 ^ 64)).ult (BitVec.ofNat 64 (cA * cB / 2 ^ 64)) =
        decide (rem / 2 ^ 64 < cA * cB / 2 ^ 64) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt hhi, bv_ofNat_toNat_of_lt hbhi]
    have hinj : (BitVec.ofNat 64 (rem / 2 ^ 64) = BitVec.ofNat 64 (cA * cB / 2 ^ 64)) ↔
        rem / 2 ^ 64 = cA * cB / 2 ^ 64 := by
      constructor
      · intro he; have := congrArg BitVec.toNat he; rwa [bv_ofNat_toNat_of_lt hhi, bv_ofNat_toNat_of_lt hbhi] at this
      · intro he; rw [he]
    have c2 : (BitVec.ofNat 64 (rem / 2 ^ 64) != BitVec.ofNat 64 (cA * cB / 2 ^ 64)) =
        decide (rem / 2 ^ 64 ≠ cA * cB / 2 ^ 64) := by
      rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, hinj]; simp
    have c3 : (BitVec.ofNat 64 (rem % 2 ^ 64)).ult (BitVec.ofNat 64 (cA * cB % 2 ^ 64)) =
        decide (rem % 2 ^ 64 < cA * cB % 2 ^ 64) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt hlo, bv_ofNat_toNat_of_lt hblo]
    have hlt := lt128 rem (cA * cB)
    -- found / continue
    by_cases hfound : rem < cA * cB
    · have hmf : mfL l sA rem = (sA, rem) := mfL_found l sA rem hsA (by rw [hb]; exact hfound)
      rw [hmf]
      by_cases hq : rem / 2 ^ 64 < cA * cB / 2 ^ 64
      · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 52) := by
          rw [hs1, SymState.toState_pc]
          simp only [uSymF1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, h12, h13, h29, BitVec.add_zero, hmA, hmB]
          rw [rv64_mulhu_ofNat _ _ hcA64 hcB64, c1, decide_eq_true hq, if_pos rfl]
          exact bv_reloc_off base _ _ _ (by decide)
        refine ⟨_, _, s1, by simp [uSymF1.res], by simp [uSymF1.res], hst1, hs1_pc,
          (hreg1 .x17 (by decide)).trans h17, (hreg1 .x11 (by decide)).trans h11,
          (hreg1 .x12 (by decide)).trans h12, hs1_6, le_rfl, hsA, by rw [hb]; exact hfound,
          hreg1.mono (by decide), hmem1⟩
      · have hq' : rem / 2 ^ 64 = cA * cB / 2 ^ 64 ∧ rem % 2 ^ 64 < cA * cB % 2 ^ 64 := by omega
        have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 42) := by
          rw [hs1, SymState.toState_pc]
          simp only [uSymF1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, h12, h13, h29, BitVec.add_zero, hmA, hmB]
          rw [rv64_mulhu_ofNat _ _ hcA64 hcB64, c1, decide_eq_false hq]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ (by decide)
        have hst2 := symRun_reloc uSymF2 uIndepF2 hF2 s1 hs1_pc (by simp [Result.obligs, uSymF2.res, Oblig.all])
        set s2 := uSymF2.res.st.toState s1 (uSymF2.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 42) - 0x1000#64))
          with hs2
        have hreg2 : RegsPreserved [] s1 s2 := SymState.regsPreserved (by decide) s1 _
        have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 43) := by
          rw [hs2, SymState.toState_pc]
          simp only [uSymF2.res, E.eval, CmpOp.eval, (hreg1 .x12 (by decide)).trans h12, hs1_28, c2, hq'.1, ne_eq,
            not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
          exact bv_reloc_off base _ _ _ (by decide)
        have hst3 := symRun_reloc uSymF3 uIndepF3 hF3 s2 hs2_pc (by simp [Result.obligs, uSymF3.res, Oblig.all])
        set s3 := uSymF3.res.st.toState s2 (uSymF3.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 43) - 0x1000#64))
          with hs3
        have hreg3 : RegsPreserved [] s2 s3 := SymState.regsPreserved (by decide) s2 _
        have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 52) := by
          rw [hs3, SymState.toState_pc]
          simp only [uSymF3.res, E.eval, CmpOp.eval, (hreg2 .x11 (by decide)).trans ((hreg1 .x11 (by decide)).trans h11),
            (hreg2 .x7 (by decide)).trans hs1_7, c3, hq'.2, decide_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ (by decide)
        refine ⟨_, _, s3, by simp [uSymF1.res, uSymF2.res, uSymF3.res], by simp [uSymF1.res, uSymF2.res, uSymF3.res],
          (hst1.trans hst2).trans hst3, hs3_pc, ?_, ?_, ?_, ?_, le_rfl, hsA, by rw [hb]; exact hfound, ?_, ?_⟩
        · rw [hreg3 .x17 (by decide), hreg2 .x17 (by decide), hreg1 .x17 (by decide), h17]
        · rw [hreg3 .x11 (by decide), hreg2 .x11 (by decide), hreg1 .x11 (by decide), h11]
        · rw [hreg3 .x12 (by decide), hreg2 .x12 (by decide), hreg1 .x12 (by decide), h12]
        · rw [hreg3 .x6 (by decide), hreg2 .x6 (by decide), hs1_6]
        · exact RegsPreserved.trans (c := [.x5, .x6, .x7, .x11, .x12, .x13, .x17, .x28, .x29])
            (RegsPreserved.trans (c := [.x5, .x6, .x7, .x28]) hreg1 hreg2 (by decide) (by decide)) hreg3
            (by decide) (by decide)
        · intro a; rw [SymState.memEq_of_nil rfl s2 _ a, SymState.memEq_of_nil rfl s1 _ a, hmem1]
    · -- continue: subtract the block and step
      have hmf : mfL l sA rem = mfL l (sA + 1) (rem - cA * cB) := mfL_next l sA rem hsA (by rw [hb]; exact hfound)
      have hts := tailSum_succ l sA hsA
      have hr' : rem - cA * cB < tailSum l (sA + 1) := by rw [hts, hb] at hr; omega
      have hsA1 : sA + 1 ≤ htVerifyChains l := by
        by_contra h; rw [tailSum_gt l (sA + 1) (by omega)] at hr'; omega
      have hsub := sub128 rem (cA * cB) (by omega) hr128
      -- reach USUB [33] in 1 or 2 more blocks
      have hreach : ∃ stu s3, (stu = 6 ∨ stu = 7) ∧ Steps image s stu (stu + 6) s3 ∧
          s3.pc = base + BitVec.ofNat 64 (4 * 44) ∧
          RegsPreserved [.x5, .x6, .x7, .x28] s s3 ∧ (∀ a, s3.getMem a = s.getMem a) ∧
          s3.getReg .x7 = BitVec.ofNat 64 (cA * cB % 2 ^ 64) ∧ s3.getReg .x28 = BitVec.ofNat 64 (cA * cB / 2 ^ 64) := by
        have hq : ¬ rem / 2 ^ 64 < cA * cB / 2 ^ 64 := by omega
        have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 42) := by
          rw [hs1, SymState.toState_pc]
          simp only [uSymF1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, h12, h13, h29, BitVec.add_zero, hmA, hmB]
          rw [rv64_mulhu_ofNat _ _ hcA64 hcB64, c1, decide_eq_false hq]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ (by decide)
        have hst2 := symRun_reloc uSymF2 uIndepF2 hF2 s1 hs1_pc (by simp [Result.obligs, uSymF2.res, Oblig.all])
        set s2 := uSymF2.res.st.toState s1 (uSymF2.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 42) - 0x1000#64))
          with hs2
        have hreg2 : RegsPreserved [] s1 s2 := SymState.regsPreserved (by decide) s1 _
        by_cases hne : rem / 2 ^ 64 = cA * cB / 2 ^ 64
        · have hge : ¬ rem % 2 ^ 64 < cA * cB % 2 ^ 64 := by omega
          have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 43) := by
            rw [hs2, SymState.toState_pc]
            simp only [uSymF2.res, E.eval, CmpOp.eval, (hreg1 .x12 (by decide)).trans h12, hs1_28, c2, hne, ne_eq,
              not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
            exact bv_reloc_off base _ _ _ (by decide)
          have hst3 := symRun_reloc uSymF3 uIndepF3 hF3 s2 hs2_pc (by simp [Result.obligs, uSymF3.res, Oblig.all])
          set s3 := uSymF3.res.st.toState s2 (uSymF3.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 43) - 0x1000#64))
            with hs3
          have hreg3 : RegsPreserved [] s2 s3 := SymState.regsPreserved (by decide) s2 _
          have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 44) := by
            rw [hs3, SymState.toState_pc]
            simp only [uSymF3.res, E.eval, CmpOp.eval,
              (hreg2 .x11 (by decide)).trans ((hreg1 .x11 (by decide)).trans h11),
              (hreg2 .x7 (by decide)).trans hs1_7, c3, hge, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_off base _ _ _ (by decide)
          refine ⟨7, s3, Or.inr rfl, Steps.of_eq ((hst1.trans hst2).trans hst3)
              (by simp [uSymF1.res, uSymF2.res, uSymF3.res]) (by simp [uSymF1.res, uSymF2.res, uSymF3.res]),
            hs3_pc,
            RegsPreserved.trans (c := [.x5, .x6, .x7, .x28])
              (RegsPreserved.trans (c := [.x5, .x6, .x7, .x28]) hreg1 hreg2 (by decide) (by decide)) hreg3
              (by decide) (by decide),
            fun a => by rw [SymState.memEq_of_nil rfl s2 _ a, SymState.memEq_of_nil rfl s1 _ a, hmem1],
            by rw [hreg3 .x7 (by decide), hreg2 .x7 (by decide), hs1_7],
            by rw [hreg3 .x28 (by decide), hreg2 .x28 (by decide), hs1_28]⟩
        · have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 44) := by
            rw [hs2, SymState.toState_pc]
            simp only [uSymF2.res, E.eval, CmpOp.eval, (hreg1 .x12 (by decide)).trans h12, hs1_28, c2, ne_eq, hne,
              not_false_eq_true, decide_true, ↓reduceIte]
            exact bv_reloc_off base _ _ _ (by decide)
          refine ⟨6, s2, Or.inl rfl, Steps.of_eq (hst1.trans hst2)
              (by simp [uSymF1.res, uSymF2.res]) (by simp [uSymF1.res, uSymF2.res]),
            hs2_pc,
            RegsPreserved.trans (c := [.x5, .x6, .x7, .x28]) hreg1 hreg2 (by decide) (by decide),
            fun a => by rw [SymState.memEq_of_nil rfl s1 _ a, hmem1],
            by rw [hreg2 .x7 (by decide), hs1_7], by rw [hreg2 .x28 (by decide), hs1_28]⟩
      obtain ⟨stu, s3, hstu, hst3, hs3_pc, hreg3, hmem3, hs3_7, hs3_28⟩ := hreach
      -- USUB [33..40]
      have hstS := symRun_reloc uSymSub uIndepSub hSb s3 hs3_pc (by simp [Result.obligs, uSymSub.res, Oblig.all])
      set s4 := uSymSub.res.st.toState s3 (uSymSub.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 44) - 0x1000#64))
        with hs4
      have hreg4 : RegsPreserved [.x5, .x11, .x12, .x13, .x17, .x29] s3 s4 := SymState.regsPreserved (by decide) s3 _
      have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil rfl s3 _
      have g11 : s3.getReg .x11 = BitVec.ofNat 64 (rem % 2 ^ 64) := (hreg3 .x11 (by decide)).trans h11
      have g12 : s3.getReg .x12 = BitVec.ofNat 64 (rem / 2 ^ 64) := (hreg3 .x12 (by decide)).trans h12
      have g13 : s3.getReg .x13 = BitVec.ofNat 64 (dpEnt l (rkA l) sA) := (hreg3 .x13 (by decide)).trans h13
      have g17 : s3.getReg .x17 = BitVec.ofNat 64 sA := (hreg3 .x17 (by decide)).trans h17
      have g29 : s3.getReg .x29 = BitVec.ofNat 64 (dpEnt l (rkB l) (htVerifyChains l - sA)) :=
        (hreg3 .x29 (by decide)).trans h29
      have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 37) := by
        rw [hs4, SymState.toState_pc]; simp only [uSymSub.res, E.eval]
        exact bv_reloc_off base _ _ _ (by decide)
      have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 ((rem - cA * cB) % 2 ^ 64) := by
        rw [hs4, SymState.toState_getReg]
        simp only [uSymSub.res, RegFile.get, E.eval, BinOp.eval, g11, hs3_7]
        exact hsub.1
      have hs4_12 : s4.getReg .x12 = BitVec.ofNat 64 ((rem - cA * cB) / 2 ^ 64) := by
        rw [hs4, SymState.toState_getReg]
        simp only [uSymSub.res, RegFile.get, E.eval, BinOp.eval, g11, g12, hs3_7, hs3_28]
        exact hsub.2
      have hs4_13 : s4.getReg .x13 = BitVec.ofNat 64 (dpEnt l (rkA l) (sA + 1)) := by
        rw [hs4, SymState.toState_getReg]
        simp only [uSymSub.res, RegFile.get, E.eval, BinOp.eval, g13]
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
        first | rfl | (congr 1; done) | (congr 1; unfold dpEnt; omega)
      have hs4_17 : s4.getReg .x17 = BitVec.ofNat 64 (sA + 1) := by
        rw [hs4, SymState.toState_getReg]
        simp only [uSymSub.res, RegFile.get, E.eval, BinOp.eval, g17]
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      have hs4_29 : s4.getReg .x29 = BitVec.ofNat 64 (dpEnt l (rkB l) (htVerifyChains l - (sA + 1))) := by
        rw [hs4, SymState.toState_getReg]
        simp only [uSymSub.res, RegFile.get, E.eval, BinOp.eval, g29]
        rw [bv_ofNat_sub8 _ (by unfold dpEnt; omega) (by unfold ADDR_DP_END at *; omega)]
        first | rfl | (congr 1; done) | (congr 1; unfold dpEnt; omega)
      have hdp4 : DpTablesAt s4 := hdp.of_getMem_eq fun a _ _ => (hmem4 a).trans (hmem3 a)
      obtain ⟨st, cy, t, hst, hcy, hstT, htpc, ht17, ht11, ht12, ht6, hle, hleV, hblk, hregT, hmemT⟩ :=
        ih (sA + 1) (rem - cA * cB) s4 (by omega) hr' (by omega) hs4_pc hs4_17 hs4_13 hs4_29 hs4_11 hs4_12 hdp4
      rw [hmf]
      refine ⟨_, _, t, ?_, ?_, ((hst3.trans hstS).trans hstT), htpc, ht17, ht11, ht12, ht6, by omega, hleV, hblk,
        RegsPreserved.trans (c := [.x5, .x6, .x7, .x11, .x12, .x13, .x17, .x28, .x29])
          (RegsPreserved.trans (c := [.x5, .x6, .x7, .x11, .x12, .x13, .x17, .x28, .x29]) hreg3 hreg4
            (by decide) (by decide)) hregT (by decide) (by decide),
        fun a => by rw [hmemT a, hmem4 a, hmem3 a]⟩
      · simp only [uSymSub.res]; rcases hstu with rfl | rfl <;> omega
      · simp only [uSymSub.res]; rcases hstu with rfl | rfl <;> omega


/-! ## §4 `wotsUnrank_spec` -/

abbrev WOTS_UNRANK_STEPS : Nat := 14000
abbrev WOTS_UNRANK_CYCLES : Nat := 18000

/-- Clobbers allowed for `wots_unrank` (frozen_a1 §5). -/
def wotsUnrankClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

theorem half_length (w : Nat) : ∀ k s r, (half w k s r).length = k := by
  intro k; induction k with
  | zero => intro s r; rfl
  | succ k ih => intro s r; simp only [half, List.length_cons, ih]

theorem decode_jal55 : decodeInstruction 0x060000ef#32 = some (.base (.JAL .x1 96#21)) := rfl
theorem decode_jal71 : decodeInstruction 0x05c000ef#32 = some (.base (.JAL .x1 92#21)) := rfl
theorem decode_jal77 : decodeInstruction 0x044000ef#32 = some (.base (.JAL .x1 68#21)) := rfl

theorem unrankL_digit_A (l : Fin 4) (r : Nat) (c : Fin (htL l)) (hc : c.val < rkA l) :
    unrankL l r c = htW l - 1 -
      (half (htW l) (rkA l) (mfL l 0 r).1
        ((mfL l 0 r).2 / cnt (htW l) (rkB l) (htVerifyChains l - (mfL l 0 r).1))).getD c.val 0 := by
  unfold unrankL unrankList unrankE
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_append_left (by rw [half_length]; exact hc)]
  rw [List.getD_eq_getElem?_getD]
  cases h : (half (htW l) (rkA l) (mfL l 0 r).1
      ((mfL l 0 r).2 / cnt (htW l) (rkB l) (htVerifyChains l - (mfL l 0 r).1)))[c.val]? with
  | none =>
    exfalso; rw [List.getElem?_eq_none_iff, half_length] at h; omega
  | some v => rfl

theorem unrankL_digit_B (l : Fin 4) (r : Nat) (c : Fin (htL l)) (hc : rkA l ≤ c.val) :
    unrankL l r c = htW l - 1 -
      (half (htW l) (rkB l) (htVerifyChains l - (mfL l 0 r).1)
        ((mfL l 0 r).2 % cnt (htW l) (rkB l) (htVerifyChains l - (mfL l 0 r).1))).getD (c.val - rkA l) 0 := by
  have hcL := c.isLt
  have hAB : htL l = rkA l + rkB l := by unfold rkA rkB; omega
  unfold unrankL unrankList unrankE
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_append_right (by rw [half_length]; exact hc),
    half_length, List.getD_eq_getElem?_getD]
  cases h : (half (htW l) (rkB l) (htVerifyChains l - (mfL l 0 r).1)
      ((mfL l 0 r).2 % cnt (htW l) (rkB l) (htVerifyChains l - (mfL l 0 r).1)))[c.val - rkA l]? with
  | none =>
    exfalso; rw [List.getElem?_eq_none_iff, half_length] at h; omega
  | some v => rfl

theorem wotsUnrank_spec {image : Image} {base : Word} (hcode : CodeAt image base UNRANKL_CODE)
    (l : Fin 4) (r : Nat) (hr : r < layerCount l)
    (s : MachineState) (hpc : s.pc = base) (hdp : DpTablesAt s)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l.val)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (r % 2 ^ 64))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64)) :
    ∃ st cyc t, st ≤ WOTS_UNRANK_STEPS ∧ cyc ≤ WOTS_UNRANK_CYCLES ∧ Steps image s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ c : Fin (htL l), t.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * c.val)) =
        BitVec.ofNat 64 (UnrankL.unrankL l r c)) ∧
      RegsPreserved wotsUnrankClob s t ∧
      MemEqOutside [(0x1500, 0x15B0)] s t := by
  have hC := layerC l
  have hAB := rkA_le_rkB l
  have hA : rkA l ≤ 11 := by
    rcases hC with ⟨_, _, hA, _⟩ | ⟨_, _, hA, _⟩ | ⟨_, _, hA, _⟩ <;> omega
  have hB11 : rkB l ≤ 11 := by
    rcases hC with ⟨_, _, _, hB, _⟩ | ⟨_, _, _, hB, _⟩ | ⟨_, _, _, hB, _⟩ <;> omega
  have hV : htVerifyChains l ≤ 552 := by
    rcases hC with ⟨_, _, _, _, hV, _⟩ | ⟨_, _, _, _, hV, _⟩ | ⟨_, _, _, _, hV, _⟩ <;> omega
  have hLsum : htL l = rkA l + rkB l := by unfold rkA rkB; omega
  have hL22 : rkA l + rkB l ≤ 22 := by omega
  have hlay : layerCount l < 2 ^ 128 := by fin_cases l <;> decide
  have hr128 : r < 2 ^ 128 := lt_trans hr hlay
  have h4 := hcode.2.1
  -- [0..2]: `addi t6, ra, 0; li t0, 2; bltu a0, t0, U01`
  have hpc0 : s.pc = base + BitVec.ofNat 64 (4 * 0) := by
    rw [hpc, show BitVec.ofNat 64 (4 * 0) = (0 : Word) from rfl]; exact (add_zero base).symm
  have hst0 := symRun_reloc uSym0 uIndep0 (uSub hcode 0 3 uBlk0 rfl (by decide)) s hpc0
    (by simp [Result.obligs, uSym0.res, Oblig.all])
  set s1 := uSym0.res.st.toState s (uSym0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 0) - 0x1000#64)) with hs1
  have hreg1 : RegsPreserved [.x5, .x31] s s1 := SymState.regsPreserved (by decide) s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hs1_31 : s1.getReg .x31 = s.getReg .x1 := by
    rw [hs1, SymState.toState_getReg]; simp [uSym0.res, RegFile.get, E.eval]
  have hs1_5 : s1.getReg .x5 = BitVec.ofNat 64 2 := by
    rw [hs1, SymState.toState_getReg]; simp [uSym0.res, RegFile.get, E.eval]
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 l.val := (hreg1 .x10 (by decide)).trans ha0
  have hl4 := l.isLt
  -- params: reach UGO `[30]` (L2 `[3..12]`, L01 `[13..21]`, L3 `[3]` + `[22..29]`)
  have hpar : ∃ stp s2, stp ≤ 13 ∧ Steps image s stp stp s2 ∧ s2.pc = base + BitVec.ofNat 64 (4 * 30) ∧
      s2.getReg .x16 = BitVec.ofNat 64 (htW l - 1) ∧ s2.getReg .x6 = BitVec.ofNat 64 (rkB l) ∧
      s2.getReg .x8 = BitVec.ofNat 64 (htVerifyChains l) ∧ s2.getReg .x7 = BitVec.ofNat 64 (rkA l) ∧
      s2.getReg .x14 = BitVec.ofNat 64 (dpR l) ∧
      s2.getReg .x15 = BitVec.ofNat 64 (dpST l) ∧ s2.getReg .x31 = s.getReg .x1 ∧
      RegsPreserved [.x5, .x6, .x7, .x8, .x14, .x15, .x16, .x31] s s2 ∧ (∀ a, s2.getMem a = s.getMem a) := by
    rcases hC with ⟨hl2, hW, hAv, hB, hVv, _, _, hR, hS, _⟩ | ⟨hl3, hW, hAv, hB, hVv, _, _, hR, hS, _⟩ |
      ⟨hl01, hW, hAv, hB, hVv, _, _, hR, hS, _⟩
    · -- L2: [2] falls through, [3] falls through, P2 [4..12] jumps to [30]
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 3) := by
        rw [hs1, SymState.toState_pc]
        simp only [uSym0.res, E.eval, BinOp.eval, CmpOp.eval, ha0, hl2]
        exact bv_reloc_off base _ _ _ (by decide)
      have hst0b := symRun_reloc uSym0b uIndep0b (uSub hcode 3 1 uBlk0b rfl (by decide)) s1 hs1_pc
        (by simp [Result.obligs, uSym0b.res, Oblig.all])
      set s1b := uSym0b.res.st.toState s1 (uSym0b.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 3) - 0x1000#64))
        with hs1b
      have hreg1b : RegsPreserved [] s1 s1b := SymState.regsPreserved (by decide) s1 _
      have hs1b_pc : s1b.pc = base + BitVec.ofNat 64 (4 * 4) := by
        rw [hs1b, SymState.toState_pc]
        simp only [uSym0b.res, E.eval, CmpOp.eval, hs1_10, hs1_5, hl2]
        exact bv_reloc_off base _ _ _ (by decide)
      have hstP := symRun_reloc uSymP2 uIndepP2 (uSub hcode 4 9 uBlkP2 rfl (by decide)) s1b hs1b_pc
        (by simp [Result.obligs, uSymP2.res, Oblig.all])
      set s2 := uSymP2.res.st.toState s1b (uSymP2.res.pc.eval s1b + (base + BitVec.ofNat 64 (4 * 4) - 0x1000#64))
        with hs2
      have hreg2 : RegsPreserved [.x6, .x7, .x8, .x14, .x15, .x16] s1b s2 := SymState.regsPreserved (by decide) s1b _
      refine ⟨_, s2, by simp [uSym0.res, uSym0b.res, uSymP2.res],
        Steps.of_eq ((hst0.trans hst0b).trans hstP) rfl (by simp [uSym0.res, uSym0b.res, uSymP2.res]),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hreg2 .x31 (by decide), hreg1b .x31 (by decide), hs1_31],
        RegsPreserved.trans (c := [.x5, .x6, .x7, .x8, .x14, .x15, .x16, .x31])
          (RegsPreserved.trans (c := [.x5, .x6, .x7, .x8, .x14, .x15, .x16, .x31]) hreg1 hreg1b
            (by decide) (by decide)) hreg2 (by decide) (by decide),
        fun a => (SymState.memEq_of_nil rfl s1b _ a).trans ((SymState.memEq_of_nil rfl s1 _ a).trans (hmem1 a))⟩
      · rw [hs2, SymState.toState_pc]; simp only [uSymP2.res, E.eval]
        exact bv_reloc_off base _ _ _ (by decide)
      all_goals (rw [hs2, SymState.toState_getReg]
                 simp only [uSymP2.res, RegFile.get, E.eval, hW, hB, hVv, hS, hR, hAv]
                 try rfl)
    · -- L3: [2] falls through, [3] jumps to U3 [22], P3 [22..29] falls into [30]
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 3) := by
        rw [hs1, SymState.toState_pc]
        simp only [uSym0.res, E.eval, BinOp.eval, CmpOp.eval, ha0, hl3]
        exact bv_reloc_off base _ _ _ (by decide)
      have hst0b := symRun_reloc uSym0b uIndep0b (uSub hcode 3 1 uBlk0b rfl (by decide)) s1 hs1_pc
        (by simp [Result.obligs, uSym0b.res, Oblig.all])
      set s1b := uSym0b.res.st.toState s1 (uSym0b.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 3) - 0x1000#64))
        with hs1b
      have hreg1b : RegsPreserved [] s1 s1b := SymState.regsPreserved (by decide) s1 _
      have hs1b_pc : s1b.pc = base + BitVec.ofNat 64 (4 * 22) := by
        rw [hs1b, SymState.toState_pc]
        simp only [uSym0b.res, E.eval, CmpOp.eval, hs1_10, hs1_5, hl3]
        exact bv_reloc_off base _ _ _ (by decide)
      have hstP := symRun_reloc uSymP3 uIndepP3 (uSub hcode 22 8 uBlkP3 rfl (by decide)) s1b hs1b_pc
        (by simp [Result.obligs, uSymP3.res, Oblig.all])
      set s2 := uSymP3.res.st.toState s1b (uSymP3.res.pc.eval s1b + (base + BitVec.ofNat 64 (4 * 22) - 0x1000#64))
        with hs2
      have hreg2 : RegsPreserved [.x6, .x7, .x8, .x14, .x15, .x16] s1b s2 := SymState.regsPreserved (by decide) s1b _
      refine ⟨_, s2, by simp [uSym0.res, uSym0b.res, uSymP3.res],
        Steps.of_eq ((hst0.trans hst0b).trans hstP) rfl (by simp [uSym0.res, uSym0b.res, uSymP3.res]),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hreg2 .x31 (by decide), hreg1b .x31 (by decide), hs1_31],
        RegsPreserved.trans (c := [.x5, .x6, .x7, .x8, .x14, .x15, .x16, .x31])
          (RegsPreserved.trans (c := [.x5, .x6, .x7, .x8, .x14, .x15, .x16, .x31]) hreg1 hreg1b
            (by decide) (by decide)) hreg2 (by decide) (by decide),
        fun a => (SymState.memEq_of_nil rfl s1b _ a).trans ((SymState.memEq_of_nil rfl s1 _ a).trans (hmem1 a))⟩
      · rw [hs2, SymState.toState_pc]; simp only [uSymP3.res, E.eval]
        exact bv_reloc_off base _ _ _ (by decide)
      all_goals (rw [hs2, SymState.toState_getReg]
                 simp only [uSymP3.res, RegFile.get, E.eval, hW, hB, hVv, hS, hR, hAv]
                 try rfl)
    · -- L0 / L1: [2] jumps to U01 [13], P01 [13..21] jumps to [30]
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 13) := by
        rw [hs1, SymState.toState_pc]
        rcases (show l.val = 0 ∨ l.val = 1 by omega) with h0 | h0 <;>
        · simp only [uSym0.res, E.eval, BinOp.eval, CmpOp.eval, ha0, h0]
          exact bv_reloc_off base _ _ _ (by decide)
      have hstP := symRun_reloc uSymP01 uIndepP01 (uSub hcode 13 9 uBlkP01 rfl (by decide)) s1 hs1_pc
        (by simp [Result.obligs, uSymP01.res, Oblig.all])
      set s2 := uSymP01.res.st.toState s1 (uSymP01.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 13) - 0x1000#64))
        with hs2
      have hreg2 : RegsPreserved [.x6, .x7, .x8, .x14, .x15, .x16] s1 s2 := SymState.regsPreserved (by decide) s1 _
      refine ⟨_, s2, by simp [uSym0.res, uSymP01.res],
        Steps.of_eq (hst0.trans hstP) rfl (by simp [uSym0.res, uSymP01.res]),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hreg2 .x31 (by decide), hs1_31],
        RegsPreserved.trans (c := [.x5, .x6, .x7, .x8, .x14, .x15, .x16, .x31]) hreg1 hreg2 (by decide) (by decide),
        fun a => (SymState.memEq_of_nil rfl s1 _ a).trans (hmem1 a)⟩
      · rw [hs2, SymState.toState_pc]; simp only [uSymP01.res, E.eval]
        exact bv_reloc_off base _ _ _ (by decide)
      all_goals (rw [hs2, SymState.toState_getReg]
                 simp only [uSymP01.res, RegFile.get, E.eval, hW, hB, hVv, hS, hR, hAv]
                 try rfl)
  obtain ⟨stp, s2, hstp, hst2, hs2_pc, g16, g6, g8, g7, g14, g15, g31, hreg2, hmem2⟩ := hpar
  have g10 : s2.getReg .x10 = BitVec.ofNat 64 l.val := (hreg2 .x10 (by decide)).trans ha0
  have g11 : s2.getReg .x11 = BitVec.ofNat 64 (r % 2 ^ 64) := (hreg2 .x11 (by decide)).trans ha1
  have g12 : s2.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64) := (hreg2 .x12 (by decide)).trans ha2
  have hdp2 : DpTablesAt s2 := hdp.of_getMem_eq fun a _ _ => hmem2 a
  -- [30..36] table pointers
  have hstG := symRun_reloc uSymGo uIndepGo (uSub hcode 30 7 uBlkGo rfl (by decide)) s2 hs2_pc
    (by simp [Result.obligs, uSymGo.res, Oblig.all])
  set s3 := uSymGo.res.st.toState s2 (uSymGo.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 30) - 0x1000#64)) with hs3
  have hreg3 : RegsPreserved [.x5, .x13, .x17, .x29] s2 s3 := SymState.regsPreserved (by decide) s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil rfl s2 _
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 37) := by
    rw [hs3, SymState.toState_pc]; simp only [uSymGo.res, E.eval]
    exact bv_reloc_off base _ _ _ (by decide)
  obtain ⟨hR0, _, _, _, _, hE0⟩ := dpEnt_bounds l (rkB l) (htVerifyChains l) le_rfl le_rfl
  unfold ADDR_DP_END at hE0
  have hs3_13 : s3.getReg .x13 = BitVec.ofNat 64 (dpEnt l (rkA l) 0) := by
    rw [hs3, SymState.toState_getReg]
    simp only [uSymGo.res, RegFile.get, E.eval, BinOp.eval, g7, g14, g15, bv_ofNat_mul, bv_ofNat_add]
    unfold dpEnt; congr 1; ring
  have hs3_29 : s3.getReg .x29 = BitVec.ofNat 64 (dpEnt l (rkB l) (htVerifyChains l - 0)) := by
    rw [hs3, SymState.toState_getReg]
    simp only [uSymGo.res, RegFile.get, E.eval, BinOp.eval, g6, g8, g14, g15, bv_ofNat_mul, bv_ofNat_add]
    rw [bv_shl3 _ (by omega), bv_ofNat_add, Nat.sub_zero]
    congr 1; unfold dpEnt; ring
  have hs3_17 : s3.getReg .x17 = BitVec.ofNat 64 0 := by
    rw [hs3, SymState.toState_getReg]; simp [uSymGo.res, RegFile.get, E.eval]
  -- [37..51] scan
  obtain ⟨stf, cyf, s4, hstf, hcyf, hst4, hs4_pc, hs4_17, hs4_11, hs4_12, hs4_6, _, hpV, hpblk, hreg4, hmem4⟩ :=
    uf_loop (uSub hcode 37 5 uBlkF1 rfl (by decide)) (uSub hcode 42 1 uBlkF2 rfl (by decide))
      (uSub hcode 43 1 uBlkF3 rfl (by decide)) (uSub hcode 44 8 uBlkSub rfl (by decide)) l
      (htVerifyChains l + 1) 0 r s3 (by omega) (by rw [tailSum_zero l]; exact hr) hr128 hs3_pc hs3_17
      hs3_13 hs3_29 ((hreg3 .x11 (by decide)).trans g11) ((hreg3 .x12 (by decide)).trans g12)
      (hdp2.of_getMem_eq fun a _ _ => hmem3 a)
  set p := mfL l 0 r with hp
  set cA := cnt (htW l) (rkA l) p.1 with hcA
  set cB := cnt (htW l) (rkB l) (htVerifyChains l - p.1) with hcB
  have hcB63 : cB < 2 ^ 63 := cnt_lt63 l _ _ le_rfl
  have hcA64 : cA < 2 ^ 64 := cnt_lt64 l _ _ hAB
  have hpblk' : p.2 < cA * cB := hpblk
  have hcBpos : 0 < cB := by
    rcases Nat.eq_zero_or_pos cB with h | h
    · rw [h, Nat.mul_zero] at hpblk'; omega
    · exact h
  have hhi : p.2 / 2 ^ 64 < cB := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc p.2 < cA * cB := hpblk'
      _ ≤ 2 ^ 64 * cB := Nat.mul_le_mul_right _ hcA64.le
      _ = cB * 2 ^ 64 := Nat.mul_comm _ _
  have hq : p.2 / cB < cA := by rw [Nat.div_lt_iff_lt_mul hcBpos]; exact hpblk'
  -- [52..54]
  have hstD := symRun_reloc uSymFd uIndepFd (uSub hcode 52 3 uBlkFd rfl (by decide)) s4 hs4_pc
    (by simp [Result.obligs, uSymFd.res, Oblig.all])
  set s5 := uSymFd.res.st.toState s4 (uSymFd.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 52) - 0x1000#64)) with hs5
  have hreg5 : RegsPreserved [.x10, .x12, .x28] s4 s5 := SymState.regsPreserved (by decide) s4 _
  have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil rfl s4 _
  have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 55) := by
    rw [hs5, SymState.toState_pc]; simp only [uSymFd.res, E.eval]
    exact bv_reloc_off base _ _ _ (by decide)
  have f10 : s4.getReg .x10 = BitVec.ofNat 64 l.val := by
    rw [hreg4 .x10 (by decide), hreg3 .x10 (by decide), g10]
  have hs5_28 : s5.getReg .x28 = BitVec.ofNat 64 l.val := by
    rw [hs5, SymState.toState_getReg]; simp only [uSymFd.res, RegFile.get, E.eval, f10, BitVec.add_zero]
  have hs5_10 : s5.getReg .x10 = BitVec.ofNat 64 (p.2 / 2 ^ 64) := by
    rw [hs5, SymState.toState_getReg]; simp only [uSymFd.res, RegFile.get, E.eval, hs4_12, BitVec.add_zero]
  have hs5_12 : s5.getReg .x12 = BitVec.ofNat 64 cB := by
    rw [hs5, SymState.toState_getReg]; simp only [uSymFd.res, RegFile.get, E.eval, hs4_6, BitVec.add_zero]
  have hs5_11 : s5.getReg .x11 = BitVec.ofNat 64 (p.2 % 2 ^ 64) := by rw [hreg5 .x11 (by decide), hs4_11]
  -- [55] jal ra, divmod128_64 (word 79)
  have hfj1 : fetch image s5 = some (.base (.JAL .x1 96#21)) := by
    rw [CodeAt.fetch_at hcode 55 0x060000ef#32 (by decide) s5 hs5_pc, decode_jal55]
  have hstJ1 := Steps.of_jal_ra hfj1
  set s5a := (s5.setReg .x1 (s5.pc + 4#64)).setPC (s5.pc + signExtend21 96#21) with hs5a
  have hdmc : CodeAt image (base + BitVec.ofNat 64 (4 * 79)) CODE_divmod128_64 := by
    have h := CodeAt.sub hcode 79 15 (by rw [UNRANKL_CODE_length]; decide)
    rwa [show (UNRANKL_CODE.drop 79).take 15 = CODE_divmod128_64 by decide] at h
  obtain ⟨std, cyd, s6, hstd, hcyd, hst6, hs6_pc, hs6_10, hs6_11, hreg6, hmem6⟩ :=
    divmod128_64_spec hdmc (p.2 / 2 ^ 64) (p.2 % 2 ^ 64) cB hhi hcB63 (Nat.mod_lt _ (by decide)) s5a
      (by rw [hs5a]; show s5.pc + signExtend21 96#21 = _
          rw [hs5_pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 55) + signExtend21 96#21 = BitVec.ofNat 64 (4 * 79) by decide])
      (by rw [hs5a, jal_getReg_ne _ _ _ (by decide), hs5_10])
      (by rw [hs5a, jal_getReg_ne _ _ _ (by decide), hs5_11])
      (by rw [hs5a, jal_getReg_ne _ _ _ (by decide), hs5_12])
  have hsplit : p.2 / 2 ^ 64 * 2 ^ 64 + p.2 % 2 ^ 64 = p.2 := by omega
  rw [hsplit] at hs6_10 hs6_11
  have hs6_pc' : s6.pc = base + BitVec.ofNat 64 (4 * 56) := by
    rw [hs6_pc, hs5a, jal_getReg_x1, hs5_pc, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 55) + 4#64 = BitVec.ofNat 64 (4 * 56) by decide]
    exact bv_pc_align h4 56 (by decide)
  have r6 : ∀ rr : Reg, rr ≠ .x1 → rr ∉ divmod128_64Clob → s6.getReg rr = s5.getReg rr := fun rr h1 h2 => by
    rw [hreg6 rr h2, hs5a, jal_getReg_ne _ _ _ h1]
  have hmem6' : ∀ a, s6.getMem a = s.getMem a := fun a => by
    rw [hmem6 a, hs5a, jal_getMem, hmem5 a, hmem4 a, hmem3 a, hmem2 a]
  -- registers carried to s6
  have k8 : s6.getReg .x8 = BitVec.ofNat 64 (htVerifyChains l) := by
    rw [r6 .x8 (by decide) (by decide), hreg5 .x8 (by decide), hreg4 .x8 (by decide), hreg3 .x8 (by decide), g8]
  have k17 : s6.getReg .x17 = BitVec.ofNat 64 p.1 := by
    rw [r6 .x17 (by decide) (by decide), hreg5 .x17 (by decide), hs4_17]
  have k28 : s6.getReg .x28 = BitVec.ofNat 64 l.val := by rw [r6 .x28 (by decide) (by decide), hs5_28]
  have k14 : s6.getReg .x14 = BitVec.ofNat 64 (dpR l) := by
    rw [r6 .x14 (by decide) (by decide), hreg5 .x14 (by decide), hreg4 .x14 (by decide), hreg3 .x14 (by decide), g14]
  have k15 : s6.getReg .x15 = BitVec.ofNat 64 (dpST l) := by
    rw [r6 .x15 (by decide) (by decide), hreg5 .x15 (by decide), hreg4 .x15 (by decide), hreg3 .x15 (by decide), g15]
  have k16 : s6.getReg .x16 = BitVec.ofNat 64 (htW l - 1) := by
    rw [r6 .x16 (by decide) (by decide), hreg5 .x16 (by decide), hreg4 .x16 (by decide), hreg3 .x16 (by decide), g16]
  have k31 : s6.getReg .x31 = s.getReg .x1 := by
    rw [r6 .x31 (by decide) (by decide), hreg5 .x31 (by decide), hreg4 .x31 (by decide), hreg3 .x31 (by decide), g31]
  -- [56..66]: reach UB [67] with a0 = rkB, s0 = rkA, a1 = V - sA, a2 = rB, t5 = q
  have hA1 : ∃ sta s7, sta ≤ 11 ∧ Steps image s6 sta sta s7 ∧ s7.pc = base + BitVec.ofNat 64 (4 * 67) ∧
      s7.getReg .x10 = BitVec.ofNat 64 (rkB l) ∧ s7.getReg .x8 = BitVec.ofNat 64 (rkA l) ∧
      s7.getReg .x11 = BitVec.ofNat 64 (htVerifyChains l - p.1) ∧
      s7.getReg .x12 = BitVec.ofNat 64 (p.2 % cB) ∧ s7.getReg .x30 = BitVec.ofNat 64 (p.2 / cB) ∧
      RegsPreserved [.x5, .x8, .x10, .x11, .x12, .x30] s6 s7 ∧ (∀ a, s7.getMem a = s6.getMem a) := by
    have hstA := symRun_reloc uSymA1 uIndepA1 (uSub hcode 56 7 uBlkA1 rfl (by decide)) s6 hs6_pc'
      (by simp [Result.obligs, uSymA1.res, Oblig.all])
    set s7 := uSymA1.res.st.toState s6 (uSymA1.res.pc.eval s6 + (base + BitVec.ofNat 64 (4 * 56) - 0x1000#64))
      with hs7
    have hreg7 : RegsPreserved [.x5, .x8, .x10, .x11, .x12, .x30] s6 s7 := SymState.regsPreserved (by decide) s6 _
    have hmem7 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil rfl s6 _
    have e11 : s7.getReg .x11 = BitVec.ofNat 64 (htVerifyChains l - p.1) := by
      rw [hs7, SymState.toState_getReg]; simp only [uSymA1.res, RegFile.get, E.eval, BinOp.eval, k8, k17]
      exact bv_ofNat_sub hpV (by omega)
    have e12 : s7.getReg .x12 = BitVec.ofNat 64 (p.2 % cB) := by
      rw [hs7, SymState.toState_getReg]; simp only [uSymA1.res, RegFile.get, E.eval, BinOp.eval, hs6_11, BitVec.add_zero]
    have e30 : s7.getReg .x30 = BitVec.ofNat 64 (p.2 / cB) := by
      rw [hs7, SymState.toState_getReg]; simp only [uSymA1.res, RegFile.get, E.eval, BinOp.eval, hs6_10, BitVec.add_zero]
    have e10 : s7.getReg .x10 = BitVec.ofNat 64 10 := by
      rw [hs7, SymState.toState_getReg]; simp [uSymA1.res, RegFile.get, E.eval]
    have e8 : s7.getReg .x8 = BitVec.ofNat 64 10 := by
      rw [hs7, SymState.toState_getReg]; simp [uSymA1.res, RegFile.get, E.eval]
    have e5 : s7.getReg .x5 = BitVec.ofNat 64 3 := by
      rw [hs7, SymState.toState_getReg]; simp [uSymA1.res, RegFile.get, E.eval]
    have e28 : s7.getReg .x28 = BitVec.ofNat 64 l.val := by rw [hreg7 .x28 (by decide), k28]
    rcases hC with ⟨hl2, _, hAv, hB, _⟩ | ⟨hl3, _, hAv, hB, _⟩ | ⟨hl01, _, hAv, hB, _⟩
    · -- L2: [62] falls through to [63..65], which jump to UB
      have hs7_pc : s7.pc = base + BitVec.ofNat 64 (4 * 63) := by
        rw [hs7, SymState.toState_pc]; simp only [uSymA1.res, E.eval, CmpOp.eval, k28, hl2]
        exact bv_reloc_off base _ _ _ (by decide)
      have hstB := symRun_reloc uSymA2 uIndepA2 (uSub hcode 63 3 uBlkA2 rfl (by decide)) s7 hs7_pc
        (by simp [Result.obligs, uSymA2.res, Oblig.all])
      set s8 := uSymA2.res.st.toState s7 (uSymA2.res.pc.eval s7 + (base + BitVec.ofNat 64 (4 * 63) - 0x1000#64))
        with hs8
      have hreg8 : RegsPreserved [.x5, .x10] s7 s8 := SymState.regsPreserved (by decide) s7 _
      refine ⟨_, s8, by simp [uSymA1.res, uSymA2.res], Steps.of_eq (hstA.trans hstB) rfl
          (by simp [uSymA1.res, uSymA2.res]), ?_, ?_, by rw [hreg8 .x8 (by decide), e8, hAv],
        by rw [hreg8 .x11 (by decide), e11], by rw [hreg8 .x12 (by decide), e12], by rw [hreg8 .x30 (by decide), e30],
        RegsPreserved.trans (c := [.x5, .x8, .x10, .x11, .x12, .x30]) hreg7 hreg8 (by decide) (by decide),
        fun a => (SymState.memEq_of_nil rfl s7 _ a).trans (hmem7 a)⟩
      · rw [hs8, SymState.toState_pc]; simp only [uSymA2.res, E.eval, CmpOp.eval, e28, hl2]
        exact bv_reloc_off base _ _ _ (by decide)
      · rw [hs8, SymState.toState_getReg]; simp [uSymA2.res, RegFile.get, E.eval, hB]
    · -- L3: [62] jumps to UB
      have hs7_pc : s7.pc = base + BitVec.ofNat 64 (4 * 67) := by
        rw [hs7, SymState.toState_pc]; simp only [uSymA1.res, E.eval, CmpOp.eval, k28, hl3]
        exact bv_reloc_off base _ _ _ (by decide)
      refine ⟨_, s7, by simp [uSymA1.res], Steps.of_eq hstA rfl (by simp [uSymA1.res]), hs7_pc,
        by rw [e10, hB], by rw [e8, hAv], e11, e12, e30, hreg7, hmem7⟩
    · -- L0 / L1: [62] and [65] fall through, [66] sets s0 = 11
      have hs7_pc : s7.pc = base + BitVec.ofNat 64 (4 * 63) := by
        rw [hs7, SymState.toState_pc]
        rcases (show l.val = 0 ∨ l.val = 1 by omega) with h0 | h0 <;>
        · simp only [uSymA1.res, E.eval, CmpOp.eval, k28, h0]
          exact bv_reloc_off base _ _ _ (by decide)
      have hstB := symRun_reloc uSymA2 uIndepA2 (uSub hcode 63 3 uBlkA2 rfl (by decide)) s7 hs7_pc
        (by simp [Result.obligs, uSymA2.res, Oblig.all])
      set s8 := uSymA2.res.st.toState s7 (uSymA2.res.pc.eval s7 + (base + BitVec.ofNat 64 (4 * 63) - 0x1000#64))
        with hs8
      have hreg8 : RegsPreserved [.x5, .x10] s7 s8 := SymState.regsPreserved (by decide) s7 _
      have hs8_pc : s8.pc = base + BitVec.ofNat 64 (4 * 66) := by
        rw [hs8, SymState.toState_pc]
        rcases (show l.val = 0 ∨ l.val = 1 by omega) with h0 | h0 <;>
        · simp only [uSymA2.res, E.eval, CmpOp.eval, e28, h0]
          exact bv_reloc_off base _ _ _ (by decide)
      have hstC := symRun_reloc uSymA3 uIndepA3 (uSub hcode 66 1 uBlkA3 rfl (by decide)) s8 hs8_pc
        (by simp [Result.obligs, uSymA3.res, Oblig.all])
      set s9 := uSymA3.res.st.toState s8 (uSymA3.res.pc.eval s8 + (base + BitVec.ofNat 64 (4 * 66) - 0x1000#64))
        with hs9
      have hreg9 : RegsPreserved [.x8] s8 s9 := SymState.regsPreserved (by decide) s8 _
      refine ⟨_, s9, by simp [uSymA1.res, uSymA2.res, uSymA3.res], Steps.of_eq ((hstA.trans hstB).trans hstC) rfl
          (by simp [uSymA1.res, uSymA2.res, uSymA3.res]), ?_, ?_, ?_,
        by rw [hreg9 .x11 (by decide), hreg8 .x11 (by decide), e11],
        by rw [hreg9 .x12 (by decide), hreg8 .x12 (by decide), e12],
        by rw [hreg9 .x30 (by decide), hreg8 .x30 (by decide), e30],
        RegsPreserved.trans (c := [.x5, .x8, .x10, .x11, .x12, .x30])
          (RegsPreserved.trans (c := [.x5, .x8, .x10, .x11, .x12, .x30]) hreg7 hreg8 (by decide) (by decide))
          hreg9 (by decide) (by decide),
        fun a => (SymState.memEq_of_nil rfl s8 _ a).trans ((SymState.memEq_of_nil rfl s7 _ a).trans (hmem7 a))⟩
      · rw [hs9, SymState.toState_pc]; simp only [uSymA3.res, E.eval]
        exact bv_reloc_off base _ _ _ (by decide)
      · rw [hreg9 .x10 (by decide), hs8, SymState.toState_getReg]; simp [uSymA2.res, RegFile.get, E.eval, hB]
      · rw [hs9, SymState.toState_getReg]; simp [uSymA3.res, RegFile.get, E.eval, hAv]
  obtain ⟨sta, s7, hsta, hst7, hs7_pc, hs7_10, hs7_8, hs7_11, hs7_12, hs7_30, hreg7, hmem7⟩ := hA1
  -- [67..70] out = 0x1500 + 8 * rkA
  have hstC := symRun_reloc uSymC1 uIndepC1 (uSub hcode 67 4 uBlkC1 rfl (by decide)) s7 hs7_pc
    (by simp [Result.obligs, uSymC1.res, Oblig.all])
  set s8 := uSymC1.res.st.toState s7 (uSymC1.res.pc.eval s7 + (base + BitVec.ofNat 64 (4 * 67) - 0x1000#64)) with hs8
  have hreg8 : RegsPreserved [.x5, .x13] s7 s8 := SymState.regsPreserved (by decide) s7 _
  have hs8_pc : s8.pc = base + BitVec.ofNat 64 (4 * 71) := by
    rw [hs8, SymState.toState_pc]; simp only [uSymC1.res, E.eval]
    exact bv_reloc_off base _ _ _ (by decide)
  have hs8_13 : s8.getReg .x13 = BitVec.ofNat 64 (0x1500 + 8 * rkA l) := by
    have hA2 : rkA l = 10 ∨ rkA l = 11 := by
      rcases hC with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> omega
    rw [hs8, SymState.toState_getReg]
    rcases hA2 with h | h <;>
    · simp only [uSymC1.res, RegFile.get, E.eval, BinOp.eval, hs7_8, h]
      try decide
  have m8 : RegsPreserved [.x5, .x8, .x10, .x11, .x12, .x13, .x30] s6 s8 :=
    RegsPreserved.trans (c := [.x5, .x8, .x10, .x11, .x12, .x13, .x30]) hreg7 hreg8 (by decide) (by decide)
  have hmem8 : ∀ a, s8.getMem a = s.getMem a := fun a => by
    rw [hs8, SymState.memEq_of_nil rfl s7 _ a, hmem7 a, hmem6' a]
  -- [71] jal ra, unrank_half (half B at 0x1500 + 8 * rkA)
  have hfj2 : fetch image s8 = some (.base (.JAL .x1 92#21)) := by
    rw [CodeAt.fetch_at hcode 71 0x05c000ef#32 (by decide) s8 hs8_pc, decode_jal71]
  have hstJ2 := Steps.of_jal_ra hfj2
  set s8a := (s8.setReg .x1 (s8.pc + 4#64)).setPC (s8.pc + signExtend21 92#21) with hs8a
  have hhc : CodeAt image (base + BitVec.ofNat 64 (4 * 94)) UNRANK_HALF_CODE := uSub hcode 94 19 _ rfl (by decide)
  have hdp8 : DpTablesAt s8a := hdp.of_getMem_eq fun a _ _ => by rw [hs8a, jal_getMem, hmem8 a]
  have hs8a_pc : s8a.pc = base + BitVec.ofNat 64 (4 * 94) := by
    rw [hs8a]; show s8.pc + signExtend21 92#21 = _
    rw [hs8_pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 71) + signExtend21 92#21 = BitVec.ofNat 64 (4 * 94) by decide]
  obtain ⟨sth1, cyh1, s9, hsth1, hcyh1, hst9, hs9_pc, hs9_dig, hreg9, hmem9⟩ :=
    unrankHalf_spec hhc l (rkB l) (htVerifyChains l - p.1) (p.2 % cB) (0x1500 + 8 * rkA l) le_rfl (by omega)
      (Nat.mod_lt _ hcBpos) (by omega) (by omega) (by omega) s8a hs8a_pc hdp8
      (by rw [hs8a, jal_getReg_ne _ _ _ (by decide), hreg8 .x10 (by decide), hs7_10])
      (by rw [hs8a, jal_getReg_ne _ _ _ (by decide), hreg8 .x11 (by decide), hs7_11])
      (by rw [hs8a, jal_getReg_ne _ _ _ (by decide), hreg8 .x12 (by decide), hs7_12])
      (by rw [hs8a, jal_getReg_ne _ _ _ (by decide), hs8_13])
      (by rw [hs8a, jal_getReg_ne _ _ _ (by decide), m8 .x14 (by decide), k14])
      (by rw [hs8a, jal_getReg_ne _ _ _ (by decide), m8 .x15 (by decide), k15])
      (by rw [hs8a, jal_getReg_ne _ _ _ (by decide), m8 .x16 (by decide), k16])
  have hs9_pc' : s9.pc = base + BitVec.ofNat 64 (4 * 72) := by
    rw [hs9_pc, hs8a, jal_getReg_x1, hs8_pc, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 71) + 4#64 = BitVec.ofNat 64 (4 * 72) by decide]
    exact bv_pc_align h4 72 (by decide)
  have r9 : ∀ rr : Reg, rr ≠ .x1 → rr ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29] →
      s9.getReg rr = s8.getReg rr := fun rr h1 h2 => by rw [hreg9 rr h2, hs8a, jal_getReg_ne _ _ _ h1]
  -- [72..76] half A arguments
  have hstC2 := symRun_reloc uSymC2 uIndepC2 (uSub hcode 72 5 uBlkC2 rfl (by decide)) s9 hs9_pc'
    (by simp [Result.obligs, uSymC2.res, Oblig.all])
  set s10 := uSymC2.res.st.toState s9 (uSymC2.res.pc.eval s9 + (base + BitVec.ofNat 64 (4 * 72) - 0x1000#64))
    with hs10
  have hreg10 : RegsPreserved [.x10, .x11, .x12, .x13] s9 s10 := SymState.regsPreserved (by decide) s9 _
  have hmem10 : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil rfl s9 _
  have hs10_pc : s10.pc = base + BitVec.ofNat 64 (4 * 77) := by
    rw [hs10, SymState.toState_pc]; simp only [uSymC2.res, E.eval]
    exact bv_reloc_off base _ _ _ (by decide)
  have q8 : s9.getReg .x8 = BitVec.ofNat 64 (rkA l) := by
    rw [r9 .x8 (by decide) (by decide), hreg8 .x8 (by decide), hs7_8]
  have q17 : s9.getReg .x17 = BitVec.ofNat 64 p.1 := by
    rw [r9 .x17 (by decide) (by decide), m8 .x17 (by decide), k17]
  have q30 : s9.getReg .x30 = BitVec.ofNat 64 (p.2 / cB) := by
    rw [r9 .x30 (by decide) (by decide), hreg8 .x30 (by decide), hs7_30]
  -- [77] jal ra, unrank_half (half A at 0x1500)
  have hfj3 : fetch image s10 = some (.base (.JAL .x1 68#21)) := by
    rw [CodeAt.fetch_at hcode 77 0x044000ef#32 (by decide) s10 hs10_pc, decode_jal77]
  have hstJ3 := Steps.of_jal_ra hfj3
  set s10a := (s10.setReg .x1 (s10.pc + 4#64)).setPC (s10.pc + signExtend21 68#21) with hs10a
  have hs10a_pc : s10a.pc = base + BitVec.ofNat 64 (4 * 94) := by
    rw [hs10a]; show s10.pc + signExtend21 68#21 = _
    rw [hs10_pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 77) + signExtend21 68#21 = BitVec.ofNat 64 (4 * 94) by decide]
  have hdp10 : DpTablesAt s10a := by
    apply hdp8.of_memEqOutside (ranges := [(0x1500 + 8 * rkA l, 0x1500 + 8 * rkA l + 8 * rkB l)])
    · intro a ha; rw [hs10a, jal_getMem, hmem10 a, hmem9 a ha]
    · intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [ADDR_DP_toNat]; omega
  obtain ⟨sth2, cyh2, s11, hsth2, hcyh2, hst11, hs11_pc, hs11_dig, hreg11, hmem11⟩ :=
    unrankHalf_spec hhc l (rkA l) p.1 (p.2 / cB) 0x1500 hAB hpV hq (by decide) (by omega) (by decide)
      s10a hs10a_pc hdp10
      (by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hs10, SymState.toState_getReg]
          simp only [uSymC2.res, RegFile.get, E.eval, BinOp.eval, q8, BitVec.add_zero])
      (by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hs10, SymState.toState_getReg]
          simp only [uSymC2.res, RegFile.get, E.eval, BinOp.eval, q17, BitVec.add_zero])
      (by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hs10, SymState.toState_getReg]
          simp only [uSymC2.res, RegFile.get, E.eval, BinOp.eval, q30, BitVec.add_zero])
      (by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hs10, SymState.toState_getReg]; simp [uSymC2.res, RegFile.get, E.eval])
      (by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hreg10 .x14 (by decide), r9 .x14 (by decide) (by decide),
            m8 .x14 (by decide), k14])
      (by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hreg10 .x15 (by decide), r9 .x15 (by decide) (by decide),
            m8 .x15 (by decide), k15])
      (by rw [hs10a, jal_getReg_ne _ _ _ (by decide), hreg10 .x16 (by decide), r9 .x16 (by decide) (by decide),
            m8 .x16 (by decide), k16])
  have hs11_pc' : s11.pc = base + BitVec.ofNat 64 (4 * 78) := by
    rw [hs11_pc, hs10a, jal_getReg_x1, hs10_pc, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 77) + 4#64 = BitVec.ofNat 64 (4 * 78) by decide]
    exact bv_pc_align h4 78 (by decide)
  have q31 : s11.getReg .x31 = s.getReg .x1 := by
    rw [hreg11 .x31 (by decide), hs10a, jal_getReg_ne _ _ _ (by decide), hreg10 .x31 (by decide),
      r9 .x31 (by decide) (by decide), m8 .x31 (by decide), k31]
  -- [78] jalr x0, 0(t6)
  have hstR := Steps.of_jalr_t6 hcode 78 (by decide) s11 hs11_pc'
  have jx1 : ∀ (u : MachineState) (v q : Word), RegsPreserved [.x1] u ((u.setReg .x1 v).setPC q) :=
    fun u v q rr hr => jal_getReg_ne u v q (fun h => hr (by simp [h]))
  have j1 : RegsPreserved [.x1] s5 s5a := by rw [hs5a]; exact jx1 _ _ _
  have j2 : RegsPreserved [.x1] s8 s8a := by rw [hs8a]; exact jx1 _ _ _
  have j3 : RegsPreserved [.x1] s10 s10a := by rw [hs10a]; exact jx1 _ _ _
  have hregAll : RegsPreserved wotsUnrankClob s s11 := by
    have t1 := RegsPreserved.trans (c := wotsUnrankClob) hreg2 hreg3 (by decide) (by decide)
    have t2 := RegsPreserved.trans (c := wotsUnrankClob) t1 hreg4 (fun _ h => h) (by decide)
    have t3 := RegsPreserved.trans (c := wotsUnrankClob) t2 hreg5 (fun _ h => h) (by decide)
    have t4 := RegsPreserved.trans (c := wotsUnrankClob) t3 j1 (fun _ h => h) (by decide)
    have t5 := RegsPreserved.trans (c := wotsUnrankClob) t4 hreg6 (fun _ h => h) (by decide)
    have t6 := RegsPreserved.trans (c := wotsUnrankClob) t5 hreg7 (fun _ h => h) (by decide)
    have t7 := RegsPreserved.trans (c := wotsUnrankClob) t6 hreg8 (fun _ h => h) (by decide)
    have t8 := RegsPreserved.trans (c := wotsUnrankClob) t7 j2 (fun _ h => h) (by decide)
    have t9 := RegsPreserved.trans (c := wotsUnrankClob) t8 hreg9 (fun _ h => h) (by decide)
    have t10 := RegsPreserved.trans (c := wotsUnrankClob) t9 hreg10 (fun _ h => h) (by decide)
    have t11 := RegsPreserved.trans (c := wotsUnrankClob) t10 j3 (fun _ h => h) (by decide)
    exact RegsPreserved.trans (c := wotsUnrankClob) t11 hreg11 (fun _ h => h) (by decide)
  have S1 := hst2.trans hstG
  have S2 := S1.trans hst4
  have S3 := S2.trans hstD
  have S4 := S3.trans hstJ1
  have S5 := S4.trans hst6
  have S6 := S5.trans hst7
  have S7 := S6.trans hstC
  have S8 := S7.trans hstJ2
  have S9 := S8.trans hst9
  have S10 := S9.trans hstC2
  have S11 := S10.trans hstJ3
  have S12 := S11.trans hst11
  have S13 := S12.trans hstR
  refine ⟨_, _, s11.setPC (s11.getReg .x31 &&& ~~~1#64), ?_, ?_, S13, ?_, ?_, ?_, ?_⟩
  · show _ ≤ 14000
    simp only [uSymGo.res, uSymFd.res, uSymC1.res, uSymC2.res]
    omega
  · show _ ≤ 18000
    simp only [uSymGo.res, uSymFd.res, uSymC1.res, uSymC2.res]
    omega
  · show s11.getReg .x31 &&& ~~~1#64 = _
    rw [q31]
  · intro c
    rw [MachineState.getMem_setPC, show (ADDR_WOTS_DIG : Word) = BitVec.ofNat 64 0x1500 from rfl, bv_ofNat_add]
    have hc := c.isLt
    by_cases hcA : c.val < rkA l
    · rw [hs11_dig c.val hcA, unrankL_digit_A l r c hcA]
    · rw [unrankL_digit_B l r c (by omega)]
      have hlt : 0x1500 + 8 * c.val < 2 ^ 64 := by omega
      rw [hmem11 _ (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; right
        rw [bv_ofNat_toNat_of_lt hlt]; omega), hs10a, jal_getMem, hmem10]
      have e : 0x1500 + 8 * c.val = 0x1500 + 8 * rkA l + 8 * (c.val - rkA l) := by omega
      rw [e, hs9_dig (c.val - rkA l) (by omega)]
  · intro rr hr; rw [MachineState.getReg_setPC]; exact hregAll rr hr
  · intro a ha
    have h0 := ha _ (List.mem_singleton_self _)
    rw [MachineState.getMem_setPC,
      hmem11 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
      hs10a, jal_getMem, hmem10 a,
      hmem9 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
      hs8a, jal_getMem, hmem8 a]

end ShrincsGolfCandidate.F5_2871.Machine.UnrankL
