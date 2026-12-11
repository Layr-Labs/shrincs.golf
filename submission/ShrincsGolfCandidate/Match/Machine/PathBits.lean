import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.Machine.Slot

/-!
# `path_slots`: the arithmetic

Three neighbouring words of the signature give 128 bits from any bit position; the rest is shifts. The rows of the data section are the lists `slotBits`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.PathP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

/-- 64 bits of `N` from bit `P`. -/
abbrev wd (N P : Nat) : Word := BitVec.ofNat 64 (N / 2 ^ P)

theorem wd_bit (N P i : Nat) : (wd N P).getLsbD i = (decide (i < 64) && N.testBit (P + i)) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_div_two_pow, Nat.add_comm]

theorem funnel (N P : Nat) : wd N (64 * (P / 64)) >>> (P % 64) ||| (wd N (64 * (P / 64) + 64) <<< 1) <<< (63 - P % 64) = wd N P := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, wd_bit, hi, decide_true, Bool.true_and]
  by_cases h : P % 64 + i < 64
  · have h2 : i < 63 - P % 64 ∨ i - (63 - P % 64) < 1 := by omega
    rw [show 64 * (P / 64) + (P % 64 + i) = P + i by omega]
    rcases h2 with h2 | h2 <;> simp [h, h2]
  · have h1 : ¬ i < 63 - P % 64 := by omega
    have h2 : ¬ i - (63 - P % 64) < 1 := by omega
    have h3 : i - (63 - P % 64) < 64 := by omega
    have h4 : i - (63 - P % 64) - 1 < 64 := by omega
    rw [show 64 * (P / 64) + 64 + (i - (63 - P % 64) - 1) = P + i by omega]
    simp [h, h1, h2, h3, h4]

/-- A path node without its matched bits: `120 - b` bits from bit `P`, and the top digit. -/
def val (N P b h : Nat) : Nat := h * 2 ^ 120 + N / 2 ^ P % 2 ^ (120 - b) * 2 ^ b

theorem val_bit {N P b h : Nat} (hb : b ≤ 19) (i : Nat) : (val N P b h).testBit i = if i < 120 then decide (b ≤ i) && N.testBit (P + (i - b)) else h.testBit (i - 120) := by
  have hlt : N / 2 ^ P % 2 ^ (120 - b) * 2 ^ b < 2 ^ 120 := by
    calc _ < 2 ^ (120 - b) * 2 ^ b := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
      _ = 2 ^ 120 := by rw [← pow_add]; congr 1; omega
  rw [val, Nat.mul_comm h, Nat.testBit_two_pow_mul_add _ hlt]
  split_ifs with hi
  · rw [Nat.testBit_mul_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm P]
    by_cases h1 : b ≤ i
    · simp [h1, show i - b < 120 - b by omega]
    · simp [h1]
  · rfl

theorem lo_word {N P b h : Nat} (hb : b ≤ 19) : wd N P <<< b = BitVec.ofNat 64 (val N P b h) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_shiftLeft, wd_bit, BitVec.getLsbD_ofNat, val_bit hb]
  simp only [ hi, decide_true, Bool.true_and, if_pos (show i < 120 by omega), show i - b < 64 by omega]
  by_cases h1 : b ≤ i
  · simp [h1, show ¬ i < b by omega]
  · simp [h1, show i < b by omega]

theorem hi_word {N P b h : Nat} (hb : b ≤ 19) :
    ((wd N (P + 64) <<< b ||| wd N P >>> 1 >>> (63 - b)) <<< 8) >>> 8 ||| BitVec.ofNat 64 h <<< 56 = BitVec.ofNat 64 (val N P b h / 2 ^ 64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, Nat.testBit_div_two_pow, val_bit hb, hi, decide_true,
    Bool.true_and]
  by_cases h1 : i < 56
  · have e1 : 8 + i - 8 = i := by omega
    simp only [e1, show 8 + i < 64 by omega, show ¬ 8 + i < 8 by omega, h1, show i + 64 < 120 by omega, show b ≤ i + 64 by omega, hi, decide_true, decide_false, Bool.true_and,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.or_false, if_true]
    by_cases h2 : i < b
    · simp only [h2, show 1 + (63 - b + i) < 64 by omega, decide_true, Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_or, Bool.true_and]
      congr 1; omega
    · simp only [h2, show ¬ 1 + (63 - b + i) < 64 by omega, show i - b < 64 by omega, decide_true, decide_false, Bool.not_false, Bool.false_and, Bool.or_false, Bool.true_and]
      congr 1; omega
  · simp [h1, show ¬ 8 + i < 64 by omega, show ¬ i + 64 < 120 by omega, show i - 56 < 64 by omega, show i + 64 - 120 = i - 56 by omega]

/-! ### Rows -/

/-- `slotBits` of a route. -/
def row (a b : Nat) : List Nat := (List.range (4 + (a + b))).map (ftsBits (4 + (a + b))) ++ (List.range 4).flatMap fun l =>
  (List.range (htHeight l - (if l = 1 then a else if l = 3 then b else 0) - 1 - if l = 3 then 1 else 0)).map fun j =>
    if j + 1 ≤ 1 then 0 else mBit l (htHeight l - (if l = 1 then a else if l = 3 then b else 0) - (j + 1))

theorem sh_lt (l lf : Nat) : shallow l lf < 2 := by unfold shallow; split_ifs <;> decide

theorem slotBits_eq (p : HTPos) : slotBits p = row (shallow 1 p.lf1.val) (shallow 3 p.lf3.val) := by
  have h0 : shallow 0 p.lf0.val = 0 := if_neg (Nat.not_le.mpr p.lf0.isLt)
  have h2 : shallow 2 p.lf2.val = 0 := if_neg (Nat.not_le.mpr p.lf2.isLt)
  have e : ∀ l < 4, shallow l (p.leafAt l) = if l = 1 then shallow 1 p.lf1.val else if l = 3 then shallow 3 p.lf3.val else 0 := by
    intro l hl
    interval_cases l
    exacts [h0, rfl, h2, rfl]
  unfold slotBits row
  refine congrArg₂ _ rfl ?_
  refine List.flatMap_congr fun l hl => ?_
  have hl4 := List.mem_range.mp hl
  simp only [layLen, layBits, pathLen, e l hl4]

/-- First bits of the slots, the end of the stream, and the bytes of the data section. -/
def offs (a b j : Nat) : Nat := (((row a b).take j).map fun x => 120 - x).sum
theorem row_ok : ∀ a < 2, ∀ b < 2, (∀ j < 36, offs a b (j + 1) = offs a b j + (120 - (row a b).getD j 0) ∧ offs a b j ≤ 4024) ∧ offs a b 36 = 4120 := by decide +kernel
theorem slotOff_eq (p : HTPos) (j : Nat) : slotOff p j = offs (shallow 1 p.lf1.val) (shallow 3 p.lf3.val) j := by rw [slotOff, slotBits_eq]; rfl

end ShrincsGolfCandidate.S2769.Machine.PathP
