import ShrincsGolfCandidate.Bgs4.Codebook

/-!
# WOTS carry

An accepted `H_wots` answer has zero bits on top of both digit words: `w0 < w^L0 < 2^(64 - wX l)` and, with the
last digit derived from the digit sum (`htW1 = w^(L1 - 1)`), `w1' < 474 · w^(L1 - 1) < 2^64`, so the top byte of
the 72-bit `w1'` (answer bits `128..135`) is zero. The signer of this scheme asks for these bits to equal a field
of the low word (`nodeLo0`) of the top tree's level-`8` authentication node `auth[3][8]` (the gate-carry node)
instead of zero; the verifier reads the field off the answer and puts it back into the node. This file has the
bit-level definitions and their algebra.

Layout inside the node word `x = nodeLo0 n` (node bits `i`; bits `0..15` are the gate carry):

| layer | from `w0` | from `w1'` (answer bits) | word bits |
| --- | --- | --- | --- |
| 0 | `[61, 64)` | `[128, 136)` | `[16, 27)` |
| 1 | `[61, 64)` | `[128, 136)` | `[27, 38)` |
| 2 | `[60, 64)` | `[128, 136)` | `[38, 50)` |
| 3 | `[60, 64)` | `[128, 136)` | `[50, 62)` |
-/

namespace ShrincsGolfCandidate.Bgs4.WotsCarry

open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook

/-- Bits taken from the top of the first digit word. -/
def wX (l : Nat) : Nat := if l < 2 then 3 else 4
/-- Bits taken from the top of the second (72-bit) digit word: its top byte. -/
def wY (_l : Nat) : Nat := 8
/-- First bit of layer `l`'s field inside the node word. -/
def wOff : Nat → Nat
  | 0 => 16
  | 1 => 27
  | 2 => 38
  | _ => 50

/-- Answer bits that a successful `decodeHWots l` forces to zero. -/
def wotsMask (l : Nat) : BitVec 256 :=
  ((BitVec.allOnes (wX l)).setWidth 256 <<< (64 - wX l)) |||
    ((BitVec.allOnes (wY l)).setWidth 256 <<< (136 - wY l))

/-- The pattern the signer of layer `l` asks for, given the node word `x`. -/
def wotsPat (l : Nat) (x : BitVec 64) : BitVec 256 :=
  (((x >>> wOff l).setWidth (wX l)).setWidth 256 <<< (64 - wX l)) |||
    (((x >>> (wOff l + wX l)).setWidth (wY l)).setWidth 256 <<< (136 - wY l))

/-- The node-word bits the verifier of layer `l` reads off an answer. -/
def wotsRest (l : Nat) (a : BitVec 256) : BitVec 64 :=
  (((a >>> (64 - wX l)).setWidth (wX l)).setWidth 64 <<< wOff l) |||
    (((a >>> (136 - wY l)).setWidth (wY l)).setWidth 64 <<< (wOff l + wX l))

/-- Node-word bits of layer `l`'s field. -/
def wSel (l : Nat) : BitVec 64 :=
  (BitVec.allOnes (wX l + wY l)).setWidth 64 <<< wOff l

/-- All WOTS-carried node-word bits: `[16, 62)`. -/
def CSEL : BitVec 64 := (BitVec.allOnes 46).setWidth 64 <<< 16

/-! ### Bit views -/

/-- Bit `i` of a field of `n` bits of `v` placed at bit `s` of a `W`-bit vector. -/
theorem field_getLsbD {m : Nat} (v : BitVec m) (n W s i : Nat) (hW : s + n ≤ W) :
    ((v.setWidth n).setWidth W <<< s).getLsbD i = (decide (s ≤ i ∧ i < s + n) && v.getLsbD (i - s)) := by
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  by_cases h1 : s ≤ i ∧ i < s + n
  · have a1 : i < W := by omega
    have a2 : ¬ i < s := by omega
    have a3 : i - s < W := by omega
    have a4 : i - s < n := by omega
    rw [decide_eq_true h1, decide_eq_true a1, decide_eq_false a2, decide_eq_true a3, decide_eq_true a4]
    rfl
  · rw [decide_eq_false h1]
    by_cases h2 : i < s
    · rw [decide_eq_true h2]; simp
    · have a4 : ¬ i - s < n := by omega
      rw [decide_eq_false a4]; simp

/-- Bit `i` of `n` ones placed at bit `s` of a `W`-bit vector. -/
theorem ones_getLsbD (n W s i : Nat) (hW : s + n ≤ W) :
    ((BitVec.allOnes n).setWidth W <<< s).getLsbD i = decide (s ≤ i ∧ i < s + n) := by
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases h1 : s ≤ i ∧ i < s + n
  · have a1 : i < W := by omega
    have a2 : ¬ i < s := by omega
    have a3 : i - s < W := by omega
    have a4 : i - s < n := by omega
    rw [decide_eq_true h1, decide_eq_true a1, decide_eq_false a2, decide_eq_true a3, decide_eq_true a4]
    rfl
  · rw [decide_eq_false h1]
    by_cases h2 : i < s
    · rw [decide_eq_true h2]; simp
    · have a4 : ¬ i - s < n := by omega
      rw [decide_eq_false a4]; simp

theorem wX_le (l : Nat) : wX l ≤ 4 := by unfold wX; split <;> omega
theorem wX_pos (l : Nat) : 1 ≤ wX l := by unfold wX; split <;> omega
theorem wY_le (l : Nat) : wY l ≤ 8 := by unfold wY; omega
theorem wY_pos (l : Nat) : 1 ≤ wY l := by unfold wY; omega
theorem wOff_le (l : Nat) : wOff l ≤ 50 := by unfold wOff; split <;> omega
theorem wOff_ge (l : Nat) : 16 ≤ wOff l := by unfold wOff; split <;> omega

theorem wotsMask_getLsbD (l i : Nat) :
    (wotsMask l).getLsbD i =
      (decide (64 - wX l ≤ i ∧ i < 64) || decide (136 - wY l ≤ i ∧ i < 136)) := by
  have hx := wX_le l; have hy := wY_le l
  unfold wotsMask
  rw [BitVec.getLsbD_or, ones_getLsbD _ _ _ _ (by omega), ones_getLsbD _ _ _ _ (by omega),
    show 64 - wX l + wX l = 64 by omega, show 136 - wY l + wY l = 136 by omega]

theorem wotsPat_getLsbD (l : Nat) (x : BitVec 64) (i : Nat) :
    (wotsPat l x).getLsbD i =
      ((decide (64 - wX l ≤ i ∧ i < 64) && x.getLsbD (wOff l + (i - (64 - wX l)))) ||
        (decide (136 - wY l ≤ i ∧ i < 136) && x.getLsbD (wOff l + wX l + (i - (136 - wY l))))) := by
  have hx := wX_le l; have hy := wY_le l
  unfold wotsPat
  rw [BitVec.getLsbD_or, field_getLsbD _ _ _ _ _ (by omega), field_getLsbD _ _ _ _ _ (by omega),
    show 64 - wX l + wX l = 64 by omega, show 136 - wY l + wY l = 136 by omega,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]

theorem wotsRest_getLsbD (l : Nat) (a : BitVec 256) (j : Nat) :
    (wotsRest l a).getLsbD j =
      ((decide (wOff l ≤ j ∧ j < wOff l + wX l) && a.getLsbD (64 - wX l + (j - wOff l))) ||
        (decide (wOff l + wX l ≤ j ∧ j < wOff l + wX l + wY l) &&
          a.getLsbD (136 - wY l + (j - (wOff l + wX l))))) := by
  have hx := wX_le l; have hy := wY_le l; have ho := wOff_le l
  unfold wotsRest
  rw [BitVec.getLsbD_or, field_getLsbD _ _ _ _ _ (by omega), field_getLsbD _ _ _ _ _ (by omega),
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]

theorem wSel_getLsbD (l j : Nat) :
    (wSel l).getLsbD j = decide (wOff l ≤ j ∧ j < wOff l + wX l + wY l) := by
  have hx := wX_le l; have hy := wY_le l; have ho := wOff_le l
  unfold wSel
  rw [ones_getLsbD _ _ _ _ (by omega), show wOff l + (wX l + wY l) = wOff l + wX l + wY l by omega]

theorem CSEL_getLsbD (j : Nat) : CSEL.getLsbD j = decide (16 ≤ j ∧ j < 62) := by
  unfold CSEL
  rw [ones_getLsbD _ _ _ _ (by omega)]

/-! ### Algebra of the two maps -/

/-- Boolean clean-up after the `decide`s have been rewritten. -/
macro "bclean" : tactic =>
  `(tactic| simp only [Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_or, Bool.and_true,
      Bool.and_false, Bool.or_self, Bool.and_self, Bool.true_or, Bool.or_true])

/-- The pattern lies on the mask. -/
theorem wotsPat_and_mask (l : Nat) (x : BitVec 64) : wotsPat l x &&& wotsMask l = wotsPat l x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [BitVec.getLsbD_and, wotsPat_getLsbD, wotsMask_getLsbD]
  by_cases h1 : 64 - wX l ≤ i ∧ i < 64
  · rw [decide_eq_true h1]; bclean
  · by_cases h2 : 136 - wY l ≤ i ∧ i < 136
    · rw [decide_eq_true h2]; bclean
    · rw [decide_eq_false h1, decide_eq_false h2]; bclean

/-- Reading a pattern gives the field of the word. -/
theorem wotsRest_wotsPat (l : Nat) (x : BitVec 64) : wotsRest l (wotsPat l x) = x &&& wSel l := by
  have hx := wX_le l; have hx1 := wX_pos l; have hy := wY_le l; have hy1 := wY_pos l
  apply BitVec.eq_of_getLsbD_eq; intro j _
  rw [wotsRest_getLsbD, BitVec.getLsbD_and, wSel_getLsbD, wotsPat_getLsbD, wotsPat_getLsbD]
  by_cases h1 : wOff l ≤ j ∧ j < wOff l + wX l
  · have a1 : 64 - wX l ≤ 64 - wX l + (j - wOff l) ∧ 64 - wX l + (j - wOff l) < 64 := by omega
    have a2 : ¬ (136 - wY l ≤ 64 - wX l + (j - wOff l) ∧ 64 - wX l + (j - wOff l) < 136) := by omega
    have a3 : ¬ (wOff l + wX l ≤ j ∧ j < wOff l + wX l + wY l) := by omega
    have a4 : wOff l ≤ j ∧ j < wOff l + wX l + wY l := by omega
    have a5 : wOff l + (64 - wX l + (j - wOff l) - (64 - wX l)) = j := by omega
    rw [decide_eq_true h1, decide_eq_true a1, decide_eq_false a2, decide_eq_false a3, decide_eq_true a4, a5]
    bclean
  · by_cases h2 : wOff l + wX l ≤ j ∧ j < wOff l + wX l + wY l
    · have a1 : ¬ (64 - wX l ≤ 136 - wY l + (j - (wOff l + wX l)) ∧
          136 - wY l + (j - (wOff l + wX l)) < 64) := by omega
      have a2 : 136 - wY l ≤ 136 - wY l + (j - (wOff l + wX l)) ∧
          136 - wY l + (j - (wOff l + wX l)) < 136 := by omega
      have a4 : wOff l ≤ j ∧ j < wOff l + wX l + wY l := by omega
      have a5 : wOff l + wX l + (136 - wY l + (j - (wOff l + wX l)) - (136 - wY l)) = j := by omega
      rw [decide_eq_false h1, decide_eq_true h2, decide_eq_false a1, decide_eq_true a2, decide_eq_true a4, a5]
      bclean
    · have a4 : ¬ (wOff l ≤ j ∧ j < wOff l + wX l + wY l) := by omega
      rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false a4]
      bclean

/-- The pattern of what was read is the answer on the mask. -/
theorem wotsPat_wotsRest (l : Nat) (a : BitVec 256) : wotsPat l (wotsRest l a) = a &&& wotsMask l := by
  have hx := wX_le l; have hx1 := wX_pos l; have hy := wY_le l; have hy1 := wY_pos l
  apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [wotsPat_getLsbD, BitVec.getLsbD_and, wotsMask_getLsbD, wotsRest_getLsbD, wotsRest_getLsbD]
  by_cases h1 : 64 - wX l ≤ i ∧ i < 64
  · have a1 : wOff l ≤ wOff l + (i - (64 - wX l)) ∧ wOff l + (i - (64 - wX l)) < wOff l + wX l := by omega
    have a2 : ¬ (wOff l + wX l ≤ wOff l + (i - (64 - wX l)) ∧
        wOff l + (i - (64 - wX l)) < wOff l + wX l + wY l) := by omega
    have a3 : ¬ (136 - wY l ≤ i ∧ i < 136) := by omega
    have a5 : 64 - wX l + (wOff l + (i - (64 - wX l)) - wOff l) = i := by omega
    rw [decide_eq_true h1, decide_eq_true a1, decide_eq_false a2, decide_eq_false a3, a5]
    bclean
  · by_cases h2 : 136 - wY l ≤ i ∧ i < 136
    · have a1 : ¬ (wOff l ≤ wOff l + wX l + (i - (136 - wY l)) ∧
          wOff l + wX l + (i - (136 - wY l)) < wOff l + wX l) := by omega
      have a2 : wOff l + wX l ≤ wOff l + wX l + (i - (136 - wY l)) ∧
          wOff l + wX l + (i - (136 - wY l)) < wOff l + wX l + wY l := by omega
      have a5 : 136 - wY l + (wOff l + wX l + (i - (136 - wY l)) - (wOff l + wX l)) = i := by omega
      rw [decide_eq_false h1, decide_eq_true h2, decide_eq_false a1, decide_eq_true a2, a5]
      bclean
    · rw [decide_eq_false h1, decide_eq_false h2]
      bclean

/-- What is read depends only on the masked answer. -/
theorem wotsRest_and_mask (l : Nat) (a : BitVec 256) : wotsRest l (a &&& wotsMask l) = wotsRest l a := by
  have hx := wX_le l; have hx1 := wX_pos l; have hy := wY_le l; have hy1 := wY_pos l
  apply BitVec.eq_of_getLsbD_eq; intro j _
  rw [wotsRest_getLsbD, wotsRest_getLsbD, BitVec.getLsbD_and, BitVec.getLsbD_and, wotsMask_getLsbD,
    wotsMask_getLsbD]
  by_cases h1 : wOff l ≤ j ∧ j < wOff l + wX l
  · have a1 : 64 - wX l ≤ 64 - wX l + (j - wOff l) ∧ 64 - wX l + (j - wOff l) < 64 := by omega
    have a3 : ¬ (wOff l + wX l ≤ j ∧ j < wOff l + wX l + wY l) := by omega
    rw [decide_eq_true h1, decide_eq_true a1, decide_eq_false a3]
    bclean
  · by_cases h2 : wOff l + wX l ≤ j ∧ j < wOff l + wX l + wY l
    · have a2 : 136 - wY l ≤ 136 - wY l + (j - (wOff l + wX l)) ∧
          136 - wY l + (j - (wOff l + wX l)) < 136 := by omega
      rw [decide_eq_false h1, decide_eq_true h2, decide_eq_true a2]
      bclean
    · rw [decide_eq_false h1, decide_eq_false h2]
      bclean

theorem wotsRest_and_wSel (l : Nat) (a : BitVec 256) : wotsRest l a &&& wSel l = wotsRest l a := by
  rw [← wotsRest_and_mask, ← wotsPat_wotsRest, wotsRest_wotsPat, BitVec.and_assoc, BitVec.and_self]

theorem wotsPat_and_wSel (l : Nat) (x : BitVec 64) : wotsPat l (x &&& wSel l) = wotsPat l x := by
  rw [← wotsRest_wotsPat, wotsPat_wotsRest, wotsPat_and_mask]

/-- Clearing the masked bits is xoring with the answer's own pattern. -/
theorem xor_and_mask (a m : BitVec 256) : a ^^^ (a &&& m) = a &&& ~~~ m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> cases m.getLsbD i <;> rfl

theorem and_mask_of_xor_and_mask_eq_zero {a p m : BitVec 256} (hp : p &&& m = p)
    (h : (a ^^^ p) &&& m = 0) : a &&& m = p := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 := congrArg (fun v : BitVec 256 => v.getLsbD i) h
  have h2 := congrArg (fun v : BitVec 256 => v.getLsbD i) hp
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at h1 h2
  rw [BitVec.getLsbD_and]
  revert h1 h2
  cases a.getLsbD i <;> cases p.getLsbD i <;> cases m.getLsbD i <;> simp

/-! ### The decoder's zero bits -/

theorem htW0_lt (l : Nat) (hl : l < 4) : htW0 l < 2 ^ (64 - wX l) := by
  have hc : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> decide

theorem hitW1_lt (l : Nat) (hl : l < 4) : WOTS_HIT_K * htW1 l < 2 ^ (72 - wY l) := by
  have hc : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> decide

/-- An accepted answer is zero on the mask. -/
theorem decodeHWots_and_mask {l : Nat} (hl : l < 4) {b : BitVec 256} {v : WotsDigits}
    (h : decodeHWots l b = some v) : b &&& wotsMask l = 0 := by
  have hx := wX_le l; have hy := wY_le l
  obtain ⟨hv, h0, h1, _⟩ := (decodeHWots_some_iff l b v).mp h
  have hw0 : (hWotsW0 b).toNat < 2 ^ (64 - wX l) := by
    rw [h0]; exact lt_trans (wotsEnc0_lt hv.1) (htW0_lt l hl)
  have hw1 : (hWotsW1 b).toNat < 2 ^ (72 - wY l) := lt_trans h1 (hitW1_lt l hl)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, wotsMask_getLsbD, show (0 : BitVec 256).getLsbD i = false by simp]
  by_cases g1 : 64 - wX l ≤ i ∧ i < 64
  · have hb : b.getLsbD i = (hWotsW0 b).getLsbD i := by
      unfold hWotsW0
      rw [BitVec.getLsbD_extractLsb', decide_eq_true g1.2, Bool.true_and, Nat.zero_add]
    have hz : (hWotsW0 b).getLsbD i = false := by
      rw [BitVec.getLsbD]; apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le hw0 (Nat.pow_le_pow_right (by decide) g1.1)
    rw [hb, hz, Bool.false_and]
  · by_cases g2 : 136 - wY l ≤ i ∧ i < 136
    · have hb : b.getLsbD i = (hWotsW1 b).getLsbD (i - 64) := by
        unfold hWotsW1
        rw [BitVec.getLsbD_extractLsb', decide_eq_true (show i - 64 < 72 by omega), Bool.true_and,
          show 64 + (i - 64) = i by omega]
      have hz : (hWotsW1 b).getLsbD (i - 64) = false := by
        rw [BitVec.getLsbD]; apply Nat.testBit_lt_two_pow
        exact lt_of_lt_of_le hw1 (Nat.pow_le_pow_right (by decide) (by omega))
      rw [hb, hz, Bool.false_and]
    · rw [decide_eq_false g1, decide_eq_false g2]; bclean

/-- **Strict decode implies the pattern and the weak decode.** -/
theorem strict_weak {l : Nat} (hl : l < 4) {a : BitVec 256} {x : BitVec 64} {v : WotsDigits}
    (h : decodeHWots l (a ^^^ wotsPat l x) = some v) :
    a &&& wotsMask l = wotsPat l x ∧ decodeHWots l (a &&& ~~~ wotsMask l) = some v := by
  have hz := decodeHWots_and_mask hl h
  have hm := and_mask_of_xor_and_mask_eq_zero (wotsPat_and_mask l x) hz
  refine ⟨hm, ?_⟩
  rw [← xor_and_mask, hm]; exact h

/-- **Weak decode with the right bits is the strict decode.** -/
theorem weak_strict {l : Nat} {a : BitVec 256} {x : BitVec 64} {v : WotsDigits}
    (h : decodeHWots l (a &&& ~~~ wotsMask l) = some v) (hr : wotsRest l a = x &&& wSel l) :
    decodeHWots l (a ^^^ wotsPat l x) = some v := by
  have hm : a &&& wotsMask l = wotsPat l x := by
    rw [← wotsPat_wotsRest, hr, wotsPat_and_wSel]
  rw [← hm, xor_and_mask]; exact h

/-- What the verifier reads off an answer the signer accepted. -/
theorem wotsRest_of_strict {l : Nat} (hl : l < 4) {a : BitVec 256} {x : BitVec 64} {v : WotsDigits}
    (h : decodeHWots l (a ^^^ wotsPat l x) = some v) : wotsRest l a = x &&& wSel l := by
  rw [← wotsRest_and_mask, (strict_weak hl h).1, wotsRest_wotsPat]

/-! ### The fields tile `CSEL` -/

theorem wSel_or : wSel 0 ||| wSel 1 ||| wSel 2 ||| wSel 3 = CSEL := by
  apply BitVec.eq_of_getLsbD_eq; intro j _
  simp only [BitVec.getLsbD_or, wSel_getLsbD, CSEL_getLsbD, wOff, wX, wY]
  simp only [show (0 : Nat) < 2 from by decide, show (1 : Nat) < 2 from by decide,
    show ¬ (2 : Nat) < 2 from by decide, show ¬ (3 : Nat) < 2 from by decide, if_true, if_false]
  by_cases h0 : 16 ≤ j ∧ j < 27
  · have : 16 ≤ j ∧ j < 62 := by omega
    simp [h0, this]
  · by_cases h1 : 27 ≤ j ∧ j < 38
    · have : 16 ≤ j ∧ j < 62 := by omega
      simp [h1, this]
    · by_cases h2 : 38 ≤ j ∧ j < 50
      · have : 16 ≤ j ∧ j < 62 := by omega
        simp [h2, this]
      · by_cases h3 : 50 ≤ j ∧ j < 62
        · have : 16 ≤ j ∧ j < 62 := by omega
          simp [h3, this]
        · have a0 : ¬ (16 ≤ j ∧ j < 16 + 3 + 8) := by omega
          have a1 : ¬ (27 ≤ j ∧ j < 27 + 3 + 8) := by omega
          have a2 : ¬ (38 ≤ j ∧ j < 38 + 4 + 8) := by omega
          have a3 : ¬ (50 ≤ j ∧ j < 50 + 4 + 8) := by omega
          have a4 : ¬ (16 ≤ j ∧ j < 62) := by omega
          simp [a0, a1, a2, a3, a4]

/-- The four fields of a word, put together, are the word on `CSEL`. -/
theorem and_wSel_or (x : BitVec 64) :
    (x &&& wSel 0) ||| (x &&& wSel 1) ||| (x &&& wSel 2) ||| (x &&& wSel 3) = x &&& CSEL := by
  rw [← wSel_or]
  apply BitVec.eq_of_getLsbD_eq; intro j _
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases x.getLsbD j <;> simp

/-- Every layer field lies in `CSEL`. -/
theorem wSel_and_CSEL (l : Nat) : wSel l &&& CSEL = wSel l := by
  apply BitVec.eq_of_getLsbD_eq; intro j _
  rw [BitVec.getLsbD_and, wSel_getLsbD, CSEL_getLsbD]
  have hx := wX_le l; have hy := wY_le l; have ho := wOff_le l; have ho' := wOff_ge l
  by_cases h : wOff l ≤ j ∧ j < wOff l + wX l + wY l
  · rw [decide_eq_true h, decide_eq_true (show 16 ≤ j ∧ j < 62 by omega)]; rfl
  · rw [decide_eq_false h]; rfl

/-- `a ⊆ m` and `b ⊆ m` give `a ∪ b ⊆ m` (as bit sets). -/
theorem or_and_not_eq_zero {a b m : BitVec 64} (ha : a &&& ~~~m = 0) (hb : b &&& ~~~m = 0) :
    (a ||| b) &&& ~~~m = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 := congrArg (fun v : BitVec 64 => v.getLsbD i) ha
  have h2 := congrArg (fun v : BitVec 64 => v.getLsbD i) hb
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_zero, hi,
    decide_true, Bool.true_and] at h1 h2 ⊢
  cases ha' : a.getLsbD i <;> cases hb' : b.getLsbD i <;> cases hm : m.getLsbD i <;> simp_all

/-- The layer-`l` field of `x` lies in `x`'s carried bits. -/
theorem and_wSel_and_not (l : Nat) (x : BitVec 64) : (x &&& wSel l) &&& ~~~(x &&& CSEL) = 0 := by
  have hs := wSel_and_CSEL l
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 := congrArg (fun v : BitVec 64 => v.getLsbD i) hs
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
    Bool.true_and] at h1 ⊢
  cases hx : x.getLsbD i <;> cases hw : (wSel l).getLsbD i <;> cases hc : CSEL.getLsbD i <;> simp_all

/-- Bits below `x`'s carried bits are below every word that agrees with `x` on `CSEL`. -/
theorem and_not_of_and_CSEL {acc x n : BitVec 64} (hacc : acc &&& ~~~(x &&& CSEL) = 0)
    (hn : n &&& CSEL = x &&& CSEL) : acc &&& ~~~n = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 := congrArg (fun v : BitVec 64 => v.getLsbD i) hacc
  have h2 := congrArg (fun v : BitVec 64 => v.getLsbD i) hn
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
    Bool.true_and] at h1 h2 ⊢
  cases ha : acc.getLsbD i <;> cases hx : x.getLsbD i <;> cases hnn : n.getLsbD i <;>
    cases hc : CSEL.getLsbD i <;> simp_all

/-- `a ⊆ b` gives `a ⊆ b ∪ c`. -/
theorem and_not_or_left {a b c : BitVec 64} (h : a &&& ~~~b = 0) : a &&& ~~~(b ||| c) = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 := congrArg (fun v : BitVec 64 => v.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_zero, hi,
    decide_true, Bool.true_and] at h1 ⊢
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> cases hc : c.getLsbD i <;> simp_all

/-- `c ⊆ b ∪ c`. -/
theorem and_not_or_right (b c : BitVec 64) : c &&& ~~~(b ||| c) = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or, show (0 : BitVec 64).getLsbD i = false by simp,
    decide_eq_true hi, Bool.true_and]
  cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

/-- An accumulator inside `x`'s carried bits that already holds the fields of layers `0, 1, 2` holds all of them once
    layer `3`'s field is added. -/
theorem acc_or_wSel_three {acc x : BitVec 64} (hacc : acc &&& ~~~(x &&& CSEL) = 0)
    (h0 : (x &&& wSel 0) &&& ~~~acc = 0) (h1 : (x &&& wSel 1) &&& ~~~acc = 0)
    (h2 : (x &&& wSel 2) &&& ~~~acc = 0) : acc ||| (x &&& wSel 3) = x &&& CSEL := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have e := congrArg (fun v : BitVec 64 => v.getLsbD i) hacc
  have e0 := congrArg (fun v : BitVec 64 => v.getLsbD i) h0
  have e1 := congrArg (fun v : BitVec 64 => v.getLsbD i) h1
  have e2 := congrArg (fun v : BitVec 64 => v.getLsbD i) h2
  have es := congrArg (fun v : BitVec 64 => v.getLsbD i) (and_wSel_or x)
  have z : (0 : BitVec 64).getLsbD i = false := by simp
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or, z, decide_eq_true hi,
    Bool.true_and] at e e0 e1 e2 es ⊢
  cases ha : acc.getLsbD i
  · rw [ha, Bool.not_false, Bool.and_true] at e0 e1 e2
    rw [e0, e1, e2, Bool.false_or, Bool.false_or, Bool.false_or] at es
    rw [Bool.false_or, es]
  · rw [ha, Bool.true_and, Bool.not_eq_false'] at e
    rw [Bool.true_or, e]

/-! ### Restoring the node -/

/-- The verifier puts the carried bits back: `acc` holds them at their node-word positions (`[16, 62)`). -/
def wcOr (n : Node) (acc : BitVec 64) : Node := n ||| acc.setWidth 129

/-- Or-ing bits that the node's low word already has changes nothing. -/
theorem wcOr_self {n : Node} {acc : BitVec 64} (h : acc &&& ~~~ nodeLo0 n = 0) : wcOr n acc = n := by
  unfold wcOr
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  rw [decide_eq_true hi, Bool.true_and]
  by_cases hi64 : i < 64
  · have h1 := congrArg (fun v : BitVec 64 => v.getLsbD i) h
    have h2 : (nodeLo0 n).getLsbD i = n.getLsbD i := by simp [nodeLo0, hi64]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi64, decide_true,
      Bool.true_and, h2] at h1
    cases ha : acc.getLsbD i <;> cases hn : n.getLsbD i <;> simp_all
  · rw [BitVec.getLsbD_of_ge acc i (by omega), Bool.or_false]

/-- The low word of `wcOr n acc` is `nodeLo0 n ||| acc`. -/
theorem nodeLo0_wcOr (n : Node) (acc : BitVec 64) : nodeLo0 (wcOr n acc) = nodeLo0 n ||| acc := by
  unfold wcOr
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [nodeLo0, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_setWidth, hi,
    decide_true, Bool.true_and, Nat.zero_add, show i < 129 by omega]

/-- `wcOr` leaves the node's high word and top bit alone. -/
theorem nodeLo1_wcOr (n : Node) (acc : BitVec 64) : nodeLo1 (wcOr n acc) = nodeLo1 n := by
  unfold wcOr
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [nodeLo1, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_setWidth, hi,
    decide_true, Bool.true_and]
  have : ¬ (64 + i < 64) := by omega
  simp [this]

theorem nodeHi_wcOr (n : Node) (acc : BitVec 64) : nodeHi (wcOr n acc) = nodeHi n := by
  unfold wcOr nodeHi
  simp [BitVec.getLsbD_or, BitVec.getLsbD_setWidth]

end ShrincsGolfCandidate.Bgs4.WotsCarry
