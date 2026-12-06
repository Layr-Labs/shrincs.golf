import ShrincsGolfCandidate.Bgs4.GateCarry
import ShrincsGolfCandidate.Bgs4.SchemeCodec
import ShrincsGolfCandidate.Bgs4.Machine.Base

/-!
# Gate carry (`S = 2,876 B`): word-level facts for the `vgate` stub (`GcBits.lean`)

Port of ercument's `GcBits` (submission c681a42f) onto the `9L5` `H_msg` layout (gate bits `24..26`, `115..127`).

- `hMsgW0_gateClear` / `hMsgW1_gateClear`: clearing the `16` gate-carry bits of the `H_msg` digest in its first two
  words (what `vgate` stores back) is `gateXor (gateC16 a) a`, so `decodeHMsg` of the stored digest is
  `decodeHMsgLo a`.
- `gateC16_word`: the `16` carried bits assembled by `vgate` (`(W0 >> 24) & 7 | (W1 >> 51) << 3`).

The node-level splice lemmas (`nodeLo0_gcSplice_or`, ...) live in `GcUnpack.lean` (they need `SchemeCodec`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.GcBits

open ShrincsGolf ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Base

theorem getLsbD_hMsgW0 (a : BitVec 256) {i : Nat} (hi : i < 64) : (hMsgW0 a).getLsbD i = a.getLsbD i := by
  simp [hMsgW0, BitVec.getLsbD_extractLsb', hi]

theorem getLsbD_hMsgW1 (a : BitVec 256) {i : Nat} (hi : i < 64) : (hMsgW1 a).getLsbD i = a.getLsbD (64 + i) := by
  simp [hMsgW1, BitVec.getLsbD_extractLsb', hi]

theorem getLsbD_seven (j : Nat) : (7#64 : BitVec 64).getLsbD j = decide (j < 3) := by
  by_cases hj : j < 3
  · have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with h | h | h <;> subst h <;> decide
  · rw [decide_eq_false hj, BitVec.getLsbD_ofNat,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp only [Bool.and_false]

/-- Clearing gate bits `24..26` in `W0`. -/
theorem hMsgW0_gateClear (a : BitVec 256) :
    hMsgW0 (gateXor (gateC16 a) a) = hMsgW0 a ^^^ (((hMsgW0 a >>> 24) &&& 7#64) <<< 24) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_hMsgW0 _ hi, getLsbD_gateXor _ _ _ (by omega), BitVec.getLsbD_xor, getLsbD_hMsgW0 _ hi,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, getLsbD_seven]
  congr 1
  unfold gateMaskBit
  rw [if_neg (by omega : ¬ (115 ≤ i ∧ i < 128))]
  by_cases h1 : 24 ≤ i ∧ i < 27
  · rw [if_pos h1, testBit_gateC16, if_pos (by omega : i - 24 < 3), show 24 + (i - 24) = i by omega,
      getLsbD_hMsgW0 _ hi]
    simp only [decide_eq_true (by omega : i - 24 < 16), decide_eq_true hi, decide_eq_false (by omega : ¬ i < 24),
      decide_eq_true (by omega : i - 24 < 3), Bool.true_and, Bool.not_false, Bool.and_true]
  · rw [if_neg h1]
    by_cases h24 : i < 24
    · simp only [decide_eq_true h24, Bool.not_true, Bool.and_false, Bool.false_and]
    · simp only [decide_eq_false h24, decide_eq_false (by omega : ¬ (i - 24 < 3)), Bool.and_false]

/-- Clearing gate bits `115..127` (= `W1` bits `51..63`). -/
theorem hMsgW1_gateClear (a : BitVec 256) :
    hMsgW1 (gateXor (gateC16 a) a) = (hMsgW1 a <<< 13) >>> 13 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_hMsgW1 _ hi, getLsbD_gateXor _ _ _ (by omega), BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft]
  unfold gateMaskBit
  rw [if_neg (by omega : ¬ (24 ≤ 64 + i ∧ 64 + i < 27))]
  by_cases h1 : 115 ≤ 64 + i ∧ 64 + i < 128
  · rw [if_pos h1, testBit_gateC16, if_neg (by omega : ¬ (64 + i - 112 < 3)),
      show 112 + (64 + i - 112) = 64 + i by omega]
    simp only [decide_eq_true (by omega : 64 + i - 112 < 16), Bool.true_and, Bool.xor_self,
      decide_eq_false (by omega : ¬ (13 + i < 64)), Bool.false_and]
  · rw [if_neg h1, show 13 + i - 13 = i by omega, getLsbD_hMsgW1 _ hi]
    simp only [Bool.xor_false, decide_eq_true (by omega : 13 + i < 64), decide_eq_false (by omega : ¬ (13 + i < 13)),
      Bool.not_false, Bool.true_and]

/-- The carried `16` bits as assembled by `vgate`. -/
theorem gateC16_word (a : BitVec 256) :
    ((hMsgW0 a >>> 24) &&& 7#64) ||| ((hMsgW1 a >>> 51) <<< 3) = BitVec.ofNat 64 (gateC16 a) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_ofNat, testBit_gateC16, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    getLsbD_seven, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h3 : i < 3
  · rw [if_pos h3, getLsbD_hMsgW0 _ (by omega)]
    simp only [decide_eq_true h3, decide_eq_true hi, decide_eq_true (by omega : i < 16), Bool.and_true,
      Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false, Bool.true_and]
  · rw [if_neg h3]
    by_cases h16 : i < 16
    · rw [getLsbD_hMsgW1 _ (by omega), show 64 + (51 + (i - 3)) = 112 + i by omega]
      simp only [decide_eq_false h3, decide_eq_true hi, decide_eq_true h16, Bool.and_false, Bool.false_or,
        Bool.not_false, Bool.true_and]
    · have hb : (hMsgW1 a).getLsbD (51 + (i - 3)) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      rw [hb]
      simp only [decide_eq_false h3, decide_eq_false h16, Bool.and_false, Bool.false_or, Bool.false_and]

/-! ### The spliced carry node (`gcSplice w c`, `InGC w`) word by word -/

theorem gcSplice0_toNat {w : Node} (hw : InGC w) : (gcSplice w 0).toNat = w.toNat * 2 ^ 62 := by
  unfold gcSplice CARRY_BITS
  unfold InGC WIRE_HI MERKLE_GC_LO at hw
  rw [BitVec.toNat_ofNat, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]

theorem gcSplice_toNat' {w : Node} {c : Nat} (hw : InGC w) (hc : c < 2 ^ 62) :
    (gcSplice w c).toNat = w.toNat * 2 ^ 62 + c := by
  unfold gcSplice CARRY_BITS
  unfold InGC WIRE_HI MERKLE_GC_LO at hw
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- `vgate`'s splice: OR-ing the carried gate bits into the low word of `gcSplice w 0`. -/
theorem nodeLo0_gcSplice_or {w : Node} {c : Nat} (hw : InGC w) (hc : c < 2 ^ 16) :
    nodeLo0 (gcSplice w 0) ||| BitVec.ofNat 64 c = nodeLo0 (gcSplice w c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, nodeLo0_toNat, nodeLo0_toNat, gcSplice0_toNat hw, gcSplice_toNat' hw (by omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega)]
  have hm : w.toNat * 2 ^ 62 % 2 ^ 64 = (w.toNat % 2 ^ 2) * 2 ^ 62 := by
    rw [show (2 : Nat) ^ 64 = 2 ^ 2 * 2 ^ 62 by norm_num, Nat.mul_mod_mul_right]
  rw [hm]
  have hor := nat_lor_eq_add_of_shift (a := c) (b := w.toNat % 2 ^ 2) (k := 62) (by omega)
  rw [Nat.shiftLeft_eq] at hor
  rw [Nat.or_comm, hor]
  omega

theorem nodeLo1_gcSplice {w : Node} {c : Nat} (hw : InGC w) (hc : c < 2 ^ 62) :
    nodeLo1 (gcSplice w c) = nodeLo1 (gcSplice w 0) := by
  apply BitVec.eq_of_toNat_eq
  rw [nodeLo1_toNat, nodeLo1_toNat, gcSplice_toNat' hw hc, gcSplice0_toNat hw]
  omega

theorem nodeHiBit_gcSplice {w : Node} {c : Nat} (hw : InGC w) (hc : c < 2 ^ 62) :
    nodeHiBit (gcSplice w c) = nodeHiBit (gcSplice w 0) := by
  rw [nodeHiBit_eq_div, nodeHiBit_eq_div, gcSplice_toNat' hw hc, gcSplice0_toNat hw]
  omega

end ShrincsGolfCandidate.Bgs4.Machine.GcBits
