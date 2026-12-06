import ShrincsGolfCandidate.Bgs4.GateCarry
import ShrincsGolfCandidate.Bgs4.SchemeCodec
import ShrincsGolfCandidate.Bgs4.Machine.Base

/-!
# Gate carry (`S = 2,880 B`): word-level facts for the `vgate` / `gx`
  stubs (`GcBits.lean`)

- `hMsgW0_gateClear` / `hMsgW1_gateClear`: clearing the `16` gate-carry bits of the `H_msg` digest in its first two
  words (what `vgate` stores back) is `gateXor (gateC16 a) a`, so `decodeHMsg` of the stored digest is
  `decodeHMsgLo a`.
- `gateC16_word`: the `16` carried bits assembled by `vgate` (`(W0 >> 26) & 1 | (W1 >> 49) << 1`).
- `nodeLo0_gcSplice_or`: OR-ing `c < 2^16` into the low word of `gcSplice w 0` gives `gcSplice w c`.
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

theorem getLsbD_one (j : Nat) : (1#64 : BitVec 64).getLsbD j = decide (j < 1) := by
  by_cases hj : j < 1
  · have : j = 0 := by omega
    subst this; decide
  · rw [decide_eq_false hj, BitVec.getLsbD_ofNat,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp only [Bool.and_false]

/-- Clearing gate bit `26` in `W0`. -/
theorem hMsgW0_gateClear (a : BitVec 256) :
    hMsgW0 (gateXor (gateC16 a) a) = hMsgW0 a ^^^ (((hMsgW0 a >>> 26) &&& 1#64) <<< 26) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_hMsgW0 _ hi, getLsbD_gateXor _ _ _ (by omega), BitVec.getLsbD_xor, getLsbD_hMsgW0 _ hi,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, getLsbD_one]
  congr 1
  unfold gateMaskBit
  rw [if_neg (by omega : ¬ (113 ≤ i ∧ i < 128))]
  by_cases h1 : 26 ≤ i ∧ i < 27
  · rw [if_pos h1, testBit_gateC16, if_pos (by omega : i - 26 < 1), show 26 + (i - 26) = i by omega,
      getLsbD_hMsgW0 _ hi]
    simp only [decide_eq_true (by omega : i - 26 < 16), decide_eq_true hi, decide_eq_false (by omega : ¬ i < 26),
      decide_eq_true (by omega : i - 26 < 1), Bool.true_and, Bool.not_false, Bool.and_true]
  · rw [if_neg h1]
    by_cases h26 : i < 26
    · simp only [decide_eq_true h26, Bool.not_true, Bool.and_false, Bool.false_and]
    · simp only [decide_eq_false h26, decide_eq_false (by omega : ¬ (i - 26 < 1)), Bool.and_false]

/-- Clearing gate bits `113..127` (= `W1` bits `49..63`). -/
theorem hMsgW1_gateClear (a : BitVec 256) :
    hMsgW1 (gateXor (gateC16 a) a) = (hMsgW1 a <<< 15) >>> 15 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_hMsgW1 _ hi, getLsbD_gateXor _ _ _ (by omega), BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft]
  unfold gateMaskBit
  rw [if_neg (by omega : ¬ (26 ≤ 64 + i ∧ 64 + i < 27))]
  by_cases h1 : 113 ≤ 64 + i ∧ 64 + i < 128
  · rw [if_pos h1, testBit_gateC16, if_neg (by omega : ¬ (64 + i - 112 < 1)),
      show 112 + (64 + i - 112) = 64 + i by omega]
    simp only [decide_eq_true (by omega : 64 + i - 112 < 16), Bool.true_and, Bool.xor_self,
      decide_eq_false (by omega : ¬ (15 + i < 64)), Bool.false_and]
  · rw [if_neg h1, show 15 + i - 15 = i by omega, getLsbD_hMsgW1 _ hi]
    simp only [Bool.xor_false, decide_eq_true (by omega : 15 + i < 64), decide_eq_false (by omega : ¬ (15 + i < 15)),
      Bool.not_false, Bool.true_and]

/-- The carried `16` bits as assembled by `vgate`. -/
theorem gateC16_word (a : BitVec 256) :
    ((hMsgW0 a >>> 26) &&& 1#64) ||| ((hMsgW1 a >>> 49) <<< 1) = BitVec.ofNat 64 (gateC16 a) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_ofNat, testBit_gateC16, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    getLsbD_one, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h1 : i < 1
  · rw [if_pos h1, getLsbD_hMsgW0 _ (by omega)]
    simp only [decide_eq_true h1, decide_eq_true hi, decide_eq_true (by omega : i < 16), Bool.and_true,
      Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false, Bool.true_and]
  · rw [if_neg h1]
    by_cases h16 : i < 16
    · rw [getLsbD_hMsgW1 _ (by omega), show 64 + (49 + (i - 1)) = 112 + i by omega]
      simp only [decide_eq_false h1, decide_eq_true hi, decide_eq_true h16, Bool.and_false, Bool.false_or,
        Bool.not_false, Bool.true_and]
    · have hb : (hMsgW1 a).getLsbD (49 + (i - 1)) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      rw [hb]
      simp only [decide_eq_false h1, decide_eq_false h16, Bool.and_false, Bool.false_or, Bool.false_and]

theorem gcSplice0_toNat {w : Node} (hw : InGC w) : (gcSplice w 0).toNat = w.toNat * 2 ^ 16 := by
  unfold gcSplice GC_BITS
  unfold InGC WIRE_HI MERKLE_GC_LO at hw
  rw [BitVec.toNat_ofNat, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]

theorem gcSplice_toNat' {w : Node} {c : Nat} (hw : InGC w) (hc : c < 2 ^ 16) :
    (gcSplice w c).toNat = w.toNat * 2 ^ 16 + c := by
  unfold gcSplice GC_BITS
  unfold InGC WIRE_HI MERKLE_GC_LO at hw
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- `vgate`'s splice: OR-ing the carried bits into the low word of `gcSplice w 0`. -/
theorem nodeLo0_gcSplice_or {w : Node} {c : Nat} (hw : InGC w) (hc : c < 2 ^ 16) :
    nodeLo0 (gcSplice w 0) ||| BitVec.ofNat 64 c = nodeLo0 (gcSplice w c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, nodeLo0_toNat, nodeLo0_toNat, gcSplice0_toNat hw, gcSplice_toNat' hw hc,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega)]
  have hm : w.toNat * 2 ^ 16 % 2 ^ 64 = (w.toNat % 2 ^ 48) * 2 ^ 16 := by
    rw [show (2 : Nat) ^ 64 = 2 ^ 48 * 2 ^ 16 by norm_num, Nat.mul_mod_mul_right]
  rw [hm]
  have hor := nat_lor_eq_add_of_shift (a := c) (b := w.toNat % 2 ^ 48) (k := 16) hc
  rw [Nat.shiftLeft_eq] at hor
  rw [Nat.or_comm, hor]
  omega

theorem nodeLo1_gcSplice {w : Node} {c : Nat} (hw : InGC w) (hc : c < 2 ^ 16) :
    nodeLo1 (gcSplice w c) = nodeLo1 (gcSplice w 0) := by
  apply BitVec.eq_of_toNat_eq
  rw [nodeLo1_toNat, nodeLo1_toNat, gcSplice_toNat' hw hc, gcSplice0_toNat hw]
  omega

theorem nodeHiBit_gcSplice {w : Node} {c : Nat} (hw : InGC w) (hc : c < 2 ^ 16) :
    nodeHiBit (gcSplice w c) = nodeHiBit (gcSplice w 0) := by
  rw [nodeHiBit_eq_div, nodeHiBit_eq_div, gcSplice_toNat' hw hc, gcSplice0_toNat hw]
  omega

/-- The verifier's spliced view is in range: `Encodable p` and `c < 2^16` give `EncodableFull (gcSpliceSig p c)` (the
    spliced slot-`GC_SLOT` (`40`) node `w · 2^16 + c < 67 · 2^121` is an ordinary Merkle node). -/
theorem encodableFull_gcSpliceSig {p : ParsedSig} {c : Nat} (hp : Encodable p) (hc : c < 2 ^ 16) :
    EncodableFull (gcSpliceSig p c) := by
  obtain ⟨hctr, hs1, hch, hmk⟩ := hp
  refine ⟨hctr, hs1, hch, fun k => ?_⟩
  have hmkk := hmk k
  unfold InMerkleSlot at hmkk
  simp only [gcSpliceSig]
  by_cases hk : k.val = GC_SLOT
  · rw [if_pos hk] at hmkk
    simp only [hk, ↓reduceIte]
    unfold InMerkle MERKLE_RADIX
    rw [gcSplice_toNat' hmkk hc]
    unfold InGC WIRE_HI MERKLE_GC_LO at hmkk
    omega
  · rw [if_neg hk] at hmkk
    simp only [hk, ↓reduceIte]; exact hmkk

end ShrincsGolfCandidate.Bgs4.Machine.GcBits
