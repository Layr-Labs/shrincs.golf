import ShrincsGolfCandidate.Bgs4.Carry
import ShrincsGolfCandidate.Bgs4.Machine.Base

/-!
# Word-level facts for the verifier's carry splice (`CarryVer.lean`)

The carried byte of a level-0 authentication node lies in the node's first 64-bit word
(`carryOff l + 8 ≤ 14`). On a node whose carried bits are zero the splice is an addition on that word, and
subtracting the word's carried byte restores it.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.CarryVer

open ShrincsGolf ShrincsGolfCandidate.Bgs4 ShrincsGolfCandidate.Bgs4.Codebook

theorem nodeLo0_toNat (n : Node) : (nodeLo0 n).toNat = n.toNat % 2 ^ 64 := by
  unfold nodeLo0; simp [BitVec.extractLsb'_toNat]

theorem nodeLo1_toNat (n : Node) : (nodeLo1 n).toNat = n.toNat / 2 ^ 64 % 2 ^ 64 := by
  unfold nodeLo1; simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem nodeHiBit_eq (n : Node) : nodeHiBit n = n.toNat / 2 ^ 128 := by
  have hn := n.isLt
  unfold nodeHiBit nodeHi
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have h2 : n.toNat / 2 ^ 128 < 2 := by omega
  by_cases h : n.toNat / 2 ^ 128 % 2 = 1
  · rw [decide_eq_true h, if_pos rfl]; omega
  · rw [decide_eq_false h, if_neg (by decide)]; omega

/-- The carried bits of the node are the carried bits of its first word. -/
theorem carryTarget_eq_word (l : Nat) (n : Node) :
    carryTarget l n = (nodeLo0 n).toNat / 2 ^ carryOff l % 2 ^ CARRY_BITS := by
  rw [nodeLo0_toNat]
  unfold carryTarget CARRY_BITS
  rcases carryOff_cases l with h | h | h | h <;> rw [h] <;> omega

/-- First word of a spliced node (wire bits zero): the old word plus the shifted payload. -/
theorem nodeLo0_splice (l : Nat) {n : Node} (hz : carryTarget l n = 0) {p : Nat} (hp : p < 2 ^ CARRY_BITS) :
    (nodeLo0 (carrySplice l n p)).toNat = (nodeLo0 n).toNat + p * 2 ^ carryOff l ∧
      (nodeLo0 n).toNat + p * 2 ^ carryOff l < 2 ^ 64 := by
  have hn := n.isLt
  have hs := carrySplice_toNat l n p
  rw [hz, Nat.zero_mul, Nat.sub_zero, Nat.mod_eq_of_lt hp] at hs
  rw [nodeLo0_toNat, nodeLo0_toNat, hs]
  unfold carryTarget at hz
  unfold CARRY_BITS at hz hp
  rcases carryOff_cases l with h | h | h | h <;> rw [h] at hz ⊢ <;> omega

theorem nodeLo1_splice (l : Nat) {n : Node} (hz : carryTarget l n = 0) {p : Nat} (hp : p < 2 ^ CARRY_BITS) :
    nodeLo1 (carrySplice l n p) = nodeLo1 n := by
  apply BitVec.eq_of_toNat_eq
  have hn := n.isLt
  have hs := carrySplice_toNat l n p
  rw [hz, Nat.zero_mul, Nat.sub_zero, Nat.mod_eq_of_lt hp] at hs
  rw [nodeLo1_toNat, nodeLo1_toNat, hs]
  unfold carryTarget at hz
  unfold CARRY_BITS at hz hp
  rcases carryOff_cases l with h | h | h | h <;> rw [h] at hz ⊢ <;> omega

theorem nodeHiBit_splice (l : Nat) {n : Node} (hz : carryTarget l n = 0) {p : Nat} (hp : p < 2 ^ CARRY_BITS) :
    nodeHiBit (carrySplice l n p) = nodeHiBit n := by
  have hn := n.isLt
  have hs := carrySplice_toNat l n p
  rw [hz, Nat.zero_mul, Nat.sub_zero, Nat.mod_eq_of_lt hp] at hs
  rw [nodeHiBit_eq, nodeHiBit_eq, hs]
  unfold carryTarget at hz
  unfold CARRY_BITS at hz hp
  rcases carryOff_cases l with h | h | h | h <;> rw [h] at hz ⊢ <;> omega

/-! ### The stub's word expressions (as the symbolic executor leaves them) -/

open ShrincsGolfCandidate.Bgs4.Machine.Base

/-- `off = (0x2456 >> 4·l) & 15`: the per-layer carry offset `6, 5, 4, 2`. -/
theorem offWord (l : Nat) (hl : l < 4) :
    (9302#64 >>> ((BitVec.ofNat 64 l <<< ((2#64 : BitVec 64).toNat % 64)).toNat % 64)) &&& 15#64 =
      BitVec.ofNat 64 (carryOff l) := by
  interval_cases l <;> decide

/-- `NARR + 32·(141 + htAuthBase l)`: the first word of layer `l`'s level-0 authentication node. -/
theorem addrWord (l : Nat) (hl : l < 4) :
    (BitVec.ofNat 64 (141 + htAuthBase l) <<< ((5#64 : BitVec 64).toNat % 64)) + 12288#64 =
      narrW (141 + htAuthBase l) 0 := by
  interval_cases l <;> decide

theorem carryOff_toNat (l : Nat) : (BitVec.ofNat 64 (carryOff l)).toNat % 64 = carryOff l := by
  rcases carryOff_cases l with h | h | h | h <;> rw [h] <;> decide

/-- The carried byte of a word. -/
theorem chkWord (l : Nat) (w : BitVec 64) :
    (w >>> ((BitVec.ofNat 64 (carryOff l)).toNat % 64)) &&& 255#64 =
      BitVec.ofNat 64 (w.toNat / 2 ^ carryOff l % 2 ^ CARRY_BITS) := by
  apply BitVec.eq_of_toNat_eq
  rw [carryOff_toNat, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  have hw := w.isLt
  unfold CARRY_BITS
  omega

theorem chkWord_node (l : Nat) (n : Node) :
    (nodeLo0 n >>> ((BitVec.ofNat 64 (carryOff l)).toNat % 64)) &&& 255#64 =
      BitVec.ofNat 64 (carryTarget l n) := by
  rw [chkWord, carryTarget_eq_word]

/-- Splice on the word: add the shifted payload. -/
theorem spliceWord (l : Nat) {n : Node} (hz : carryTarget l n = 0) {p : Nat} (hp : p < 2 ^ CARRY_BITS) :
    nodeLo0 n + (BitVec.ofNat 64 p <<< ((BitVec.ofNat 64 (carryOff l)).toNat % 64)) =
      nodeLo0 (carrySplice l n p) := by
  obtain ⟨h1, h2⟩ := nodeLo0_splice l hz hp
  apply BitVec.eq_of_toNat_eq
  rw [carryOff_toNat, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, h1]
  have hp64 : p % 2 ^ 64 = p := Nat.mod_eq_of_lt (lt_trans hp (by decide))
  have hlt : p * 2 ^ carryOff l < 2 ^ 64 := by omega
  rw [hp64, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt h2]

/-- Restore on the word: subtract the word's own carried byte. -/
theorem restoreWord (l : Nat) {n : Node} (hz : carryTarget l n = 0) {p : Nat} (hp : p < 2 ^ CARRY_BITS) :
    nodeLo0 (carrySplice l n p) -
        (((nodeLo0 (carrySplice l n p) >>> ((BitVec.ofNat 64 (carryOff l)).toNat % 64)) &&& 255#64) <<<
          ((BitVec.ofNat 64 (carryOff l)).toNat % 64)) = nodeLo0 n := by
  rw [chkWord_node, carryTarget_splice, Nat.mod_eq_of_lt hp, ← spliceWord l hz hp]
  exact BitVec.add_sub_cancel _ _

/-- Clear on the word: subtract the carried byte in place. -/
theorem clearWord (l : Nat) (n : Node) :
    nodeLo0 n - (((nodeLo0 n >>> ((BitVec.ofNat 64 (carryOff l)).toNat % 64)) &&& 255#64) <<<
      ((BitVec.ofNat 64 (carryOff l)).toNat % 64)) = nodeLo0 (carryClear l n) := by
  have h := restoreWord l (carryTarget_clear l n) (carryTarget_lt l n)
  rwa [carrySplice_clear] at h

theorem nodeLo1_clear (l : Nat) (n : Node) : nodeLo1 (carryClear l n) = nodeLo1 n := by
  have h := nodeLo1_splice l (carryTarget_clear l n) (carryTarget_lt l n)
  rw [carrySplice_clear] at h
  exact h.symm

theorem nodeHiBit_clear (l : Nat) (n : Node) : nodeHiBit (carryClear l n) = nodeHiBit n := by
  have h := nodeHiBit_splice l (carryTarget_clear l n) (carryTarget_lt l n)
  rw [carrySplice_clear] at h
  exact h.symm

/-- The per-target decode is the decode at the answer's own payload, gated on the payload. -/
theorem decodeHWotsT_eq_payload (l tgt : Nat) (ans : BitVec 256) :
    decodeHWotsT l tgt ans =
      if carryPayload l ans = tgt then decodeHWotsT l (carryPayload l ans) ans else none := by
  by_cases h : carryPayload l ans = tgt
  · rw [if_pos h, h]
  · rw [if_neg h]
    unfold carryPayload at h
    unfold decodeHWotsT
    simp only [h, false_and, ↓reduceIte]

end ShrincsGolfCandidate.Bgs4.Machine.CarryVer
