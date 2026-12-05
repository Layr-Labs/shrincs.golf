/- The transmitted 2,926-byte signature and the internal 2,928-byte wire it stands for.
   The layout follows the selective-salt wire of the public 2,940-byte V3 entry (792bdbac):
   fields above the salt keep their byte addresses, and the last two bytes of the internal
   wire travel in the two unused bytes above the 112-bit salt. -/
import ShrincsGolfCandidate.Sparse2928.Proof.SparseWire

namespace ShrincsGolfCandidate.Sparse2928.Wire
open ShrincsGolf
set_option exponentiation.threshold 30000
set_option maxRecDepth 12000

/-- The transmitted signature. -/
abbrev Public := Bytes 2926

/-- Rebuild the internal wire: the two bytes above the salt move back to the end, and the two
    bytes above the salt become zero. -/
def widen (s : Public) : Signature :=
  s.extractLsb' 112 16 ++ (s.extractLsb' 128 23280 ++ ((0#16) ++ s.extractLsb' 0 112))

/-- Drop the two bytes above the salt and store the last two bytes of the internal wire there. -/
def compact (s : Signature) : Public :=
  s.extractLsb' 128 23280 ++ (s.extractLsb' 23408 16 ++ s.extractLsb' 0 112)

/-- The internal wires that honest signing produces: the two bytes above the salt are zero. -/
def normalized (s : Signature) : Prop := s.extractLsb' 112 16 = 0

/-- Bit `i` of the rebuilt internal wire. -/
theorem widen_getLsbD (s : Public) (i : Nat) :
    (widen s).getLsbD i =
      if i < 112 then s.getLsbD i else if i < 128 then false
      else if i < 23408 then s.getLsbD i else if i < 23424 then s.getLsbD (i - 23296) else false := by
  unfold widen
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero, Nat.zero_add]
  by_cases a : i < 112
  · have b : i < 128 := by omega
    have c : i < 23280 + (16 + 112) := by omega
    simp only [a, b, c, if_true, decide_true, Bool.true_and]
  · by_cases b : i < 128
    · have c : i < 23280 + (16 + 112) := by omega
      simp only [a, b, c, if_true, if_false]
    · by_cases c : i < 23408
      · have c' : i < 23280 + (16 + 112) := c
        have d : i - 128 < 23280 := by omega
        have e : 128 + (i - 128) = i := by omega
        simp only [a, b, c, c', d, e, if_true, if_false, decide_true, Bool.true_and]
      · have c' : ¬ i < 23280 + (16 + 112) := c
        by_cases d : i < 23424
        · have f : i - (23280 + (16 + 112)) < 16 := by omega
          have g : 112 + (i - (23280 + (16 + 112))) = i - 23296 := by omega
          simp only [a, b, c, c', d, f, g, if_true, if_false, decide_true, Bool.true_and]
        · have f : ¬ i - (23280 + (16 + 112)) < 16 := by omega
          simp only [a, b, c, c', d, f, if_false, decide_false, Bool.false_and]

/-- Bit `i` of the transmitted signature. -/
theorem compact_getLsbD (s : Signature) (i : Nat) :
    (compact s).getLsbD i =
      if i < 112 then s.getLsbD i else if i < 128 then s.getLsbD (i + 23296)
      else if i < 23408 then s.getLsbD i else false := by
  unfold compact
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases a : i < 112
  · have b : i < 16 + 112 := by omega
    simp only [a, b, if_true, decide_true, Bool.true_and]
  · by_cases b : i < 128
    · have b' : i < 16 + 112 := b
      have d : i - 112 < 16 := by omega
      have e : 23408 + (i - 112) = i + 23296 := by omega
      simp only [a, b, b', d, e, if_true, if_false, decide_true, Bool.true_and]
    · have b' : ¬ i < 16 + 112 := b
      by_cases c : i < 23408
      · have d : i - (16 + 112) < 23280 := by omega
        have e : 128 + (i - (16 + 112)) = i := by omega
        simp only [a, b, b', c, d, e, if_true, if_false, decide_true, Bool.true_and]
      · have d : ¬ i - (16 + 112) < 23280 := by omega
        simp only [a, b, b', c, d, if_false, decide_false, Bool.false_and]

theorem compact_widen (s : Public) : compact (widen s) = s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i < 23408 := hi
  rw [compact_getLsbD]
  by_cases a : i < 112
  · rw [if_pos a, widen_getLsbD, if_pos a]
  · rw [if_neg a]
    by_cases b : i < 128
    · rw [if_pos b, widen_getLsbD, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      exact congrArg s.getLsbD (by omega)
    · rw [if_neg b, if_pos hi', widen_getLsbD, if_neg a, if_neg b, if_pos hi']

theorem normalized_widen (s : Public) : normalized (widen s) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', widen_getLsbD, if_neg (by omega), if_pos (by omega)]
  simp

theorem widen_compact {s : Signature} (h : normalized s) : widen (compact s) = s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i < 23424 := hi
  have zero (j : Nat) (hj : j < 16) : s.getLsbD (112 + j) = false := by
    have := congrArg (fun v : BitVec 16 => v.getLsbD j) h
    simpa [BitVec.getLsbD_extractLsb', hj] using this
  rw [widen_getLsbD]
  by_cases a : i < 112
  · rw [if_pos a, compact_getLsbD, if_pos a]
  · rw [if_neg a]
    by_cases b : i < 128
    · rw [if_pos b]
      have := zero (i - 112) (by omega)
      rw [show 112 + (i - 112) = i by omega] at this
      exact this.symm
    · rw [if_neg b]
      by_cases c : i < 23408
      · rw [if_pos c, compact_getLsbD, if_neg a, if_neg b, if_pos c]
      · rw [if_neg c, if_pos hi', compact_getLsbD, if_neg (by omega), if_pos (by omega)]
        exact congrArg s.getLsbD (by omega)

theorem widen_injective : Function.Injective widen := fun a b h => by
  simpa only [compact_widen] using congrArg compact h

/-! ### Word and byte forms, for the loader in the verifier and the last step of the signer -/

/-- The word that holds the last eight bytes of the internal wire: six transmitted bytes and the
    two bytes that travelled above the nonce. -/
theorem widen_last_word (w : Public) :
    (widen w).extractLsb' 23360 64 =
      w.extractLsb' 23360 64 ||| ((w.extractLsb' 64 64 >>> 48) <<< 48) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', widen_getLsbD]
  have a : ¬ 23360 + j < 112 := by omega
  have b : ¬ 23360 + j < 128 := by omega
  by_cases low : j < 48
  · have c : 23360 + j < 23408 := by omega
    simp [hj, low, a, b, c]
  · have c : ¬ 23360 + j < 23408 := by omega
    have d : 23360 + j < 23424 := by omega
    have e : 23360 + j - 23296 = 64 + j := by omega
    have f : 48 + (j - 48) = j := by omega
    have g : w.getLsbD (23360 + j) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp [hj, low, a, b, c, d, e, f, g]

/-- The word that holds bytes 8 to 15: the upper six nonce bytes, then two zero bytes. -/
theorem widen_nonce_word (w : Public) :
    (widen w).extractLsb' 64 64 = (w.extractLsb' 64 64 <<< 16) >>> 16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', widen_getLsbD]
  by_cases low : j < 48
  · have a : 64 + j < 112 := by omega
    have b : 16 + j < 64 := by omega
    have c : ¬ 16 + j < 16 := by omega
    have d : 16 + j - 16 = j := by omega
    simp [hj, low, a, b, c, d]
  · have a : ¬ 64 + j < 112 := by omega
    have b : 64 + j < 128 := by omega
    have c : ¬ 16 + j < 64 := by omega
    simp [hj, low, a, b, c]

/-- Every other word of the internal wire is the transmitted word at the same place. -/
theorem widen_other_word (w : Public) (off : Nat) (aligned : off % 8 = 0) (inside : off < 2926)
    (notNonce : off ≠ 8) (notLast : off ≠ 2920) :
    (widen w).extractLsb' (8 * off) 64 = w.extractLsb' (8 * off) 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', widen_getLsbD]
  by_cases first : off = 0
  · subst off
    have a : j < 112 := by omega
    simp [a]
  · have a : ¬ 8 * off + j < 112 := by omega
    have b : ¬ 8 * off + j < 128 := by omega
    have c : 8 * off + j < 23408 := by omega
    simp [a, b, c]

/-- Byte `i` of the transmitted signature. -/
theorem compact_byte (s : Signature) (i : Nat) (hi : i < 2926) :
    (compact s).extractLsb' (8 * i) 8 =
      if 14 ≤ i ∧ i < 16 then s.extractLsb' (8 * (i + 2912)) 8 else s.extractLsb' (8 * i) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb', compact_getLsbD]
  by_cases top : 14 ≤ i ∧ i < 16
  · have a : ¬ 8 * i + j < 112 := by omega
    have b : 8 * i + j < 128 := by omega
    have c : 8 * i + j + 23296 = 8 * (i + 2912) + j := by omega
    rw [if_pos top, BitVec.getLsbD_extractLsb']
    simp [hj, a, b, c]
  · rw [if_neg top, BitVec.getLsbD_extractLsb']
    by_cases low : i < 14
    · have a : 8 * i + j < 112 := by omega
      simp [hj, a]
    · have a : ¬ 8 * i + j < 112 := by omega
      have b : ¬ 8 * i + j < 128 := by omega
      have c : 8 * i + j < 23408 := by omega
      simp [hj, a, b, c]

end ShrincsGolfCandidate.Sparse2928.Wire
#print axioms ShrincsGolfCandidate.Sparse2928.Wire.compact_widen
#print axioms ShrincsGolfCandidate.Sparse2928.Wire.widen_compact
