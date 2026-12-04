import ShrincsGolfCandidate.V3.Compact2942.VerifyTailLoader
import ShrincsGolfCandidate.V3.Compact2942.SignTailBits
namespace ShrincsGolfCandidate.V3.Compact2942.VerifyTail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def sw (q : Wire.ShortParts) (i : Nat) := (SignMachine.tail q).extractLsb' (64 * i) 64

theorem tail_parts (q : Wire.ShortParts) (i : Nat) : tailWord (Wire.compactView.symm q) i = sw q i := by
  unfold tailWord sw
  rw [SignMachine.wireAppend, BitVec.extractLsb'_append_eq_of_le (by omega)]
  simp

private theorem mask8 (i : Nat) : (18446744073709551608#64).getLsbD i = decide (3 ≤ i ∧ i < 64) := by
  by_cases h : i < 64
  · interval_cases i <;> rfl
  · simp [BitVec.getLsbD_of_ge _ _ (by omega : 64 ≤ i), h]

def old0 (s0 c0 : Word) := ((s0 <<< 23) >>> 23) ||| (c0 <<< 41)
def old1 (s0 s1 c1 : Word) := (s0 >>> 41) ||| ((s1 <<< 43) >>> 20) ||| (c1 <<< 44)
def old2 (c1 c2 c3 f : Word) := (c1 >>> 20) ||| (c2 <<< 3) ||| (c3 <<< 26) ||| (f <<< 48)
def old3 (s1 s2 f : Word) := (s1 >>> 21) ||| ((s2 <<< 52) >>> 9) ||| ((f >>> 16) <<< 55)

def longTail (q : Wire.Parts) : BitVec 256 :=
  ((((((((q.f.extractLsb' 16 9 ++ q.bgs) ++ q.f.extractLsb' 0 16) ++ q.c3) ++ q.c2) ++ q.c1) ++ q.w13) ++ q.c0) ++ q.w02)

def lw (q : Wire.Parts) (i : Nat) := (longTail q).extractLsb' (64 * i) 64

theorem long_parts (q : Wire.Parts) (i : Nat) : (Wire.longView.symm q).extractLsb' (23296 + 64 * i) 64 = lw q i := by
  change ((longTail q) ++ q.lowNodes).extractLsb' (23296 + 64 * i) 64 = _
  rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
  simp [lw]

theorem mixed (q : Wire.ShortParts) : ((sw q 3 <<< 16) >>> 30) = q.counters.mixed.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have ranges : i < 34 ∨ (34 ≤ i ∧ i < 64) := by omega
  rcases ranges with h | ⟨h, k⟩
  all_goals simp (disch := omega) only [sw, lw, SignMachine.tail, longTail, old0, old1, old2, old3,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, mask8,
    BitVec.getLsbD_of_ge, decide_eq_true, decide_eq_false, decide_true, decide_false, Bool.not_true, Bool.not_false,
    Bool.and_false, Bool.false_and, Bool.true_and, Bool.and_true, Bool.or_false, Bool.false_or, if_pos, if_neg,
    Nat.reduceMul, Nat.zero_add]
  all_goals first | rfl | (congr 1 <;> omega)

theorem base (q : Wire.ShortParts) : (((sw q 2 <<< 30) >>> 39) &&& 18446744073709551608#64) = (q.group.setWidth 64 <<< 3) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have ranges : i < 3 ∨ (3 ≤ i ∧ i < 25) ∨ (25 ≤ i ∧ i < 64) := by omega
  rcases ranges with h | ⟨h, k⟩ | ⟨h, k⟩
  all_goals simp (disch := omega) only [sw, lw, SignMachine.tail, longTail, old0, old1, old2, old3,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, mask8,
    BitVec.getLsbD_of_ge, decide_eq_true, decide_eq_false, decide_true, decide_false, Bool.not_true, Bool.not_false,
    Bool.and_false, Bool.false_and, Bool.true_and, Bool.and_true, Bool.or_false, Bool.false_or, if_pos, if_neg,
    Nat.reduceMul, Nat.zero_add]
  all_goals first | rfl | (congr 1 <;> omega)

theorem lo0 (q : Wire.ShortParts) : ((sw q 2 <<< 19) >>> 53) = q.counters.l0.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have ranges : i < 11 ∨ (11 ≤ i ∧ i < 64) := by omega
  rcases ranges with h | ⟨h, k⟩
  all_goals simp (disch := omega) only [sw, lw, SignMachine.tail, longTail, old0, old1, old2, old3,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, mask8,
    BitVec.getLsbD_of_ge, decide_eq_true, decide_eq_false, decide_true, decide_false, Bool.not_true, Bool.not_false,
    Bool.and_false, Bool.false_and, Bool.true_and, Bool.and_true, Bool.or_false, Bool.false_or, if_pos, if_neg,
    Nat.reduceMul, Nat.zero_add]
  all_goals first | rfl | (congr 1 <;> omega)

theorem lo1 (q : Wire.ShortParts) : ((sw q 2 <<< 8) >>> 53) = q.counters.l1.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have ranges : i < 11 ∨ (11 ≤ i ∧ i < 64) := by omega
  rcases ranges with h | ⟨h, k⟩
  all_goals simp (disch := omega) only [sw, lw, SignMachine.tail, longTail, old0, old1, old2, old3,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, mask8,
    BitVec.getLsbD_of_ge, decide_eq_true, decide_eq_false, decide_true, decide_false, Bool.not_true, Bool.not_false,
    Bool.and_false, Bool.false_and, Bool.true_and, Bool.and_true, Bool.or_false, Bool.false_or, if_pos, if_neg,
    Nat.reduceMul, Nat.zero_add]
  all_goals first | rfl | (congr 1 <;> omega)

theorem lo2 (q : Wire.ShortParts) : ((sw q 2 >>> 56) ||| ((sw q 3 <<< 61) >>> 53)) = q.counters.l2.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have ranges : i < 8 ∨ (8 ≤ i ∧ i < 11) ∨ (11 ≤ i ∧ i < 64) := by omega
  rcases ranges with h | ⟨h, k⟩ | ⟨h, k⟩
  all_goals simp (disch := omega) only [sw, lw, SignMachine.tail, longTail, old0, old1, old2, old3,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, mask8,
    BitVec.getLsbD_of_ge, decide_eq_true, decide_eq_false, decide_true, decide_false, Bool.not_true, Bool.not_false,
    Bool.and_false, Bool.false_and, Bool.true_and, Bool.and_true, Bool.or_false, Bool.false_or, if_pos, if_neg,
    Nat.reduceMul, Nat.zero_add]
  all_goals first | rfl | (congr 1 <;> omega)

theorem lo3 (q : Wire.ShortParts) : ((sw q 3 <<< 50) >>> 53) = q.counters.l3.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have ranges : i < 11 ∨ (11 ≤ i ∧ i < 64) := by omega
  rcases ranges with h | ⟨h, k⟩
  all_goals simp (disch := omega) only [sw, lw, SignMachine.tail, longTail, old0, old1, old2, old3,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, mask8,
    BitVec.getLsbD_of_ge, decide_eq_true, decide_eq_false, decide_true, decide_false, Bool.not_true, Bool.not_false,
    Bool.and_false, Bool.false_and, Bool.true_and, Bool.and_true, Bool.or_false, Bool.false_or, if_pos, if_neg,
    Nat.reduceMul, Nat.zero_add]
  all_goals first | rfl | (congr 1 <;> omega)

theorem short_fields (s : Wire.Short) :
    ((tailWord s 3 <<< 16) >>> 30) = (Wire.compactView s).counters.mixed.setWidth 64 ∧
    (((tailWord s 2 <<< 30) >>> 39) &&& 18446744073709551608#64) = ((Wire.compactView s).group.setWidth 64 <<< 3) ∧
    ((tailWord s 2 <<< 19) >>> 53) = (Wire.compactView s).counters.l0.setWidth 64 ∧
    ((tailWord s 2 <<< 8) >>> 53) = (Wire.compactView s).counters.l1.setWidth 64 ∧
    ((tailWord s 2 >>> 56) ||| ((tailWord s 3 <<< 61) >>> 53)) = (Wire.compactView s).counters.l2.setWidth 64 ∧
    ((tailWord s 3 <<< 50) >>> 53) = (Wire.compactView s).counters.l3.setWidth 64 := by
  obtain ⟨q, rfl⟩ := Wire.compactView.symm.surjective s
  simp only [tail_parts, Equiv.apply_symm_apply]
  exact ⟨mixed q, base q, lo0 q, lo1 q, lo2 q, lo3 q⟩

def parts (q : Wire.ShortParts) (f : BitVec 25) (c0 c1 c2 : BitVec 23) (c3 : BitVec 22) : Wire.Parts :=
  ⟨q.lowNodes, q.w02, q.w13, q.bgs, f, c0, c1, c2, c3⟩

theorem output0 (q : Wire.ShortParts) (f : BitVec 25) (c0 c1 c2 : BitVec 23) (c3 : BitVec 22) : old0 (sw q 0) (c0.setWidth 64) = lw (parts q f c0 c1 c2 c3) 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have ranges : i < 41 ∨ (41 ≤ i ∧ i < 64) := by omega
  rcases ranges with h | ⟨h, k⟩
  all_goals simp (disch := omega) only [parts, sw, lw, SignMachine.tail, longTail, old0, old1, old2, old3,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, mask8,
    BitVec.getLsbD_of_ge, decide_eq_true, decide_eq_false, decide_true, decide_false, Bool.not_true, Bool.not_false,
    Bool.and_false, Bool.false_and, Bool.true_and, Bool.and_true, Bool.or_false, Bool.false_or, if_pos, if_neg,
    Nat.reduceMul, Nat.zero_add]
  all_goals first | rfl | (congr 1 <;> omega)

theorem output1 (q : Wire.ShortParts) (f : BitVec 25) (c0 c1 c2 : BitVec 23) (c3 : BitVec 22) : old1 (sw q 0) (sw q 1) (c1.setWidth 64) = lw (parts q f c0 c1 c2 c3) 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have ranges : i < 23 ∨ (23 ≤ i ∧ i < 44) ∨ (44 ≤ i ∧ i < 64) := by omega
  rcases ranges with h | ⟨h, k⟩ | ⟨h, k⟩
  all_goals simp (disch := omega) only [parts, sw, lw, SignMachine.tail, longTail, old0, old1, old2, old3,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, mask8,
    BitVec.getLsbD_of_ge, decide_eq_true, decide_eq_false, decide_true, decide_false, Bool.not_true, Bool.not_false,
    Bool.and_false, Bool.false_and, Bool.true_and, Bool.and_true, Bool.or_false, Bool.false_or, if_pos, if_neg,
    Nat.reduceMul, Nat.zero_add]
  all_goals first | rfl | (congr 1 <;> omega)

theorem output2 (q : Wire.ShortParts) (f : BitVec 25) (c0 c1 c2 : BitVec 23) (c3 : BitVec 22) : old2 (c1.setWidth 64) (c2.setWidth 64) (c3.setWidth 64) (f.setWidth 64) = lw (parts q f c0 c1 c2 c3) 2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have ranges : i < 3 ∨ (3 ≤ i ∧ i < 26) ∨ (26 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 64) := by omega
  rcases ranges with h | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩
  all_goals simp (disch := omega) only [parts, sw, lw, SignMachine.tail, longTail, old0, old1, old2, old3,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, mask8,
    BitVec.getLsbD_of_ge, decide_eq_true, decide_eq_false, decide_true, decide_false, Bool.not_true, Bool.not_false,
    Bool.and_false, Bool.false_and, Bool.true_and, Bool.and_true, Bool.or_false, Bool.false_or, if_pos, if_neg,
    Nat.reduceMul, Nat.zero_add]
  all_goals first | rfl | (congr 1 <;> omega)

theorem output3 (q : Wire.ShortParts) (f : BitVec 25) (c0 c1 c2 : BitVec 23) (c3 : BitVec 22) : old3 (sw q 1) (sw q 2) (f.setWidth 64) = lw (parts q f c0 c1 c2 c3) 3 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have ranges : i < 43 ∨ (43 ≤ i ∧ i < 55) ∨ (55 ≤ i ∧ i < 64) := by omega
  rcases ranges with h | ⟨h, k⟩ | ⟨h, k⟩
  all_goals simp (disch := omega) only [parts, sw, lw, SignMachine.tail, longTail, old0, old1, old2, old3,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, mask8,
    BitVec.getLsbD_of_ge, decide_eq_true, decide_eq_false, decide_true, decide_false, Bool.not_true, Bool.not_false,
    Bool.and_false, Bool.false_and, Bool.true_and, Bool.and_true, Bool.or_false, Bool.false_or, if_pos, if_neg,
    Nat.reduceMul, Nat.zero_add]
  all_goals first | rfl | (congr 1 <;> omega)

end ShrincsGolfCandidate.V3.Compact2942.VerifyTail
