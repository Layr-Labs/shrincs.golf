import ShrincsGolfCandidate.V3.WireViews
import ShrincsGolfCandidate.V3.RvCommon

namespace ShrincsGolfCandidate.V3.VerifyWire

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 CounterWire RvCommon

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

def fields (a b c d : Word) : Groups :=
  ⟨a.extractLsb' 41 23, c.extractLsb' 0 1 ++ b.extractLsb' 44 20,
   c.extractLsb' 1 18, c.extractLsb' 19 20, c.extractLsb' 39 17,
   d.extractLsb' 55 1 ++ c.extractLsb' 56 8⟩

theorem fields_wire (w : Bytes 2943) :
    fields (w.extractLsb' 23296 64) (w.extractLsb' 23360 64)
      (w.extractLsb' 23424 64) (w.extractLsb' 23488 64) = (readShort w).2 := by
  apply Groups.ext <;>
    simp (discharger := decide) only [fields, readShort, splitAt, extract_inside, Nat.reduceAdd, Nat.zero_add,
      BitVec.extractLsb'_append_extractLsb'_eq_extractLsb']

  exact BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (x := w) (start₁ := 23404) (start₂ := 23424) (len₁ := 20) (len₂ := 1) (by decide)

def rankWord (c d : Word) : Word :=
  (c >>> (56 : Nat)) ||| (((d >>> (55 : Nat)) &&& 1) <<< (8 : Nat))

def counterWord (a b c d : Word) : Fin 5 → Word
  | 0 => (a >>> (41 : Nat)) * 3
  | 1 => ((b >>> (44 : Nat)) ||| ((c &&& 1) <<< (20 : Nat))) * 3
  | 2 => ((((c <<< (45 : Nat)) >>> (45 : Nat)) &&& (-2 : Word))) |||
      (rv64_remu (rankWord c d) 13 <<< (19 : Nat))
  | 3 => (((c <<< (25 : Nat)) >>> (44 : Nat)) <<< (1 : Nat)) |||
      (rv64_remu (rv64_divu (rankWord c d) 13) 3 <<< (21 : Nat))
  | 4 => (((c <<< (8 : Nat)) >>> (47 : Nat)) <<< (1 : Nat)) |||
      (rv64_divu (rv64_divu (rankWord c d) 13) 3 <<< (18 : Nat))

private theorem bitOne (i : Nat) : (1 : Word).getLsbD i = decide (i = 0) := by
  change (1#64).getLsbD i = _
  rw [BitVec.getLsbD_one]
  rfl

private theorem ftsSlice (a : Word) :
    a >>> (41 : Nat) = (a.extractLsb' 41 23).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  try rw [show (-2 : Word) = ~~~(1#64) by decide]
  repeat rw [BitVec.getLsbD_setWidth]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
      BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false,
      BitVec.getLsbD_not, bitOne, BitVec.getLsbD_one, Nat.reduceEqDiff] <;>
    (try (repeat rw [BitVec.getLsbD_append])) <;>
    try simp (discharger := decide) only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.reduceLT, Nat.reduceSub,
      Nat.reduceAdd, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false] <;> rfl

private theorem zeroSlice (b c : Word) :
    (b >>> (44 : Nat)) ||| ((c &&& 1) <<< (20 : Nat)) = (c.extractLsb' 0 1 ++ b.extractLsb' 44 20).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  try rw [show (-2 : Word) = ~~~(1#64) by decide]
  repeat rw [BitVec.getLsbD_setWidth]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
      BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false,
      BitVec.getLsbD_not, bitOne, BitVec.getLsbD_one, Nat.reduceEqDiff] <;>
    (try (repeat rw [BitVec.getLsbD_append])) <;>
    try simp (discharger := decide) only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.reduceLT, Nat.reduceSub,
      Nat.reduceAdd, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false] <;> rfl

private theorem rankSlice (c d : Word) :
    rankWord c d = (d.extractLsb' 55 1 ++ c.extractLsb' 56 8).setWidth 64 := by
  unfold rankWord
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  try rw [show (-2 : Word) = ~~~(1#64) by decide]
  repeat rw [BitVec.getLsbD_setWidth]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
      BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false,
      BitVec.getLsbD_not, bitOne, BitVec.getLsbD_one, Nat.reduceEqDiff] <;>
    (try (repeat rw [BitVec.getLsbD_append])) <;>
    try simp (discharger := decide) only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.reduceLT, Nat.reduceSub,
      Nat.reduceAdd, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false] <;> rfl

private theorem oneSlice (c : Word) :
    (((c <<< (45 : Nat)) >>> (45 : Nat)) &&& (-2 : Word)) = (c.extractLsb' 1 18).setWidth 64 <<< (1 : Nat) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  try rw [show (-2 : Word) = ~~~(1#64) by decide]
  repeat rw [BitVec.getLsbD_setWidth]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
      BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false,
      BitVec.getLsbD_not, bitOne, BitVec.getLsbD_one, Nat.reduceEqDiff] <;>
    (try (repeat rw [BitVec.getLsbD_append])) <;>
    try simp (discharger := decide) only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.reduceLT, Nat.reduceSub,
      Nat.reduceAdd, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false] <;> rfl

private theorem twoSlice (c : Word) :
    (((c <<< (25 : Nat)) >>> (44 : Nat)) <<< (1 : Nat)) = (c.extractLsb' 19 20).setWidth 64 <<< (1 : Nat) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  try rw [show (-2 : Word) = ~~~(1#64) by decide]
  repeat rw [BitVec.getLsbD_setWidth]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
      BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false,
      BitVec.getLsbD_not, bitOne, BitVec.getLsbD_one, Nat.reduceEqDiff] <;>
    (try (repeat rw [BitVec.getLsbD_append])) <;>
    try simp (discharger := decide) only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.reduceLT, Nat.reduceSub,
      Nat.reduceAdd, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false] <;> rfl

private theorem threeSlice (c : Word) :
    (((c <<< (8 : Nat)) >>> (47 : Nat)) <<< (1 : Nat)) = (c.extractLsb' 39 17).setWidth 64 <<< (1 : Nat) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  try rw [show (-2 : Word) = ~~~(1#64) by decide]
  repeat rw [BitVec.getLsbD_setWidth]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
      BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false,
      BitVec.getLsbD_not, bitOne, BitVec.getLsbD_one, Nat.reduceEqDiff] <;>
    (try (repeat rw [BitVec.getLsbD_append])) <;>
    try simp (discharger := decide) only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.reduceLT, Nat.reduceSub,
      Nat.reduceAdd, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false] <;> rfl


private theorem word_nat (v : Word) : v = BitVec.ofNat 64 v.toNat := (BitVec.ofNat_toNat 64 v).symm

private theorem gather (n : Nat) (lo : BitVec n) (hi : Word) (fit : lo.toNat + 2^n * hi.toNat < 2^63) :
    (lo.setWidth 64 <<< (1 : Nat)) ||| (hi <<< (n + 1)) =
      BitVec.ofNat 64 (2 * (lo.toNat + 2^n * hi.toNat)) := by
  have low : 2 * lo.toNat < 2^(n+1) := by have := lo.isLt; rw [pow_succ]; omega
  have form : lo.toNat * 2 + hi.toNat * 2^(n+1) = 2 * (lo.toNat + 2^n * hi.toNat) := by ring
  rw [← BitVec.ofNat_toNat 64 lo]
  rw [wordShl, show 2^1 = 2 by decide]
  conv_lhs => rhs; rw [word_nat hi]
  rw [word_or_shift _ _ _ (by omega) (by rw [form]; omega), form]

theorem counter_value (a b c d : Word) (i : Fin 5) :
    counterWord a b c d i = BitVec.ofNat 64 (groupSize i * index (fields a b c d) i) := by
  let g := fields a b c d
  change _ = BitVec.ofNat 64 (groupSize i * index g i)
  have f : a >>> (41 : Nat) = BitVec.ofNat 64 g.fts.toNat := (ftsSlice a).trans (BitVec.ofNat_toNat 64 g.fts).symm
  have z : ((b >>> (44 : Nat)) ||| ((c &&& 1) <<< (20 : Nat))) = BitVec.ofNat 64 g.ht0.toNat := (zeroSlice b c).trans (BitVec.ofNat_toNat 64 g.ht0).symm
  have r : (rankWord c d).toNat = g.rank.toNat := by
    change (rankWord c d).toNat = (fields a b c d).rank.toNat
    rw [rankSlice, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt ((fields a b c d).rank.isLt.trans (by decide : 2^9 < 2^64))
  have a1 : (rv64_remu (rankWord c d) 13).toNat = g.rank.toNat % 13 := by
    exact ((wordRem_toNat (rankWord c d) 13 (by decide) (by decide)).trans (congrArg (· % 13) r))
  have rd : (rv64_divu (rankWord c d) 13).toNat = g.rank.toNat / 13 := by
    exact ((wordDiv_toNat (rankWord c d) 13 (by decide) (by decide)).trans (congrArg (· / 13) r))
  have a2 : (rv64_remu (rv64_divu (rankWord c d) 13) 3).toNat = g.rank.toNat / 13 % 3 := by
    exact ((wordRem_toNat (rv64_divu (rankWord c d) 13) 3 (by decide) (by decide)).trans (congrArg (· % 3) rd))
  have a3 : (rv64_divu (rv64_divu (rankWord c d) 13) 3).toNat = g.rank.toNat / 39 := by
    exact ((wordDiv_toNat (rv64_divu (rankWord c d) 13) 3 (by decide) (by decide)).trans (congrArg (· / 3) rd)).trans (Nat.div_div_eq_div_mul _ _ _)
  have hr : g.rank.toNat < 512 := g.rank.isLt
  fin_cases i
  · change (a >>> (41 : Nat)) * BitVec.ofNat 64 3 = BitVec.ofNat 64 (3 * g.fts.toNat)
    rw [f, ofNat64_mul, Nat.mul_comm]
  · change ((b >>> (44 : Nat)) ||| ((c &&& 1) <<< (20 : Nat))) * BitVec.ofNat 64 3 =
      BitVec.ofNat 64 (3 * g.ht0.toNat)
    rw [z, ofNat64_mul, Nat.mul_comm]
  · simp only [counterWord, oneSlice]
    have hb : g.lo1.toNat + 2^18 * (rv64_remu (rankWord c d) 13).toNat < 2^63 := by
      rw [a1]
      have bl : g.lo1.toNat < 262144 := g.lo1.isLt
      norm_num
      omega
    exact (gather 18 g.lo1 (rv64_remu (rankWord c d) 13) hb).trans (by rw [a1]; rfl)
  · simp only [counterWord, twoSlice]
    have hb : g.lo2.toNat + 2^20 * (rv64_remu (rv64_divu (rankWord c d) 13) 3).toNat < 2^63 := by
      rw [a2]
      have bl : g.lo2.toNat < 1048576 := g.lo2.isLt
      norm_num
      omega
    exact (gather 20 g.lo2 (rv64_remu (rv64_divu (rankWord c d) 13) 3) hb).trans (by rw [a2]; rfl)
  · simp only [counterWord, threeSlice]
    have hb : g.lo3.toNat + 2^17 * (rv64_divu (rv64_divu (rankWord c d) 13) 3).toNat < 2^63 := by
      rw [a3]
      have bl : g.lo3.toNat < 131072 := g.lo3.isLt
      norm_num
      omega
    exact (gather 17 g.lo3 (rv64_divu (rv64_divu (rankWord c d) 13) 3) hb).trans (by rw [a3]; rfl)

end ShrincsGolfCandidate.V3.VerifyWire
