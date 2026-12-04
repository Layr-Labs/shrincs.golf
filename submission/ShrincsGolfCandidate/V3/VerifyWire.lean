import ShrincsGolfCandidate.V3.WireViews
import ShrincsGolfCandidate.V3.RvCommon

namespace ShrincsGolfCandidate.V3.VerifyWire

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 CounterWire RvCommon

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false


def fields (a b c : Word) : Groups :=
  ⟨a.extractLsb' 41 15, b.extractLsb' 44 7 ++ a.extractLsb' 56 8,
   c.extractLsb' 0 2 ++ b.extractLsb' 51 13, c.extractLsb' 2 15, c.extractLsb' 17 15, c.extractLsb' 32 25⟩

theorem fields_wire (w : Bytes 2942) : fields (w.extractLsb' 23296 64) (w.extractLsb' 23360 64)
      (w.extractLsb' 23424 64) = (readShort w).2 := by
  apply Groups.ext <;>
    simp (discharger := decide) only [fields, readShort, splitAt, extract_inside, Nat.reduceAdd, Nat.zero_add]
  exact BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (x := w) (start₁ := 23411) (start₂ := 23424)
    (len₁ := 13) (len₂ := 2) (by decide)

def rankWord (c : Word) : Word := (c <<< (7 : Nat)) >>> (39 : Nat)

def counterWord (a b c _d : Word) (i : Fin 5) : Word :=
  let r := rankWord c
  let q1 := rv64_divu r 25
  let q2 := rv64_divu q1 27
  let q3 := rv64_divu q2 26
  match i with
  | 0 => ((rv64_divu q3 17 <<< (15 : Nat)) ||| ((a <<< (8 : Nat)) >>> (49 : Nat)))*7
  | 1 => ((a >>> (56 : Nat)) ||| (((b >>> (44 : Nat)) &&& 127) <<< (8 : Nat)) ||| (rv64_remu r 25 <<< (15 : Nat)))*7
  | 2 => ((b >>> (51 : Nat)) ||| ((c &&& 3) <<< (13 : Nat)) ||| (rv64_remu q1 27 <<< (15 : Nat)))*7
  | 3 => (((c <<< (47 : Nat)) >>> (49 : Nat)) ||| (rv64_remu q2 26 <<< (15 : Nat)))*7
  | 4 => (((c <<< (32 : Nat)) >>> (49 : Nat)) ||| (rv64_remu q3 17 <<< (15 : Nat)))*7

private theorem bits3 (i : Nat) : (3 : Word).getLsbD i = decide (i < 2) := by
  rw [show (3 : Word) = (BitVec.allOnes 2).setWidth 64 by decide,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases small : i<2
  · simp [small, show i<64 by omega]
  · simp [small]

private theorem bits127 (i : Nat) : (127 : Word).getLsbD i = decide (i < 7) := by
  rw [show (127 : Word) = (BitVec.allOnes 7).setWidth 64 by decide,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases small : i<7
  · simp [small, show i<64 by omega]
  · simp [small]

private theorem fSlice (a : Word) : ((a <<< (8 : Nat)) >>> (49 : Nat)) = (a.extractLsb' 41 15).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  repeat rw [BitVec.getLsbD_setWidth]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
      BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false,
      bits3, bits127, BitVec.getLsbD_one, Nat.reduceEqDiff] <;>
    (try (repeat rw [BitVec.getLsbD_append])) <;>
    try simp (discharger := decide) only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.reduceLT, Nat.reduceSub,
      Nat.reduceAdd, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false] <;> rfl

private theorem zeroSlice (a b : Word) : (a >>> (56 : Nat)) ||| (((b >>> (44 : Nat)) &&& 127) <<< (8 : Nat)) = (b.extractLsb' 44 7 ++ a.extractLsb' 56 8).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  repeat rw [BitVec.getLsbD_setWidth]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
      BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false,
      bits3, bits127, BitVec.getLsbD_one, Nat.reduceEqDiff] <;>
    (try (repeat rw [BitVec.getLsbD_append])) <;>
    try simp (discharger := decide) only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.reduceLT, Nat.reduceSub,
      Nat.reduceAdd, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false] <;> rfl

private theorem oneSlice (b c : Word) : (b >>> (51 : Nat)) ||| ((c &&& 3) <<< (13 : Nat)) = (c.extractLsb' 0 2 ++ b.extractLsb' 51 13).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  repeat rw [BitVec.getLsbD_setWidth]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
      BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false,
      bits3, bits127, BitVec.getLsbD_one, Nat.reduceEqDiff] <;>
    (try (repeat rw [BitVec.getLsbD_append])) <;>
    try simp (discharger := decide) only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.reduceLT, Nat.reduceSub,
      Nat.reduceAdd, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false] <;> rfl

private theorem twoSlice (c : Word) : ((c <<< (47 : Nat)) >>> (49 : Nat)) = (c.extractLsb' 2 15).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  repeat rw [BitVec.getLsbD_setWidth]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
      BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false,
      bits3, bits127, BitVec.getLsbD_one, Nat.reduceEqDiff] <;>
    (try (repeat rw [BitVec.getLsbD_append])) <;>
    try simp (discharger := decide) only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.reduceLT, Nat.reduceSub,
      Nat.reduceAdd, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false] <;> rfl

private theorem threeSlice (c : Word) : ((c <<< (32 : Nat)) >>> (49 : Nat)) = (c.extractLsb' 17 15).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  repeat rw [BitVec.getLsbD_setWidth]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
      BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false,
      bits3, bits127, BitVec.getLsbD_one, Nat.reduceEqDiff] <;>
    (try (repeat rw [BitVec.getLsbD_append])) <;>
    try simp (discharger := decide) only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.reduceLT, Nat.reduceSub,
      Nat.reduceAdd, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false] <;> rfl

private theorem rankSlice (c : Word) : rankWord c = (c.extractLsb' 32 25).setWidth 64 := by
  unfold rankWord
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  repeat rw [BitVec.getLsbD_setWidth]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
      BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false,
      bits3, bits127, BitVec.getLsbD_one, Nat.reduceEqDiff] <;>
    (try (repeat rw [BitVec.getLsbD_append])) <;>
    try simp (discharger := decide) only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.reduceLT, Nat.reduceSub,
      Nat.reduceAdd, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false] <;> rfl


private theorem gather (lo : BitVec 15) (hi : Word) (bound : hi.toNat<128) :
    (lo.setWidth 64 ||| (hi <<< (15 : Nat))) * 7 = BitVec.ofNat 64 (7*(lo.toNat + 32768*hi.toNat)) := by
  have maxLo : lo.toNat < 32768 := lo.isLt
  have width : hi = BitVec.ofNat 64 hi.toNat := (BitVec.ofNat_toNat 64 hi).symm
  rw [← BitVec.ofNat_toNat 64 lo]
  conv_lhs => lhs; rhs; rw [width]
  rw [word_or_shift _ _ _ maxLo (by omega)]
  change BitVec.ofNat 64 _ * BitVec.ofNat 64 7 = _
  rw [ofNat64_mul]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem counter_value (a b c d : Word) (i : Fin 5) :
    counterWord a b c d i = BitVec.ofNat 64 (groupSize i * index (fields a b c) i) := by
  let g := fields a b c
  let r := rankWord c
  let v1 := rv64_divu r 25
  let v2 := rv64_divu v1 27
  let v3 := rv64_divu v2 26
  have rr : r.toNat = g.rank.toNat := by
    change (rankWord c).toNat = _
    rw [rankSlice, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (g.rank.isLt.trans (by decide : 2^25<2^64))
  have hr : g.rank.toNat < 33554432 := g.rank.isLt
  have d1 : (rv64_divu r 25).toNat = g.rank.toNat/25 :=
    (wordDiv_toNat r 25 (by decide) (by decide)).trans (congrArg (· / 25) rr)
  have m1 : (rv64_remu r 25).toNat = g.rank.toNat%25 :=
    (wordRem_toNat r 25 (by decide) (by decide)).trans (congrArg (· % 25) rr)
  have d2 : (rv64_divu v1 27).toNat = g.rank.toNat/25/27 :=
    (wordDiv_toNat v1 27 (by decide) (by decide)).trans (congrArg (· / 27) d1)
  have m2 : (rv64_remu v1 27).toNat = g.rank.toNat/25%27 :=
    (wordRem_toNat v1 27 (by decide) (by decide)).trans (congrArg (· % 27) d1)
  have d3 : (rv64_divu v2 26).toNat = g.rank.toNat/25/27/26 :=
    (wordDiv_toNat v2 26 (by decide) (by decide)).trans (congrArg (· / 26) d2)
  have m3 : (rv64_remu v2 26).toNat = g.rank.toNat/25/27%26 :=
    (wordRem_toNat v2 26 (by decide) (by decide)).trans (congrArg (· % 26) d2)
  have d4 : (rv64_divu v3 17).toNat = g.rank.toNat/25/27/26/17 :=
    (wordDiv_toNat v3 17 (by decide) (by decide)).trans (congrArg (· / 17) d3)
  have m4 : (rv64_remu v3 17).toNat = g.rank.toNat/25/27/26%17 :=
    (wordRem_toNat v3 17 (by decide) (by decide)).trans (congrArg (· % 17) d3)
  fin_cases i
  · simp only [counterWord, fSlice]
    rw [BitVec.or_comm]
    have bound : (rv64_divu v3 17).toNat < 128 := by rw [d4]; omega
    exact (gather g.loF (rv64_divu v3 17) bound).trans (by rw [d4]; rfl)
  · simp only [counterWord, zeroSlice]
    have bound : (rv64_remu r 25).toNat < 128 := by rw [m1]; omega
    exact (gather g.lo0 (rv64_remu r 25) bound).trans (by rw [m1]; rfl)
  · simp only [counterWord, oneSlice]
    have bound : (rv64_remu v1 27).toNat < 128 := by rw [m2]; omega
    exact (gather g.lo1 (rv64_remu v1 27) bound).trans (by rw [m2]; rfl)
  · simp only [counterWord, twoSlice]
    have bound : (rv64_remu v2 26).toNat < 128 := by rw [m3]; omega
    exact (gather g.lo2 (rv64_remu v2 26) bound).trans (by rw [m3]; rfl)
  · simp only [counterWord, threeSlice]
    have bound : (rv64_remu v3 17).toNat < 128 := by rw [m4]; omega
    exact (gather g.lo3 (rv64_remu v3 17) bound).trans (by rw [m4]; rfl)

theorem forest_value (w : Bytes 2942) :
    (w.extractLsb' 23424 64 >>> (57 : Nat)) ||| (w.extractLsb' 23488 64 <<< (7 : Nat)) =
      (w.extractLsb' 23481 55).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false, decide_true, decide_false,
      Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false] <;> rfl

end ShrincsGolfCandidate.V3.VerifyWire
