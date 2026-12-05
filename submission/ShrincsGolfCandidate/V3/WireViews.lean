import ShrincsGolfCandidate.V3.CounterArithmetic

namespace ShrincsGolfCandidate.V3.CounterWire

open ShrincsGolf

theorem extract_inside {w : Nat} (x : BitVec w) (a len b n : Nat) (h : b + n ≤ len) :
    (x.extractLsb' a len).extractLsb' b n = x.extractLsb' (a + b) n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb', hi, show b + i < len by omega, Nat.add_assoc]

theorem readLong_nodes (b : Bytes 2938) :
    (readLong b).1.nodes = b.extractLsb' 0 23296 := by
  simp (discharger := decide) only [readLong, splitAt, BitVec.extractLsb'_extractLsb'_of_le]

theorem readLong_w13 (b : Bytes 2938) :
    (readLong b).1.w13 = b.extractLsb' 23296 22 := by
  simp (discharger := decide) only [readLong, splitAt, BitVec.extractLsb'_extractLsb'_of_le]

theorem readLong_w02 (b : Bytes 2938) :
    (readLong b).1.w02 = b.extractLsb' 23318 21 := by
  simp (discharger := decide) only [readLong, splitAt, BitVec.extractLsb'_extractLsb'_of_le]

theorem readLong_bgs (b : Bytes 2938) :
    (readLong b).1.bgs = b.extractLsb' 23465 39 := by
  simp (discharger := decide) only [readLong, splitAt, BitVec.extractLsb'_extractLsb'_of_le]

theorem readShort_nodes (b : Bytes 2935) :
    (readShort b).1.nodes = b.extractLsb' 0 23296 := by
  simp (discharger := decide) only [readShort, splitAt, BitVec.extractLsb'_extractLsb'_of_le]

theorem readShort_w13 (b : Bytes 2935) :
    (readShort b).1.w13 = b.extractLsb' 23296 22 := by
  simp (discharger := decide) only [readShort, splitAt, BitVec.extractLsb'_extractLsb'_of_le]

theorem readShort_w02 (b : Bytes 2935) :
    (readShort b).1.w02 = b.extractLsb' 23318 21 := by
  simp (discharger := decide) only [readShort, splitAt, BitVec.extractLsb'_extractLsb'_of_le]

theorem unpack_nodes (w : Bytes 2935) (j : Fin 5 → Nat) :
    (unpack w j).extractLsb' 0 23296 = w.extractLsb' 0 23296 := by
  rw [← readLong_nodes, ← readShort_nodes]
  simp only [unpack, read_writeLong]

theorem unpack_w13 (w : Bytes 2935) (j : Fin 5 → Nat) :
    (unpack w j).extractLsb' 23296 22 = w.extractLsb' 23296 22 := by
  rw [← readLong_w13, ← readShort_w13]
  simp only [unpack, read_writeLong]

theorem unpack_w02 (w : Bytes 2935) (j : Fin 5 → Nat) :
    (unpack w j).extractLsb' 23318 21 = w.extractLsb' 23318 21 := by
  rw [← readLong_w02, ← readShort_w02]
  simp only [unpack, read_writeLong]

theorem unpack_low (w : Bytes 2935) (j : Fin 5 → Nat) (a n : Nat) (h : a + n ≤ 23296) :
    (unpack w j).extractLsb' a n = w.extractLsb' a n := by
  rw [← BitVec.extractLsb'_extractLsb'_of_le (x := unpack w j) h, unpack_nodes,
    BitVec.extractLsb'_extractLsb'_of_le h]

/-- Clean 3-word trailer (64 + 64 + 48 = 176 bits = 22 bytes): only `p.bgs` crosses a word boundary! -/
def shortWord (p : Payload) (g : Groups) : Fin 3 → BitVec 64
  | 0 => g.gF ++ (p.w02 ++ p.w13)
  | 1 => p.bgs.extractLsb' 0 4 ++ (g.lo3 ++ (g.lo2 ++ (g.lo1 ++ g.lo0)))
  | 2 => (p.bgs.extractLsb' 4 35 ++ g.rank).setWidth 64

private theorem appendNat {a b : Nat} (x : BitVec a) (y : BitVec b) :
    (x ++ y).toNat = x.toNat * 2 ^ b + y.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm x.toNat, ← Nat.two_pow_add_eq_or_of_lt y.isLt]

set_option exponentiation.threshold 30000 in
set_option maxRecDepth 8192 in
theorem short_words (p : Payload) (g : Groups) :
    writeShort p g =
      (shortWord p g 2).extractLsb' 0 56 ++
      (shortWord p g 1 ++ (shortWord p g 0 ++ p.nodes)) := by
  unfold writeShort shortWord splitAt
  dsimp only
  apply BitVec.eq_of_toNat_eq
  simp (discharger := decide) only [BitVec.extractLsb'_setWidth_of_le, BitVec.extractLsb'_eq_self,
    appendNat, pow_add]
  ring

end ShrincsGolfCandidate.V3.CounterWire
