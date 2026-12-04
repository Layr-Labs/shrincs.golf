import ShrincsGolfCandidate.V3.CounterArithmetic

namespace ShrincsGolfCandidate.V3.CounterWire

open ShrincsGolf

theorem extract_inside {w : Nat} (x : BitVec w) (a len b n : Nat) (h : b + n ≤ len) :
    (x.extractLsb' a len).extractLsb' b n = x.extractLsb' (a + b) n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb', hi, show b + i < len by omega, Nat.add_assoc]

theorem readLong_nodes (b : Bytes 2944) :
    (readLong b).1.nodes = b.extractLsb' 0 23296 := by
  simp (discharger := decide) only [readLong, splitAt, BitVec.extractLsb'_extractLsb'_of_le]

theorem readLong_w02 (b : Bytes 2944) :
    (readLong b).1.w02 = b.extractLsb' 23296 41 := by
  simp (discharger := decide) only [readLong, splitAt, BitVec.extractLsb'_extractLsb'_of_le]

theorem readLong_w13 (b : Bytes 2944) :
    (readLong b).1.w13 = b.extractLsb' 23360 44 := by
  simp (discharger := decide) only [readLong, splitAt, BitVec.extractLsb'_extractLsb'_of_le]

theorem readLong_bgs (b : Bytes 2944) :
    (readLong b).1.bgs = b.extractLsb' 23488 55 := by
  simp (discharger := decide) only [readLong, splitAt, BitVec.extractLsb'_extractLsb'_of_le]

theorem readShort_nodes (b : Bytes 2942) :
    (readShort b).1.nodes = b.extractLsb' 0 23296 := by
  simp (discharger := decide) only [readShort, splitAt, BitVec.extractLsb'_extractLsb'_of_le]

theorem readShort_w02 (b : Bytes 2942) :
    (readShort b).1.w02 = b.extractLsb' 23296 41 := by
  simp (discharger := decide) only [readShort, splitAt, BitVec.extractLsb'_extractLsb'_of_le]

theorem readShort_w13 (b : Bytes 2942) :
    (readShort b).1.w13 = b.extractLsb' 23360 44 := by
  simp (discharger := decide) only [readShort, splitAt, BitVec.extractLsb'_extractLsb'_of_le]

theorem readShort_bgs (b : Bytes 2942) :
    (readShort b).1.bgs = b.extractLsb' 23424 55 := by
  simp (discharger := decide) only [readShort, splitAt, BitVec.extractLsb'_extractLsb'_of_le]

theorem unpack_nodes (w : Bytes 2942) (j : Fin 5 → Nat) :
    (unpack w j).extractLsb' 0 23296 = w.extractLsb' 0 23296 := by
  rw [← readLong_nodes, ← readShort_nodes]
  simp only [unpack, read_writeLong]

theorem unpack_w02 (w : Bytes 2942) (j : Fin 5 → Nat) :
    (unpack w j).extractLsb' 23296 41 = w.extractLsb' 23296 41 := by
  rw [← readLong_w02, ← readShort_w02]
  simp only [unpack, read_writeLong]

theorem unpack_w13 (w : Bytes 2942) (j : Fin 5 → Nat) :
    (unpack w j).extractLsb' 23360 44 = w.extractLsb' 23360 44 := by
  rw [← readLong_w13, ← readShort_w13]
  simp only [unpack, read_writeLong]

theorem unpack_bgs (w : Bytes 2942) (j : Fin 5 → Nat) :
    (unpack w j).extractLsb' 23488 55 = w.extractLsb' 23424 55 := by
  rw [← readLong_bgs, ← readShort_bgs]
  simp only [unpack, read_writeLong]


theorem unpack_low (w : Bytes 2942) (j : Fin 5 → Nat) (a n : Nat) (h : a + n ≤ 23296) :
    (unpack w j).extractLsb' a n = w.extractLsb' a n := by
  rw [← BitVec.extractLsb'_extractLsb'_of_le (x := unpack w j) h, unpack_nodes,
    BitVec.extractLsb'_extractLsb'_of_le h]

/-- Trailer word values, with zero padding on the last external word. -/
def shortWord (p : Payload) (g : Groups) : Fin 4 → BitVec 64 :=
  let v := Compact2942.CounterGroups.wire.symm g
  let a := splitAt 77 23 v
  let b := splitAt 57 20 a.1
  let d := splitAt 48 9 b.1
  fun i => match i with
  | 0 => a.2 ++ p.w02
  | 1 => b.2 ++ p.w13
  | 2 => d.2 ++ p.bgs
  | 3 => d.1.setWidth 64

private theorem appendNat {a b : Nat} (x : BitVec a) (y : BitVec b) :
    (x ++ y).toNat = x.toNat * 2^b + y.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm x.toNat, ← Nat.two_pow_add_eq_or_of_lt y.isLt]

set_option exponentiation.threshold 30000 in
set_option maxRecDepth 8192 in
theorem short_words (p : Payload) (g : Groups) :
    writeShort p g =
      (shortWord p g 3).extractLsb' 0 48 ++
      (shortWord p g 2 ++ (shortWord p g 1 ++ (shortWord p g 0 ++ p.nodes))) := by
  unfold writeShort shortWord
  dsimp only
  apply BitVec.eq_of_toNat_eq
  simp (discharger := decide) only [BitVec.extractLsb'_setWidth_of_le, BitVec.extractLsb'_eq_self, appendNat]
  ring

end ShrincsGolfCandidate.V3.CounterWire
