import ShrincsGolfCandidate.V3.WireCarry

namespace ShrincsGolfCandidate.V3.CarryWire

open ShrincsGolf CounterWire
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem subfield {w : Nat} (x : BitVec w) (a len b n : Nat) (h : b + n ≤ len) :
    (x.extractLsb' a len).extractLsb' b n = x.extractLsb' (a+b) n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, show b+i<len by omega, Nat.add_assoc]

abbrev atWord {n : Nat} (b : Bytes n) (j : Nat) : BitVec 64 := b.extractLsb' (64*j) 64
private theorem long_pre (b : Bytes 2944) :
    (readLong b).1.pre = b.extractLsb' 0 10368 := by
  simp (discharger := decide) only [readLong,splitAt, BitVec.extractLsb'_extractLsb'_of_le]

private theorem long_gap01 (b : Bytes 2944) :
    (readLong b).1.gap01 = b.extractLsb' 10432 3904 := by
  simp (discharger := decide) only [readLong,splitAt, BitVec.extractLsb'_extractLsb'_of_le]

private theorem long_gap12 (b : Bytes 2944) :
    (readLong b).1.gap12 = b.extractLsb' 14400 3776 := by
  simp (discharger := decide) only [readLong,splitAt, BitVec.extractLsb'_extractLsb'_of_le]

private theorem long_gap23 (b : Bytes 2944) :
    (readLong b).1.gap23 = b.extractLsb' 18240 3904 := by
  simp (discharger := decide) only [readLong,splitAt, BitVec.extractLsb'_extractLsb'_of_le]

private theorem long_rest (b : Bytes 2944) :
    (readLong b).1.rest = b.extractLsb' 22208 1088 := by
  simp (discharger := decide) only [readLong,splitAt, BitVec.extractLsb'_extractLsb'_of_le]

private theorem long_t0 (b : Bytes 2944) :
    (readLong b).1.t0 = b.extractLsb' 23296 64 := by
  simp (discharger := decide) only [readLong,splitAt, BitVec.extractLsb'_extractLsb'_of_le]

private theorem long_t1 (b : Bytes 2944) :
    (readLong b).1.t1 = b.extractLsb' 23360 64 := by
  simp (discharger := decide) only [readLong,splitAt, BitVec.extractLsb'_extractLsb'_of_le]

private theorem long_t2 (b : Bytes 2944) :
    (readLong b).1.t2 = b.extractLsb' 23424 64 := by
  simp (discharger := decide) only [readLong,splitAt, BitVec.extractLsb'_extractLsb'_of_le]

private theorem long_t3 (b : Bytes 2944) :
    (readLong b).1.t3 = b.extractLsb' 23488 64 := by
  simp (discharger := decide) only [readLong,splitAt, BitVec.extractLsb'_extractLsb'_of_le]

private theorem short_pre (b : Bytes 2938) :
    (readShort b).1.pre = b.extractLsb' 0 10368 := by
  simp (discharger := decide) only [readShort,splitAt, BitVec.extractLsb'_extractLsb'_of_le]

private theorem short_gap01 (b : Bytes 2938) :
    (readShort b).1.gap01 = b.extractLsb' 10432 3904 := by
  simp (discharger := decide) only [readShort,splitAt, BitVec.extractLsb'_extractLsb'_of_le]

private theorem short_gap12 (b : Bytes 2938) :
    (readShort b).1.gap12 = b.extractLsb' 14400 3776 := by
  simp (discharger := decide) only [readShort,splitAt, BitVec.extractLsb'_extractLsb'_of_le]

private theorem short_gap23 (b : Bytes 2938) :
    (readShort b).1.gap23 = b.extractLsb' 18240 3904 := by
  simp (discharger := decide) only [readShort,splitAt, BitVec.extractLsb'_extractLsb'_of_le]

private theorem short_rest (b : Bytes 2938) :
    (readShort b).1.rest = b.extractLsb' 22208 1088 := by
  simp (discharger := decide) only [readShort,splitAt, BitVec.extractLsb'_extractLsb'_of_le]

private theorem short_t0 (b : Bytes 2938) :
    (readShort b).1.t0 = b.extractLsb' 10368 64 := by
  simp (discharger := decide) only [readShort,splitAt, BitVec.extractLsb'_extractLsb'_of_le]

private theorem short_t1 (b : Bytes 2938) :
    (readShort b).1.t1 = b.extractLsb' 14336 64 := by
  simp (discharger := decide) only [readShort,splitAt, BitVec.extractLsb'_extractLsb'_of_le]

private theorem short_t2 (b : Bytes 2938) :
    (readShort b).1.t2 = b.extractLsb' 18176 64 := by
  simp (discharger := decide) only [readShort,splitAt, BitVec.extractLsb'_extractLsb'_of_le]

private theorem short_t3 (b : Bytes 2938) :
    (readShort b).1.t3 = b.extractLsb' 22144 64 := by
  simp (discharger := decide) only [readShort,splitAt, BitVec.extractLsb'_extractLsb'_of_le]

private theorem short_x0 (b : Bytes 2938) :
    (readShort b).2.x0 = b.extractLsb' 23296 52 := by
  simp (discharger := decide) only [readShort, splitAt, BitVec.extractLsb'_extractLsb'_of_le]

private theorem short_x1 (b : Bytes 2938) :
    (readShort b).2.x1 = b.extractLsb' 23348 51 := by
  simp (discharger := decide) only [readShort, splitAt, BitVec.extractLsb'_extractLsb'_of_le]

private theorem short_x2 (b : Bytes 2938) :
    (readShort b).2.x2 = b.extractLsb' 23399 52 := by
  simp (discharger := decide) only [readShort, splitAt, BitVec.extractLsb'_extractLsb'_of_le]

private theorem short_x3 (b : Bytes 2938) :
    (readShort b).2.x3 = b.extractLsb' 23451 53 := by
  simp (discharger := decide) only [readShort, splitAt, BitVec.extractLsb'_extractLsb'_of_le]

private theorem pack_pre (b : Bytes 2944) :
    (pack b).extractLsb' 0 10368 = b.extractLsb' 0 10368 := by
  rw [← short_pre, ← long_pre]
  simp only [pack, read_writeShort]

private theorem pack_gap01 (b : Bytes 2944) :
    (pack b).extractLsb' 10432 3904 = b.extractLsb' 10432 3904 := by
  rw [← short_gap01, ← long_gap01]
  simp only [pack, read_writeShort]

private theorem pack_gap12 (b : Bytes 2944) :
    (pack b).extractLsb' 14400 3776 = b.extractLsb' 14400 3776 := by
  rw [← short_gap12, ← long_gap12]
  simp only [pack, read_writeShort]

private theorem pack_gap23 (b : Bytes 2944) :
    (pack b).extractLsb' 18240 3904 = b.extractLsb' 18240 3904 := by
  rw [← short_gap23, ← long_gap23]
  simp only [pack, read_writeShort]

private theorem pack_rest (b : Bytes 2944) :
    (pack b).extractLsb' 22208 1088 = b.extractLsb' 22208 1088 := by
  rw [← short_rest, ← long_rest]
  simp only [pack, read_writeShort]

theorem pack_ordinary (b : Bytes 2944) (j : Nat) (below : j < 364)
    (n0 : j ≠ 162) (n1 : j ≠ 224) (n2 : j ≠ 284) (n3 : j ≠ 346) :
    atWord (pack b) j = atWord b j := by
  have within (off width start : Nat) (eq : off=64*start) (le : start ≤ j)
      (room : 64*(j-start)+64 ≤ width) (part : (pack b).extractLsb' off width = b.extractLsb' off width) :
      atWord (pack b) j = atWord b j := by
    have pos : off+64*(j-start) = 64*j := by omega
    unfold atWord
    rw [← pos, ← subfield _ off width _ _ room, part, subfield _ off width _ _ room]
  by_cases b162 : j<162
  · exact within 0 10368 0 rfl (by omega) (by omega) (pack_pre b)
  by_cases b224 : j<224
  · exact within 10432 3904 163 rfl (by omega) (by omega) (pack_gap01 b)
  by_cases b284 : j<284
  · exact within 14400 3776 225 rfl (by omega) (by omega) (pack_gap12 b)
  by_cases b346 : j<346
  · exact within 18240 3904 285 rfl (by omega) (by omega) (pack_gap23 b)
  exact within 22208 1088 347 rfl (by omega) (by omega) (pack_rest b)
theorem pack_moved0 (b : Bytes 2944) : atWord (pack b) 162 = atWord b 364 := by
  change (pack b).extractLsb' 10368 64 = b.extractLsb' 23296 64
  rw [← long_t0, ← short_t0 (pack b)]
  simp only [pack,read_writeShort]

theorem pack_moved1 (b : Bytes 2944) : atWord (pack b) 224 = atWord b 365 := by
  change (pack b).extractLsb' 14336 64 = b.extractLsb' 23360 64
  rw [← long_t1, ← short_t1 (pack b)]
  simp only [pack,read_writeShort]

theorem pack_moved2 (b : Bytes 2944) : atWord (pack b) 284 = atWord b 366 := by
  change (pack b).extractLsb' 18176 64 = b.extractLsb' 23424 64
  rw [← long_t2, ← short_t2 (pack b)]
  simp only [pack,read_writeShort]

theorem pack_moved3 (b : Bytes 2944) : atWord (pack b) 346 = atWord b 367 := by
  change (pack b).extractLsb' 22144 64 = b.extractLsb' 23488 64
  rw [← long_t3, ← short_t3 (pack b)]
  simp only [pack,read_writeShort]

private theorem unpack_pre (b : Bytes 2938) :
    (unpack b).extractLsb' 0 10368 = b.extractLsb' 0 10368 := by
  rw [← long_pre, ← short_pre]
  simp only [unpack, read_writeLong]

private theorem unpack_gap01 (b : Bytes 2938) :
    (unpack b).extractLsb' 10432 3904 = b.extractLsb' 10432 3904 := by
  rw [← long_gap01, ← short_gap01]
  simp only [unpack, read_writeLong]

private theorem unpack_gap12 (b : Bytes 2938) :
    (unpack b).extractLsb' 14400 3776 = b.extractLsb' 14400 3776 := by
  rw [← long_gap12, ← short_gap12]
  simp only [unpack, read_writeLong]

private theorem unpack_gap23 (b : Bytes 2938) :
    (unpack b).extractLsb' 18240 3904 = b.extractLsb' 18240 3904 := by
  rw [← long_gap23, ← short_gap23]
  simp only [unpack, read_writeLong]

private theorem unpack_rest (b : Bytes 2938) :
    (unpack b).extractLsb' 22208 1088 = b.extractLsb' 22208 1088 := by
  rw [← long_rest, ← short_rest]
  simp only [unpack, read_writeLong]

theorem unpack_ordinary (b : Bytes 2938) (j : Nat) (below : j < 364)
    (n0 : j ≠ 162) (n1 : j ≠ 224) (n2 : j ≠ 284) (n3 : j ≠ 346) :
    atWord (unpack b) j = atWord b j := by
  have within (off width start : Nat) (eq : off=64*start) (le : start ≤ j)
      (room : 64*(j-start)+64 ≤ width) (part : (unpack b).extractLsb' off width = b.extractLsb' off width) :
      atWord (unpack b) j = atWord b j := by
    have pos : off+64*(j-start) = 64*j := by omega
    unfold atWord
    rw [← pos, ← subfield _ off width _ _ room, part, subfield _ off width _ _ room]
  by_cases b162 : j<162
  · exact within 0 10368 0 rfl (by omega) (by omega) (unpack_pre b)
  by_cases b224 : j<224
  · exact within 10432 3904 163 rfl (by omega) (by omega) (unpack_gap01 b)
  by_cases b284 : j<284
  · exact within 14400 3776 225 rfl (by omega) (by omega) (unpack_gap12 b)
  by_cases b346 : j<346
  · exact within 18240 3904 285 rfl (by omega) (by omega) (unpack_gap23 b)
  exact within 22208 1088 347 rfl (by omega) (by omega) (unpack_rest b)
theorem unpack_moved0 (b : Bytes 2938) : atWord (unpack b) 364 = atWord b 162 := by
  change (unpack b).extractLsb' 23296 64 = b.extractLsb' 10368 64
  rw [← short_t0, ← long_t0 (unpack b)]
  simp only [unpack,read_writeLong]

theorem unpack_moved1 (b : Bytes 2938) : atWord (unpack b) 365 = atWord b 224 := by
  change (unpack b).extractLsb' 23360 64 = b.extractLsb' 14336 64
  rw [← short_t1, ← long_t1 (unpack b)]
  simp only [unpack,read_writeLong]

theorem unpack_moved2 (b : Bytes 2938) : atWord (unpack b) 366 = atWord b 284 := by
  change (unpack b).extractLsb' 23424 64 = b.extractLsb' 18176 64
  rw [← short_t2, ← long_t2 (unpack b)]
  simp only [unpack,read_writeLong]

theorem unpack_moved3 (b : Bytes 2938) : atWord (unpack b) 367 = atWord b 346 := by
  change (unpack b).extractLsb' 23488 64 = b.extractLsb' 22144 64
  rw [← short_t3, ← long_t3 (unpack b)]
  simp only [unpack,read_writeLong]


def trailer (a : Upper) : Fin 4 → BitVec 64
  | 0 => a.x1.extractLsb' 0 12 ++ a.x0
  | 1 => a.x2.extractLsb' 0 25 ++ a.x1.extractLsb' 12 39
  | 2 => a.x3.extractLsb' 0 37 ++ a.x2.extractLsb' 25 27
  | 3 => (a.x3.extractLsb' 37 16).setWidth 64

private theorem lastPad (b : Bytes 2938) :
    (b.extractLsb' 23488 16).setWidth 64 = b.extractLsb' 23488 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i<16
  · simp [BitVec.getLsbD_setWidth, h, hi]
  · have off : 8*2938 ≤ 23488+i := by omega
    simp [BitVec.getLsbD_setWidth, h, hi, BitVec.getLsbD_of_ge b _ off]

theorem short_trailer (b : Bytes 2938) (i : Fin 4) :
    trailer (readShort b).2 i = atWord b (364+i.val) := by
  fin_cases i
  · simp (discharger := decide) only [trailer,short_x0,short_x1,subfield,Nat.reduceAdd,Nat.zero_add]
    exact BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (x := b) (start₁ := 23296) (start₂ := 23348)
      (len₁ := 52) (len₂ := 12) (by decide)
  · simp (discharger := decide) only [trailer,short_x1,short_x2,subfield,Nat.reduceAdd,Nat.zero_add]
    exact BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (x := b) (start₁ := 23360) (start₂ := 23399)
      (len₁ := 39) (len₂ := 25) (by decide)
  · simp (discharger := decide) only [trailer,short_x2,short_x3,subfield,Nat.reduceAdd,Nat.zero_add]
    exact BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (x := b) (start₁ := 23424) (start₂ := 23451)
      (len₁ := 27) (len₂ := 37) (by decide)

  · simp (discharger := decide) only [trailer,short_x3,subfield,Nat.reduceAdd]
    exact lastPad b

theorem pack_trailer (b : Bytes 2944) (i : Fin 4) :
    atWord (pack b) (364+i.val) = trailer (upper (readLong b).2) i := by
  rw [← short_trailer]
  simp only [pack,read_writeShort]

theorem unpack_limb0 (b : Bytes 2938) : atWord (unpack b) 162 = (cleared (readShort b).2).x0 := by
  change (unpack b).extractLsb' 10368 64 = _
  rw [← long_limb0]
  simp only [unpack, read_writeLong]

theorem unpack_limb1 (b : Bytes 2938) : atWord (unpack b) 224 = (cleared (readShort b).2).x1 := by
  change (unpack b).extractLsb' 14336 64 = _
  rw [← long_limb1]
  simp only [unpack, read_writeLong]

theorem unpack_limb2 (b : Bytes 2938) : atWord (unpack b) 284 = (cleared (readShort b).2).x2 := by
  change (unpack b).extractLsb' 18176 64 = _
  rw [← long_limb2]
  simp only [unpack, read_writeLong]

theorem unpack_limb3 (b : Bytes 2938) : atWord (unpack b) 346 = (cleared (readShort b).2).x3 := by
  change (unpack b).extractLsb' 22144 64 = _
  rw [← long_limb3]
  simp only [unpack, read_writeLong]

end ShrincsGolfCandidate.V3.CarryWire
