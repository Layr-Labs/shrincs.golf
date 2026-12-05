import ShrincsGolfCandidate.V3.SpecCarry
import ShrincsGolfCandidate.V3.CounterWire

namespace ShrincsGolfCandidate.V3.CarryWire

open ShrincsGolf CounterWire

set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

/-- All complete words shared by the 2944-byte workspace and the compressed signature. -/
structure Common where
  pre : BitVec 10368
  gap01 : BitVec 3904
  gap12 : BitVec 3776
  gap23 : BitVec 3904
  rest : BitVec 1088
  t0 : BitVec 64
  t1 : BitVec 64
  t2 : BitVec 64
  t3 : BitVec 64

structure Limbs where
  x0 : BitVec 64
  x1 : BitVec 64
  x2 : BitVec 64
  x3 : BitVec 64

structure Upper where
  x0 : BitVec 52
  x1 : BitVec 51
  x2 : BitVec 52
  x3 : BitVec 53

def writeLong (q : Common) (a : Limbs) : Bytes 2944 :=
  q.t3 ++ (q.t2 ++ (q.t1 ++ (q.t0 ++ (q.rest ++ (a.x3 ++ (q.gap23 ++ (a.x2 ++ (q.gap12 ++ (a.x1 ++ (q.gap01 ++ (a.x0 ++ (q.pre))))))))))))

def readLong (b : Bytes 2944) : Common × Limbs :=
  let part0 := splitAt 64 23488 b
  let part1 := splitAt 64 23424 part0.2
  let part2 := splitAt 64 23360 part1.2
  let part3 := splitAt 64 23296 part2.2
  let part4 := splitAt 1088 22208 part3.2
  let part5 := splitAt 64 22144 part4.2
  let part6 := splitAt 3904 18240 part5.2
  let part7 := splitAt 64 18176 part6.2
  let part8 := splitAt 3776 14400 part7.2
  let part9 := splitAt 64 14336 part8.2
  let part10 := splitAt 3904 10432 part9.2
  let part11 := splitAt 64 10368 part10.2
  (⟨part11.2, part10.1, part8.1, part6.1, part4.1, part3.1, part2.1, part1.1, part0.1⟩,
    ⟨part11.1, part9.1, part7.1, part5.1⟩)

@[simp] theorem read_writeLong (q : Common) (a : Limbs) : readLong (writeLong q a) = (q,a) := by
  cases q; cases a
  simp only [readLong, writeLong, split_join]

@[simp] theorem write_readLong (b : Bytes 2944) : writeLong (readLong b).1 (readLong b).2 = b := by
  simp only [writeLong, readLong, join_split]


def writeShort (q : Common) (a : Upper) : Bytes 2938 :=
  a.x3 ++ (a.x2 ++ (a.x1 ++ (a.x0 ++ (q.rest ++ (q.t3 ++ (q.gap23 ++ (q.t2 ++ (q.gap12 ++ (q.t1 ++ (q.gap01 ++ (q.t0 ++ (q.pre))))))))))))

def readShort (b : Bytes 2938) : Common × Upper :=
  let part0 := splitAt 53 23451 b
  let part1 := splitAt 52 23399 part0.2
  let part2 := splitAt 51 23348 part1.2
  let part3 := splitAt 52 23296 part2.2
  let part4 := splitAt 1088 22208 part3.2
  let part5 := splitAt 64 22144 part4.2
  let part6 := splitAt 3904 18240 part5.2
  let part7 := splitAt 64 18176 part6.2
  let part8 := splitAt 3776 14400 part7.2
  let part9 := splitAt 64 14336 part8.2
  let part10 := splitAt 3904 10432 part9.2
  let part11 := splitAt 64 10368 part10.2
  (⟨part11.2, part10.1, part8.1, part6.1, part4.1, part11.1, part9.1, part7.1, part5.1⟩,
    ⟨part3.1, part2.1, part1.1, part0.1⟩)

@[simp] theorem read_writeShort (q : Common) (a : Upper) : readShort (writeShort q a) = (q,a) := by
  cases q; cases a
  simp only [readShort, writeShort, split_join]

@[simp] theorem write_readShort (b : Bytes 2938) : writeShort (readShort b).1 (readShort b).2 = b := by
  simp only [writeShort, readShort, join_split]

def upper (a : Limbs) : Upper :=
  ⟨(splitAt 52 12 a.x0).1, (splitAt 51 13 a.x1).1, (splitAt 52 12 a.x2).1, (splitAt 53 11 a.x3).1⟩

def cleared (a : Upper) : Limbs :=
  ⟨a.x0 ++ (0 : BitVec 12), a.x1 ++ (0 : BitVec 13), a.x2 ++ (0 : BitVec 12), a.x3 ++ (0 : BitVec 11)⟩

def ZeroLow (a : Limbs) : Prop :=
  (splitAt 52 12 a.x0).2 = 0 ∧ (splitAt 51 13 a.x1).2 = 0 ∧ (splitAt 52 12 a.x2).2 = 0 ∧ (splitAt 53 11 a.x3).2 = 0


@[simp] theorem upper_cleared (a : Upper) : upper (cleared a) = a := by
  cases a; simp only [upper, cleared, split_join]

private theorem cleared_limb_zero {k p : Nat} (h : BitVec k) :
    (splitAt k p (h ++ (0 : BitVec p))).2 = 0 :=
  congrArg Prod.snd (split_join h (0 : BitVec p))

theorem cleared_zero (a : Upper) : ZeroLow (cleared a) :=
  ⟨cleared_limb_zero a.x0, cleared_limb_zero a.x1, cleared_limb_zero a.x2, cleared_limb_zero a.x3⟩

private theorem restore_limb {k p : Nat} (x : BitVec (k+p)) (zero : (splitAt k p x).2 = 0) :
    (splitAt k p x).1 ++ (0 : BitVec p) = x :=
  (congrArg (fun y : BitVec p => (splitAt k p x).1 ++ y) zero.symm).trans (join_split x)

theorem cleared_upper (a : Limbs) (zero : ZeroLow a) : cleared (upper a) = a := by
  obtain ⟨z0,z1,z2,z3⟩ := zero
  have a0 := restore_limb _ z0
  have a1 := restore_limb _ z1
  have a2 := restore_limb _ z2
  have a3 := restore_limb _ z3
  simp only [cleared,upper,a0,a1,a2,a3]

def pack (w : Bytes 2944) : Bytes 2938 := writeShort (readLong w).1 (upper (readLong w).2)
def unpack (w : Bytes 2938) : Bytes 2944 := writeLong (readShort w).1 (cleared (readShort w).2)

theorem pack_unpack (w : Bytes 2938) : pack (unpack w) = w := by
  simp only [pack, unpack, read_writeLong, upper_cleared, write_readShort]

theorem unpack_zero (w : Bytes 2938) : ZeroLow (readLong (unpack w)).2 := by
  simp only [unpack, read_writeLong]
  exact cleared_zero _

theorem unpack_pack (b : Bytes 2944) (h : ZeroLow (readLong b).2) : unpack (pack b) = b := by
  simp only [unpack, pack, read_writeShort, cleared_upper _ h, write_readLong]

theorem long_limb0 (b : Bytes 2944) : (readLong b).2.x0 = b.extractLsb' 10368 64 := by
  simp (discharger := decide) only [readLong, splitAt, BitVec.extractLsb'_extractLsb'_of_le]

theorem long_limb1 (b : Bytes 2944) : (readLong b).2.x1 = b.extractLsb' 14336 64 := by
  simp (discharger := decide) only [readLong, splitAt, BitVec.extractLsb'_extractLsb'_of_le]

theorem long_limb2 (b : Bytes 2944) : (readLong b).2.x2 = b.extractLsb' 18176 64 := by
  simp (discharger := decide) only [readLong, splitAt, BitVec.extractLsb'_extractLsb'_of_le]

theorem long_limb3 (b : Bytes 2944) : (readLong b).2.x3 = b.extractLsb' 22144 64 := by
  simp (discharger := decide) only [readLong, splitAt, BitVec.extractLsb'_extractLsb'_of_le]


end ShrincsGolfCandidate.V3.CarryWire

namespace ShrincsGolfCandidate.V3.Spec

open ShrincsGolf Requests Digits CounterWire

abbrev CarryShort := Bytes 2938
abbrev packCarry := CarryWire.pack
abbrev expandCarry := CarryWire.unpack
def encodeSigC (s : Sig) : CarryShort := packCarry (encodeSigLong s)
def decodeSigC (w : CarryShort) : Sig := decodeSigLong (expandCarry w)

def carryCanonical (s : Sig) : Prop :=
  ∀ l : Fin 4, carryTarget l ((s.ht l).auth ⟨0, by fin_cases l <;> decide⟩) = 0

private theorem low_nat {p k : Nat} (x : BitVec (k+p)) :
    (splitAt k p x).2 = 0 ↔ x.toNat % 2^p = 0 := by
  rw [← BitVec.toNat_inj]
  simp only [splitAt, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  rfl

theorem zero_iff_canonical (b : Bytes 2944) :
    CarryWire.ZeroLow (CarryWire.readLong b).2 ↔ carryCanonical (decodeSigLong b) := by
  unfold CarryWire.ZeroLow
  rw [low_nat,low_nat,low_nat,low_nat,CarryWire.long_limb0,CarryWire.long_limb1,CarryWire.long_limb2,CarryWire.long_limb3]
  constructor
  · intro h l
    fin_cases l
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  · intro h
    exact ⟨h 0,h 1,h 2,h 3⟩

theorem encodeSigC_decodeSigC (w : CarryShort) : encodeSigC (decodeSigC w) = w := by
  rw [encodeSigC, decodeSigC, encodeSigLong_decodeSigLong]
  exact CarryWire.pack_unpack w

theorem canonical_decodeSigC (w : CarryShort) : carryCanonical (decodeSigC w) :=
  (zero_iff_canonical _).mp (CarryWire.unpack_zero w)

theorem decodeSigC_encodeSigC (s : Sig) (canonical : carryCanonical s) : decodeSigC (encodeSigC s) = s := by
  have good : CarryWire.ZeroLow (CarryWire.readLong (encodeSigLong s)).2 :=
    (zero_iff_canonical _).mpr (by simpa only [decodeSigLong_encodeSigLong] using canonical)
  exact (congrArg decodeSigLong (CarryWire.unpack_pack (encodeSigLong s) good)).trans (decodeSigLong_encodeSigLong s)

end ShrincsGolfCandidate.V3.Spec
