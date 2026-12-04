import ShrincsGolf
import ShrincsGolfCandidate.V3.Compact2942.CounterGroups

namespace ShrincsGolfCandidate.V3.CounterWire

open ShrincsGolf

/-- Two contiguous, little-endian fields. -/
def splitAt (hi lo : Nat) (x : BitVec (hi + lo)) : BitVec hi × BitVec lo :=
  (x.extractLsb' lo hi, x.extractLsb' 0 lo)

@[simp] theorem split_join {hi lo : Nat} (a : BitVec hi) (b : BitVec lo) :
    splitAt hi lo (a ++ b) = (a, b) :=
  Prod.ext BitVec.extractLsb'_append_eq_left BitVec.extractLsb'_append_eq_right

@[simp] theorem join_split {hi lo : Nat} (x : BitVec (hi + lo)) :
    (splitAt hi lo x).1 ++ (splitAt hi lo x).2 = x :=
  BitVec.extractLsb'_append_extractLsb'

structure Payload where
  nodes : BitVec 23296
  w02   : BitVec 41
  w13   : BitVec 44
  bgs   : BitVec 55

@[ext] structure Raw where
  fts : BitVec 25
  ht0 : BitVec 23
  ht1 : BitVec 23
  ht2 : BitVec 23
  ht3 : BitVec 22

abbrev Groups := Compact2942.CounterGroups.Fields

def writeLong (p : Payload) (c : Raw) : Bytes 2944 :=
  let pieces := splitAt 9 16 c.fts
  pieces.1 ++ (p.bgs ++ (pieces.2 ++ (c.ht3 ++ (c.ht2 ++ (c.ht1 ++ (p.w13 ++ (c.ht0 ++ (p.w02 ++ (p.nodes)))))))))

def readLong (bits : Bytes 2944) : Payload × Raw :=
  let part0 := splitAt 9 23543 bits
  let part1 := splitAt 55 23488 part0.2
  let part2 := splitAt 16 23472 part1.2
  let part3 := splitAt 22 23450 part2.2
  let part4 := splitAt 23 23427 part3.2
  let part5 := splitAt 23 23404 part4.2
  let part6 := splitAt 44 23360 part5.2
  let part7 := splitAt 23 23337 part6.2
  let part8 := splitAt 41 23296 part7.2
  (⟨part8.2, part8.1, part6.1, part1.1⟩,
    ⟨part0.1 ++ part2.1, part7.1, part5.1, part4.1, part3.1⟩)

@[simp] theorem read_writeLong (p : Payload) (c : Raw) :
    readLong (writeLong p c) = (p, c) := by
  cases p
  cases c
  simp only [readLong, writeLong, split_join, join_split]

@[simp] theorem write_readLong (b : Bytes 2944) :
    writeLong (readLong b).1 (readLong b).2 = b := by
  simp only [writeLong, readLong, split_join, join_split]

/-- The mask fields occupy the low bits of the first three trailer words.
    Their remaining bits and the final six bytes hold the packed group fields. -/
def writeShort (p : Payload) (c : Groups) : Bytes 2942 :=
  let v := Compact2942.CounterGroups.wire.symm c
  let a := splitAt 77 23 v
  let b := splitAt 57 20 a.1
  let d := splitAt 48 9 b.1
  d.1 ++ (d.2 ++ (p.bgs ++ (b.2 ++ (p.w13 ++ (a.2 ++ (p.w02 ++ p.nodes))))))

def readShort (bits : Bytes 2942) : Payload × Groups :=
  let a := splitAt 48 23488 bits
  let b := splitAt 9 23479 a.2
  let c := splitAt 55 23424 b.2
  let d := splitAt 20 23404 c.2
  let e := splitAt 44 23360 d.2
  let f := splitAt 23 23337 e.2
  let g := splitAt 41 23296 f.2
  (⟨g.2, g.1, e.1, c.1⟩, Compact2942.CounterGroups.wire (((a.1 ++ b.1) ++ d.1) ++ f.1))

@[simp] theorem read_writeShort (p : Payload) (c : Groups) :
    readShort (writeShort p c) = (p, c) := by
  cases p
  simp only [readShort, writeShort, split_join, join_split, Equiv.apply_symm_apply]

@[simp] theorem write_readShort (b : Bytes 2942) :
    writeShort (readShort b).1 (readShort b).2 = b := by
  simp only [writeShort, readShort, split_join, join_split, Equiv.symm_apply_apply]

def groupSize : Fin 5 → Nat := ![7, 8, 7, 7, 7]

def capGroups : Fin 5 → Nat := ![4096 * 747, 4096 * 193, 4096 * 230, 4096 * 229, 4096 * 143]

def raw (c : Raw) : Fin 5 → Nat :=
  ![c.fts.toNat, c.ht0.toNat, c.ht1.toNat, c.ht2.toNat, c.ht3.toNat]

def index (c : Groups) : Fin 5 → Nat :=
  let g := Compact2942.CounterGroups.unpack c
  ![g.message, g.layer0, g.layer1, g.layer2, g.layer3]

def rawGroups (c : Raw) : Compact2942.CounterGroups.Groups :=
  ⟨c.ht0.toNat / 8, c.ht1.toNat / 7, c.ht2.toNat / 7, c.ht3.toNat / 7, c.fts.toNat / 7⟩

def compress (c : Raw) : Groups := Compact2942.CounterGroups.pack (rawGroups c)

def expand (c : Groups) (j : Fin 5 → Nat) : Raw :=
  let n (i : Fin 5) := groupSize i * index c i + j i % groupSize i
  ⟨BitVec.ofNat 25 (n 0), BitVec.ofNat 23 (n 1), BitVec.ofNat 23 (n 2),
   BitVec.ofNat 23 (n 3), BitVec.ofNat 22 (n 4)⟩

def pack (w : Bytes 2944) : Bytes 2942 :=
  let (p, c) := readLong w
  writeShort p (compress c)

def unpack (w : Bytes 2942) (j : Fin 5 → Nat) : Bytes 2944 :=
  let (p, c) := readShort w
  writeLong p (expand c j)

end ShrincsGolfCandidate.V3.CounterWire
