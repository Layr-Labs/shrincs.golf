import ShrincsGolf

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

@[ext] structure Groups where
  fts : BitVec 23
  ht0 : BitVec 21
  lo1 : BitVec 18
  lo2 : BitVec 20
  lo3 : BitVec 17
  rank : BitVec 9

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

def writeShort (p : Payload) (c : Groups) : Bytes 2943 :=
  let pieces := splitAt 1 8 c.rank
  pieces.1 ++ (p.bgs ++ (pieces.2 ++ (c.lo3 ++ (c.lo2 ++ (c.lo1 ++ (c.ht0 ++ (p.w13 ++ (c.fts ++ (p.w02 ++ (p.nodes))))))))))

def readShort (bits : Bytes 2943) : Payload × Groups :=
  let part0 := splitAt 1 23543 bits
  let part1 := splitAt 55 23488 part0.2
  let part2 := splitAt 8 23480 part1.2
  let part3 := splitAt 17 23463 part2.2
  let part4 := splitAt 20 23443 part3.2
  let part5 := splitAt 18 23425 part4.2
  let part6 := splitAt 21 23404 part5.2
  let part7 := splitAt 44 23360 part6.2
  let part8 := splitAt 23 23337 part7.2
  let part9 := splitAt 41 23296 part8.2
  (⟨part9.2, part9.1, part7.1, part1.1⟩,
    ⟨part8.1, part6.1, part5.1, part4.1, part3.1, part0.1 ++ part2.1⟩)

@[simp] theorem read_writeShort (p : Payload) (c : Groups) :
    readShort (writeShort p c) = (p, c) := by
  cases p
  cases c
  simp only [readShort, writeShort, split_join, join_split]

@[simp] theorem write_readShort (b : Bytes 2943) :
    writeShort (readShort b).1 (readShort b).2 = b := by
  simp only [writeShort, readShort, split_join, join_split]


def groupSize : Fin 5 → Nat := ![3, 3, 2, 2, 2]

def capGroups : Fin 5 → Nat := ![2^23, 2^21, 13 * 2^18, 3 * 2^20, 13 * 2^17]

def raw (c : Raw) : Fin 5 → Nat :=
  ![c.fts.toNat, c.ht0.toNat, c.ht1.toNat, c.ht2.toNat, c.ht3.toNat]

def index (c : Groups) : Fin 5 → Nat :=
  ![c.fts.toNat, c.ht0.toNat,
    c.lo1.toNat + 2^18 * (c.rank.toNat % 13),
    c.lo2.toNat + 2^20 * (c.rank.toNat / 13 % 3),
    c.lo3.toNat + 2^17 * (c.rank.toNat / 39)]

def compress (c : Raw) : Groups :=
  let g1 := c.ht1.toNat / 2
  let g2 := c.ht2.toNat / 2
  let g3 := c.ht3.toNat / 2
  ⟨BitVec.ofNat 23 (c.fts.toNat / 3), BitVec.ofNat 21 (c.ht0.toNat / 3),
   BitVec.ofNat 18 g1, BitVec.ofNat 20 g2, BitVec.ofNat 17 g3,
   BitVec.ofNat 9 (g1 / 2^18 + 13 * (g2 / 2^20 + 3 * (g3 / 2^17)))⟩

def expand (c : Groups) (j : Fin 5 → Nat) : Raw :=
  let n (i : Fin 5) := groupSize i * index c i + j i % groupSize i
  ⟨BitVec.ofNat 25 (n 0), BitVec.ofNat 23 (n 1), BitVec.ofNat 23 (n 2),
   BitVec.ofNat 23 (n 3), BitVec.ofNat 22 (n 4)⟩

def pack (w : Bytes 2944) : Bytes 2943 :=
  let (p, c) := readLong w
  writeShort p (compress c)

def unpack (w : Bytes 2943) (j : Fin 5 → Nat) : Bytes 2944 :=
  let (p, c) := readShort w
  writeLong p (expand c j)

end ShrincsGolfCandidate.V3.CounterWire
