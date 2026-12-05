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
  w02   : BitVec 21
  w13   : BitVec 22
  bgs   : BitVec 39

@[ext] structure Raw where
  fts : BitVec 26
  ht0 : BitVec 25
  ht1 : BitVec 25
  ht2 : BitVec 25
  ht3 : BitVec 25

/-- 94-bit counter trailer:
    - `gF   : BitVec 21` (FTS group index `< 2^21`, `k_fts = 10` => `20,971,520` raw trials)
    - `lo0..lo3 : 4 × BitVec 13` (HT low group bits, `2^13 = 8,192` groups per chunk)
    - `rank : BitVec 21` (4D colexicographic simplex rank for `hi0 + hi1 + hi2 + hi3 ≤ 81`,
      `C(85, 4) = 2,024,785 < 2^21`). -/
@[ext] structure Groups where
  gF   : BitVec 21
  lo0  : BitVec 15
  lo1  : BitVec 15
  lo2  : BitVec 15
  lo3  : BitVec 15
  rank : BitVec 21

/-- Long expanded wire: 23296 + 21 + 22 + 39 + 26 + 4*25 = 23,504 bits = 2,938 bytes. -/
def writeLong (p : Payload) (c : Raw) : Bytes 2938 :=
  p.bgs ++ (c.fts ++ (c.ht3 ++ (c.ht2 ++ (c.ht1 ++ (c.ht0 ++ (p.w02 ++ (p.w13 ++ p.nodes)))))))

def readLong (bits : Bytes 2938) : Payload × Raw :=
  let p0 := splitAt 39 23465 bits
  let p1 := splitAt 26 23439 p0.2
  let p2 := splitAt 25 23414 p1.2
  let p3 := splitAt 25 23389 p2.2
  let p4 := splitAt 25 23364 p3.2
  let p5 := splitAt 25 23339 p4.2
  let p6 := splitAt 21 23318 p5.2
  let p7 := splitAt 22 23296 p6.2
  (⟨p7.2, p6.1, p7.1, p0.1⟩, ⟨p1.1, p5.1, p4.1, p3.1, p2.1⟩)

@[simp] theorem read_writeLong (p : Payload) (c : Raw) :
    readLong (writeLong p c) = (p, c) := by
  cases p; cases c
  simp only [readLong, writeLong, split_join]

@[simp] theorem write_readLong (b : Bytes 2938) :
    writeLong (readLong b).1 (readLong b).2 = b := by
  simp only [writeLong, readLong, join_split]

/-- Short expanded wire (2,934 bytes = 23,472 bits; 176-bit trailer = 64 + 64 + 48):
    Word 0 (64b): gF(21) ++ w02(21) ++ w13(22)
    Word 1 (64b): bgs[0..11](12) ++ lo3(13) ++ lo2(13) ++ lo1(13) ++ lo0(13)
    Word 2 (48b): bgs[12..38](27) ++ rank(21)  [top 16b = bgs[23..38] moved into salt by compact!] -/
def writeShort (p : Payload) (c : Groups) : Bytes 2935 :=
  let b := splitAt 35 4 p.bgs
  b.1 ++ (c.rank ++ (b.2 ++ (c.lo3 ++ (c.lo2 ++ (c.lo1 ++ (c.lo0 ++ (c.gF ++ (p.w02 ++ (p.w13 ++ p.nodes)))))))))

def readShort (bits : Bytes 2935) : Payload × Groups :=
  let p0 := splitAt 35 23445 bits
  let p1 := splitAt 21 23424 p0.2
  let p2 := splitAt 4 23420 p1.2
  let p3 := splitAt 15 23405 p2.2
  let p4 := splitAt 15 23390 p3.2
  let p5 := splitAt 15 23375 p4.2
  let p6 := splitAt 15 23360 p5.2
  let p7 := splitAt 21 23339 p6.2
  let p8 := splitAt 21 23318 p7.2
  let p9 := splitAt 22 23296 p8.2
  (⟨p9.2, p8.1, p9.1, p0.1 ++ p2.1⟩, ⟨p7.1, p6.1, p5.1, p4.1, p3.1, p1.1⟩)

@[simp] theorem read_writeShort (p : Payload) (c : Groups) : readShort (writeShort p c) = (p, c) := by
  cases p; cases c
  simp only [readShort, writeShort, split_join, join_split]

@[simp] theorem write_readShort (b : Bytes 2935) : writeShort (readShort b).1 (readShort b).2 = b := by
  simp only [writeShort, readShort, split_join, join_split]

/-- Balanced retry group sizes: `k_fts = 10`, `k_ht = [10, 15, 12, 14]`
    (`∑ (k_i - 1) = 56`, total verify calls = `2,349 + 56 = 2,405 ≤ 2,405`). -/
def groupSize : Fin 5 → Nat := ![10, 6, 9, 7, 9]
def chunkGroups : Nat := 32768            -- 2^13 groups per HT chunk
def simplexCap : Nat := 81               -- hi0 + hi1 + hi2 + hi3 ≤ 81
def simplexCard : Nat := 2024785         -- Nat.choose 85 4 < 2^21
def capGroups : Fin 5 → Nat := ![2097152, 2686976, 2686976, 2686976, 2686976]

def raw (c : Raw) : Fin 5 → Nat :=
  ![c.fts.toNat, c.ht0.toNat, c.ht1.toNat, c.ht2.toNat, c.ht3.toNat]

/-- Closed-form binomial coefficients `C(n, k)` for `k ∈ {1..4}` (all fit in `u64` for `n ≤ 85`). -/
def choose1 (n : Nat) : Nat := n
def choose2 (n : Nat) : Nat := n * (n - 1) / 2
def choose3 (n : Nat) : Nat := n * (n - 1) * (n - 2) / 6
def choose4 (n : Nat) : Nat := n * (n - 1) * (n - 2) * (n - 3) / 24

/-- 4D colexicographic simplex rank for `(h0, h1, h2, h3)` with `h0 + h1 + h2 + h3 ≤ 81`. -/
def simplexRank (h0 h1 h2 h3 : Nat) : Nat :=
  let x0 := h0
  let x1 := x0 + h1 + 1
  let x2 := x1 + h2 + 1
  let x3 := x2 + h3 + 1
  choose1 x0 + choose2 x1 + choose3 x2 + choose4 x3

/-- Find largest `x` with `chooseK x ≤ rem` by linear scan downward from `hi`. -/
def findLargest (f : Nat → Nat) (rem : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if f (n + 1) ≤ rem then n + 1 else findLargest f rem n

/-- 4D colexicographic simplex unrank (`r < C(85, 4) = 2,024,785`). -/
def simplexUnrankTuple (r : Nat) : Nat × Nat × Nat × Nat :=
  let x3 := findLargest choose4 r 84
  let r3 := r - choose4 x3
  let x2 := findLargest choose3 r3 (x3 - 1)
  let r2 := r3 - choose3 x2
  let x1 := findLargest choose2 r2 (x2 - 1)
  let r1 := r2 - choose2 x1
  let x0 := r1
  (x0, x1 - x0 - 1, x2 - x1 - 1, x3 - x2 - 1)

def htHighDigit (r : Nat) : Fin 4 → Nat :=
  let (h0, h1, h2, h3) := simplexUnrankTuple r
  ![h0, h1, h2, h3]

def htLowDigit (c : Groups) : Fin 4 → Nat :=
  ![c.lo0.toNat, c.lo1.toNat, c.lo2.toNat, c.lo3.toNat]

def index (c : Groups) : Fin 5 → Nat
  | ⟨0, _⟩ => c.gF.toNat
  | ⟨1, _⟩ => c.lo0.toNat + 32768 * htHighDigit c.rank.toNat 0
  | ⟨2, _⟩ => c.lo1.toNat + 32768 * htHighDigit c.rank.toNat 1
  | ⟨3, _⟩ => c.lo2.toNat + 32768 * htHighDigit c.rank.toNat 2
  | ⟨4, _⟩ => c.lo3.toNat + 32768 * htHighDigit c.rank.toNat 3

def compress (c : Raw) : Groups :=
  let f := c.fts.toNat / 10
  let a := c.ht0.toNat / 6
  let b := c.ht1.toNat / 9
  let d := c.ht2.toNat / 7
  let e := c.ht3.toNat / 9
  ⟨BitVec.ofNat 21 f, BitVec.ofNat 15 a, BitVec.ofNat 15 b, BitVec.ofNat 15 d, BitVec.ofNat 15 e,
   BitVec.ofNat 21 (simplexRank (a / 32768) (b / 32768) (d / 32768) (e / 32768))⟩

def expand (c : Groups) (j : Fin 5 → Nat) : Raw :=
  let n (i : Fin 5) := groupSize i * index c i + j i % groupSize i
  ⟨BitVec.ofNat 26 (n 0), BitVec.ofNat 25 (n 1), BitVec.ofNat 25 (n 2),
   BitVec.ofNat 25 (n 3), BitVec.ofNat 25 (n 4)⟩

/-- Validity predicate for a `Groups` trailer: `rank < C(85, 4)`. -/
def validGroups (c : Groups) : Prop := c.rank.toNat < simplexCard

/-- Validity predicate for `Raw` counters: `fts < 10 * 2^21` and 4D HT simplex sum `≤ 81`. -/
def inSimplex (c : Raw) : Prop :=
  c.fts.toNat < 10 * 2097152 ∧
  c.ht0.toNat / (6 * 32768) + c.ht1.toNat / (9 * 32768) +
    c.ht2.toNat / (7 * 32768) + c.ht3.toNat / (9 * 32768) ≤ 81

def pack (w : Bytes 2938) : Bytes 2935 :=
  let x := readLong w
  writeShort x.1 (compress x.2)

def unpack (w : Bytes 2935) (j : Fin 5 → Nat) : Bytes 2938 :=
  let x := readShort w
  writeLong x.1 (expand x.2 j)

end ShrincsGolfCandidate.V3.CounterWire
