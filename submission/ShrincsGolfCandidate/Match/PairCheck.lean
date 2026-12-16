-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import Mathlib.Data.Nat.Factorial.Basic

/-! Integer checker for the pair tables. The soundness proof is in PairEval. -/

namespace ShrincsGolfCandidate.Match.Pair

/-- `x % Y ^ h` and `x / Y ^ h` for `Y = 2 ^ s`, by bit operations (GMP division is slow). -/
def lowD (Y h x : ℕ) : ℕ := Nat.land x (Y ^ h - 1)
def highD (s h x : ℕ) : ℕ := Nat.shiftRight x (s * h)

/-- Apply `φ` to each of the `n` lowest base-`Y` digits. -/
def red (s Y : ℕ) (φ : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => φ (x % Y)
  | f + 1, n, x => bif Nat.ble n 1 then φ (x % Y) else
      red s Y φ f (n / 2) (lowD Y (n / 2) x) + Y ^ (n / 2) * red s Y φ f (n - n / 2) (highD s (n / 2) x)

/-- The number with digits `g lo, g (lo + 1), ...`. -/
def bld (Y : ℕ) (g : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, lo => g lo
  | f + 1, n, lo => bif Nat.ble n 1 then g lo else
      bld Y g f (n / 2) lo + Y ^ (n / 2) * bld Y g f (n - n / 2) (lo + n / 2)

/-- The `n` lowest digits as a list. -/
def digs (s Y : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, x => [x % Y]
  | f + 1, n, x => bif Nat.ble n 1 then [x % Y] else
      digs s Y f (n / 2) (lowD Y (n / 2) x) ++ digs s Y f (n - n / 2) (highD s (n / 2) x)

section
variable (N K B s Y u : ℕ)

/-- Inverse of `j!` modulo `B ^ K`, from the inverse `u` of `(N - 1)!`. -/
def inv (j : ℕ) : ℕ := u * ((N - 1).factorial / j.factorial) % B ^ K

/-- One residue. -/
def start : ℕ :=
  bld (Y ^ (2 * N)) (fun n => bld Y (fun j => B ^ (n * j) * inv N K B u n * inv N K B u j % B ^ K) 7 N 0) 7 N 0

/-- Twice as many residues. -/
def next (Z : ℕ) : ℕ :=
  red (s * (2 * N)) (Y ^ (2 * N)) (fun r => red s Y (fun c => c % B ^ K) 7 N r) 7 N (lowD (Y ^ (2 * N)) N (Z * Z))

end

/-- Compare the running sum of the digits of `w` (over `C`) with the table row `r` (over `2 ^ 20`). -/
def scan (B C : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k + 1, w, acc, r => Nat.ble ((acc + w % B) * 2 ^ 20) (r % 2 ^ 21 * C) && scan B C k (w / B) (acc + w % B) (r / 2 ^ 21)

/-- Rows `t, t + 1, ...` of a table: lists of `(t + 1) / 2` and `t / 2` entries. -/
def rows (N K B Y b : ℕ) (d : List ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | t, r :: l => Nat.blt t (2 * N - 1) && Nat.blt ((2 ^ b) ^ t) B &&
      scan B ((2 ^ b) ^ t) K ((d.getD ((t + 1) / 2) 0 / Y ^ (t / 2) % Y) * ((t + 1) / 2).factorial
        * (t / 2).factorial % B ^ K) 0 r && rows N K B Y b d (t + 1) l

/-- Tables for `2 ^ (b + 1), 2 ^ (b + 2), ...` residues. -/
def tabs (N K B s Y : ℕ) : ℕ → ℕ → List (List ℕ) → Bool
  | _, _, [] => true
  | b, Z, l :: ls => rows N K B Y (b + 1) (digs (s * (2 * N)) (Y ^ (2 * N)) 7 N (lowD (Y ^ (2 * N)) N (Z * Z))) 0 l &&
      tabs N K B s Y (b + 1) (next N K B s Y Z) ls

def check (N K B s Y u : ℕ) (ls : List (List ℕ)) : Bool :=
  Nat.beq Y (2 ^ s) && Nat.blt 0 B && Nat.blt 0 N && Nat.ble N 128 && Nat.beq (u * (N - 1).factorial % B ^ K) 1 &&
    Nat.blt (N ^ 4 * (B ^ K * B ^ K)) Y && tabs N K B s Y 0 (start N K B Y u) ls

/-- Table entry: an upper bound, over `2 ^ 20`, for the chance of at most `T` pairs. -/
def ent (r T : ℕ) : ℕ := r / (2 ^ 21) ^ T % 2 ^ 21

/-- The first T digits sum modulo B-1. Use a spare unit in the radix so
that even the whole mass fits, then charge all omitted load mass. -/
def cdfBound (bits T p den retained scale upper : ℕ) : Bool :=
  let B := 2^bits
  Nat.ble ((lowD B T p % (B-1) + (den-retained)) * scale) (upper * den)

namespace Triangle

/-! A row contains the packed words for (n,n), (n,n-1), ..., (n,0).
Keep rows newest first. The first m entries of the next row are likewise
stored in reverse order, so the two lookups only require small offsets. -/

abbrev Rows := List (List ℕ)

def prior (r : Rows) (a : List ℕ) (n m x y : ℕ) :=
  let u := max x y
  let v := min x y
  bif Nat.beq u n then a.getD (m-1-v) 0
  else (r.getD (n-1-u) []).getD (u-v) 0

def binom (n i : ℕ) := n.factorial / (i.factorial * (n-i).factorial)

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total f k + f k

/-- Split the signs before summation so all the large operations are on naturals.
Truncate the shifted polynomial before applying the signed weight. -/
def part (L c bits K n m : ℕ) (r : Rows) (a : List ℕ) (pos : Bool) :=
  total (fun i => total (fun j =>
    let t := (c+1)*(i+j)
    let w := bif pos then t - (n+m) else (n+m) - t
    bif Nat.beq (i+j) 0 || Nat.beq w 0 || Nat.ble K (i*j) then 0
    else w * binom n i * binom m j *
      lowD (2^bits) K (Nat.shiftLeft (prior r a n m (n-i) (m-j)) (bits*(i*j))))
    (min L m + 1)) (min L n + 1)

def cell (L c bits K n m : ℕ) (r : Rows) (a : List ℕ) :=
  bif Nat.beq (n+m) 0 then 1
  else (part L c bits K n m r a true - part L c bits K n m r a false) / (n+m)

def line (L c bits K n : ℕ) (r : Rows) : ℕ → List ℕ
  | 0 => []
  | m+1 =>
    let a := line L c bits K n r m
    cell L c bits K n m r a :: a

/-- Starting with n completed rows, produce h more. -/
def chunk (L c bits K n : ℕ) (r : Rows) : ℕ → Rows
  | 0 => r
  | h+1 =>
    let q := chunk L c bits K n r h
    line L c bits K (n+h) q (n+h+1) :: q

/-- Offset d=0 selects the even row (n,n), d=1 the odd row (n,n-1).
The last entry of each line gives the single-list count at that length. -/
def test (c bits n d T scale upper : ℕ) (r : Rows) :=
  let b := r.getD 0 []
  cdfBound bits T (b.getD d 0) (c^(n+(n-d)))
    (b.getD n 0 * (r.getD d []).getD (n-d) 0) scale upper

/-- A row of 32-bit upper bounds, allowing one extra bit to represent one. -/
def entry (row i : ℕ) := row / (2^33)^i % 2^33

/-- Start the running sum at the omitted mass. -/
def scan32 (bits den : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k+1, p, a, row =>
    let b := a + Nat.land p (2^bits-1)
    Nat.ble (b * 2^32) (row % 2^33 * den) &&
      scan32 bits den k (Nat.shiftRight p bits) b (Nat.shiftRight row 33)

def check32 (c bits K n d row : ℕ) (r : Rows) :=
  let b := r.getD 0 []
  let den := c^(n+(n-d))
  scan32 bits den K (b.getD d 0)
    (den - b.getD n 0 * (r.getD d []).getD (n-d) 0) row

/-- Check h pairs of consecutive CDF rows starting at length 2n+1.
The initial state r already includes line n. -/
def block (L c bits K n : ℕ) (r : Rows) (rows : List ℕ) : ℕ → Bool
  | 0 => true
  | h+1 =>
    let q := chunk L c bits K (n+1) r (h+1)
    check32 c bits K (n+h+1) 1 (rows.getD (2*h) 0) q &&
    check32 c bits K (n+h+1) 0 (rows.getD (2*h+1) 0) q &&
    block L c bits K n r rows h

end Triangle

end ShrincsGolfCandidate.Match.Pair

namespace ShrincsGolfCandidate.Match.Pair.Cyclic

/-! Raise the truncated one-bucket exponential generating function by
cyclic convolution. Each slot stores an upper bound in units of 2⁻ᶠ.
Check the high bits of every product before discarding the low f bits.
Scale the two list lengths by a/d and each bucket by H/D to keep the
digits near the requested coefficients well above the rounding unit. -/

def units (Y N : ℕ) := (Y^N-1)/(Y-1)
def mask (Y N d : ℕ) := units Y N * (2^d-1)
def round (Y N d f x : ℕ) :=
  Nat.land (Nat.shiftRight x f) (mask Y N d) + units Y N

def fold (b N p : ℕ) := lowD (2^b) N p + highD b N p

def safe (b f N x y : ℕ) :=
  Nat.beq (Nat.land (Nat.shiftRight (fold b N (x*y)) (f+f)) (mask (2^b) N (b-(f+f)))) 0

def mul (b f N x y : ℕ) := round (2^b) N f f (fold b N (x*y))

/-- The two list lengths occupy base-M places above the match count.
Aliasing is harmless because all the coefficients are nonnegative. -/
structure Grid where
  b : ℕ
  f : ℕ
  M : ℕ
  K : ℕ
  L : ℕ
  a : ℕ
  d : ℕ
  D : ℕ
  H : ℕ

namespace Grid
variable (p : Grid)
def size := p.M*p.M*p.K
def idx (i j k : ℕ) := (p.M*i+j)*p.K+k

def entry (p : Grid) (i j : ℕ) :=
  2^p.f * (p.a^(i+j)*p.H) / (p.d^(i+j)*p.D*i.factorial*j.factorial) + 1

def base (p : Grid) :=
  let Y := 2^p.b
  bld (Y^(p.M*p.K)) (fun i => bld (Y^p.K)
    (fun j => p.entry i j * Y^(i*j)) 6 (p.L+1) 0) 6 (p.L+1) 0

def checkBase (p : Grid) :=
  (List.range (p.L+1)).all fun i =>
    (List.range (p.L+1)).all fun j => Nat.ble (p.entry i j) (2^p.f)

/-- The lower denominator converts one scaled digit back to probability.
Reject zero denominators in the checker. -/
def den (p : Grid) (c n m : ℕ) :=
  2^p.f * (p.a^(n+m)*p.H^c) * c^(n+m) / (p.d^(n+m)*p.D^c*n.factorial*m.factorial)

def startAt (p : Grid) (n m : ℕ) := (p.M*n+m) % (p.M*p.M) * p.K
/-- Share the high shift between nearby reads. Otherwise reducing a
block retains a large suffix of the product for every row. -/
def slice (b size x K start : ℕ) :=
  let step := size / 8 + 1
  let lo := step * (start / step)
  let part := lowD (2^b) (step+K) (highD b lo x)
  lowD (2^b) K (highD b (start%step) part)

def window (p : Grid) (x K n m : ℕ) := slice p.b p.size x K (p.startAt n m)

end Grid

/-- Count a single list using the one-dimensional signed recurrence.
Keep length n first and n-i at offset i-1 in the preceding list. -/
def sidePart (L c n : ℕ) (r : List ℕ) (pos : Bool) :=
  Triangle.total (fun t =>
    let i := t+1
    let a := (c+1)*i
    let w := bif pos then a-n else n-a
    w * Triangle.binom n i * r.getD t 0) L

def sides (L c : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | n+1 =>
    let r := sides L c n
    ((sidePart L c (n+1) r true - sidePart L c (n+1) r false) / (n+1)) :: r

namespace Grid

/-- Addition chains are independent of the widths of the grid. -/
inductive Tree where
  | one
  | add (a b : Tree)

def Tree.count : Tree → ℕ
  | .one => 1
  | .add a b => b.count + a.count

def value (p : Grid) : Tree → ℕ
  | .one => p.base
  | .add a b => mul p.b p.f p.size (value p a) (value p b)

def valid (p : Grid) : Tree → Bool
  | .one => true
  | .add a b => valid p a && valid p b && safe p.b p.f p.size (p.value a) (p.value b)

def check (p : Grid) (c x K z n m row : ℕ) (r : List ℕ) :=
  let t := c^(n+m)
  let d := p.den c n m
  let lost := t - r.getD (z-n) 0 * r.getD (z-m) 0
  Nat.blt 0 d && Triangle.scan32 p.b d K (p.window x K n m) (lost*d/t+1) row

def checks (p : Grid) (c x K z n : ℕ) (r rows : List ℕ) : ℕ → Bool
  | 0 => true
  | h+1 =>
    p.check c x K z (n+h+1) (n+h) (rows.getD (2*h) 0) r &&
    p.check c x K z (n+h+1) (n+h+1) (rows.getD (2*h+1) 0) r &&
    checks p c x K z n r rows h

def block (p : Grid) (a : Tree) (c K n h : ℕ) (rows : List ℕ) :=
  p.valid a && p.checks c (p.value a) K (n+h) n (sides p.L c (n+h)) rows h

end Grid
end ShrincsGolfCandidate.Match.Pair.Cyclic
