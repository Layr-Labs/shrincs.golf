import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalData

/-!
# RHO-B1 · kernel evaluators for the D180 `f2`, `F3`, `J` tables

Kernel-cost rules (measured on gate): `Nat` arithmetic on literals is GMP-backed and essentially free,
`Int` arithmetic and long list manipulations are not.  So every evaluator here is `Nat`-only, keeps a
`(pos, neg)` pair instead of signed values, and accumulates all outputs of one table in a single
*packed* natural number: output field `f` sits at `B ^ f` (`B = XB = 2^320` or `XH = 2^640`).

* `pdfs` — pair DFS over coordinates `k..` with the per-coordinate *max case split*
  (`ch = 0`: `k ∉ S`; `ch = 2c-1`: value `c`, `e1_k = c ∧ e2_k ≤ c`; `ch = 2c`: value `c`, `e1_k < c ∧ e2_k = c`).
* `dfs1` — single-codeword DFS (`ch = 0` or value `c`, `e_k = c`), also tracking `F_d` (`fs`).
Both stop after the given rows and call a leaf function on the state.  Leaves collapse coordinate `6`
through the digit-6 histograms of the bitsets.

Kernel-checked; standard axioms only.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal

/-! ### Packing -/

/-- `hor cs z = Σ_i cs[i] · z^i` (Horner). -/
def hor : List Nat → Nat → Nat
  | [], _ => 0
  | c :: cs, z => c + z * hor cs z

/-- Packing base of `f2` / `F3` outputs. -/
def XB : Nat := 2 ^ 320
/-- Packing base of the `J` half-sums and products. -/
def XH : Nat := 2 ^ 640

/-- `qa Y A = Σ_{v=1..4} A^v Y^v`. -/
def qa (Y A : Nat) : Nat := hor [0, 1, 1, 1, 1] (A * Y)

/-- `pw B D = Σ_{k<10} D^k B^k`. -/
def pw (B D : Nat) : Nat := hor [1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (D * B)

/-- `pws B D = Σ_{k<10} (9!/k!) D^k B^k` (prescaled for binomial convolution). -/
def pws (B D : Nat) : Nat := hor [362880, 362880, 181440, 60480, 15120, 3024, 504, 72, 9, 1] (D * B)

/-! ### Bitset rows (EXT-4 `pqLit`: `pqP k c = [digit k < c]`, `pqQ k c = [digit k = c]`) -/

/-- `[digit k ≤ c]` for `1 ≤ c ≤ cap k`. -/
def leB (k c : Nat) : Nat := if c = bgsCap k then tbLit.ones else pqP pqLit k (c + 1)

/-- Row of coordinate `k`: `(lt, eq, le)` bitsets for `c = 1..cap k`. -/
def rowOf (k : Nat) : List (Nat × Nat × Nat) :=
  (List.range' 1 (bgsCap k)).map fun c => (pqP pqLit k c, pqQ pqLit k c, leB k c)

/-- Rows of coordinates `k..k+n-1`. -/
def rows (k n : Nat) : List (List (Nat × Nat × Nat)) := (List.range' k n).map rowOf

/-- `[digit 6 = c]`, `c = 0..8`. -/
def h6 : List Nat := pqP pqLit 6 1 :: (List.range' 1 8).map (pqQ pqLit 6)

/-- Digit-6 histogram of a bitset. -/
def hist (x : Nat) : List Nat := h6.map fun h => pop (x &&& h)

def add2 (a b : Nat × Nat) : Nat × Nat := (a.1 + b.1, a.2 + b.2)

/-! ### Pair DFS -/

structure PSt where
  am : Nat
  e1 : Nat
  e2 : Nat
  D : Nat
  s : Bool

/-- The pair-DFS child of `st` at coordinate `k` for row entry `t = (lt, eq, le)`, case A or B. -/
def pA (t : Nat × Nat × Nat) (st : PSt) : PSt := ⟨st.am &&& t.1, st.e1 &&& t.2.1, st.e2 &&& t.2.2, st.D, !st.s⟩
def pB (t : Nat × Nat × Nat) (st : PSt) : PSt := ⟨st.am &&& t.1, st.e1 &&& t.1, st.e2 &&& t.2.1, st.D, !st.s⟩
/-- The `ch = 0` child (`k ∉ S`): the LCA-depth-`k` leaves join the `D` count. -/
def p0 (k : Nat) (st : PSt) : PSt := ⟨st.am, st.e1, st.e2, st.D + 2 ^ (5 - k) * pop st.am, st.s⟩

def PSt.dead (st : PSt) : Bool := st.am == 0 || st.e1 == 0 || st.e2 == 0

def pdfs (leaf : PSt → Nat × Nat) : List (List (Nat × Nat × Nat)) → Nat → PSt → Nat × Nat
  | [], _, st => leaf st
  | row :: rs, k, st =>
      row.foldl (fun acc t =>
          let a := pA t st
          let b := pB t st
          let acc := if a.dead then acc else add2 acc (pdfs leaf rs (k + 1) a)
          if b.dead then acc else add2 acc (pdfs leaf rs (k + 1) b))
        (pdfs leaf rs (k + 1) (p0 k st))

/-- Choice-indexed pair step (`ch = 0`, `2c-1` = case A, `2c` = case B), used to name slices. -/
def pstep (k ch : Nat) (st : PSt) : PSt :=
  if ch = 0 then p0 k st
  else if ch % 2 = 1 then pA (pqP pqLit k ((ch + 1) / 2), pqQ pqLit k ((ch + 1) / 2), leB k ((ch + 1) / 2)) st
  else pB (pqP pqLit k (ch / 2), pqQ pqLit k (ch / 2), leB k (ch / 2)) st

/-- State after the choices `chs` at coordinates `k, k+1, …`. -/
def prun : Nat → List Nat → PSt → PSt
  | _, [], st => st
  | k, ch :: chs, st => prun (k + 1) chs (pstep k ch st)

def pinit : PSt := ⟨tbLit.ones, tbLit.ones, tbLit.ones, 0, true⟩

/-! ### Single DFS -/

structure SSt where
  am : Nat
  em : Nat
  D : Nat
  fs : Nat
  s : Bool

def sC (t : Nat × Nat × Nat) (st : SSt) : SSt := ⟨st.am &&& t.1, st.em &&& t.2.1, st.D, st.fs, !st.s⟩
def s0 (k : Nat) (st : SSt) : SSt :=
  ⟨st.am, st.em, st.D + 2 ^ (5 - k) * pop st.am, st.fs + pop st.am * 2 ^ (16 * k), st.s⟩

def SSt.dead (st : SSt) : Bool := st.am == 0 || st.em == 0

def dfs1 (leaf : SSt → Nat × Nat) : List (List (Nat × Nat × Nat)) → Nat → SSt → Nat × Nat
  | [], _, st => leaf st
  | row :: rs, k, st =>
      row.foldl (fun acc t =>
          let a := sC t st
          if a.dead then acc else add2 acc (dfs1 leaf rs (k + 1) a))
        (dfs1 leaf rs (k + 1) (s0 k st))

def sstep (k ch : Nat) (st : SSt) : SSt :=
  if ch = 0 then s0 k st else sC (pqP pqLit k ch, pqQ pqLit k ch, leB k ch) st

def srun : Nat → List Nat → SSt → SSt
  | _, [], st => st
  | k, ch :: chs, st => srun (k + 1) chs (sstep k ch st)

def sinit : SSt := ⟨tbLit.ones, tbLit.ones, 0, 0, true⟩

/-! ### Leaves (coordinate `6` collapsed through histograms) -/

/-- `qa Y A` with direct `Nat` primitives (kernel-fast). -/
def qaN (Y A : Nat) : Nat :=
  let z := Nat.mul A Y
  Nat.mul z (Nat.add 1 (Nat.mul z (Nat.add 1 (Nat.mul z (Nat.add 1 z)))))

/-- One pass over the digit-6 bins `h6` for the pair leaf: running counts `c1 = #{e1 < c}`,
`c2 = #{e2 < c}`, `ca = #{am < c}`; adds `(h1[c]·#{e2 ≤ c} + #{e1 < c}·h2[c]) · qa(#{am < c})`. -/
def lsum2 (Y e1 e2 am : Nat) : List Nat → Nat → Nat → Nat → Nat → Nat
  | h :: hs, c1, c2, ca, acc =>
      let a := Nat.mod (Nat.land e1 h) 16383
      let b := Nat.mod (Nat.land e2 h) 16383
      let t := Nat.add (Nat.mul a (Nat.add c2 b)) (Nat.mul c1 b)
      lsum2 Y e1 e2 am hs (Nat.add c1 a) (Nat.add c2 b) (Nat.add ca (Nat.mod (Nat.land am h) 16383))
        (if t = 0 then acc else Nat.add acc (Nat.mul t (qaN Y ca)))
  | [], _, _, _, acc => acc

/-- Single leaf pass: adds `h[c] · qa(#{am < c})`. -/
def lsum1 (Y em am : Nat) : List Nat → Nat → Nat → Nat
  | h :: hs, ca, acc =>
      let a := Nat.mod (Nat.land em h) 16383
      lsum1 Y em am hs (Nat.add ca (Nat.mod (Nat.land am h) 16383))
        (if a = 0 then acc else Nat.add acc (Nat.mul a (qaN Y ca)))
  | [], _, acc => acc

def sgnPair (s : Bool) (w0 w1 : Nat) : Nat × Nat := if s then (w0, w1) else (w1, w0)

/-- `Σ_{k<10} D^k B^k` (explicit Horner). -/
def pwN (B D : Nat) : Nat :=
  let z := Nat.mul D B
  let f := fun r => Nat.add 1 (Nat.mul z r)
  f (f (f (f (f (f (f (f (f 1))))))))

/-- `Σ_{k<10} (9!/k!) D^k B^k` (explicit Horner). -/
def pwsN (B D : Nat) : Nat :=
  let z := Nat.mul D B
  let f := fun c r => Nat.add c (Nat.mul z r)
  f 362880 (f 362880 (f 181440 (f 60480 (f 15120 (f 3024 (f 504 (f 72 (f 9 1))))))))

/-- `f2` leaf: fields `10 v + k` (base `XB`) hold `Σ sgn · |E1| |E2| A^v D^k`. -/
def leafF2 (st : PSt) : Nat × Nat :=
  let Y := XB ^ 10
  let g := pwN XB st.D
  sgnPair st.s (Nat.mul (Nat.mul (Nat.mul (pop st.e1) (pop st.e2)) (qaN Y (pop st.am))) g)
    (Nat.mul (lsum2 Y st.e1 st.e2 st.am h6 0 0 0 0) g)

/-- `F_d` stored in `fs`. -/
def fsGet (fs d : Nat) : Nat := fs / 2 ^ (16 * d) % 2 ^ 16

/-- `Σ_d XB^(150 d) Σ_{x<3} F_d^x XB^(50 x) · pw (D - F_d)`. -/
def gF3 (D fs : Nat) : Nat :=
  (List.range 6).foldr (fun d acc =>
    let F := fsGet fs d
    acc + XB ^ (150 * d) * hor [1, 1, 1] (F * XB ^ 50) * pwN XB (D - F)) 0

/-- `F3` leaf: field `150 d + 50 x + 10 v + k` holds `Σ sgn · M A^v F_d^x (D - F_d)^k`. -/
def leafF3 (st : SSt) : Nat × Nat :=
  let Y := XB ^ 10
  let g := gF3 st.D st.fs
  sgnPair st.s (Nat.mul (Nat.mul (pop st.em) (qaN Y (pop st.am))) g) (Nat.mul (lsum1 Y st.em st.am h6 0 0) g)

/-- `J` half-sum leaf (base `XH`): field `10 v + m` holds `Σ sgn · M A^v (9!/m!) R^m`. -/
def leafH (st : SSt) : Nat × Nat :=
  let Y := XH ^ 10
  let g := pwsN XH st.D
  sgnPair st.s (Nat.mul (Nat.mul (pop st.em) (qaN Y (pop st.am))) g) (Nat.mul (lsum1 Y st.em st.am h6 0 0) g)

/-- `v`-block (10 fields) of a packed half-sum. -/
def blk (P v : Nat) : Nat := P / XH ^ (10 * v) % XH ^ 10

/-- `(v1, v2)` pairs of the `J` table (`v1 + v2 ≤ 4`), output block `i` at `XH^(20 i)`. -/
def jPairs : List (Nat × Nat) := [(1, 1), (1, 2), (2, 1), (1, 3), (2, 2), (3, 1)]

/-- Signed products of the half-sum blocks, all `(v1, v2)` at once. -/
def jComb (H1 H2 : Nat × Nat) (s : Bool) : Nat × Nat :=
  let r := (jPairs.zip (List.range 6)).foldr (fun pi acc =>
    let a := blk H1.1 pi.1.1; let b := blk H1.2 pi.1.1
    let c := blk H2.1 pi.1.2; let e := blk H2.2 pi.1.2
    let sh := XH ^ (20 * pi.2)
    (acc.1 + (a * c + b * e) * sh, acc.2 + (a * e + b * c) * sh)) (0, 0)
  sgnPair s r.1 r.2

/-- `J` low leaf at depth `d`: two single DFS over coordinates `d+1..5` (+ coordinate 6 in the leaf). -/
def leafJ (d : Nat) (st : PSt) : Nat × Nat :=
  jComb (dfs1 leafH (rows (d + 1) (5 - d)) (d + 1) ⟨st.am, st.e1, st.D, 0, true⟩)
        (dfs1 leafH (rows (d + 1) (5 - d)) (d + 1) ⟨st.am, st.e2, 0, 0, true⟩) st.s

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
