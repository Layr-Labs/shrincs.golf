/-!
# FABLE-T1 · Exact-integer pair-chain evaluator (kernel-computable, no rounding)

`pairNum T q` is the exact numerator of the collapsed two-target ("pair") chain at load `q`:

    P_same(q) ≤ pairNum T q / pairDen T q,     pairDen T q = 2^(u (q+1)) · (64^(q+1) · 63 · B²)^8,  B = 2^K,

for one-layer transition kernels `T` (integer upper bounds, weights folded in; `py/pair_exact.py` is the
bit-identical Python mirror and documents every kernel).

State spaces (exact `m_cut` saturation collapse): a tree holding more than `m_cut = 10` visitors has local
coverage factor `1` by the certified convention, so its visitors are indistinguishable from outsiders and
the state is `min(n, 11)`:

* same-tree states `n ∈ {0..11}` (`List Nat`, index 11 = saturated);
* two-tree states `(n1, n2) ∈ {0..cap+1}²`, `cap = 10` at layer 0 and `cap = mc2` at layers `≥ 1`
  (tables clamped to `1` above `mc2` there: an upper bound).

`step1 w` / `step2 w` add one free visitor (it reaches a given next tree with probability `1/64`, or
`1/2^u` for the first-tree choice), numerators over the common denominator.  A layer is
`value[state] = Σ kernel[state][seed] · (free^(q - |state|) next)[seed]`: plain dot products.

Structural recursion over `Nat`/`List` only, so the kernel evaluates it with GMP arithmetic
(`decide +kernel`).  No `sorry`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Fable.T1.PairDP

/-- Saturating shift: `(up l)[i] = l[min (i+1) (length-1)]`. -/
def up {α : Type} : List α → List α
  | [] => []
  | [x] => [x]
  | _ :: y :: ys => y :: up (y :: ys)

def lin2 (w : Nat) : List Nat → List Nat → List Nat
  | a :: as, b :: bs => (w * a + b) :: lin2 w as bs
  | _, _ => []

/-- `(step1 w V)[p] = w · V[p] + V[p+1]` (saturating). -/
def step1 (w : Nat) (V : List Nat) : List Nat := lin2 w V (up V)

def lin3 (w : Nat) : List Nat → List Nat → List Nat → List Nat
  | a :: as, b :: bs, c :: cs => (w * a + b + c) :: lin3 w as bs cs
  | _, _, _ => []

def rows2 (w : Nat) : List (List Nat) → List (List Nat) → List (List Nat)
  | r :: rs, r' :: rs' => lin3 w r r' (up r) :: rows2 w rs rs'
  | _, _ => []

/-- `(step2 w M)[p][r] = w · M[p][r] + M[p+1][r] + M[p][r+1]` (saturating). -/
def step2 (w : Nat) (M : List (List Nat)) : List (List Nat) := rows2 w M (up M)

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iter f n (f x)

def scanRev {α : Type} (f : α → α) : Nat → α → List α → List α
  | 0, x, acc => x :: acc
  | n + 1, x, acc => scanRev f n (f x) (x :: acc)

/-- `[f^q V, f^(q-1) V, …, f^(q - min q k) V]`: entry `n` is `f^(q-n) V`. -/
def wins {α : Type} (f : α → α) (q k : Nat) (V : α) : List α :=
  scanRev f (q - (q - k)) (iter f (q - k) V) []

def dot : List Nat → List Nat → Nat
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

def dot2 : List (List Nat) → List (List Nat) → Nat
  | a :: as, b :: bs => dot a b + dot2 as bs
  | _, _ => 0

def hd1 (V : List Nat) : Nat := V.headD 0
def hd2 (M : List (List Nat)) : Nat := (M.headD []).headD 0

/-- One-layer transition kernels (weights folded in), all indexed by the visitor counts of the trees. -/
structure TK where
  /-- first-tree bits (`2^u` first trees) -/
  u : Nat
  /-- table scale bits (`B = 2^K`) -/
  K : Nat
  /-- two-tree cap at layers `≥ 1` -/
  mc2 : Nat
  /-- `S1[n][v] = C(n,v) 63^(n-v) fUb n v` -/
  S1 : List (List Nat)
  /-- `S2[n][v] = C(n,v) 63^(n-v) f2Ub n v` -/
  S2 : List (List Nat)
  /-- same-tree split: `SJ[n][p][r]`, seeds `(p, r)` of the two next trees -/
  SJ : List (List (List Nat))
  /-- two-tree merge: `M[n1][n2][t]`, seed `t` of the common next tree -/
  M : List (List (List Nat))
  /-- two-tree split: `X[n1][n2][p][r]` -/
  X : List (List (List (List Nat)))
  /-- one-sided two-tree split (other tree free): `XA[n][p][r]` -/
  XA : List (List (List Nat))
  /-- transpose of `XA` -/
  XB : List (List (List Nat))

/-- Same-tree values for `n = 1, 2, …` (lists aligned at `n = 1`; missing window ⇒ `q < n` ⇒ `0`). -/
def sameRow (B : Nat) : List (List Nat) → List (List (List Nat)) → List (List Nat) →
    List (List (List Nat)) → List Nat
  | s :: ss, j :: js, a :: as, w :: ws => 63 * B * (dot s a + dot2 j w) :: sameRow B ss js as ws
  | _ :: ss, _ :: js, _, _ => 0 :: sameRow B ss js [] []
  | _, _, _, _ => []

/-- Two-tree values `(n1, n2)` for `n2 = 1..c` (windows aligned at `n1 + 1`). -/
def pairRow : Nat → List (List Nat) → List (List (List Nat)) → List (List Nat) →
    List (List (List Nat)) → List Nat
  | 0, _, _, _, _ => []
  | c + 1, m :: ms, x :: xs, a :: as, w :: ws => 63 * (dot m a + dot2 x w) :: pairRow c ms xs as ws
  | c + 1, _ :: ms, _ :: xs, _, _ => 0 :: pairRow c ms xs [] []
  | _ + 1, _, _, _, _ => []

/-- One tree saturated / free, the other holds `n` visitors (window aligned at `n`). -/
def oneSided (B : Nat) (s : List Nat) (xa : List (List Nat)) : List (List Nat) →
    List (List (List Nat)) → Nat
  | a :: _, w :: _ => 63 * B * (dot s a + dot2 xa w)
  | _, _ => 0

def satRow (B : Nat) : Nat → List (List Nat) → List (List (List Nat)) → List (List Nat) →
    List (List (List Nat)) → List Nat
  | 0, _, _, _, _ => []
  | c + 1, s :: ss, xb :: xbs, a :: as, w :: ws =>
      63 * B * (dot s a + dot2 xb w) :: satRow B c ss xbs as ws
  | c + 1, _ :: ss, _ :: xbs, _, _ => 0 :: satRow B c ss xbs [] []
  | _ + 1, _, _, _, _ => []

/-- Rows `n1 = 1..c` of the two-tree array (all lists aligned at `n1`). -/
def pairRows (B cap : Nat) : Nat → List (List (List Nat)) → List (List (List (List Nat))) →
    List (List Nat) → List (List (List Nat)) → List (List Nat) → List (List (List Nat)) →
    List (List Nat)
  | 0, _, _, _, _, _, _ => []
  | c + 1, m :: ms, x :: xs, s :: ss, xa :: xas, w1, w2 =>
      (0 :: (pairRow cap m.tail x.tail w1.tail w2.tail ++ [oneSided B s xa w1 w2])) ::
        pairRows B cap c ms xs ss xas w1.tail w2.tail
  | _ + 1, _, _, _, _, _, _ => []

/-- One backward layer: `(Vs, Vt)` of the next layer ↦ `(Vs, Vt)` of this layer (`cap` = its two-tree cap). -/
def layer (T : TK) (q cap : Nat) (Vs : List Nat) (Vt : List (List Nat)) :
    List Nat × List (List Nat) :=
  let B := 2 ^ T.K
  let w1 := wins (step1 63) q 20 Vs
  let w2 := wins (step2 62) q 20 Vt
  let sat := 63 * B * B * (hd1 (w1.headD []) + 63 * hd2 (w2.headD []))
  (0 :: (sameRow B T.S2.tail T.SJ.tail w1.tail w2.tail ++ [sat]),
   List.replicate (cap + 2) 0 ::
     (pairRows B cap cap T.M.tail T.X.tail T.S1.tail T.XA.tail w1.tail w2.tail ++
       [0 :: (satRow B cap T.S1.tail T.XB.tail w1.tail w2.tail ++ [sat])]))

/-- The 8 layers, from the last (`s = 7`) down to the first (`s = 0`, two-tree cap 10). -/
def layers (T : TK) (q : Nat) : Nat → List Nat × List (List Nat) → List Nat × List (List Nat)
  | 0, x => x
  | s + 1, x => layers T q s (layer T q (if s = 0 then 10 else T.mc2) x.1 x.2)

/-- Exact numerator of `P_same(q)` over `pairDen T q`. -/
def pairNum (T : TK) (q : Nat) : Nat :=
  let v := layers T q 8 (List.replicate 12 1, List.replicate (T.mc2 + 2) (List.replicate (T.mc2 + 2) 1))
  hd1 (iter (step1 (2 ^ T.u - 1)) q v.1) + (2 ^ T.u - 1) * hd2 (iter (step2 (2 ^ T.u - 2)) q v.2)

def pairDen (T : TK) (q : Nat) : Nat :=
  2 ^ (T.u * (q + 1)) * (64 ^ (q + 1) * 63 * (2 ^ T.K) ^ 2) ^ 8

def singleRow : List (List Nat) → List (List Nat) → List Nat
  | s :: ss, a :: as => dot s a :: singleRow ss as
  | _ :: ss, _ => 0 :: singleRow ss []
  | _, _ => []

/-- Single-chain layer (certified convention, same collapse). -/
def layer1 (T : TK) (q : Nat) (V : List Nat) : List Nat :=
  let w1 := wins (step1 63) q 10 V
  0 :: (singleRow T.S1.tail w1.tail ++ [2 ^ T.K * hd1 (w1.headD [])])

/-- Exact numerator of the single-target coverage `E1(q)` over `singleDen T q`. -/
def singleNum (T : TK) (q : Nat) : Nat :=
  hd1 (iter (step1 (2 ^ T.u - 1)) q (iter (layer1 T q) 8 (List.replicate 12 1)))

def singleDen (T : TK) (q : Nat) : Nat := 2 ^ (T.u * q) * (64 ^ q * 2 ^ T.K) ^ 8

end ShrincsGolfCandidate.Fable.T1.PairDP
