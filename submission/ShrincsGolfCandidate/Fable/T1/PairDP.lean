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


namespace V5

/-- Fixed point denominator for the backward pair recurrence. -/
def scale : Nat := 2 ^ 256

/-- Local probability weights scaled by `LocalTables.scale`. The probabilities
    include the multinomial counts of priors assigned to the required leaves. -/
structure LocalTables where
  scale : Nat
  single : Nat → Nat → Nat
  shared : Nat → Nat → Nat
  split : Nat → Nat → Nat → Nat
  cross : Nat → Nat → Nat → Nat

def ceilDiv (n d : Nat) : Nat := (n + d - 1) / d

abbrev SingleValues := Array Nat
abbrev PairValues := Array (Array Nat)

def value1 (V : SingleValues) (x : Nat) : Nat :=
  V[min x 11]?.getD 0

def value2 (V : PairValues) (x y : Nat) : Nat :=
  ((V[min x 7]?.getD #[])[min y 7]?).getD 0

/-- Add one prior that enters the next owner with probability `1 / denom`. -/
def addSingle (denom : Nat) (V : SingleValues) : SingleValues :=
  Array.ofFn (fun x : Fin 12 =>
    ceilDiv ((denom - 1) * value1 V x + value1 V (x + 1)) denom)

theorem value1_addSingle (denom : Nat) (V : SingleValues) (x : Nat) :
    value1 (addSingle denom V) x = ceilDiv ((denom - 1) * value1 V x + value1 V (x + 1)) denom := by
  have hx : min x 11 < 12 := by omega
  simp only [value1, addSingle, Array.getElem?_ofFn, hx, ↓reduceDIte, Option.getD_some]
  simp only [Nat.min_assoc, Nat.min_self, show min (min x 11 + 1) 11 = min (x + 1) 11 by omega]

/-- Add one prior that enters either of two distinct next owners, with
    probability `numerator / denom` for each owner. -/
def addWeightedPair (numerator denom : Nat) (V : PairValues) : PairValues :=
  Array.ofFn (fun x : Fin 8 => Array.ofFn (fun y : Fin 8 =>
    ceilDiv ((denom - 2 * numerator) * value2 V x y +
      numerator * value2 V (x + 1) y + numerator * value2 V x (y + 1)) denom))

theorem value2_addWeightedPair (numerator denom : Nat) (V : PairValues) (x y : Nat) :
    value2 (addWeightedPair numerator denom V) x y =
      ceilDiv ((denom - 2 * numerator) * value2 V x y +
        numerator * value2 V (x + 1) y + numerator * value2 V x (y + 1)) denom := by
  have hx : min x 7 < 8 := by omega
  have hy : min y 7 < 8 := by omega
  simp only [value2, addWeightedPair, Array.getElem?_ofFn, hx, hy, ↓reduceDIte, Option.getD_some]
  simp only [Nat.min_assoc, Nat.min_self,
    show min (min x 7 + 1) 7 = min (x + 1) 7 by omega,
    show min (min y 7 + 1) 7 = min (y + 1) 7 by omega]

/-- Add one prior with marginal `1 / denom` for each next owner. -/
def addPair (denom : Nat) (V : PairValues) : PairValues := addWeightedPair 1 denom V

theorem value2_addPair (denom : Nat) (V : PairValues) (x y : Nat) :
    value2 (addPair denom V) x y =
      ceilDiv ((denom - 2) * value2 V x y + value2 V (x + 1) y + value2 V x (y + 1)) denom := by
  simpa only [addPair, Nat.mul_one, Nat.one_mul] using value2_addWeightedPair 1 denom V x y

def iterates {α : Type} (step : α → α) (n : Nat) (initial : α) : Array α :=
  (List.range n).foldl
    (fun states _ => states.push (step (states.back?.getD initial))) #[initial]

private theorem iterates_succ {α : Type} (step : α → α) (n : Nat) (x : α) :
    iterates step (n + 1) x = (iterates step n x).push (step ((iterates step n x).back?.getD x)) := by
  simp only [iterates, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem iterates_size {α : Type} (step : α → α) (n : Nat) (x : α) : (iterates step n x).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterates_succ, Array.size_push, ih]

theorem iterates_getElem? {α : Type} (step : α → α) (n : Nat) (x : α) (k : Nat) (hk : k ≤ n) :
    (iterates step n x)[k]? = some (iter step k x) := by
  have hIter (j : Nat) (y : α) : step (iter step j y) = iter step (j + 1) y := by
    induction j generalizing y with
    | zero => rfl
    | succ j ih => exact ih (step y)
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ n ih =>
    rw [iterates_succ, Array.getElem?_push]
    by_cases h : k = n + 1
    · subst k
      have hBack : (iterates step n x).back? = some (iter step n x) := by
        rw [Array.back?_eq_getElem?, iterates_size]
        exact ih n (by omega)
      simp only [iterates_size, ↓reduceIte, hBack, Option.getD_some, hIter]
    · simpa only [iterates_size, h, ↓reduceIte] using ih k (by omega)

/-- Cache the warm transitions from each cold window. Two inputs with
    the same sum `active + hot` share a cold window and its warm iterates. -/
def mixedWindows {α : Type} (step : α → α) (q s : Nat) (cold : Array α) (empty : α) : Nat → Nat → α :=
  let cache := Array.ofFn fun used : Fin (min q 22 + 1) =>
    iterates step (if s = 0 then 0 else min 10 used.val) (cold[q - used.val]?.getD empty)
  fun active hot =>
    if active ≤ 12 ∧ hot ≤ (if s = 0 then 0 else min 10 (q - active)) then
      if q < active then cold[0]?.getD empty else ((cache[active + hot]?.getD #[])[hot]?).getD empty
    else empty

theorem mixedWindows_eq {α : Type} (step : α → α) (q s : Nat) (cold : Array α) (empty : α)
    (active hot : Nat) (ha : active ≤ 12) (hh : hot ≤ (if s = 0 then 0 else min 10 (q - active))) :
    mixedWindows step q s cold empty active hot = iter step hot (cold[q - active - hot]?.getD empty) := by
  by_cases hq : q < active
  · have hzero : hot = 0 := by split at hh <;> omega
    have hdiff : q - active = 0 := by omega
    simp only [mixedWindows, ha, hq, hdiff, hzero, Nat.sub_zero, Nat.zero_le, and_self, ↓reduceIte, iter]
  have hUsed : active + hot < min q 22 + 1 := by split at hh <;> omega
  have hHot : hot ≤ (if s = 0 then 0 else min 10 (active + hot)) := by
    by_cases h : s = 0 <;> simp only [h, ↓reduceIte] at hh ⊢ <;> omega
  simp only [mixedWindows, ha, hh, and_self, ↓reduceIte, hq, Array.getElem?_ofFn, hUsed, ↓reduceDIte, Option.getD_some]
  rw [iterates_getElem? _ _ _ _ hHot, Option.getD_some, Nat.sub_sub]

def countSum (m : Nat) (f : Nat → Nat) : Nat :=
  ((List.range' 1 m).map f).sum

def countSumZero (m : Nat) (f : Nat → Nat) : Nat :=
  ((List.range (m + 1)).map f).sum

def mixture (denom yes no : Nat) : Nat :=
  ceilDiv (yes + (denom - 1) * no) denom

/-- At later layers the chance of equal target tags can depend on the resolved
    subtree split. Maximize the continuation over probabilities up to `1/4`. -/
def tagMixture (layer aligned separate : Nat) : Nat :=
  if layer = 0 then mixture 5 aligned separate
  else max separate (mixture 4 aligned separate)

structure Values where
  single : SingleValues
  pair : Array PairValues
  deriving DecidableEq

def initial : Values :=
  ⟨Array.replicate 12 scale, Array.replicate 11 (Array.replicate 8 (Array.replicate 8 scale))⟩

def Values.atHot (V : Values) (hot : Nat) : PairValues :=
  V.pair[min hot 10]?.getD #[]

/-- The four continuation windows used by a layer. -/
structure Windows where
  extraSingle : Nat → Nat → Nat → Nat
  extraPair : Nat → Nat → Nat → Nat → Nat → Nat
  saturatedSingle : Nat → Nat → Nat
  saturatedPair : Nat → Nat → Nat → Nat → Nat

def layerSharedEntry (T : LocalTables) (q : Nat) (W : Windows) (n : Nat) : Nat :=
  if n = 0 ∨ q < n then 0
  else if n = 11 then mixture 32 (W.saturatedSingle q 0) (W.saturatedPair 0 q 0 0)
  else
    let diag := countSum n (fun v => T.shared n v * W.extraSingle n 0 v)
    let off := countSum n fun v => countSum (n - v) fun w =>
      T.split n v w * W.extraPair (n - v - w) n 0 v w
    ceilDiv (diag + 31 * off) (32 * T.scale)

/-- The ordered branch values correspond to equal and distinct source tags. -/
def layerPairBranches (T : LocalTables) (q s : Nat) (W : Windows) (hot n m : Nat) : Nat × Nat :=
  if n = 0 ∨ m = 0 ∨ q < n + m then (0, 0)
  else if n = 7 ∧ m = 7 then
    let single := W.saturatedSingle q 0
    let pair := W.saturatedPair 0 q 0 0
    (mixture 32 single pair, pair)
  else if n = 7 ∨ m = 7 then
    let active := min n m
    let pairFree := fun nextHot v w =>
      if n = 7 then W.saturatedPair nextHot (q - active) w v
      else W.saturatedPair nextHot (q - active) v w
    let diag := countSum active fun v => T.single active v * W.saturatedSingle (q - active) v
    let off := countSum active fun v => countSumZero (active - v) fun x =>
      T.cross active v x * pairFree (active - v - x) v x
    let diff := countSum active fun v =>
      T.single active v * pairFree (active - v) v 0
    (ceilDiv (diag + 31 * off) (32 * T.scale), ceilDiv diff T.scale)
  else
    let d := n + m
    let hot := if s = 0 then 0 else min hot (q - d)
    let normalSingle := W.extraSingle d hot
    let normalPair := fun nextHot => W.extraPair nextHot d hot
    let diag := countSum n fun v => countSum m fun w =>
      T.single n v * T.single m w * normalSingle (v + w)
    let off := countSum n fun v => countSum m fun w =>
      countSumZero (n - v) fun x => countSumZero (m - w) fun y =>
        T.cross n v x * T.cross m w y * normalPair (d - v - w - x - y) (v + y) (w + x)
    let diff := countSum n fun v => countSum m fun w =>
      T.single n v * T.single m w * normalPair (d - v - w) v w
    (ceilDiv (diag + 31 * off) (32 * T.scale ^ 2), ceilDiv diff (T.scale ^ 2))

/-- Compute the local layer update given its continuation probabilities. -/
def layerFromWindows (T : LocalTables) (q s : Nat) (W : Windows) : Values :=
  ⟨Array.ofFn (fun n : Fin 12 => layerSharedEntry T q W n.val),
    Array.ofFn (fun k : Fin 11 => Array.ofFn fun n : Fin 8 => Array.ofFn fun m : Fin 8 =>
      let entries := layerPairBranches T q s W k.val n.val m.val
      tagMixture s entries.1 entries.2)⟩

theorem value1_layerFromWindows (T : LocalTables) (q s : Nat) (W : Windows) (n : Nat) :
    value1 (layerFromWindows T q s W).single n = layerSharedEntry T q W (min n 11) := by
  have hn : min n 11 < 12 := by omega
  simp only [value1, layerFromWindows, Array.getElem?_ofFn, hn, ↓reduceDIte, Option.getD_some]

theorem value2_layerFromWindows (T : LocalTables) (q s : Nat) (W : Windows) (hot n m : Nat) :
    value2 ((layerFromWindows T q s W).atHot hot) n m =
      let e := layerPairBranches T q s W (min hot 10) (min n 7) (min m 7)
      tagMixture s e.1 e.2 := by
  have hh : min hot 10 < 11 := by omega
  have hn : min n 7 < 8 := by omega
  have hm : min m 7 < 8 := by omega
  simp only [value2, Values.atHot, layerFromWindows, Array.getElem?_ofFn, hh, hn, hm, ↓reduceDIte, Option.getD_some]

structure WindowLE (q s : Nat) (A B : Windows) : Prop where
  single : ∀ d hot v, d ≤ 12 → hot ≤ (if s = 0 then 0 else min 10 (q - d)) →
    A.extraSingle d hot v ≤ B.extraSingle d hot v
  pair : ∀ k d hot v w, d ≤ 12 → hot ≤ (if s = 0 then 0 else min 10 (q - d)) →
    A.extraPair k d hot v w ≤ B.extraPair k d hot v w
  satSingle : ∀ n v, q - 6 ≤ n → n ≤ q → A.saturatedSingle n v ≤ B.saturatedSingle n v
  satPair : ∀ k n v w, q - 6 ≤ n → n ≤ q → A.saturatedPair k n v w ≤ B.saturatedPair k n v w

private theorem sumMap_le (xs : List Nat) (f g : Nat → Nat) (h : ∀ x, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x) ih

private theorem countSum_le (n : Nat) {f g : Nat → Nat} (h : ∀ x, f x ≤ g x) : countSum n f ≤ countSum n g :=
  sumMap_le _ f g h

private theorem countSumZero_le (n : Nat) {f g : Nat → Nat} (h : ∀ x, f x ≤ g x) :
    countSumZero n f ≤ countSumZero n g := sumMap_le _ f g h

theorem ceilDiv_mono {a b d : Nat} (h : a ≤ b) : ceilDiv a d ≤ ceilDiv b d :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h _) _)

theorem mixture_mono {d a b c e : Nat} (ha : a ≤ c) (hb : b ≤ e) : mixture d a b ≤ mixture d c e :=
  ceilDiv_mono (Nat.add_le_add ha (Nat.mul_le_mul_left _ hb))

theorem tagMixture_mono {s a b c e : Nat} (ha : a ≤ c) (hb : b ≤ e) : tagMixture s a b ≤ tagMixture s c e := by
  unfold tagMixture
  split
  · exact mixture_mono ha hb
  · have hm := mixture_mono (d := 4) ha hb
    omega

theorem layerSharedEntry_mono (T : LocalTables) {q s : Nat} {A B : Windows} (h : WindowLE q s A B)
    (n : Nat) (hn : n ≤ 11) : layerSharedEntry T q A n ≤ layerSharedEntry T q B n := by
  unfold layerSharedEntry
  split
  · exact Nat.le_refl _
  split
  · exact mixture_mono (h.satSingle q 0 (by omega) (by omega)) (h.satPair 0 q 0 0 (by omega) (by omega))
  apply ceilDiv_mono
  apply Nat.add_le_add
  · apply countSum_le
    intro v
    exact Nat.mul_le_mul_left _ (h.single _ _ _ (by omega) (Nat.zero_le _))
  apply Nat.mul_le_mul_left
  apply countSum_le
  intro v
  apply countSum_le
  intro w
  exact Nat.mul_le_mul_left _ (h.pair _ _ _ _ _ (by omega) (Nat.zero_le _))

theorem layerPairBranches_mono (T : LocalTables) {q s : Nat} {A B : Windows} (h : WindowLE q s A B)
    (k n m : Nat) (hk : k ≤ 10) (hn : n ≤ 7) (hm : m ≤ 7) :
    let a := layerPairBranches T q s A k n m
    let b := layerPairBranches T q s B k n m
    a.1 ≤ b.1 ∧ a.2 ≤ b.2 := by
  simp only [layerPairBranches]
  split
  · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  split
  · have hb := h.satPair 0 q 0 0 (by omega) (by omega)
    exact ⟨mixture_mono (h.satSingle q 0 (by omega) (by omega)) hb, hb⟩
  split
  · have hmin : min n m ≤ 6 := by omega
    have hs (v : Nat) := h.satSingle (q - min n m) v (by omega) (by omega)
    have hp (k v w : Nat) :
        (if n = 7 then A.saturatedPair k (q - min n m) w v else A.saturatedPair k (q - min n m) v w) ≤
        (if n = 7 then B.saturatedPair k (q - min n m) w v else B.saturatedPair k (q - min n m) v w) := by
      split <;> apply h.satPair <;> omega
    constructor
    · apply ceilDiv_mono
      apply Nat.add_le_add
      · exact countSum_le _ fun v => Nat.mul_le_mul_left _ (hs v)
      · apply Nat.mul_le_mul_left
        exact countSum_le _ fun v => countSumZero_le _ fun x => Nat.mul_le_mul_left _ (hp _ v x)
    · exact ceilDiv_mono (countSum_le _ fun v => Nat.mul_le_mul_left _ (hp _ v 0))
  · have hnm : n + m ≤ 12 := by omega
    let hot := if s = 0 then 0 else min k (q - (n + m))
    have hh : hot ≤ (if s = 0 then 0 else min 10 (q - (n + m))) := by
      unfold hot
      split
      · exact Nat.le_refl _
      · omega
    constructor
    · apply ceilDiv_mono
      apply Nat.add_le_add
      · exact countSum_le _ fun v => countSum_le _ fun w => Nat.mul_le_mul_left _ (h.single _ _ _ hnm hh)
      · apply Nat.mul_le_mul_left
        exact countSum_le _ fun v => countSum_le _ fun w => countSumZero_le _ fun x => countSumZero_le _ fun y =>
          Nat.mul_le_mul_left _ (h.pair _ _ _ _ _ hnm hh)
    · exact ceilDiv_mono (countSum_le _ fun v => countSum_le _ fun w => Nat.mul_le_mul_left _ (h.pair _ _ _ _ _ hnm hh))


structure ValuesLE (A B : Values) : Prop where
  single : ∀ n, value1 A.single n ≤ value1 B.single n
  pair : ∀ k n m, value2 (A.atHot k) n m ≤ value2 (B.atHot k) n m

theorem layerFromWindows_mono (T : LocalTables) {q s : Nat} {A B : Windows} (h : WindowLE q s A B) :
    ValuesLE (layerFromWindows T q s A) (layerFromWindows T q s B) where
  single n := by
    rw [value1_layerFromWindows, value1_layerFromWindows]
    exact layerSharedEntry_mono T h _ (by omega)
  pair k n m := by
    rw [value2_layerFromWindows, value2_layerFromWindows]
    have h := layerPairBranches_mono T h (min k 10) (min n 7) (min m 7) (by omega) (by omega) (by omega)
    exact tagMixture_mono h.1 h.2

def exactWindows (q s : Nat) (V : Values) : Windows :=
  let coldSingle := iterates (addSingle (if s = 0 then 160 else 124)) q V.single
  let satSingle := iterates (addSingle 32) q V.single
  let coldPair := V.pair.map fun M =>
    iterates (if s = 0 then addWeightedPair 3 448 else addPair 124) q M
  let satPair := V.pair.map fun M => iterates (addPair 32) q M
  let satPairAt := fun (k n : Nat) =>
    ((satPair[min k 10]?.getD #[])[n]?).getD #[]
  let extraSingle := mixedWindows (addSingle 32) q s coldSingle #[]
  let mixedPair := Array.ofFn (fun k : Fin 11 =>
    mixedWindows (addPair 32) q s (coldPair[k.val]?.getD #[]) #[])
  let extraPair := fun (k : Nat) => mixedPair[min k 10]?.getD (fun _ _ => #[])
  ⟨(fun d hot n => value1 (extraSingle d hot) n),
   (fun k d hot n m => value2 (extraPair k d hot) n m),
   (fun n v => value1 (satSingle[n]?.getD #[]) v),
   (fun k n v w => value2 (satPairAt k n) v w)⟩

def layer (T : LocalTables) (q s : Nat) (V : Values) : Values :=
  layerFromWindows T q s (exactWindows q s V)

theorem exact_extraSingle_eq (q s : Nat) (V : Values) (d hot n : Nat) (hd : d ≤ 12)
    (hh : hot ≤ (if s = 0 then 0 else min 10 (q - d))) :
    (exactWindows q s V).extraSingle d hot n =
      value1 (iter (addSingle 32) hot (iter (addSingle (if s = 0 then 160 else 124)) (q - d - hot) V.single)) n := by
  have hi : q - d - hot ≤ q := by omega
  simp only [exactWindows, mixedWindows_eq _ _ _ _ _ _ _ hd hh, iterates_getElem? _ _ _ _ hi, Option.getD_some]

theorem exact_extraPair_eq (q s : Nat) (V : Values) (hV : V.pair.size = 11) (k d hot n m : Nat) (hd : d ≤ 12)
    (hh : hot ≤ (if s = 0 then 0 else min 10 (q - d))) :
    (exactWindows q s V).extraPair k d hot n m = value2 (iter (addPair 32) hot
      (iter (if s = 0 then addWeightedPair 3 448 else addPair 124) (q - d - hot) (V.atHot k))) n m := by
  have hi : q - d - hot ≤ q := by omega
  have hk : min k 10 < 11 := by omega
  have hk' : min k 10 < V.pair.size := by omega
  have hGet : V.pair[min k 10]? = some V.pair[min k 10] := Array.getElem?_eq_getElem hk'
  simp only [exactWindows, Array.getElem?_ofFn, hk, ↓reduceDIte, Option.getD_some, Array.getElem?_map, hGet,
    Option.map_some, Values.atHot, mixedWindows_eq _ _ _ _ _ _ _ hd hh, iterates_getElem? _ _ _ _ hi]

theorem exact_satSingle_eq (q s : Nat) (V : Values) (n v : Nat) (hn : n ≤ q) :
    (exactWindows q s V).saturatedSingle n v = value1 (iter (addSingle 32) n V.single) v := by
  simp only [exactWindows, iterates_getElem? _ _ _ _ hn, Option.getD_some]

theorem exact_satPair_eq (q s : Nat) (V : Values) (hV : V.pair.size = 11) (k n v w : Nat) (hn : n ≤ q) :
    (exactWindows q s V).saturatedPair k n v w = value2 (iter (addPair 32) n (V.atHot k)) v w := by
  have hk : min k 10 < V.pair.size := by omega
  have hGet : V.pair[min k 10]? = some V.pair[min k 10] := Array.getElem?_eq_getElem hk
  simp only [exactWindows, Array.getElem?_map, hGet, Option.map_some, Option.getD_some, Values.atHot,
    iterates_getElem? _ _ _ _ hn]

theorem layer_pair_size (T : LocalTables) (q s : Nat) (V : Values) : (layer T q s V).pair.size = 11 := by
  simp only [layer, layerFromWindows, Array.size_ofFn]

private theorem saturatedPairWindow_eq (q : Nat) (V : Values) (hV : 0 < V.pair.size) :
    ((((V.pair.map fun M => iterates (addPair 32) q M)[0]?.getD #[])[q]?).getD #[]) =
      iter (addPair 32) q (V.atHot 0) := by
  have hGet : V.pair[0]? = some V.pair[0] := Array.getElem?_eq_getElem hV
  simp only [Values.atHot, Nat.zero_min, Array.getElem?_map, hGet, Option.map_some, Option.getD_some,
    iterates_getElem? _ _ _ _ (Nat.le_refl q)]

theorem layer_shared_saturated_eq (T : LocalTables) (q s : Nat) (V : Values)
    (hV : 0 < V.pair.size) (hq : 11 ≤ q) :
    value1 (layer T q s V).single 11 = mixture 32
      (value1 (iter (addSingle 32) q V.single) 0) (value2 (iter (addPair 32) q (V.atHot 0)) 0 0) := by
  have hq' : ¬ q < 11 := by omega
  simp only [value1, Nat.min_self, layer, layerFromWindows, layerSharedEntry, exactWindows, Array.getElem?_ofFn, Nat.reduceLT, ↓reduceDIte,
    Option.getD_some, Nat.reduceEqDiff, hq', or_self, ↓reduceIte, Nat.zero_min,
    iterates_getElem? _ _ _ _ (Nat.le_refl q), saturatedPairWindow_eq q V hV]

theorem layer_pair_saturated_eq (T : LocalTables) (q s : Nat) (V : Values)
    (hV : 0 < V.pair.size) (hq : 14 ≤ q) (hot : Nat) :
    value2 ((layer T q s V).atHot hot) 7 7 =
      let a := value1 (iter (addSingle 32) q V.single) 0
      let b := value2 (iter (addPair 32) q (V.atHot 0)) 0 0
      tagMixture s (mixture 32 a b) b := by
  have hq' : ¬ q < 14 := by omega
  have hHot : min hot 10 < 11 := by omega
  simp only [value2, Values.atHot, Nat.min_self, layer, layerFromWindows, layerPairBranches, exactWindows, Array.getElem?_ofFn, hHot,
    Nat.reduceLT, ↓reduceDIte, Option.getD_some, Nat.reduceEqDiff, Nat.reduceAdd, hq', or_self, and_self,
    ↓reduceIte, Nat.zero_min, iterates_getElem? _ _ _ _ (Nat.le_refl q), saturatedPairWindow_eq q V hV]

/-- Average the continuation over the two targets' initial owners. -/
def fromInitialOwners (q : Nat) (V : Values) : Nat :=
  let diag := value1 (iter (addSingle 16) q V.single) 0
  let off := value2 (iter (addPair 16) q (V.atHot 0)) 0 0
  mixture 16 diag off

/-- V5 two-target evaluator. Its initial transitions use sixteen owners and
    its saturated transitions use the leaf match probability `1/32`. -/
def pairNum (T : LocalTables) (q : Nat) : Nat :=
  fromInitialOwners q ((List.range 9).foldr (layer T q) initial)

end V5

end ShrincsGolfCandidate.Fable.T1.PairDP
