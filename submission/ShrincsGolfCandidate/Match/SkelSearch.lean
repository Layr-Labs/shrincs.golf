-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.SkelParams
import ShrincsGolfCandidate.S2795.Scheme
import ShrincsGolfCandidate.Match.SearchShape

/-! # Matched search
Tree 3 uses lazy search and batch recovery. Trees 0, 1, 2 and F stop at
exhaustion or a twin. The postprocessing of a raw entry saves the guard
value needed to open it. Only endpoints take part in matching. -/

namespace ShrincsGolfCandidate.S2769

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.Match (disc)

inductive Tr
  | tip (r : Nat)
  | join (b n : Nat) (l r : Tr)
  deriving Repr, DecidableEq

namespace Tr
/-- Longest list at the node. -/
def cap : Tr → Nat
  | tip r => r
  | join _ n _ _ => n
/-- Calls below the top pair, and at the node itself, for every oracle. -/
def hardAt : Tr → Nat
  | tip r => r
  | join _ n l r => 2 * n + hardAt l + hardAt r
def hard : Tr → Nat
  | tip _ => 0
  | join _ _ l r => hardAt l + hardAt r
/-- The lazy-only cap includes the entire guard chain at each entry. -/
def lazyAt (weight : Nat → Nat) : Tr → Nat → Nat
  | tip r, k => r * weight k
  | join _ n l r, k => n * weight k + lazyAt weight l (k - 1) + lazyAt weight r (k - 1)
def lazyHard (weight : Nat → Nat) : Tr → Nat → Nat
  | tip _, _ => 0
  | join _ _ l r, k => lazyAt weight l (k - 1) + lazyAt weight r (k - 1)
end Tr

/-- F descends from owners to halves, quarters and nonce-bearing eighths.
The last three owner caps of mCaps 4 are indexed by u = 4, 5, 6. -/
def ownerShape (u : Nat) : Tr :=
  let e := Tr.tip (mNonce 4)
  let q := Tr.join 1 (mQuarterCap u) e e
  let h := Tr.join 1 (mHalfCap u) q q
  .join 1 (mCap 4 (u + 2)) h h

/-- HT height counts down to the deep leaves. A shallow subtree skips
the penultimate modulus, keeping the final modulus and an unmatched leaf
join. For F, m counts down to the owners, with three more levels below. -/
def shape (t nd : Nat) : Nat → Nat → Nat → Tr
  | 0, d, _ => if t = 4 then ownerShape d else .tip (mNonce t)
  | m + 1, d, i =>
    if t ≠ 4 ∧ m = 0 ∧ nd ≤ 2 * i then .tip (mNonce t)
    else
      let short := t ≠ 4 ∧ m = 1 ∧ nd ≤ 4 * i
      let b := if m = 0 ∨ short then mModTip t
        else if t ≠ 4 ∧ m = 2 ∧ nd ≤ 8 * i then mMod t (htHeight t - 1)
        else mMod t (d + 1)
      let n := if d = 0 then mTop t else if short then mCap t (htHeight t) else mCap t d
      .join b n (shape t nd m (d + 1) (2 * i)) (shape t nd m (d + 1) (2 * i + 1))

/-- A chosen node: its value and how it was made. -/
inductive VT
  | low (v : Node) (nonce : Nat) (mid : Node)
  | up (v : Node) (l r : VT) (mid : Node)
  deriving DecidableEq

instance : Inhabited VT := ⟨.low 0 0 0⟩

namespace VT
def val : VT → Node
  | low v _ _ => v
  | up v _ _ _ => v
def mid : VT → Node
  | low _ _ x | up _ _ _ x => x
/-- Way down to the nonce node on the route `bs` (top first, `true` is right): siblings, lowest first, and the nonce. -/
def path : VT → List Bool → List Node × Nat
  | low _ n _, _ => ([], n)
  | up _ _ _ _, [] => ([], 0)
  | up _ l r _, b :: bs => let p := (if b then r else l).path bs; (p.1 ++ [(if b then l else r).val], p.2)
/-- Sibling guard openings in bottom-up order. -/
def openings : VT → List Bool → List Node
  | up _ l r _, b :: bs => (if b then r else l).openings bs ++ [(if b then l else r).mid]
  | _, _ => []
end VT

/-- The hash of a tree. Node `(k, i)`: height and index; `ask k i nonce a b` is its query, and `lv k i` are the two values below a nonce node. -/
structure Ctx where
  ask : Nat → Nat → Nat → Node → Node → Query
  lv : Nat → Nat → Node × Node
  finish : Nat → Nat → BitVec 256 → OracleComp HashSpec (Node × Node) :=
    fun _ _ a => pure (merkleNodeOf a, 0)

def agree (b : Nat) (x y : Node) : Bool := x.toNat % b == y.toNat % b

/-- What the lazy phase knows at a node. `seen`: examined inputs with their values, oldest first. `xs`, `ys`: entries read from the children, oldest first;
`q`: pairs found and not yet hashed. -/
inductive St
  | tip (seen : List Node)
  | join (seen : List ((Node × Node) × Node)) (l r : St) (xs ys : List VT) (q : List (VT × VT))

def St.init : Tr → St
  | .tip _ => .tip []
  | .join _ _ l r => .join [] (init l) (init r) [] [] []

/-- The part of a `join` state that the search for pairs changes. -/
structure Half where
  l : St
  r : St
  xs : List VT
  ys : List VT
  q : List (VT × VT)

/-- Read entries, left and right in turn, until a pair is found. -/
def fillM (b : Nat) (nl nr : St → OracleComp HashSpec (Option VT × St)) : Nat → Half → OracleComp HashSpec (Bool × Half)
  | 0, h => pure (!h.q.isEmpty, h)
  | fuel + 1, h =>
    if !h.q.isEmpty then pure (true, h)
    else if h.xs.length = h.ys.length then do
      let (x, l') ← nl h.l
      match x with
      | none => pure (false, { h with l := l' })
      | some x => fillM b nl nr fuel { h with l := l', xs := h.xs ++ [x], q := (h.ys.filter fun y => agree b x.val y.val).map fun y => (x, y) }
    else do
      let (y, r') ← nr h.r
      match y with
      | none => pure (false, { h with r := r' })
      | some y => fillM b nl nr fuel { h with r := r', ys := h.ys ++ [y], q := (h.xs.filter fun x => agree b x.val y.val).map fun x => (x, y) }

/-- The next entry of node `(k, i)`; `none` if the list is full or the new value has a twin. -/
def nextM (c : Ctx) : Tr → Nat → Nat → St → OracleComp HashSpec (Option VT × St)
  | .tip r, k, i, .tip seen =>
    if seen.length < r then do
      let a ← hQuery (c.ask k i seen.length (c.lv k i).1 (c.lv k i).2)
      let (v, mid) ← c.finish k i a
      pure (if seen.contains v then none else some (.low v seen.length mid), .tip (seen ++ [v]))
    else pure (none, .tip seen)
  | .join b n tl tr, k, i, .join seen l r xs ys q =>
    if seen.length < n then do
      let (ok, h) ← fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) (tl.cap + tr.cap) ⟨l, r, xs, ys, q⟩
      match ok, h.q with
      | true, p :: q' => do
          let a ← hQuery (c.ask k i 0 p.1.val p.2.val)
          let (v, mid) ← c.finish k i a
          pure (if (seen.map Prod.snd).contains v then none else some (.up v p.1 p.2 mid), .join (seen ++ [((p.1.val, p.2.val), v)]) h.l h.r h.xs h.ys q')
      | _, _ => pure (none, .join seen h.l h.r h.xs h.ys h.q)
    else pure (none, .join seen l r xs ys q)
  | _, _, _, s => pure (none, s)

/-- Run `f` over a list. -/
def forL {α β : Type} (f : α → OracleComp HashSpec β) : List α → OracleComp HashSpec (List β)
  | [] => pure []
  | a :: as => do
      let b ← f a
      let bs ← forL f as
      pure (b :: bs)

/-- All pairs of two lists that agree modulo `b`. -/
def pairs (b : Nat) (L R : List VT) : List (VT × VT) := L.flatMap fun x => (R.filter fun y => agree b x.val y.val).map fun y => (x, y)

/-- Entries whose value occurs once among the examined values `ex`. -/
def lone (ex : List Node) (l : List VT) : List VT := l.filter fun x => ex.count x.val == 1

/-- The first `n` pairs of two lists, in the order in which the lazy phase finds them. -/
def dl (b n : Nat) (X Y : List Node) : List (Node × Node) := (disc (agree b) X Y (X.length + Y.length)).take n

/-- Hash the inputs that are not in the memory `m`, and add them. -/
def addM (c : Ctx) (k i : Nat) : List (Node × Node) → List ((Node × Node) × Node) → OracleComp HashSpec (List ((Node × Node) × Node))
  | [], m => pure m
  | p :: ps, m =>
    if (m.lookup p).isSome then addM c k i ps m
    else do
      let a ← hQuery (c.ask k i 0 p.1 p.2)
      addM c k i ps (m ++ [(p, merkleNodeOf a)])

/-- Tree 3 only (plain Merkle reduction, no guards). Complete list and usable entries of node `(k, i)`, after a lazy phase that ended in the given state. -/
def batchM (c : Ctx) : Tr → Nat → Nat → St → OracleComp HashSpec (List Node × List VT)
  | .tip r, k, i, .tip seen => do
      let new ← forL (fun n => do
        let a ← hQuery (c.ask k i n (c.lv k i).1 (c.lv k i).2)
        pure (merkleNodeOf a)) ((List.range r).drop seen.length)
      let vs := seen ++ new
      pure (vs, lone vs ((List.range r).map fun n => .low (vs.getD n 0) n 0))
  | .join b n tl tr, k, i, .join seen l r _ _ _ => do
      let L ← batchM c tl (k - 1) (2 * i) l
      let R ← batchM c tr (k - 1) (2 * i + 1) r
      let F := dl b n L.1 R.1
      let C := (pairs b L.2 R.2).take n
      let m ← addM c k i (F ++ C.map fun p => (p.1.val, p.2.val)) seen
      let g := fun p : Node × Node => (m.lookup p).getD 0
      pure (F.map g, lone (m.map Prod.snd) (C.map fun p => .up (g (p.1.val, p.2.val)) p.1 p.2 0))
  | _, _, _, _ => pure ([], [])

/-- **The search**: the two matched nodes below the root `(k, 0)`. -/
def searchM (c : Ctx) : Tr → Nat → OracleComp HashSpec (Option (VT × VT))
  | .tip _, _ => pure none
  | .join b _ tl tr, k => do
      let (_, h) ← fillM b (nextM c tl (k - 1) 0) (nextM c tr (k - 1) 1) (tl.cap + tr.cap) ⟨St.init tl, St.init tr, [], [], []⟩
      match h.q with
      | p :: _ => pure (some p)
      | [] => do
          let L ← batchM c tl (k - 1) 0 h.l
          let R ← batchM c tr (k - 1) 1 h.r
          pure (pairs b L.2 R.2).head?

/-! ### A tree whose top pair is found with the message hash above it (no counter is sent)

`fullU` offers the top pairs in order of discovery to the root call `c.ask k 0 0`, which is the message hash of the leaf above, until an answer is accepted.
Exhaustion, a twin, the offer cap or refusal number SKIP_K + 1 ends the attempt. -/

/-- What an answer means: an accepted word, or a word that is refused. -/
structure Judge where
  ok : BitVec 256 → Bool
  bad : BitVec 256 → Bool
instance : CoeFun Judge fun _ => BitVec 256 → Bool := ⟨Judge.ok⟩
instance : Coe Judge (BitVec 256 → Bool) := ⟨Judge.ok⟩
/-- No refused word is left (`j` of them were). -/
def Judge.stop (A : Judge) (j : Nat) (a : BitVec 256) : Bool := A.bad a && j == 0
def Judge.left (A : Judge) (j : Nat) (a : BitVec 256) : Nat := if A.bad a then j - 1 else j

/-- The first phase met no twin: every node has examined different values. -/
def St.clean : St → Bool
  | .tip seen => decide seen.Nodup
  | .join seen l r _ _ _ => decide (seen.map Prod.snd).Nodup && clean l && clean r

/-- Offer at most `n` pairs, one message call each, with `j` refused words to spare. `rest` goes on when no pair comes. -/
def tryM (c : Ctx) (A : Judge) (rest : Nat → Half → OracleComp HashSpec (Option (VT × VT))) (b : Nat) (tl tr : Tr) (k : Nat) : Nat → Nat → Half → OracleComp HashSpec (Option (VT × VT))
  | 0, _, _ => pure none
  | n + 1, j, H => do
    let x ← fillM b (nextM c tl (k - 1) (2 * 0)) (nextM c tr (k - 1) (2 * 0 + 1)) (tl.cap + tr.cap) H
    match x.2.q with
    | [] => rest j x.2
    | p :: q => do
      let a ← hQuery (c.ask k 0 0 p.1.val p.2.val)
      if A a then pure (some p) else if A.stop j a then pure none else tryM c A rest b tl tr k n (A.left j a) { x.2 with q := q }

def searchU (c : Ctx) (A : Judge) (rest : Nat → Half → OracleComp HashSpec (Option (VT × VT))) : Tr → Nat → OracleComp HashSpec (Option (VT × VT))
  | .tip _, _ => pure none
  | .join b n tl tr, k => tryM c A rest b tl tr k n SKIP_K ⟨St.init tl, St.init tr, [], [], []⟩

/-- The retryable searches never run batch recovery. -/
def restU (_j : Nat) (_h : Half) : OracleComp HashSpec (Option (VT × VT)) := pure none

def fullU (c : Ctx) (A : Judge) : Tr → Nat → OracleComp HashSpec (Option (VT × VT)) :=
  searchU c A restU

/-- Honest choice at every node: matched siblings, and every value is the hash of what lies below it. -/
def VT.Good (h : Hash) (c : Ctx) : Tr → Nat → Nat → VT → Prop
  | .tip r, k, i, .low v n mid => n < r ∧
      (v, mid) = evalWithAnswerFn h (c.finish k i (h (c.ask k i n (c.lv k i).1 (c.lv k i).2)))
  | .join b _ tl tr, k, i, .up v x y mid => agree b x.val y.val = true ∧
      (v, mid) = evalWithAnswerFn h (c.finish k i (h (c.ask k i 0 x.val y.val))) ∧
      Good h c tl (k - 1) (2 * i) x ∧ Good h c tr (k - 1) (2 * i + 1) y
  | _, _, _, _ => False

/-- Result of a whole search. -/
def PairGood (h : Hash) (c : Ctx) : Tr → Nat → VT × VT → Prop
  | .join b _ tl tr, k, p => agree b p.1.val p.2.val = true ∧ p.1.Good h c tl (k - 1) 0 ∧ p.2.Good h c tr (k - 1) 1
  | _, _, _ => False

end ShrincsGolfCandidate.S2769
