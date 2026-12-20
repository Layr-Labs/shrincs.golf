-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.SkelSearch

section E1SearchP


namespace ShrincsGolfCandidate.S2769

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)

structure PEnt where
  v : Node
  li : Nat
  ri : Nat
  mid : Node
  deriving DecidableEq, Inhabited

inductive PSt
  | tip (es : List PEnt)
  | join (es : List PEnt) (l r : PSt) (s : Nat) (q : List (Nat × Nat))

namespace PSt
def es : PSt → List PEnt
  | tip es => es
  | join es _ _ _ _ => es
def init : Tr → PSt
  | .tip _ => .tip []
  | .join _ _ l r => .join [] (init l) (init r) 0 []
def at' (st : PSt) (j : Nat) : Node := (st.es.getD j default).v
def twins : PSt → Bool
  | tip es => !decide (es.map PEnt.v).Nodup
  | join es l r _ _ => !decide (es.map PEnt.v).Nodup || twins l || twins r
def pick : PSt → Nat → VT
  | tip es, j => .low (es.getD j default).v j (es.getD j default).mid
  | join es l r _ _, j => .up (es.getD j default).v (pick l (es.getD j default).li) (pick r (es.getD j default).ri) (es.getD j default).mid
end PSt

def newP (b : Nat) (X Y : List PEnt) (s : Nat) : List (Nat × Nat) :=
  if s % 2 = 0 then
    match X[s / 2]? with
    | none => []
    | some x => ((List.range (min (s / 2) Y.length)).filter fun j => agree b x.v (Y.getD j default).v).map fun j => (s / 2, j)
  else
    match Y[s / 2]? with
    | none => []
    | some y => ((List.range (min (s / 2 + 1) X.length)).filter fun j => agree b (X.getD j default).v y.v).map fun j => (j, s / 2)


structure HalfP where
  l : PSt
  r : PSt
  s : Nat
  q : List (Nat × Nat)

def fillP (b : Nat) (nl nr : PSt → OracleComp HashSpec (Bool × PSt)) : Nat → HalfP → OracleComp HashSpec (Bool × HalfP)
  | 0, h => pure (!h.q.isEmpty, h)
  | fuel + 1, h =>
    if !h.q.isEmpty then pure (true, h)
    else if h.s % 2 = 0 then do
      let (ok, l') ← nl h.l
      if ok then fillP b nl nr fuel ⟨l', h.r, h.s + 1, newP b l'.es h.r.es h.s⟩ else pure (false, { h with l := l' })
    else do
      let (ok, r') ← nr h.r
      if ok then fillP b nl nr fuel ⟨h.l, r', h.s + 1, newP b h.l.es r'.es h.s⟩ else pure (false, { h with r := r' })

def askP (c : Ctx) (k i : Nat) (l r : PSt) (p : Nat × Nat) : OracleComp HashSpec PEnt := do
  let a ← hQuery (c.ask k i 0 (l.at' p.1) (r.at' p.2))
  let (v, mid) ← c.finish k i a
  pure ⟨v, p.1, p.2, mid⟩

def tipP (c : Ctx) (k i n : Nat) : OracleComp HashSpec PEnt := do
  let a ← hQuery (c.ask k i n (c.lv k i).1 (c.lv k i).2)
  let (v, mid) ← c.finish k i a
  pure ⟨v, 0, 0, mid⟩

def nextP (c : Ctx) : Tr → Nat → Nat → PSt → OracleComp HashSpec (Bool × PSt)
  | .tip r, k, i, .tip es =>
    if es.length < r then do
      let e ← tipP c k i es.length
      pure (true, .tip (es ++ [e]))
    else pure (false, .tip es)
  | .join b n tl tr, k, i, .join es l r s q =>
    if es.length < n then do
      let (ok, h) ← fillP b (nextP c tl (k - 1) (2 * i)) (nextP c tr (k - 1) (2 * i + 1)) (tl.cap + tr.cap) ⟨l, r, s, q⟩
      match ok, h.q with
      | true, p :: q' => do
          let e ← askP c k i h.l h.r p
          pure (true, .join (es ++ [e]) h.l h.r h.s q')
      | _, _ => pure (false, .join es h.l h.r h.s h.q)
    else pure (false, .join es l r s q)
  | _, _, _, st => pure (false, st)


def tipsP (c : Ctx) (k i : Nat) : Nat → List PEnt → OracleComp HashSpec (List PEnt)
  | 0, es => pure es
  | m + 1, es => do
      let e ← tipP c k i es.length
      tipsP c k i m (es ++ [e])

def moreP (c : Ctx) (b n k i : Nat) (l r : PSt) (X Y : List PEnt) : Nat → List PEnt → Nat → List (Nat × Nat) → OracleComp HashSpec (List PEnt)
  | 0, es, _, _ => pure es
  | fuel + 1, es, s, q =>
    if n ≤ es.length then pure es
    else match q with
      | p :: q' => do
          let e ← askP c k i l r p
          moreP c b n k i l r X Y fuel (es ++ [e]) s q'
      | [] => if s < X.length + Y.length then moreP c b n k i l r X Y fuel es (s + 1) (newP b X Y s) else pure es

def pairsP (b : Nat) (l r : PSt) (L R : List Nat) : List (Nat × Nat) :=
  L.flatMap fun x => (R.filter fun y => agree b (l.at' x) (r.at' y)).map fun y => (x, y)

def useP (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt) : List (Nat × Nat) → List PEnt → List Nat → OracleComp HashSpec (List PEnt × List Nat)
  | [], es, out => pure (es, out)
  | p :: ps, es, out =>
    match F.findIdx? fun e => e.li == p.1 && e.ri == p.2 with
    | some j => useP c k i l r F ps es (out ++ [j])
    | none => do
        let e ← askP c k i l r p
        useP c k i l r F ps (es ++ [e]) (out ++ [es.length])

def loneP (es : List PEnt) (out : List Nat) : List Nat := out.filter fun j => (es.map PEnt.v).count (es.getD j default).v == 1

def batchP (c : Ctx) : Tr → Nat → Nat → PSt → OracleComp HashSpec (PSt × Nat × List Nat)
  | .tip r, k, i, .tip es => do
      let es ← tipsP c k i (r - es.length) es
      pure (.tip es, es.length, loneP es (List.range es.length))
  | .join b n tl tr, k, i, .join es l r s q => do
      let (l, nl, ul) ← batchP c tl (k - 1) (2 * i) l
      let (r, nr, ur) ← batchP c tr (k - 1) (2 * i + 1) r
      let F ← moreP c b n k i l r (l.es.take nl) (r.es.take nr) (n + nl + nr) es s q
      let (es, out) ← useP c k i l r F ((pairsP b l r ul ur).take n) F []
      pure (.join es l r s q, F.length, loneP es out)
  | _, _, _, st => pure (st, 0, [])

def searchP (c : Ctx) : Tr → Nat → OracleComp HashSpec (Option (VT × VT))
  | .tip _, _ => pure none
  | .join b _ tl tr, k => do
      let (_, h) ← fillP b (nextP c tl (k - 1) 0) (nextP c tr (k - 1) 1) (tl.cap + tr.cap) ⟨PSt.init tl, PSt.init tr, 0, []⟩
      match h.q, h.l.twins || h.r.twins with
      | p :: _, false => pure (some (h.l.pick p.1, h.r.pick p.2))
      | _, _ => do
          let (l, _, ul) ← batchP c tl (k - 1) 0 h.l
          let (r, _, ur) ← batchP c tr (k - 1) 1 h.r
          pure ((pairsP b l r ul ur).head?.map fun p => (l.pick p.1, r.pick p.2))

end ShrincsGolfCandidate.S2769

end E1SearchP

section E1SearchUP


namespace ShrincsGolfCandidate.S2769

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)

def offP (c : Ctx) (A : Judge) (k : Nat) (l r : PSt) : List (Nat × Nat) → Nat → Nat → OracleComp HashSpec (Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat))
  | [], n, j => pure (.inr (n, j))
  | p :: ps, n, j => do
    let a ← hQuery (c.ask k 0 0 (l.at' p.1) (r.at' p.2))
    if A a then pure (.inl (some (p, a))) else if A.stop j a || n == 1 then pure (.inl none) else offP c A k l r ps (n - 1) (A.left j a)

def restUP (_h : HalfP) : OracleComp HashSpec (Option ((VT × VT) × BitVec 256)) := pure none

def tryP (c : Ctx) (A : Judge) (b : Nat) (tl tr : Tr) (k : Nat) : Nat → Nat → Nat → HalfP → OracleComp HashSpec (Option ((VT × VT) × BitVec 256))
  | 0, _, _, _ => pure none
  | f + 1, n, j, h => do
    let (ok, h) ← fillP b (nextP c tl (k - 1) 0) (nextP c tr (k - 1) 1) (tl.cap + tr.cap) h
    if ok then
      match ← offP c A k h.l h.r h.q n j with
      | .inl (some (p, a)) => pure (if h.l.twins || h.r.twins then none else some ((h.l.pick p.1, h.r.pick p.2), a))
      | .inl none => pure none
      | .inr (n, j) => tryP c A b tl tr k f n j { h with q := [] }
    else restUP h

def fullUP (c : Ctx) (A : Judge) : Tr → Nat → OracleComp HashSpec (Option ((VT × VT) × BitVec 256))
  | .tip _, _ => pure none
  | .join b n tl tr, k => tryP c A b tl tr k (tl.cap + tr.cap + 1) n SKIP_K ⟨PSt.init tl, PSt.init tr, 0, []⟩

end ShrincsGolfCandidate.S2769

end E1SearchUP
