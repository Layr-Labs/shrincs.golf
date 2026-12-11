import ShrincsGolfCandidate.Match.SearchP

/-!
# The search of trees 0 to 2 as the program runs it (`SearchUP.lean`)

`fullUP` makes the calls of `ms_search` with `match_u.s` in the same order. Definitions only. Differences from `fullU` (`SkelSearch.lean`):

* the first phase goes on after a twin. All lists are checked when a pair is accepted or a list is full; a twin then fails the search;
* the second phase skips old pairs by index (`newI`), not by value;
* it returns the accepted pair **with the answer** of its message call, so nobody asks that call again (`Bud.askU` asks it again).

To prove, for every hash: same result as `Bud.askU fullU`; every input of `fullU` is asked; at most `mTop + Tr.hard` calls; as many calls as `fullU` if no node has a twin.
-/

namespace ShrincsGolfCandidate.S2769

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)

/-- Offer the pairs of a list [`u_offer`]; `n` offers left (at least 1), `j` refused words left. `inl (some _)`: accepted; `inl none`: failed; `inr (n, j)`: go on. -/
def offP (c : Ctx) (A : Judge) (k : Nat) (l r : PSt) : List (Nat × Nat) → Nat → Nat → OracleComp HashSpec (Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat))
  | [], n, j => pure (.inr (n, j))
  | p :: ps, n, j => do
    let a ← hQuery (c.ask k 0 0 (l.at' p.1) (r.at' p.2))
    if A a then pure (.inl (some (p, a))) else if A.stop j a || n == 1 then pure (.inl none) else offP c A k l r ps (n - 1) (A.left j a)

/-- The first phase has not offered the pair [`u2_y`]. `s`: half-steps of the root. -/
def newI (s : Nat) (p : Nat × Nat) : Bool := !(decide (p.1 < (s + 1) / 2) && decide (p.2 < s / 2))

/-- A list is full [`u_stop`, `u_clean`, `u2_root`]: nothing if there is a twin, else the second phase. -/
def restUP (c : Ctx) (A : Judge) (b : Nat) (tl tr : Tr) (k n j : Nat) (h : HalfP) : OracleComp HashSpec (Option ((VT × VT) × BitVec 256)) :=
  if h.l.twins || h.r.twins then pure none else do
    let (l, _, ul) ← batchP c tl (k - 1) 0 h.l
    let (r, _, ur) ← batchP c tr (k - 1) 1 h.r
    match ← offP c A k l r ((pairsP b l r ul ur).filter (newI h.s)) n j with
    | .inl (some (p, a)) => pure (some ((l.pick p.1, r.pick p.2), a))
    | _ => pure none

/-- First phase [`u1_offers`]: one round per read that finds partners. -/
def tryP (c : Ctx) (A : Judge) (b : Nat) (tl tr : Tr) (k : Nat) : Nat → Nat → Nat → HalfP → OracleComp HashSpec (Option ((VT × VT) × BitVec 256))
  | 0, _, _, _ => pure none
  | f + 1, n, j, h => do
    let (ok, h) ← fillP b (nextP c tl (k - 1) 0) (nextP c tr (k - 1) 1) (tl.cap + tr.cap) h
    if ok then
      match ← offP c A k h.l h.r h.q n j with
      | .inl (some (p, a)) => pure (if h.l.twins || h.r.twins then none else some ((h.l.pick p.1, h.r.pick p.2), a))
      | .inl none => pure none
      | .inr (n, j) => tryP c A b tl tr k f n j { h with q := [] }
    else restUP c A b tl tr k n j h

/-- **`ms_search` for trees 0 to 2.** -/
def fullUP (c : Ctx) (A : Judge) : Tr → Nat → OracleComp HashSpec (Option ((VT × VT) × BitVec 256))
  | .tip _, _ => pure none
  | .join b n tl tr, k => tryP c A b tl tr k (tl.cap + tr.cap + 1) n SKIP_K ⟨PSt.init tl, PSt.init tr, 0, []⟩

end ShrincsGolfCandidate.S2769
