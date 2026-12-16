-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.SkelSearch
import ShrincsGolfCandidate.Match.SignerScan
import ShrincsGolfCandidate.S2795.RedFts

/-!
# The matched search with a twin rule that can be proved (`SignerSearch.lean`)

`searchM` has the type of `searchM` and the same lazy phase. The second phase (`batchM`) differs: every node first completes the list that the lazy
phase reads from (`full`), and drops a value if any input that the node has examined has the same value. So what a node examines depends only on the
hashes strictly below it, and `SearchAll.full_fail` applies. Answers are reused; a node examines at most `2 n` inputs, so `Tr.hard` stays.

`E` (complete lists), `UV` (usable values), `Lz`, `Lx` (examined inputs after the lazy and after the second phase) say what the program computes
for a fixed hash.
-/

namespace ShrincsGolfCandidate.S2769.Signer

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_pure asked_hQuery)
open ShrincsGolfCandidate.Match (disc newp tauH prs lon)

/-! ### Model for a fixed hash -/

section
variable (h : Hash) (c : Ctx)

/-- Batch recovery is used only with direct Merkle reduction. -/
def Plain : Prop := ∀ k i a, c.finish k i a = pure (merkleNodeOf a, 0)

/-- Include the saved opening in the witness, projecting to the endpoint for matching. -/
def finishAt (k i : Nat) (q : Query) : Node × Node := evalWithAnswerFn h (c.finish k i (h q))
def tipOut (k i n : Nat) := finishAt h c k i (c.ask k i n (c.lv k i).1 (c.lv k i).2)
def joinOut (k i : Nat) (p : Node × Node) := finishAt h c k i (c.ask k i 0 p.1 p.2)
def tv (k i n : Nat) : Node := (tipOut h c k i n).1
def jv (k i : Nat) (p : Node × Node) : Node := (joinOut h c k i p).1

theorem finish_plain (hc : Plain c) (k i : Nat) (q : Query) :
    finishAt h c k i q = (merkleNodeOf (h q), 0) := by
  rw [finishAt, hc, evalWithAnswerFn_pure]

/-- Complete list of values of a node. -/
def E : Tr → Nat → Nat → List Node
  | .tip r, k, i => (List.range r).map (tv h c k i)
  | .join b n l r, k, i => (dl b n (E l (k - 1) (2 * i)) (E r (k - 1) (2 * i + 1))).map (jv h c k i)

/-- All pairs of the children, and the half-steps until `m` pairs are found. -/
def D (b : Nat) (l r : Tr) (k i : Nat) : List (Node × Node) :=
  disc (agree b) (E h c l (k - 1) (2 * i)) (E h c r (k - 1) (2 * i + 1)) ((E h c l (k - 1) (2 * i)).length + (E h c r (k - 1) (2 * i + 1)).length)
def ta (b : Nat) (l r : Tr) (k i m : Nat) : Nat := tauH (agree b) (E h c l (k - 1) (2 * i)) (E h c r (k - 1) (2 * i + 1)) m

/-- Usable values of a node in the second phase. -/
def UV : Tr → Nat → Nat → List Node
  | .tip r, k, i => lon (E h c (.tip r) k i) (E h c (.tip r) k i)
  | .join b n l r, k, i =>
    let C := (prs (agree b) (UV l (k - 1) (2 * i)) (UV r (k - 1) (2 * i + 1))).take n
    lon ((((D h c b l r k i).take n ++ C).dedup).map (jv h c k i)) (C.map (jv h c k i))

/-- Examined inputs, node by node. -/
inductive Lt
  | tip (l : List Nat)
  | join (J : List (Node × Node)) (a b : Lt)

/-- The calls of examined inputs. -/
def Lt.qs : Lt → Nat → Nat → List Query
  | .tip l, k, i => l.map fun n => c.ask k i n (c.lv k i).1 (c.lv k i).2
  | .join J a b, k, i => J.map (fun p => c.ask k i 0 p.1 p.2) ++ (a.qs (k - 1) (2 * i) ++ b.qs (k - 1) (2 * i + 1))

/-- Actual queries at a lazy entry, counting every guard step including repeats. -/
def entryLog (k i : Nat) (q : Query) : List Query := [q] ++ asked h (c.finish k i (h q))

def Lt.log : Lt → Nat → Nat → List Query
  | .tip l, k, i => l.flatMap fun n => entryLog h c k i (c.ask k i n (c.lv k i).1 (c.lv k i).2)
  | .join J a b, k, i => (J.flatMap fun p => entryLog h c k i (c.ask k i 0 p.1 p.2)) ++
      (a.log (k - 1) (2 * i) ++ b.log (k - 1) (2 * i + 1))

theorem Lt.log_plain (hc : Plain c) : ∀ (L : Lt) (k i : Nat), L.log h c k i = L.qs c k i
  | .tip _, _, _ => by simp only [log, qs, entryLog, hc _ _ _, asked_pure, List.append_nil, List.map_eq_flatMap]
  | .join _ a b, _, _ => by
    simp only [log, qs, entryLog, hc _ _ _, asked_pure, List.append_nil, List.map_eq_flatMap, log_plain hc a, log_plain hc b]

/-- Examined inputs of a state. -/
def lt : St → Lt
  | .tip seen => .tip (List.range seen.length)
  | .join seen l r _ _ _ => .join (seen.map Prod.fst) (lt l) (lt r)

/-- Examined inputs when the lazy phase has read `m` entries of the node. -/
def Lz : Tr → Nat → Nat → Nat → Lt
  | .tip _, _, _, m => .tip (List.range m)
  | .join b _ l r, k, i, m => .join ((D h c b l r k i).take m) (Lz l (k - 1) (2 * i) ((ta h c b l r k i m + 1) / 2))
      (Lz r (k - 1) (2 * i + 1) (ta h c b l r k i m / 2))

/-- Examined inputs after the second phase. -/
def Lx : Tr → Nat → Nat → Lt
  | .tip r, _, _ => .tip (List.range r)
  | .join b n l r, k, i => .join ((D h c b l r k i).take n ++ (prs (agree b) (UV h c l (k - 1) (2 * i)) (UV h c r (k - 1) (2 * i + 1))).take n).dedup
      (Lx l (k - 1) (2 * i)) (Lx r (k - 1) (2 * i + 1))

/-- A chosen node made of examined inputs; no other examined input of the same node has the same value. -/
def Alone : Tr → Nat → Nat → Lt → VT → Prop
  | .tip r, k, i, .tip l, .low v n mid => n < r ∧ (v, mid) = tipOut h c k i n ∧ n ∈ l ∧ ∀ n' ∈ l, tv h c k i n' = v → n' = n
  | .join b _ tl tr, k, i, .join J x y, .up v a a' mid => agree b a.val a'.val = true ∧ (v, mid) = joinOut h c k i (a.val, a'.val) ∧ (a.val, a'.val) ∈ J ∧
      (∀ p ∈ J, jv h c k i p = v → p = (a.val, a'.val)) ∧ Alone tl (k - 1) (2 * i) x a ∧ Alone tr (k - 1) (2 * i + 1) y a'
  | _, _, _, _, _ => False

theorem Alone.good : ∀ {t : Tr} {k i : Nat} {L : Lt} {v : VT}, Alone h c t k i L v → v.Good h c t k i
  | .tip _, _, _, .tip _, .low _ _ _, e => ⟨e.1, e.2.1⟩
  | .join .., _, _, .join .., .up .., e => ⟨e.1, e.2.1, e.2.2.2.2.1.good, e.2.2.2.2.2.good⟩
  | .tip _, _, _, .tip _, .up .., e => e.elim
  | .tip _, _, _, .join .., _, e => by cases ‹VT› <;> exact e.elim
  | .join .., _, _, .tip _, _, e => by cases ‹VT› <;> exact e.elim
  | .join .., _, _, .join .., .low .., e => e.elim

/-- Number of calls. -/
def Lt.sz : Lt → Nat
  | .tip l => l.length
  | .join J a b => J.length + (a.sz + b.sz)
theorem Lt.length_qs : ∀ (L : Lt) (k i : Nat), (L.qs c k i).length = L.sz
  | .tip _, _, _ => List.length_map _
  | .join J a b, k, i => by simp only [qs, sz, List.length_append, List.length_map, length_qs a, length_qs b]

end
end ShrincsGolfCandidate.S2769.Signer
