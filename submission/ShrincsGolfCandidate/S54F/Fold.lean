-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.SkelParams
import ShrincsGolfCandidate.S2795.Scheme

/-! Three absorbing tiers. Chain indices are in topological order.
Digits count steps from the top, wire addresses count from the bottom. -/
namespace ShrincsGolfCandidate.S54F

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery compBlocks compBlocks_bind compBlocks_pure compBlocks_hQuery)

open ShrincsGolfCandidate.S2769.Scheme.Fold (wireFold wireFoldLeaf)

structure Row where
  layer : Fin 4
  cuts : Nat
  target : Nat

def built (l : Fin 4) : Row := ⟨l, 0, [440,399,440,399].getD l 0⟩
def package91 (l : Fin 4) : Row :=
  ⟨l, [1,2,1,0].getD l 0, [443,398,443,398].getD l 0⟩

structure Address where
  tree : Fin (2^64)
  leaf : Fin 4096

abbrev Digits := Nat → Nat
abbrev Sends := Nat → Node
abbrev Table := Nat → Nat → Node

namespace Row
variable (r : Row)
def plain := htL r.layer - 9
def size := r.plain + 9
def m := (r.plain + 1) / 2
def width (c : Nat) := htW r.layer - if c < r.cuts then 1 else 0
def top (c : Nat) := r.width c - 1
def tier (c : Nat) :=
  if c < r.plain then 0 else if c < r.plain + 4 then 1 else if c < r.plain + 6 then 2 else 3

theorem shape : (r.plain = 12 ∧ r.m = 6 ∨ r.plain = 13 ∧ r.m = 7) ∧
    r.size = htL r.layer ∧ (htW r.layer = 54 ∨ htW r.layer = 43) ∧ mNonce r.layer ≤ 128 := by
  rcases r with ⟨l, _, _⟩
  fin_cases l <;> simp [size, plain, m, htL, htW, mNonce]

def offset (i : Nat) : Nat :=
  (if r.m = 6 then [0,2,3,5,1,4,0,2,4] else [0,2,4,5,1,3,0,3,6]).getD i 0

/-- Pair index at depth j from the top. The two R pairs are swapped on v and b. -/
def schedule (c j : Nat) : Nat :=
  let i := c - r.plain
  let delay := if i < 4 then 0 else if i < 6 then 2 else 3
  if j < delay then
    if delay = 3 ∧ j = 0 then r.m + 2
    else r.m + ((j - (delay - 2) + (if i = 5 ∨ i = 7 then 1 else 0)) % 2)
  else (r.offset i + (j - delay)) % r.m

def ix (c st : Nat) := r.schedule c (r.top c - 1 - st)
def left (p : Nat) := if p < r.m then 2*p else r.plain + 2*(p-r.m)
def pad (p : Nat) : Prop := p < r.m ∧ r.plain ≤ 2*p+1
instance (p : Nat) : Decidable (r.pad p) := by unfold pad; infer_instance

def endAt (v : Table) (c : Nat) := v c (r.top c)
def pair (v : Table) (p : Nat) : Node × Node :=
  (r.endAt v (r.left p), if r.pad p then 0 else r.endAt v (r.left p + 1))
def roots (v : Table) : List Node :=
  [r.endAt v (r.plain+6), r.endAt v (r.plain+7), r.endAt v (r.plain+8)]

theorem earlier {c : Nat} (hc : r.plain ≤ c) (j : Nat) :
    let p := r.schedule c j
    p < r.m + 3 ∧ r.left p < c ∧ (¬ r.pad p → r.left p + 1 < c) := by
  have hs := r.shape.1
  have hd : (if c - r.plain < 4 then 0 else if c - r.plain < 6 then 2 else 3) = 0 ∨
      r.plain+4 ≤ c := by split_ifs <;> omega
  have hu : (if c - r.plain < 4 then 0 else if c - r.plain < 6 then 2 else 3) = 3 →
      r.plain+6 ≤ c := by split_ifs <;> simp; omega
  simp only [schedule]
  generalize (if c - r.plain < 4 then 0 else if c - r.plain < 6 then 2 else 3) = k at *
  split
  · split
    · unfold left pad; split_ifs <;> omega
    · unfold left pad; split_ifs <;> omega
  · have h := Nat.mod_lt (r.offset (c - r.plain) + (j - k)) (show 0 < r.m by omega)
    unfold left pad
    rw [if_pos h]
    omega

/-- The first prefix length hitting p, or the digit radix if no prefix hits. -/
def first (c p : Nat) : Nat → Nat → Nat
  | 0, j => j+1
  | n+1, j => if r.schedule c j = p then j+1 else first c p n (j+1)

def cap (c p : Nat) := if c < r.plain then r.width c else r.first c p (r.top c) 0
def Covers (d : Digits) : Prop := ∀ p < r.m+3, ∃ c < r.size, r.cap c p ≤ d c
def Valid (d : Digits) : Prop := (∀ c < r.size, d c < r.width c) ∧
    ∑ c ∈ Finset.range r.size, d c = r.target
def Admissible (d : Digits) : Prop := r.Valid d ∧ r.Covers d
instance (d : Digits) : Decidable (r.Admissible d) := by
  unfold Admissible Valid Covers; infer_instance

def start (d : Digits) (c : Nat) := r.top c - d c
def reveal (v : Table) (d : Digits) : Sends := fun c => v c (r.start d c)

variable (a : Address)
def query (v : Table) (c st : Nat) (x : Node) : Query :=
  if c < r.plain then wireF r.layer a.tree a.leaf c st x
  else wireFold r.layer a.tree a.leaf c st x (r.pair v (r.ix c st))

def finish (nonce : Nat) (v : Table) : Query :=
  wireFoldLeaf r.layer a.tree a.leaf nonce (r.roots v)

/-- Retain all visited states, including the zero-step opening. -/
def walkM (v : Table) (c : Nat) : Nat → Nat → Node → OracleComp HashSpec (Nat → Node)
  | 0, _, x => pure (fun _ => x)
  | n+1, st, x => do
    let ans ← hQuery (r.query a v c st x)
    let rest ← walkM v c n (st+1) (chainNodeOf ans)
    pure (fun i => if i = st then x else rest i)

/-- Bottom-up table. Full walks for generation, suffixes for verification. -/
def runM (d : Digits) (x : Sends) : Nat → OracleComp HashSpec Table
  | 0 => pure (fun _ _ => 0)
  | c+1 => do
    let v ← runM d x c
    let t ← r.walkM a v c (d c) (r.start d c) (x c)
    pure (Function.update v c t)

def leafM (nonce : Nat) (v : Table) : OracleComp HashSpec Node := do
  let ans ← hQuery (r.finish a nonce v)
  pure (leafNodeOf r.layer ans)

def generateM (nonce : Nat) (seed : Sends) : OracleComp HashSpec (Node × Table) := do
  let v ← r.runM a r.top seed r.size
  let z ← r.leafM a nonce v
  pure (z,v)

def keygenM (nonce : Nat) (seed : Sends) : OracleComp HashSpec Node := do
  let g ← r.generateM a nonce seed
  pure g.1

/-- At the stand-alone boundary enforce the nonce range normally guaranteed by the codec. -/
def signM (nonce : Nat) (seed : Sends) (d : Digits) : OracleComp HashSpec (Option (Node × Sends)) :=
  if nonce < mNonce r.layer ∧ r.Admissible d then do
    let g ← r.generateM a nonce seed
    pure (some (g.1, r.reveal g.2 d))
  else pure none

def foldM (nonce : Nat) (d : Digits) (x : Sends) : OracleComp HashSpec Node := do
  let v ← r.runM a d x r.size
  r.leafM a nonce v

def verifyM (nonce : Nat) (d : Digits) (x : Sends) : OracleComp HashSpec (Option Node) :=
  if nonce < mNonce r.layer ∧ r.Admissible d then do
    let z ← r.foldM a nonce d x
    pure (some z)
  else pure none

end Row
end ShrincsGolfCandidate.S54F
