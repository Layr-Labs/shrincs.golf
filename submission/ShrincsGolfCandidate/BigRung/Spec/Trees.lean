/-
SPEC-B: Merkle trees (`big/SPEC.md` 4.1, 4.2, 9.1, 10), shared by the hypertree layers and the forest.

A tree of height `h` is built as the reference builds it: the `2^h` leaves in order (each leaf a program
returning its public key and the values it records), then the levels bottom-up, each level left to right
(`levelUp`). The path of a selected leaf is read from the levels (no call). The verifier's `climb`
recomputes a root from a leaf, its position and its path, one node call per height.
-/
import ShrincsGolfCandidate.BigRung.Spec.OneTime

namespace ShrincsGolfCandidate.BigRung.Spec

open ShrincsGolf OracleComp OracleSpec

/-- One level up: node `y` of the next level from nodes `2y`, `2y+1` (first word `word y`). -/
def levelUp (word : ℕ → ℕ) (level : List (BitVec 128)) : Prog (List (BitVec 128)) :=
  (List.range (level.length / 2)).mapM fun y => do
    let a ← ask (nodeQuery (word y) (level.getD (2 * y) 0) (level.getD (2 * y + 1) 0))
    pure (T128 a)

/-- All levels from height `e` (given) to height `e + n`; `word e y` is the first word of node `y` (local
index) at height `e`. -/
def climbAll (word : ℕ → ℕ → ℕ) : (e n : ℕ) → List (BitVec 128) → Prog (List (List (BitVec 128)))
  | _, 0, level => pure [level]
  | e, n + 1, level => do
      let next ← levelUp (word (e + 1)) level
      let rest ← climbAll word (e + 1) n next
      pure (level :: rest)

/-- A tree of height `h` with leaves `leaf y` and node words `word e y`: its root, the values recorded by
leaf `sel`, and the path of leaf `sel` (`node(e, (sel / 2^e) xor 1)`, `e < h`). -/
def tree (leaf : ℕ → Prog (BitVec 128 × List (BitVec 129))) (h : ℕ) (word : ℕ → ℕ → ℕ) (sel : ℕ) :
    Prog (BitVec 128 × List (BitVec 129) × List (BitVec 128)) := do
  let leaves ← (List.range (2 ^ h)).mapM leaf
  let levels ← climbAll word 0 h (leaves.map Prod.fst)
  let path := (List.range h).map fun e => (levels.getD e []).getD ((sel / 2 ^ e) ^^^ 1) 0
  pure ((levels.getD h []).getD 0 0, (leaves.getD sel (0, [])).2, path)

/-- The verifier's climb from height `e`: `n` node calls; at height `e` the sibling is `path[e]`, on the
left iff bit `e` of the position `pos` is set; `nw e' y` is the first word of the node at height `e'` with
global index `y`. -/
def climb (nw : ℕ → ℕ → ℕ) (pos : ℕ) (path : List (BitVec 128)) :
    (e : ℕ) → (node : BitVec 128) → (n : ℕ) → Prog (BitVec 128)
  | _, node, 0 => pure node
  | e, node, n + 1 => do
      let sib := path.getD e 0
      let w0 := nw (e + 1) (pos / 2 ^ (e + 1))
      let a ← ask (if pos / 2 ^ e % 2 = 1 then nodeQuery w0 sib node else nodeQuery w0 node sib)
      climb nw pos path (e + 1) (T128 a) n

/-! ### Hypertree trees -/

/-- First word of the hypertree node of layer `i` at height `e`, global index `g`. -/
def onodeWord (i e g : ℕ) : ℕ := wordAH 4 i e g

/-- Tree `tau` of layer `i` (height `L.h`): leaves are the one-time keys `tau 2^h + y`; leaf `sel` records
its one-time signature of `digits`. As `_ots_tree`. -/
def otsTree (L : LayerP) (sk : SecretKey) (i tau sel : ℕ) (digits : Option (List ℕ)) :
    Prog (BitVec 128 × List (BitVec 129) × List (BitVec 128)) :=
  tree (fun y => otsKey L sk i (tau * 2 ^ L.h + y) (if y = sel then digits else none)) L.h
    (fun e y => onodeWord i e (tau * 2 ^ L.h / 2 ^ e + y)) sel

end ShrincsGolfCandidate.BigRung.Spec
