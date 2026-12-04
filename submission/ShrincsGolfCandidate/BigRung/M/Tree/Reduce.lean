/-
M.Tree.Reduce (KEYGEN-M). REDUCE's functional side: the levels of `Spec.climbAll` level by level
(`lev`, `up`, `upQs`) and the facts the contract uses (`levelUp_spec`, `climbAll_spec`, lengths).
-/
import ShrincsGolfCandidate.BigRung.M.Tree.OtsKeyLoop
import ShrincsGolfCandidate.BigRung.M.Tree.ReduceBlocks

namespace ShrincsGolfCandidate.BigRung.M.Tree.REDUCE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Spec

/-- The input of node `y` at height `e` from the level below. -/
def nodeQ (word : ℕ → ℕ → ℕ) (e : ℕ) (lvl : List (BitVec 128)) (y : ℕ) : Query :=
  nodeQuery (word e y) (lvl.getD (2 * y) 0) (lvl.getD (2 * y + 1) 0)

def upQs (word : ℕ → ℕ → ℕ) (e : ℕ) (lvl : List (BitVec 128)) : List Query :=
  (List.range (lvl.length / 2)).map (nodeQ word e lvl)

def up (H : Hash) (word : ℕ → ℕ → ℕ) (e : ℕ) (lvl : List (BitVec 128)) : List (BitVec 128) :=
  (List.range (lvl.length / 2)).map fun y => T128 (H (nodeQ word e lvl y))

/-- Level `k` of the tree over the leaves `L`. -/
def lev (H : Hash) (word : ℕ → ℕ → ℕ) (L : List (BitVec 128)) : ℕ → List (BitVec 128)
  | 0 => L
  | k + 1 => up H word (k + 1) (lev H word L k)

theorem levelUp_spec (H : Hash) (word : ℕ → ℕ → ℕ) (e : ℕ) (lvl : List (BitVec 128)) :
    qtrace H (levelUp (word e) lvl) = upQs word e lvl ∧ eval H (levelUp (word e) lvl) = up H word e lvl := by
  unfold levelUp upQs up
  simp only [qtrace_mapM, eval_mapM, qtrace_bind, eval_bind, qtrace_ask, eval_ask, qtrace_pure, eval_pure,
    List.append_nil]
  refine ⟨?_, rfl⟩
  induction (List.range (lvl.length / 2)) with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.flatten_cons, ih]; rfl

theorem climbAll_spec (H : Hash) (word : ℕ → ℕ → ℕ) (L : List (BitVec 128)) : ∀ n k,
    qtrace H (climbAll word k n (lev H word L k)) =
        (List.range n).flatMap (fun j => upQs word (k + j + 1) (lev H word L (k + j))) ∧
      eval H (climbAll word k n (lev H word L k)) = (List.range (n + 1)).map (fun j => lev H word L (k + j)) := by
  intro n
  induction n with
  | zero => intro k; simp [climbAll]
  | succ n ih =>
    intro k
    have h1 := levelUp_spec H word (k + 1) (lev H word L k)
    have h2 := ih (k + 1)
    have hl : up H word (k + 1) (lev H word L k) = lev H word L (k + 1) := rfl
    simp only [climbAll, qtrace_bind, eval_bind, qtrace_pure, eval_pure, h1.1, h1.2, hl, h2.1, h2.2,
      List.append_nil]
    constructor
    · rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp only [Nat.add_zero]
      congr 1
      exact List.flatMap_congr (fun j _ => by rw [show k + 1 + j + 1 = k + (j + 1) + 1 by ring,
        show k + 1 + j = k + (j + 1) by ring])
    · rw [List.range_succ_eq_map (n := n + 1), List.map_cons, List.map_map]
      simp only [Nat.add_zero]
      congr 1
      exact List.map_congr_left (fun j _ => by simp [Function.comp, show k + 1 + j = k + (j + 1) by ring])

theorem up_length (H : Hash) (word : ℕ → ℕ → ℕ) (e : ℕ) (lvl : List (BitVec 128)) :
    (up H word e lvl).length = lvl.length / 2 := by simp [up]

theorem lev_length (H : Hash) (word : ℕ → ℕ → ℕ) (L : List (BitVec 128)) (h : ℕ) (hL : L.length = 2 ^ h) :
    ∀ k, k ≤ h → (lev H word L k).length = 2 ^ (h - k) := by
  intro k
  induction k with
  | zero => intro _; simpa [lev] using hL
  | succ k ih =>
    intro hk
    rw [lev, up_length, ih (by omega), show h - k = (h - (k + 1)) + 1 by omega, pow_succ]; simp

end ShrincsGolfCandidate.BigRung.M.Tree.REDUCE
