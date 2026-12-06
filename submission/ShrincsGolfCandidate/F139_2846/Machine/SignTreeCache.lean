import ShrincsGolfCandidate.F139_2846.Machine.SignTreeIdeal

namespace ShrincsGolfCandidate.F139_2846.Machine.SignTreeCache

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.SignTreeIdeal

structure Tree where
  root : NodeM
  node : Nat → Nat → NodeM

/-- Cache the nodes written by the depth-first up-front XMSS routine.
    Lookup takes the height and the index within that row of the subtree. -/
def build (seed : Node) (l : Fin 4) (tree : BitVec 64) : Nat → Nat → OracleComp HashSpec Tree
  | 0, p => do
    let x ← WotsSignIdeal.leaf seed l p tree
    return ⟨x, fun _ _ => x⟩
  | k + 1, p => do
    let a ← build seed l tree k (2 * p)
    let b ← build seed l tree k (2 * p + 1)
    let x ← qQuery (reqXmssNode l.val (k + 1) p tree a.root b.root)
    let root := loNodeM x
    return ⟨root, fun d j =>
      if d = k + 1 then root
      else if j < 2 ^ (k - d) then a.node d j else b.node d (j - 2 ^ (k - d))⟩

private theorem eval_query (h : Hash) (q : Query) : evalWithAnswerFn h (qQuery q) = h q := rfl

section
attribute [local irreducible] reqXmssNode WotsSignIdeal.leaf

theorem eval_root (h : Hash) (seed : Node) (l : Fin 4) (tree : BitVec 64) (k p : Nat) :
    (evalWithAnswerFn h (build seed l tree k p)).root = xmssNodeMF h seed l tree k p := by
  induction k generalizing p with
  | zero => simp only [build, xmssNodeMF, evalWithAnswerFn_bind, evalWithAnswerFn_pure, WotsSignIdeal.eval_leaf]
  | succ k ih =>
    simp only [build, xmssNodeMF, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_query, ih]

theorem eval_node (h : Hash) (seed : Node) (l : Fin 4) (tree : BitVec 64) (k p d j : Nat)
    (hd : d ≤ k) (hj : j < 2 ^ (k - d)) :
    (evalWithAnswerFn h (build seed l tree k p)).node d j =
      xmssNodeMF h seed l tree d (p * 2 ^ (k - d) + j) := by
  induction k generalizing p j with
  | zero =>
    have hdz : d = 0 := by omega
    subst d
    have hjz : j = 0 := by simpa using hj
    subst j
    simp only [build, xmssNodeMF, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
      WotsSignIdeal.eval_leaf, Nat.sub_zero, pow_zero, Nat.mul_one, Nat.add_zero]
  | succ k ih =>
    simp only [build, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_query]
    by_cases he : d = k + 1
    · have hje : j = 0 := by
        simpa [he] using hj
      subst j
      simp only [he, if_true, Nat.sub_self, pow_zero, Nat.mul_one, Nat.add_zero, xmssNodeMF]
      exact congrArg₂ (fun a b => loNodeM (h (reqXmssNode l.val (k + 1) p tree a b)))
        (eval_root h seed l tree k (2 * p)) (eval_root h seed l tree k (2 * p + 1))
    · have hdk : d ≤ k := by omega
      have hp : 2 ^ (k + 1 - d) = 2 ^ (k - d) * 2 := by
        rw [show k + 1 - d = (k - d) + 1 by omega, pow_succ]
      simp only [if_neg he, hp]
      split
      · rename_i hleft
        rw [ih (2 * p) j hdk hleft]
        congr 1
        ring
      · rename_i hn
        rw [ih (2 * p + 1) (j - 2 ^ (k - d)) hdk (by rw [hp] at hj; omega)]
        congr 1
        rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_gt hn)]
        ring

end

/-- The up-front cache supplies both targets and the later top-layer path
    at the same compression and call counts as the key generation tree. -/
theorem build_cost (h : Hash) (seed : Node) (l : Fin 4) (tree : BitVec 64) (k p : Nat) :
    qBlocks h (build seed l tree k p) + 1 = 2 ^ k * (leafBlocks l + 1) ∧
      Spec.hashCalls h (build seed l tree k p) + 1 = 2 ^ k * (leafCalls l + 1) := by
  induction k generalizing p with
  | zero =>
    simp only [build, qBlocks_bind, Base.hashCalls_bind, qBlocks_pure, Base.hashCalls_pure,
      WotsSignIdeal.leaf_cost, Nat.add_zero, pow_zero, Nat.one_mul, and_self]
  | succ k ih =>
    simp only [build, qBlocks_bind, Base.hashCalls_bind, qBlocks_qQuery, Base.hashCalls_qQuery,
      show ∀ a b, (reqXmssNode l.val (k + 1) p tree a b).blocks = 1 from fun _ _ => rfl,
      qBlocks_pure, Base.hashCalls_pure, Nat.add_zero, pow_succ, Nat.mul_two, Nat.add_mul]
    have hl := ih (2 * p)
    have hr := ih (2 * p + 1)
    exact ⟨by omega, by omega⟩

theorem build_bounded (seed : Node) (l : Fin 4) (tree : BitVec 64) (k p : Nat) :
    AllQueriesBounded (build seed l tree k p) := by
  induction k generalizing p with
  | zero => exact allQueriesBounded_bind (leaf_bounded seed l p tree) fun _ => trivial
  | succ k ih =>
    refine allQueriesBounded_bind (ih _) fun _ => allQueriesBounded_bind (ih _) fun _ => ?_
    exact allQueriesBounded_bind ⟨show (0 : Nat) < 6 from by decide, fun _ => trivial⟩ fun _ => trivial

theorem top_cost (h : Hash) (seed : Node) :
    qBlocks h (build seed 3 0#64 8 0) = KEYGEN_COMPS ∧
      Spec.hashCalls h (build seed 3 0#64 8 0) = KEYGEN_CALLS := by
  have ⟨hb, hc⟩ := build_cost h seed 3 0#64 8 0
  change _ + 1 = 357888 at hb
  change _ + 1 = 356608 at hc
  change _ = 357887 ∧ _ = 356607
  omega

end ShrincsGolfCandidate.F139_2846.Machine.SignTreeCache
