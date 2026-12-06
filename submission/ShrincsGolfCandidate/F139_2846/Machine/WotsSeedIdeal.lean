import ShrincsGolfCandidate.F139_2846.Machine.Base

namespace ShrincsGolfCandidate.F139_2846.Machine.WotsSeedIdeal

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Base

private theorem eval_query (h : Hash) (q : Query) : evalWithAnswerFn h (qQuery q) = h q := rfl

def pairs (seed : Node) (l : Fin 4) (lf : Nat) (tree : BitVec 64) :
    (n : Nat) → Nat → OracleComp HashSpec (Fin n → BitVec 256)
  | 0, _ => pure Fin.elim0
  | n + 1, start => do
    let a ← qQuery (reqPrfWotsPair l.val lf start tree seed)
    let rest ← pairs seed l lf tree n (start + 1)
    return Fin.cons a rest

theorem eval_pairs (h : Hash) (seed : Node) (l : Fin 4) (lf : Nat) (tree : BitVec 64)
    (n start : Nat) (i : Fin n) :
    evalWithAnswerFn h (pairs seed l lf tree n start) i =
      h (reqPrfWotsPair l.val lf (start + i.val) tree seed) := by
  induction n generalizing start with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [pairs, evalWithAnswerFn_bind, eval_query]
    · simp only [pairs, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Fin.cons_succ, ih, Fin.val_succ]
      rw [show start + 1 + j.val = start + (j.val + 1) by omega]

private theorem pairs_cost (h : Hash) (seed : Node) (l : Fin 4) (lf : Nat) (tree : BitVec 64)
    (n start : Nat) :
    qBlocks h (pairs seed l lf tree n start) = n ∧ Spec.hashCalls h (pairs seed l lf tree n start) = n := by
  induction n generalizing start with
  | zero => simp [pairs]
  | succ n ih =>
    simp [pairs, qBlocks_bind, Base.hashCalls_bind, ih, reqPrfWotsPair, qBlock1, Query.blocks, Nat.add_comm]

/-- Seed all WOTS chains for a leaf. The pair answers and the shared
    extension answer are sampled before any chain begins. -/
def seeds (seed : Node) (l : Fin 4) (lf : Nat) (tree : BitVec 64) :
    OracleComp HashSpec (Fin (htL l) → NodeC) := do
  let pair ← pairs seed l lf tree ((htL l + 1) / 2) 0
  let ext ← qQuery (reqPrfWotsExt l.val lf tree seed)
  return fun c => seedNodeCFromPairExt (pair ⟨c.val / 2, by have := c.isLt; omega⟩) ext c.val

theorem eval_seeds (h : Hash) (seed : Node) (l : Fin 4) (lf : Nat) (tree : BitVec 64)
    (i : Fin (htL l)) :
    evalWithAnswerFn h (seeds seed l lf tree) i = wotsSeedF h seed l tree lf i.val := by
  simp only [seeds, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_query, eval_pairs,
    Nat.zero_add, wotsSeedF]
  rw [Nat.zero_add]

theorem seeds_cost (h : Hash) (seed : Node) (l : Fin 4) (lf : Nat) (tree : BitVec 64) :
    qBlocks h (seeds seed l lf tree) = (htL l + 1) / 2 + 1 ∧
      Spec.hashCalls h (seeds seed l lf tree) = (htL l + 1) / 2 + 1 := by
  simp [seeds, qBlocks_bind, Base.hashCalls_bind, pairs_cost, reqPrfWotsExt, qBlock1, Query.blocks]

private theorem pairs_bounded (seed : Node) (l : Fin 4) (lf : Nat) (tree : BitVec 64)
    (n start : Nat) : AllQueriesBounded (pairs seed l lf tree n start) := by
  induction n generalizing start with
  | zero => trivial
  | succ n ih =>
    exact allQueriesBounded_bind ⟨show (0 : Nat) < 6 from by decide, fun _ => trivial⟩ fun _ =>
      allQueriesBounded_bind (ih _) fun _ => trivial

theorem seeds_bounded (seed : Node) (l : Fin 4) (lf : Nat) (tree : BitVec 64) :
    AllQueriesBounded (seeds seed l lf tree) :=
  allQueriesBounded_bind (pairs_bounded seed l lf tree _ _) fun _ =>
    allQueriesBounded_bind ⟨show (0 : Nat) < 6 from by decide, fun _ => trivial⟩ fun _ => trivial

end ShrincsGolfCandidate.F139_2846.Machine.WotsSeedIdeal
