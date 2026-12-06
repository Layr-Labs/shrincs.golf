import ShrincsGolfCandidate.F139_2846.Machine.VerifyBgsRound

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsSchedule

open ShrincsGolf OracleComp BigOperators
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Base

/-- Fill a row in increasing address order. Its elements can be read after
    the hashes for the complete row have run. -/
def row {α : Type} (f : Nat → OracleComp HashSpec α) :
    (n : Nat) → Nat → OracleComp HashSpec (Fin n → α)
  | 0, _ => pure Fin.elim0
  | n + 1, start => do
    let x ← f start
    let xs ← row f n (start + 1)
    return Fin.cons x xs

theorem eval_row {α : Type} (h : Hash) (f : Nat → OracleComp HashSpec α) (n i : Nat) (k : Fin n) :
    evalWithAnswerFn h (row f n i) k = evalWithAnswerFn h (f (i + k.val)) := by
  induction n generalizing i with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) k
    · simp [row, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    · simp only [row, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Fin.cons_succ, ih, Fin.val_succ]
      rw [show i + 1 + k.val = i + (k.val + 1) by omega]

theorem row_cost {α : Type} (h : Hash) (f : Nat → OracleComp HashSpec α) (n i cost : Nat)
    (hf : ∀ j, i ≤ j → j < i + n → qBlocks h (f j) = cost ∧ Spec.hashCalls h (f j) = cost) :
    qBlocks h (row f n i) = n * cost ∧ Spec.hashCalls h (row f n i) = n * cost := by
  induction n generalizing i with
  | zero => simp [row]
  | succ n ih =>
    have hfirst := hf i le_rfl (by omega)
    have htail := ih (i + 1) (fun j hj hjn => hf j (by omega) (by omega))
    simp [row, qBlocks_bind, Base.hashCalls_bind, hfirst, htail, Nat.succ_mul, Nat.add_comm]

theorem row_bounded {α : Type} (f : Nat → OracleComp HashSpec α) (n i : Nat)
    (hf : ∀ j, i ≤ j → j < i + n → AllQueriesBounded (f j)) :
    AllQueriesBounded (row f n i) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    exact allQueriesBounded_bind (hf i le_rfl (by omega)) fun _ =>
      allQueriesBounded_bind (ih (i + 1) (fun j hj hjn => hf j (by omega) (by omega))) fun _ => trivial

/-- Retain a selected prefix, then continue the same addressed chain to its
    endpoint. A full-only chain is the special case `stop = cap`. -/
def walk (req : Nat → NodeC → Query) (node : NodeC) (cap stop : Nat) :
    OracleComp HashSpec (NodeC × NodeC) := do
  let mid ← VerifyBgsRound.chain req 0 node stop
  let endNode ← VerifyBgsRound.chain req stop mid (cap - stop)
  return (mid, endNode)

theorem walk_cost (h : Hash) (req : Nat → NodeC → Query) (node : NodeC) (cap stop : Nat)
    (hs : stop ≤ cap) (hq : ∀ i node, (req i node).blocks = 1) :
    qBlocks h (walk req node cap stop) = cap ∧ Spec.hashCalls h (walk req node cap stop) = cap := by
  simp [walk, qBlocks_bind, Base.hashCalls_bind, VerifyBgsRound.chain_cost, hq,
    Nat.add_sub_of_le hs]

theorem walk_bounded (req : Nat → NodeC → Query) (node : NodeC) (cap stop : Nat)
    (hq : ∀ i node, (req i node).1 < 6) : AllQueriesBounded (walk req node cap stop) :=
  allQueriesBounded_bind (VerifyBgsRound.chain_bounded req hq 0 node stop) fun mid =>
    allQueriesBounded_bind (VerifyBgsRound.chain_bounded req hq stop mid (cap - stop)) fun _ => trivial

theorem eval_guard (h : Hash) (ri ow lf : Nat) (ta : BitVec 64) (node : NodeC) (cap stop : Nat)
    (hs : stop ≤ cap) :
    evalWithAnswerFn h (walk (fun k x => reqBgsGuard ri ow lf k ta x) node cap stop) =
      (bgsGuardChainF h ri ow lf ta 0 node stop, bgsGuardChainF h ri ow lf ta 0 node cap) := by
  have he := bgsGuardChainF_add h ri ow lf ta 0 node stop (cap - stop)
  simp only [Nat.zero_add, Nat.add_sub_of_le hs] at he
  simp only [walk, evalWithAnswerFn_bind, evalWithAnswerFn_pure, VerifyBgsRound.eval_guard, he]

theorem eval_edge (h : Hash) (ri ow d idx : Nat) (ta : BitVec 64) (node : NodeC) (cap stop : Nat)
    (hs : stop ≤ cap) :
    evalWithAnswerFn h (walk (fun k x => reqBgsEdge ri ow d idx k ta x) node cap stop) =
      (bgsEdgeChainF h ri ow d idx ta 0 node stop, bgsEdgeChainF h ri ow d idx ta 0 node cap) := by
  have he := bgsEdgeChainF_add h ri ow d idx ta 0 node stop (cap - stop)
  simp only [Nat.zero_add, Nat.add_sub_of_le hs] at he
  simp only [walk, evalWithAnswerFn_bind, evalWithAnswerFn_pure, VerifyBgsRound.eval_edge, he]

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsSchedule
