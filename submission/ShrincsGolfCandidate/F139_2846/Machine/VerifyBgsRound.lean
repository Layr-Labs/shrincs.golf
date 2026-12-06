import ShrincsGolfCandidate.F139_2846.Machine.Base

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyBgsRound

open ShrincsGolf OracleComp BigOperators
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Base

private theorem eval_query (h : Hash) (q : Query) : evalWithAnswerFn h (qQuery q) = h q := rfl

/-- Run the remaining steps of a chain with a fixed address and changing counter. -/
def chain (request : Nat → NodeC → Query) : Nat → NodeC → Nat → OracleComp HashSpec NodeC
  | _, node, 0 => pure node
  | st, node, n + 1 => do
    let a ← qQuery (request st node)
    chain request (st + 1) (loNodeC a) n

theorem eval_guard (h : Hash) (ri ow lf : Nat) (ta : BitVec 64) (st : Nat) (node : NodeC) (n : Nat) :
    evalWithAnswerFn h (chain (fun k x => reqBgsGuard ri ow lf k ta x) st node n) =
      bgsGuardChainF h ri ow lf ta st node n := by
  induction n generalizing st node with
  | zero => rfl
  | succ n ih => simp only [chain, bgsGuardChainF, evalWithAnswerFn_bind, eval_query, ih]

theorem eval_edge (h : Hash) (ri ow d idx : Nat) (ta : BitVec 64) (st : Nat) (node : NodeC) (n : Nat) :
    evalWithAnswerFn h (chain (fun k x => reqBgsEdge ri ow d idx k ta x) st node n) =
      bgsEdgeChainF h ri ow d idx ta st node n := by
  induction n generalizing st node with
  | zero => rfl
  | succ n ih => simp only [chain, bgsEdgeChainF, evalWithAnswerFn_bind, eval_query, ih]

theorem chain_cost (h : Hash) (request : Nat → NodeC → Query)
    (hb : ∀ i node, (request i node).blocks = 1) (st : Nat) (node : NodeC) (n : Nat) :
    qBlocks h (chain request st node n) = n ∧ Spec.hashCalls h (chain request st node n) = n := by
  induction n generalizing st node with
  | zero => simp [chain]
  | succ n ih =>
    simp [chain, qBlocks_bind, Base.hashCalls_bind, hb, ih, Nat.add_comm]

theorem chain_bounded (request : Nat → NodeC → Query) (hb : ∀ i node, (request i node).1 < 6)
    (st : Nat) (node : NodeC) (n : Nat) : AllQueriesBounded (chain request st node n) := by
  induction n generalizing st node with
  | zero => trivial
  | succ n ih => exact allQueriesBounded_bind ⟨hb st node, fun _ => trivial⟩ fun _ => ih _ _

def guard (ta : BitVec 64) (ri ow lf cap dig : Nat) (node : NodeC) : OracleComp HashSpec NodeC :=
  chain (fun k x => reqBgsGuard ri ow lf k ta x) (cap - dig) node dig

def leaf (ta : BitVec 64) (ri ow lf : Nat) (g child : NodeC) : OracleComp HashSpec NodeC := do
  let a ← qQuery (reqBgsLeaf ri ow lf ta g child)
  return loNodeC a

def level (ta : BitVec 64) (ri ow lf d dig : Nat) (sib cur : NodeC) (k : Nat) :
    OracleComp HashSpec NodeC := do
  let idx := lf / 2 ^ k
  let cap := rowCap ri d
  let endCur ← chain (fun j x => reqBgsEdge ri ow d idx j ta x) 0 cur cap
  let endSib ← chain (fun j x => reqBgsEdge ri ow d (idx ^^^ 1) j ta x) (cap - dig) sib dig
  let p := ordered idx endCur endSib
  let a ← qQuery (reqBgsMerge ri ow d (idx / 2) ta p.1 p.2)
  return loNodeC a

private theorem eval_leaf (h : Hash) (ta : BitVec 64) (ri ow lf : Nat) (g child : NodeC) :
    evalWithAnswerFn h (leaf ta ri ow lf g child) = loNodeC (h (reqBgsLeaf ri ow lf ta g child)) := rfl

private theorem eval_level (h : Hash) (ta : BitVec 64) (ri ow lf d dig : Nat)
    (sib cur : NodeC) (k : Nat) :
    evalWithAnswerFn h (level ta ri ow lf d dig sib cur k) =
      let idx := lf / 2 ^ k
      let cap := rowCap ri d
      let endCur := bgsEdgeChainF h ri ow d idx ta 0 cur cap
      let endSib := bgsEdgeChainF h ri ow d (idx ^^^ 1) ta (cap - dig) sib dig
      let p := ordered idx endCur endSib
      loNodeC (h (reqBgsMerge ri ow d (idx / 2) ta p.1 p.2)) := by
  simp only [level, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_query, eval_edge]

def climb4 (ta : BitVec 64) (ri ow lf : Nat) (digs : Fin 4 → Nat) (edges : Fin 4 → NodeC)
    (g child : NodeC) : OracleComp HashSpec NodeC := do
  let cur ← leaf ta ri ow lf g child
  let cur ← level ta ri ow lf 3 (digs 3) (edges 3) cur 0
  let cur ← level ta ri ow lf 2 (digs 2) (edges 2) cur 1
  let cur ← level ta ri ow lf 1 (digs 1) (edges 1) cur 2
  level ta ri ow lf 0 (digs 0) (edges 0) cur 3

def climbGL4 (ta : BitVec 64) (ri ow lf : Nat) (digs : Fin 4 → Nat) (edges : Fin 4 → NodeC)
    (child : NodeC) : OracleComp HashSpec NodeC :=
  climb4 ta ri ow lf digs edges zeroNodeC child

def climbG4 (ta : BitVec 64) (ow lf : Nat) (digs : Fin 5 → Nat) (sig : BgsRoundG4Sig)
    (child : NodeC) : OracleComp HashSpec NodeC := do
  let g ← guard ta 5 ow lf (capListG 4) (digs 4) sig.guard
  climb4 ta 5 ow lf (fun k => digs k.castSucc) sig.edges g child

def climbG3 (ta : BitVec 64) (ow lf : Nat) (digs : Fin 4 → Nat) (sig : BgsRoundG3Sig) :
    OracleComp HashSpec NodeC := do
  let g ← guard ta 11 ow lf (capListL 3) (digs 3) sig.guard
  let cur ← leaf ta 11 ow lf g zeroNodeC
  let cur ← level ta 11 ow lf 2 (digs 2) (sig.edges 2) cur 0
  let cur ← level ta 11 ow lf 1 (digs 1) (sig.edges 1) cur 1
  level ta 11 ow lf 0 (digs 0) (sig.edges 0) cur 2

theorem eval_climbGL4 (h : Hash) (ta : BitVec 64) (ri ow lf : Nat) (digs : Fin 4 → Nat)
    (edges : Fin 4 → NodeC) (child : NodeC) :
    evalWithAnswerFn h (climbGL4 ta ri ow lf digs edges child) =
      bgsClimbGL4C h ta ri ow lf digs edges child := by
  simp only [climbGL4, climb4, evalWithAnswerFn_bind, eval_leaf, eval_level]
  rfl

theorem eval_climbG4 (h : Hash) (ta : BitVec 64) (ow lf : Nat) (digs : Fin 5 → Nat)
    (sig : BgsRoundG4Sig) (child : NodeC) :
    evalWithAnswerFn h (climbG4 ta ow lf digs sig child) = bgsClimbG4C h ta ow lf digs sig child := by
  simp only [climbG4, climb4, guard, evalWithAnswerFn_bind, eval_guard, eval_leaf, eval_level]
  rfl

theorem eval_climbG3 (h : Hash) (ta : BitVec 64) (ow lf : Nat) (digs : Fin 4 → Nat)
    (sig : BgsRoundG3Sig) : evalWithAnswerFn h (climbG3 ta ow lf digs sig) =
      bgsClimbG3C h ta ow lf digs sig := by
  simp only [climbG3, guard, evalWithAnswerFn_bind, eval_guard, eval_leaf, eval_level]
  rfl

private theorem guard_cost (h : Hash) (ta : BitVec 64) (ri ow lf cap dig : Nat) (node : NodeC) :
    qBlocks h (guard ta ri ow lf cap dig node) = dig ∧
      Spec.hashCalls h (guard ta ri ow lf cap dig node) = dig :=
  chain_cost h _ (fun _ _ => rfl) _ _ _

private theorem leaf_cost (h : Hash) (ta : BitVec 64) (ri ow lf : Nat) (g child : NodeC) :
    qBlocks h (leaf ta ri ow lf g child) = 1 ∧ Spec.hashCalls h (leaf ta ri ow lf g child) = 1 :=
  ⟨rfl, rfl⟩

private theorem edge_cost (h : Hash) (ta : BitVec 64) (ri ow d idx st : Nat)
    (node : NodeC) (n : Nat) :
    qBlocks h (chain (fun k x => reqBgsEdge ri ow d idx k ta x) st node n) = n ∧
      Spec.hashCalls h (chain (fun k x => reqBgsEdge ri ow d idx k ta x) st node n) = n :=
  chain_cost h _ (fun _ _ => rfl) _ _ _

private theorem level_cost (h : Hash) (ta : BitVec 64) (ri ow lf d dig : Nat)
    (sib cur : NodeC) (k : Nat) :
    qBlocks h (level ta ri ow lf d dig sib cur k) = rowCap ri d + dig + 1 ∧
      Spec.hashCalls h (level ta ri ow lf d dig sib cur k) = rowCap ri d + dig + 1 := by
  simp only [level, qBlocks_bind, Base.hashCalls_bind, edge_cost, qBlocks_qQuery, hashCalls_qQuery,
    qBlocks_pure, Base.hashCalls_pure, Nat.add_zero, reqBgsMerge, qBlock1, Query.blocks]
  omega

private theorem sum_four (f : Fin 4 → Nat) : (∑ i, f i) = f 0 + (f 1 + (f 2 + f 3)) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, Nat.add_zero]
  rfl

private theorem sum_five (f : Fin 5 → Nat) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, Nat.add_zero]
  rfl

theorem climbGL4_cost (h : Hash) (ta : BitVec 64) (ri ow lf : Nat) (digs : Fin 4 → Nat)
    (edges : Fin 4 → NodeC) (child : NodeC) :
    let count := 5 + rowCap ri 0 + rowCap ri 1 + rowCap ri 2 + rowCap ri 3 + ∑ j, digs j
    qBlocks h (climbGL4 ta ri ow lf digs edges child) = count ∧
      Spec.hashCalls h (climbGL4 ta ri ow lf digs edges child) = count := by
  simp only [climbGL4, climb4, qBlocks_bind, Base.hashCalls_bind, level_cost, leaf_cost,
    sum_four]
  constructor <;> omega

theorem climbG4_cost (h : Hash) (ta : BitVec 64) (ow lf : Nat) (digs : Fin 5 → Nat)
    (sig : BgsRoundG4Sig) (child : NodeC) :
    let count := 5 + rowCap 5 0 + rowCap 5 1 + rowCap 5 2 + rowCap 5 3 + ∑ j, digs j
    qBlocks h (climbG4 ta ow lf digs sig child) = count ∧
      Spec.hashCalls h (climbG4 ta ow lf digs sig child) = count := by
  simp only [climbG4, climb4, qBlocks_bind, Base.hashCalls_bind, level_cost, leaf_cost, guard_cost,
    sum_five, show (0 : Fin 4).castSucc = 0 from rfl, show (1 : Fin 4).castSucc = 1 from rfl,
    show (2 : Fin 4).castSucc = 2 from rfl, show (3 : Fin 4).castSucc = 3 from rfl]
  constructor <;> omega

theorem climbG3_cost (h : Hash) (ta : BitVec 64) (ow lf : Nat) (digs : Fin 4 → Nat)
    (sig : BgsRoundG3Sig) :
    let count := 4 + rowCap 11 0 + rowCap 11 1 + rowCap 11 2 + ∑ j, digs j
    qBlocks h (climbG3 ta ow lf digs sig) = count ∧ Spec.hashCalls h (climbG3 ta ow lf digs sig) = count := by
  simp only [climbG3, qBlocks_bind, Base.hashCalls_bind, level_cost, leaf_cost, guard_cost,
    sum_four]
  constructor <;> omega

private theorem guard_bounded (ta : BitVec 64) (ri ow lf cap dig : Nat) (node : NodeC) :
    AllQueriesBounded (guard ta ri ow lf cap dig node) :=
  chain_bounded _ (fun _ _ => show (0 : Nat) < 6 from by decide) _ _ _

private theorem leaf_bounded (ta : BitVec 64) (ri ow lf : Nat) (g child : NodeC) :
    AllQueriesBounded (leaf ta ri ow lf g child) := ⟨show (0 : Nat) < 6 from by decide, fun _ => trivial⟩

private theorem level_bounded (ta : BitVec 64) (ri ow lf d dig : Nat) (sib cur : NodeC) (k : Nat) :
    AllQueriesBounded (level ta ri ow lf d dig sib cur k) :=
  allQueriesBounded_bind (chain_bounded _ (fun _ _ => show (0 : Nat) < 6 from by decide) _ _ _) fun _ =>
    allQueriesBounded_bind (chain_bounded _ (fun _ _ => show (0 : Nat) < 6 from by decide) _ _ _) fun _ =>
      ⟨show (0 : Nat) < 6 from by decide, fun _ => trivial⟩

theorem climbGL4_bounded (ta : BitVec 64) (ri ow lf : Nat) (digs : Fin 4 → Nat)
    (edges : Fin 4 → NodeC) (child : NodeC) : AllQueriesBounded (climbGL4 ta ri ow lf digs edges child) :=
  allQueriesBounded_bind (leaf_bounded ..) fun _ =>
    allQueriesBounded_bind (level_bounded ..) fun _ =>
      allQueriesBounded_bind (level_bounded ..) fun _ =>
        allQueriesBounded_bind (level_bounded ..) fun _ => level_bounded ..

theorem climbG4_bounded (ta : BitVec 64) (ow lf : Nat) (digs : Fin 5 → Nat)
    (sig : BgsRoundG4Sig) (child : NodeC) : AllQueriesBounded (climbG4 ta ow lf digs sig child) :=
  allQueriesBounded_bind (guard_bounded ..) fun _ =>
    allQueriesBounded_bind (leaf_bounded ..) fun _ =>
      allQueriesBounded_bind (level_bounded ..) fun _ =>
        allQueriesBounded_bind (level_bounded ..) fun _ =>
          allQueriesBounded_bind (level_bounded ..) fun _ => level_bounded ..

theorem climbG3_bounded (ta : BitVec 64) (ow lf : Nat) (digs : Fin 4 → Nat)
    (sig : BgsRoundG3Sig) : AllQueriesBounded (climbG3 ta ow lf digs sig) :=
  allQueriesBounded_bind (guard_bounded ..) fun _ =>
    allQueriesBounded_bind (leaf_bounded ..) fun _ =>
      allQueriesBounded_bind (level_bounded ..) fun _ =>
        allQueriesBounded_bind (level_bounded ..) fun _ => level_bounded ..

end ShrincsGolfCandidate.F139_2846.Machine.VerifyBgsRound
