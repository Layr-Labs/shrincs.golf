import ShrincsGolfCandidate.F139_2846.Machine.SignBgsSchedule

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsLeaf

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsSchedule

private theorem eval_query (h : Hash) (q : Query) : evalWithAnswerFn h (qQuery q) = h q := rfl

private def guardWalk (seed : Node) (ta : BitVec 64) (ri ow lf stop : Nat) :
    OracleComp HashSpec (NodeC × NodeC) :=
  if rowHasGuard ri then do
    let g ← qQuery (reqPrfBgs ri ow lf ta seed)
    walk (fun k x => reqBgsGuard ri ow lf k ta x) (loNodeC g) (rowCap ri (rowDepth ri)) stop
  else pure (zeroNodeC, zeroNodeC)

/-- The selected guard leaf saves a chain prefix before the leaf merges
    with its next-row child. Other leaves execute the same total chain work. -/
def leaf (seed : Node) (ta : BitVec 64) (ri ow lf stop : Nat) (child : NodeC) :
    OracleComp HashSpec (NodeC × NodeC) := do
  let (guardSig, guardEnd) ← guardWalk seed ta ri ow lf stop
  let a ← qQuery (reqBgsLeaf ri ow lf ta guardEnd child)
  return (loNodeC a, guardSig)

theorem eval_leaf (h : Hash) (seed : Node) (ta : BitVec 64) (ri ow lf stop : Nat)
    (next : Nat → NodeC) (hs : stop ≤ rowCap ri (rowDepth ri)) :
    evalWithAnswerFn h (leaf seed ta ri ow lf stop (next lf)) =
      (bgsSubtreeF h seed ta ri ow next 0 lf,
        if rowHasGuard ri then bgsGuardChainF h ri ow lf ta 0 (loNodeC (h (reqPrfBgs ri ow lf ta seed))) stop
        else zeroNodeC) := by
  by_cases hg : rowHasGuard ri = true
  · simp only [leaf, guardWalk, bgsSubtreeF, hg, if_true, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
      eval_query, eval_guard h ri ow lf ta _ _ _ hs]
    rw [if_pos hg]
  · simp only [leaf, guardWalk, bgsSubtreeF, if_neg hg, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_query]
    rw [if_neg hg]

abbrev leafCost (ri : Nat) : Nat := 1 + if rowHasGuard ri then 1 + rowCap ri (rowDepth ri) else 0

theorem leaf_cost (h : Hash) (seed : Node) (ta : BitVec 64) (ri ow lf stop : Nat) (child : NodeC)
    (hs : stop ≤ rowCap ri (rowDepth ri)) :
    qBlocks h (leaf seed ta ri ow lf stop child) = leafCost ri ∧
      Spec.hashCalls h (leaf seed ta ri ow lf stop child) = leafCost ri := by
  have hb (j : Nat) (n : NodeC) : (reqBgsGuard ri ow lf j ta n).blocks = 1 := rfl
  have hp : (reqPrfBgs ri ow lf ta seed).blocks = 1 := rfl
  have hl (g : NodeC) : (reqBgsLeaf ri ow lf ta g child).blocks = 1 := rfl
  by_cases hg : rowHasGuard ri = true
  · simp [leaf, guardWalk, leafCost, hg, qBlocks_bind, Base.hashCalls_bind, hp, hl,
      walk_cost h _ _ _ _ hs hb, Nat.add_comm]
  · simp [leaf, guardWalk, leafCost, hg, hl]

theorem leaf_bounded (seed : Node) (ta : BitVec 64) (ri ow lf stop : Nat) (child : NodeC) :
    AllQueriesBounded (leaf seed ta ri ow lf stop child) := by
  unfold leaf
  have hGuard : AllQueriesBounded (guardWalk seed ta ri ow lf stop) := by
    unfold guardWalk
    split
    · exact allQueriesBounded_bind ⟨show (0 : Nat) < 6 from by decide, fun _ => trivial⟩ fun _ =>
        walk_bounded _ _ _ _ (fun _ _ => show (0 : Nat) < 6 from by decide)
    · trivial
  refine allQueriesBounded_bind hGuard ?_
  rintro ⟨guardSig, guardEnd⟩
  exact allQueriesBounded_bind (p := qQuery (reqBgsLeaf ri ow lf ta guardEnd child))
    ⟨show (0 : Nat) < 6 from by decide, fun _ => trivial⟩ fun _ => trivial

/-- Every owner rebuilds all its leaves. Only the selected leaf is split
    at the decoded guard digit. -/
def leafRow (seed : Node) (ta : BitVec 64) (ri ow selected dig : Nat) (tracked : Bool)
    (next : Nat → NodeC) : OracleComp HashSpec (Fin (2 ^ rowDepth ri) → NodeC × NodeC) :=
  row (fun lf => leaf seed ta ri ow lf
    (rowCap ri (rowDepth ri) - if tracked && lf == selected then dig else 0) (next lf))
    (2 ^ rowDepth ri) 0

theorem eval_leafRow (h : Hash) (seed : Node) (ta : BitVec 64) (ri ow selected dig : Nat)
    (tracked : Bool) (next : Nat → NodeC) (lf : Fin (2 ^ rowDepth ri)) :
    evalWithAnswerFn h (leafRow seed ta ri ow selected dig tracked next) lf =
      (bgsSubtreeF h seed ta ri ow next 0 lf.val,
        if rowHasGuard ri then bgsGuardChainF h ri ow lf.val ta 0
          (loNodeC (h (reqPrfBgs ri ow lf.val ta seed)))
          (rowCap ri (rowDepth ri) - if tracked && lf.val == selected then dig else 0)
        else zeroNodeC) := by
  simpa only [leafRow, eval_row, Nat.zero_add] using
    eval_leaf h seed ta ri ow lf.val _ next (Nat.sub_le ..)

theorem leafRow_cost (h : Hash) (seed : Node) (ta : BitVec 64) (ri ow selected dig : Nat)
    (tracked : Bool) (next : Nat → NodeC) :
    qBlocks h (leafRow seed ta ri ow selected dig tracked next) = 2 ^ rowDepth ri * leafCost ri ∧
      Spec.hashCalls h (leafRow seed ta ri ow selected dig tracked next) = 2 ^ rowDepth ri * leafCost ri :=
  row_cost h _ _ _ _ (fun _ _ _ => leaf_cost h seed ta ri ow _ _ _ (Nat.sub_le ..))

theorem leafRow_bounded (seed : Node) (ta : BitVec 64) (ri ow selected dig : Nat)
    (tracked : Bool) (next : Nat → NodeC) : AllQueriesBounded (leafRow seed ta ri ow selected dig tracked next) :=
  row_bounded _ _ _ (fun _ _ _ => leaf_bounded seed ta ri ow _ _ _)

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsLeaf
