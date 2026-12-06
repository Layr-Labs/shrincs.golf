import ShrincsGolfCandidate.F139_2846.Machine.SignBgsSchedule

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsLevel

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsSchedule

private theorem eval_query (h : Hash) (q : Query) : evalWithAnswerFn h (qQuery q) = h q := rfl

private theorem pow_double (d : Nat) : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, Nat.mul_comm]

abbrev sibling (ri d leaf : Nat) : Nat := (leaf / 2 ^ (rowDepth ri - 1 - d)) ^^^ 1

abbrev cell {α : Type} {n : Nat} (xs : Fin (2 ^ n) → α) (j : Nat) : α :=
  xs ⟨j % 2 ^ n, Nat.mod_lt _ (by positivity)⟩

/-- Process the entire edge row before merging any pair. A tracked sibling
    records the intermediate chain value determined by the decoded digit. -/
def edgeRow (ta : BitVec 64) (ri ow d leaf digit : Nat) (tracked : Bool)
    (xs : Fin (2 ^ (d + 1)) → NodeC) :
    OracleComp HashSpec (Fin (2 ^ (d + 1)) → NodeC × NodeC) :=
  row (fun j => walk (fun k x => reqBgsEdge ri ow d j k ta x) (cell xs j)
    (rowCap ri d) (rowCap ri d - if tracked && j == sibling ri d leaf then digit else 0))
    (2 ^ (d + 1)) 0

def mergeRow (ta : BitVec 64) (ri ow d : Nat) (xs : Fin (2 ^ (d + 1)) → NodeC × NodeC) :
    OracleComp HashSpec (Fin (2 ^ d) → NodeC) :=
  row (fun j => do
    let a ← qQuery (reqBgsMerge ri ow d j ta (cell xs (2 * j)).2 (cell xs (2 * j + 1)).2)
    return loNodeC a) (2 ^ d) 0

def level (ta : BitVec 64) (ri ow d leaf digit : Nat) (tracked : Bool)
    (xs : Fin (2 ^ (d + 1)) → NodeC) :
    OracleComp HashSpec ((Fin (2 ^ d) → NodeC) × NodeC) := do
  let ends ← edgeRow ta ri ow d leaf digit tracked xs
  let parents ← mergeRow ta ri ow d ends
  return (parents, (cell ends (sibling ri d leaf)).1)

theorem eval_edgeRow (h : Hash) (ta : BitVec 64) (ri ow d leaf digit : Nat) (tracked : Bool)
    (xs : Fin (2 ^ (d + 1)) → NodeC) (j : Fin (2 ^ (d + 1))) :
    evalWithAnswerFn h (edgeRow ta ri ow d leaf digit tracked xs) j =
      (bgsEdgeChainF h ri ow d j.val ta 0 (xs j)
        (rowCap ri d - if tracked && j.val == sibling ri d leaf then digit else 0),
        bgsEdgeChainF h ri ow d j.val ta 0 (xs j) (rowCap ri d)) := by
  simp only [edgeRow, eval_row, Nat.zero_add, eval_edge h _ _ _ _ _ _ _ _ (Nat.sub_le ..)]
  simp only [cell, Nat.mod_eq_of_lt j.isLt, Fin.eta]

theorem eval_mergeRow (h : Hash) (ta : BitVec 64) (ri ow d : Nat)
    (xs : Fin (2 ^ (d + 1)) → NodeC × NodeC) (j : Fin (2 ^ d)) :
    evalWithAnswerFn h (mergeRow ta ri ow d xs) j =
      loNodeC (h (reqBgsMerge ri ow d j.val ta (cell xs (2 * j.val)).2 (cell xs (2 * j.val + 1)).2)) := by
  simp only [mergeRow, eval_row, Nat.zero_add, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_query]

/-- Merging the edge endpoints advances the specification subtree height by one. -/
theorem eval_parents (h : Hash) (seed : Node) (ta : BitVec 64) (ri ow d k leaf digit : Nat)
    (tracked : Bool) (next : Nat → NodeC) (xs : Fin (2 ^ (d + 1)) → NodeC)
    (hk : k + 1 + d = rowDepth ri)
    (hx : ∀ j, xs j = bgsSubtreeF h seed ta ri ow next k j.val) (j : Fin (2 ^ d)) :
    (evalWithAnswerFn h (level ta ri ow d leaf digit tracked xs)).1 j =
      bgsSubtreeF h seed ta ri ow next (k + 1) j.val := by
  have hj := j.isLt
  have hleft : 2 * j.val < 2 ^ (d + 1) := by rw [pow_double]; omega
  have hright : 2 * j.val + 1 < 2 ^ (d + 1) := by rw [pow_double]; omega
  simp only [level, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_mergeRow, bgsSubtreeF]
  rw [show rowDepth ri - (k + 1) = d by omega]
  have hEdge (i : Nat) (hi : i < 2 ^ (d + 1)) :
      (cell (evalWithAnswerFn h (edgeRow ta ri ow d leaf digit tracked xs)) i).2 =
        bgsEdgeChainF h ri ow d i ta 0 (bgsSubtreeF h seed ta ri ow next k i) (rowCap ri d) := by
    have hh := congrArg Prod.snd (eval_edgeRow h ta ri ow d leaf digit tracked xs ⟨i, hi⟩)
    simpa only [cell, Nat.mod_eq_of_lt hi, Fin.val_mk, hx] using hh
  rw [hEdge _ hleft, hEdge _ hright]

/-- The selected sibling supplies the prefix saved by the signer. -/
theorem eval_saved (h : Hash) (seed : Node) (ta : BitVec 64) (ri ow d k leaf digit : Nat)
    (next : Nat → NodeC) (xs : Fin (2 ^ (d + 1)) → NodeC)
    (hi : sibling ri d leaf < 2 ^ (d + 1))
    (hx : ∀ j, xs j = bgsSubtreeF h seed ta ri ow next k j.val) :
    (evalWithAnswerFn h (level ta ri ow d leaf digit true xs)).2 =
      bgsEdgeChainF h ri ow d (sibling ri d leaf) ta 0
        (bgsSubtreeF h seed ta ri ow next k (sibling ri d leaf)) (rowCap ri d - digit) := by
  simp only [level, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_edgeRow, Nat.mod_eq_of_lt hi,
    hx, Bool.true_and, beq_self_eq_true, if_true]

abbrev levelCost (ri d : Nat) : Nat := 2 ^ (d + 1) * rowCap ri d + 2 ^ d

theorem level_cost (h : Hash) (ta : BitVec 64) (ri ow d leaf digit : Nat) (tracked : Bool)
    (xs : Fin (2 ^ (d + 1)) → NodeC) :
    qBlocks h (level ta ri ow d leaf digit tracked xs) = levelCost ri d ∧
      Spec.hashCalls h (level ta ri ow d leaf digit tracked xs) = levelCost ri d := by
  have he := row_cost h
    (fun j => walk (fun k x => reqBgsEdge ri ow d j k ta x) (cell xs j)
      (rowCap ri d) (rowCap ri d - if tracked && j == sibling ri d leaf then digit else 0))
    (2 ^ (d + 1)) 0 (rowCap ri d) (fun _ _ _ => walk_cost h _ _ _ _ (Nat.sub_le ..) (fun _ _ => rfl))
  have hm (ys : Fin (2 ^ (d + 1)) → NodeC × NodeC) :
      qBlocks h (mergeRow ta ri ow d ys) = 2 ^ d ∧ Spec.hashCalls h (mergeRow ta ri ow d ys) = 2 ^ d := by
    unfold mergeRow
    have hc (j : Nat) : (reqBgsMerge ri ow d j ta (cell ys (2 * j)).2 (cell ys (2 * j + 1)).2).blocks = 1 := rfl
    simpa only [Nat.mul_one] using row_cost h _ (2 ^ d) 0 1 (fun j _ _ => by
      simp only [qBlocks_bind, Base.hashCalls_bind, hc, qBlocks_qQuery, Base.hashCalls_qQuery,
        qBlocks_pure, Base.hashCalls_pure, Nat.add_zero, and_self])
  simp only [level, edgeRow, qBlocks_bind, Base.hashCalls_bind, he, hm, qBlocks_pure, Base.hashCalls_pure,
    Nat.add_zero, levelCost, and_self]

theorem level_bounded (ta : BitVec 64) (ri ow d leaf digit : Nat) (tracked : Bool)
    (xs : Fin (2 ^ (d + 1)) → NodeC) : AllQueriesBounded (level ta ri ow d leaf digit tracked xs) := by
  refine allQueriesBounded_bind ?_ fun ends => allQueriesBounded_bind ?_ fun _ => trivial
  · exact row_bounded _ _ _ (fun _ _ _ => walk_bounded _ _ _ _ (fun _ _ => show (0 : Nat) < 6 from by decide))
  · exact row_bounded _ _ _ (fun _ _ _ =>
      allQueriesBounded_bind ⟨show (0 : Nat) < 6 from by decide, fun _ => trivial⟩ fun _ => trivial)

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsLevel
