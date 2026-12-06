import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRows

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsTopIdeal

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsSchedule
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsLevel (cell)

private theorem eval_query (h : Hash) (q : Query) : evalWithAnswerFn h (qQuery q) = h q := rfl

private def mergeC (ta : BitVec 64) (xs : Fin 32 → NodeC) :
    OracleComp HashSpec (Fin 16 → NodeM) :=
  row (fun j => do
    let a ← qQuery (reqBgsTopMerge4 j ta (cell (n := 5) xs (2 * j)) (cell (n := 5) xs (2 * j + 1)))
    return loNodeM a) 16 0

private def mergeM (ta : BitVec 64) (d : Nat) (xs : Fin (2 ^ (d + 1)) → NodeM) :
    OracleComp HashSpec (Fin (2 ^ d) → NodeM) :=
  row (fun j => do
    let a ← qQuery (reqBgsTopMerge d j ta (cell xs (2 * j)) (cell xs (2 * j + 1)))
    return loNodeM a) (2 ^ d) 0

structure Top where
  root : BitVec 256
  siblingC : NodeC
  siblingsM : Fin 4 → NodeM

private def siblings (u : Fin 32) (m0 : Fin 16 → NodeM) (m1 : Fin 8 → NodeM)
    (m2 : Fin 4 → NodeM) (m3 : Fin 2 → NodeM) : Fin 4 → NodeM
  | 0 => cell (n := 4) m0 ((u.val / 2 ^ 1) ^^^ 1)
  | 1 => cell (n := 3) m1 ((u.val / 2 ^ 2) ^^^ 1)
  | 2 => cell (n := 2) m2 ((u.val / 2 ^ 3) ^^^ 1)
  | 3 => cell (n := 1) m3 ((u.val / 2 ^ 4) ^^^ 1)

/-- Merge the 32 round-zero owner roots, retaining the siblings needed by
    the selected owner. Keep the final root answer at its full width. -/
def top (ta : BitVec 64) (u : Fin 32) (xs : Fin 32 → NodeC) : OracleComp HashSpec Top := do
  let m0 ← mergeC ta xs
  let m1 ← mergeM ta 3 m0
  let m2 ← mergeM ta 2 m1
  let m3 ← mergeM ta 1 m2
  let ans ← qQuery (reqBgsTopMerge 0 0 ta (m3 0) (m3 1))
  return ⟨ans, cell (n := 5) xs (u.val ^^^ 1), siblings u m0 m1 m2 m3⟩

private theorem eval_mergeC (h : Hash) (seed : Node) (ta : BitVec 64) (xs : Fin 32 → NodeC)
    (hx : ∀ i, xs i = bgsTopLeafC h seed ta i.val) (j : Fin 16) :
    evalWithAnswerFn h (mergeC ta xs) j = bgsTopNodeM h seed ta 0 j.val := by
  have hj := j.isLt
  have hl : 2 * j.val < 32 := by omega
  have hr : 2 * j.val + 1 < 32 := by omega
  simp only [mergeC, eval_row, Nat.zero_add, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_query,
    cell, show 2 ^ 5 = (32 : Nat) by decide, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hr, hx, bgsTopNodeM]

private theorem eval_mergeM (h : Hash) (seed : Node) (ta : BitVec 64) (d height : Nat)
    (hd : d = 4 - (height + 1)) (xs : Fin (2 ^ (d + 1)) → NodeM)
    (hx : ∀ i, xs i = bgsTopNodeM h seed ta height i.val) (j : Fin (2 ^ d)) :
    evalWithAnswerFn h (mergeM ta d xs) j = bgsTopNodeM h seed ta (height + 1) j.val := by
  have hj := j.isLt
  have hl : 2 * j.val < 2 ^ (d + 1) := by rw [pow_succ]; omega
  have hr : 2 * j.val + 1 < 2 ^ (d + 1) := by rw [pow_succ]; omega
  simp only [mergeM, eval_row, Nat.zero_add, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_query,
    cell, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hr, hx, bgsTopNodeM]
  rw [← hd]

private theorem eval_cell {α : Type} {n : Nat} (xs : Fin (2 ^ n) → α)
    (f : Nat → α) (h : ∀ i, xs i = f i.val) (j : Nat) (hj : j < 2 ^ n) :
    cell xs j = f j := by
  simpa only [cell, Nat.mod_eq_of_lt hj] using h ⟨j, hj⟩

private theorem eval_siblings (h : Hash) (seed : Node) (ta : BitVec 64) (u : Fin 32)
    (m0 : Fin 16 → NodeM) (m1 : Fin 8 → NodeM) (m2 : Fin 4 → NodeM) (m3 : Fin 2 → NodeM)
    (h0 : ∀ i, m0 i = bgsTopNodeM h seed ta 0 i.val)
    (h1 : ∀ i, m1 i = bgsTopNodeM h seed ta 1 i.val)
    (h2 : ∀ i, m2 i = bgsTopNodeM h seed ta 2 i.val)
    (h3 : ∀ i, m3 i = bgsTopNodeM h seed ta 3 i.val) :
    siblings u m0 m1 m2 m3 = bgsSignUPathF h seed ta u.val := by
  have hM (k : Fin 4) : (u.val / 2 ^ (k.val + 1)) ^^^ 1 < 2 ^ (4 - k.val) := by
    apply Nat.xor_lt_two_pow
    · apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      rw [← pow_add, show 4 - k.val + (k.val + 1) = 5 by have := k.isLt; omega]
      exact u.isLt
    · exact Nat.one_lt_two_pow (by have := k.isLt; omega)
  funext i
  fin_cases i
  · exact eval_cell (n := 4) m0 (bgsTopNodeM h seed ta 0) h0 _ (hM 0)
  · exact eval_cell (n := 3) m1 (bgsTopNodeM h seed ta 1) h1 _ (hM 1)
  · exact eval_cell (n := 2) m2 (bgsTopNodeM h seed ta 2) h2 _ (hM 2)
  · exact eval_cell (n := 1) m3 (bgsTopNodeM h seed ta 3) h3 _ (hM 3)

private theorem top_extensionality (a b : Top)
    (hr : a.root = b.root) (hc : a.siblingC = b.siblingC) (hm : a.siblingsM = b.siblingsM) :
    a = b := by
  cases a; cases b; cases hr; cases hc; cases hm; rfl

theorem eval_top (h : Hash) (seed : Node) (ta : BitVec 64) (u : Fin 32) (xs : Fin 32 → NodeC)
    (hx : ∀ i, xs i = bgsTopLeafC h seed ta i.val) :
    evalWithAnswerFn h (top ta u xs) =
      ⟨bgsRoot256F h seed ta, bgsSignUPath0F h seed ta u.val, bgsSignUPathF h seed ta u.val⟩ := by
  let m0 := evalWithAnswerFn h (mergeC ta xs)
  let m1 := evalWithAnswerFn h (mergeM ta 3 m0)
  let m2 := evalWithAnswerFn h (mergeM ta 2 m1)
  let m3 := evalWithAnswerFn h (mergeM ta 1 m2)
  have h0 := eval_mergeC h seed ta xs hx
  have h1 := eval_mergeM h seed ta 3 0 rfl m0 h0
  have h2 := eval_mergeM h seed ta 2 1 rfl m1 h1
  have h3 := eval_mergeM h seed ta 1 2 rfl m2 h2
  have hu := u.isLt
  have hC : u.val ^^^ 1 < 32 := Nat.xor_lt_two_pow (n := 5) hu (by decide)
  simp only [top, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_query]
  change Top.mk (h (reqBgsTopMerge 0 0 ta (m3 0) (m3 1))) _ _ = _
  apply top_extensionality
  · change h (reqBgsTopMerge 0 0 ta (m3 0) (m3 1)) = _
    have h30 : m3 0 = bgsTopNodeM h seed ta 3 0 := h3 0
    have h31 : m3 1 = bgsTopNodeM h seed ta 3 1 := h3 1
    rw [h30, h31]
    rfl
  · exact eval_cell (n := 5) xs (bgsTopLeafC h seed ta) hx _ hC
  · exact eval_siblings h seed ta u m0 m1 m2 m3 h0 h1 h2 h3

private theorem mergeC_cost (h : Hash) (ta : BitVec 64) (xs : Fin 32 → NodeC) :
    qBlocks h (mergeC ta xs) = 16 ∧ Spec.hashCalls h (mergeC ta xs) = 16 := by
  apply row_cost h _ 16 0 1 (by
    intro j _ _
    simp [reqBgsTopMerge4, qBlock1, Query.blocks])

private theorem mergeM_cost (h : Hash) (ta : BitVec 64) (d : Nat) (xs : Fin (2 ^ (d + 1)) → NodeM) :
    qBlocks h (mergeM ta d xs) = 2 ^ d ∧ Spec.hashCalls h (mergeM ta d xs) = 2 ^ d := by
  simpa only [mergeM, Nat.mul_one] using row_cost h _ (2 ^ d) 0 1 (fun j _ _ => by
    simp [reqBgsTopMerge, qBlock1, Query.blocks])

theorem top_cost (h : Hash) (ta : BitVec 64) (u : Fin 32) (xs : Fin 32 → NodeC) :
    qBlocks h (top ta u xs) = 31 ∧ Spec.hashCalls h (top ta u xs) = 31 := by
  simp only [top, qBlocks_bind, Base.hashCalls_bind, mergeC_cost, mergeM_cost,
    show ∀ a b, (reqBgsTopMerge 0 0 ta a b).blocks = 1 from fun _ _ => rfl,
    qBlocks_qQuery, Base.hashCalls_qQuery, qBlocks_pure, Base.hashCalls_pure]
  decide

private theorem mergeC_bounded (ta : BitVec 64) (xs : Fin 32 → NodeC) :
    AllQueriesBounded (mergeC ta xs) :=
  row_bounded _ _ _ (fun _ _ _ =>
    allQueriesBounded_bind ⟨show (0 : Nat) < 6 from by decide, fun _ => trivial⟩ fun _ => trivial)

private theorem mergeM_bounded (ta : BitVec 64) (d : Nat) (xs : Fin (2 ^ (d + 1)) → NodeM) :
    AllQueriesBounded (mergeM ta d xs) :=
  row_bounded _ _ _ (fun _ _ _ =>
    allQueriesBounded_bind ⟨show (0 : Nat) < 6 from by decide, fun _ => trivial⟩ fun _ => trivial)

theorem top_bounded (ta : BitVec 64) (u : Fin 32) (xs : Fin 32 → NodeC) :
    AllQueriesBounded (top ta u xs) :=
  allQueriesBounded_bind (mergeC_bounded ta xs) fun m0 =>
    allQueriesBounded_bind (mergeM_bounded ta 3 m0) fun m1 =>
      allQueriesBounded_bind (mergeM_bounded ta 2 m1) fun m2 =>
        allQueriesBounded_bind (mergeM_bounded ta 1 m2) fun _ =>
          allQueriesBounded_bind ⟨show (0 : Nat) < 6 from by decide, fun _ => trivial⟩ fun _ => trivial

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsTopIdeal
