import ShrincsGolfCandidate.F139_2846.Machine.SignBgsOwner

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRows

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsOwner
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsSchedule

def owners (ri : Nat) : Nat := if ri = 0 then 32 else 256

structure Selection where
  owner : Nat → Nat
  leaf : Nat → Nat
  digit : Nat → Nat → Nat

structure RowResult (k : Nat) where
  entries : Fin (owners (11 - k)) → OwnerResult (11 - k)
  previous : (ri : Nat) → Option (OwnerResult ri)

private def ownerAt {ri : Nat} (xs : Fin (owners ri) → OwnerResult ri) (ow : Nat) : OwnerResult ri :=
  xs ⟨ow % owners ri, Nat.mod_lt _ (by unfold owners; split <;> decide)⟩

private def ownerRow (seed : Node) (ta : BitVec 64) (sel : Selection) (ri : Nat)
    (next : Nat → Nat → NodeC) : OracleComp HashSpec (Fin (owners ri) → OwnerResult ri) :=
  row (fun ow => owner seed ta ri ow (sel.leaf ri) (sel.digit ri) (ow == sel.owner ri) (next ow))
    (owners ri) 0

/-- Fill the owner rows in reverse round order. Each completed row supplies
    the next round's children, and the selected records retain their prefixes. -/
def rows (seed : Node) (ta : BitVec 64) (sel : Selection) :
    (k : Nat) → OracleComp HashSpec (RowResult k)
  | 0 => do
    let entries ← ownerRow seed ta sel 11 (fun _ _ => zeroNodeC)
    return ⟨entries, fun _ => none⟩
  | k + 1 => do
    let prev ← rows seed ta sel k
    let ri := 11 - (k + 1)
    let entries ← ownerRow seed ta sel ri (fun ow lf => (ownerAt prev.entries ((ow % 16) * 16 + lf)).root)
    return ⟨entries, fun r =>
      if hr : 11 - k = r then some (hr ▸ ownerAt prev.entries (sel.owner (11 - k))) else prev.previous r⟩

private theorem eq_subtree (h : Hash) (seed : Node) (ta : BitVec 64) (ri ow : Nat)
    (a b : Nat → NodeC) (k p n : Nat)
    (hbound : (p + 1) * 2 ^ k ≤ n) (he : ∀ i < n, a i = b i) :
    bgsSubtreeF h seed ta ri ow a k p = bgsSubtreeF h seed ta ri ow b k p := by
  induction k generalizing p with
  | zero =>
    simp only [pow_zero, Nat.mul_one] at hbound
    simp only [bgsSubtreeF]
    rw [he p (by omega)]
  | succ k ih =>
    have hh : (2 * p + 1 + 1) * 2 ^ k = (p + 1) * 2 ^ (k + 1) := by
      rw [pow_succ]; ring
    have hr : (2 * p + 1 + 1) * 2 ^ k ≤ n := hh.le.trans hbound
    have hl : (2 * p + 1) * 2 ^ k ≤ n :=
      (Nat.mul_le_mul_right _ (by omega)).trans hr
    simp only [bgsSubtreeF]
    rw [ih (2 * p) hl, ih (2 * p + 1) hr]

private theorem eval_ownerRow (h : Hash) (seed : Node) (ta : BitVec 64) (sel : Selection) (ri : Nat)
    (next : Nat → Nat → NodeC) (ow : Fin (owners ri)) :
    (evalWithAnswerFn h (ownerRow seed ta sel ri next) ow).root =
      bgsSubtreeF h seed ta ri ow.val (next ow.val) (rowDepth ri) 0 := by
  simp only [ownerRow, eval_row, Nat.zero_add, eval_owner_root]

theorem eval_rows (h : Hash) (seed : Node) (ta : BitVec 64) (sel : Selection)
    (k : Nat) (hk : k ≤ 11) (ow : Fin (owners (11 - k))) :
    ((evalWithAnswerFn h (rows seed ta sel k)).entries ow).root = bgsRoundRootC h seed ta k ow.val := by
  induction k with
  | zero =>
    simp only [rows, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_ownerRow]
    rfl
  | succ k ih =>
    have hr : rowDepth (11 - (k + 1)) = 4 := by
      unfold rowDepth
      rw [if_neg (by omega)]
    have howners : owners (11 - k) = 256 := by
      unfold owners
      rw [if_neg (by omega)]
    simp only [rows, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_ownerRow, bgsRoundRootC]
    rw [← hr]
    refine eq_subtree h seed ta _ _ _ _ _ _ 16 (by rw [hr]; decide) ?_
    intro lf hlf
    have hx : (ow.val % 16) * 16 + lf < owners (11 - k) := by
      rw [howners]
      have := Nat.mod_lt ow.val (by decide : 0 < 16)
      omega
    simpa only [ownerAt, Nat.mod_eq_of_lt hx] using ih (by omega)
      ⟨(ow.val % 16) * 16 + lf, hx⟩

def rowCost : Nat → Nat
  | 0 => owners 11 * ownerCost 11
  | k + 1 => rowCost k + owners (11 - (k + 1)) * ownerCost (11 - (k + 1))

private theorem ownerRow_cost (h : Hash) (seed : Node) (ta : BitVec 64) (sel : Selection)
    (ri : Nat) (next : Nat → Nat → NodeC) :
    qBlocks h (ownerRow seed ta sel ri next) = owners ri * ownerCost ri ∧
      Spec.hashCalls h (ownerRow seed ta sel ri next) = owners ri * ownerCost ri :=
  row_cost h _ _ _ _ (fun ow _ _ => owner_cost h seed ta ri ow (sel.leaf ri) (sel.digit ri) _ (next ow))

theorem rows_cost (h : Hash) (seed : Node) (ta : BitVec 64) (sel : Selection) (k : Nat) :
    qBlocks h (rows seed ta sel k) = rowCost k ∧ Spec.hashCalls h (rows seed ta sel k) = rowCost k := by
  induction k with
  | zero =>
    simp only [rows, rowCost, qBlocks_bind, Base.hashCalls_bind, ownerRow_cost, qBlocks_pure,
      Base.hashCalls_pure, Nat.add_zero, and_self]
  | succ k ih =>
    simp only [rows, rowCost, qBlocks_bind, Base.hashCalls_bind, ownerRow_cost, ih, qBlocks_pure,
      Base.hashCalls_pure, Nat.add_zero, and_self]

private theorem ownerRow_bounded (seed : Node) (ta : BitVec 64) (sel : Selection)
    (ri : Nat) (next : Nat → Nat → NodeC) : AllQueriesBounded (ownerRow seed ta sel ri next) :=
  row_bounded _ _ _ (fun ow _ _ => owner_bounded seed ta ri ow (sel.leaf ri) (sel.digit ri) _ (next ow))

theorem rows_bounded (seed : Node) (ta : BitVec 64) (sel : Selection) (k : Nat) :
    AllQueriesBounded (rows seed ta sel k) := by
  induction k with
  | zero => exact allQueriesBounded_bind (ownerRow_bounded seed ta sel 11 _) fun _ => trivial
  | succ k ih =>
    exact allQueriesBounded_bind ih fun _ =>
      allQueriesBounded_bind (ownerRow_bounded seed ta sel _ _) fun _ => trivial

/-- The top tree merges 32 roots with 31 further single-block queries. -/
theorem rows_and_top_cost : rowCost 11 + 31 = BGS_SIGN_COMPS := by decide

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRows
