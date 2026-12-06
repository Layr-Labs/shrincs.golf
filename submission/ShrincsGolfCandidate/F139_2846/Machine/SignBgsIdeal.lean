import ShrincsGolfCandidate.F139_2846.Machine.SignBgsTopIdeal

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsIdeal

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRows
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsTopIdeal

/-- The signer folds the owner rows into the BGS root and keeps the selected
    owner records and the upper authentication path for signature assembly. -/
def bgs (seed : Node) (ta : BitVec 64) (sel : Selection) (u : Fin 32) :
    OracleComp HashSpec (RowResult 11 × Top) := do
  let roots ← rows seed ta sel 11
  let root ← top ta u (fun i => (roots.entries i).root)
  return (roots, root)

theorem eval_bgs_top (h : Hash) (seed : Node) (ta : BitVec 64) (sel : Selection) (u : Fin 32) :
    (evalWithAnswerFn h (bgs seed ta sel u)).2 =
      ⟨bgsRoot256F h seed ta, bgsSignUPath0F h seed ta u.val, bgsSignUPathF h seed ta u.val⟩ := by
  simp only [bgs, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  exact eval_top h seed ta u _ (fun i => eval_rows h seed ta sel 11 le_rfl i)

theorem bgs_cost (h : Hash) (seed : Node) (ta : BitVec 64) (sel : Selection) (u : Fin 32) :
    qBlocks h (bgs seed ta sel u) = BGS_SIGN_COMPS ∧
      Spec.hashCalls h (bgs seed ta sel u) = BGS_SIGN_COMPS := by
  simp only [bgs, qBlocks_bind, Base.hashCalls_bind, rows_cost, top_cost,
    qBlocks_pure, Base.hashCalls_pure, Nat.add_zero, rows_and_top_cost, and_self]

section

attribute [local irreducible] SignBgsRows.rows SignBgsTopIdeal.top

theorem bgs_bounded (seed : Node) (ta : BitVec 64) (sel : Selection) (u : Fin 32) :
    AllQueriesBounded (bgs seed ta sel u) := by
  let k : RowResult 11 → OracleComp HashSpec (RowResult 11 × Top) :=
    fun roots => do
      let a ← top ta u (fun i => (roots.entries i).root)
      return (roots, a)
  change AllQueriesBounded (rows seed ta sel 11 >>= k)
  apply allQueriesBounded_bind (p := rows seed ta sel 11) (k := k) (rows_bounded seed ta sel 11)
  intro roots
  let xs : Fin 32 → NodeC := fun i => (roots.entries i).root
  exact allQueriesBounded_bind (p := top ta u xs) (k := fun a => pure (roots, a))
    (top_bounded ta u xs) fun _ => trivial

end

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsIdeal
