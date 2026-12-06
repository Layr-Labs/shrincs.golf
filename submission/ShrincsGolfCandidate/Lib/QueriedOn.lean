import ShrincsGolfCandidate.Lib.FiniteTable

/-!
# Exact Deterministic Query Trace (`queriedOn`)

`queriedOn h oa` is the ordered list of `HASH` queries `oa` issues when every query is answered by
the deterministic oracle `h`. Lives in namespace `ShrincsGolfCandidate.Lib.FiniteTable` (reopened
here so that adding it does not invalidate `FiniteTable.olean` and its many dependents).

Definitional unfolding (used by `change` downstream):
- `queriedOn h (pure a) = []`,
- `queriedOn h (query q >>= k) = q :: queriedOn h (k (h q))`.
-/

namespace ShrincsGolfCandidate.Lib.FiniteTable

open ShrincsGolf OracleComp OracleSpec

/-- Ordered list of queries issued by `oa` under deterministic oracle `h`. -/
def queriedOn (h : Hash) : {α : Type} → OracleComp HashSpec α → List Query
  | _, oa => OracleComp.construct (fun _ => []) (fun q _ k => q :: k (h q)) oa

@[simp] theorem queriedOn_pure (h : Hash) {α : Type} (a : α) :
    queriedOn h (pure a : OracleComp HashSpec α) = [] := rfl

@[simp] theorem queriedOn_hQuery (h : Hash) (q : Query) :
    queriedOn h (hQuery q) = [q] := rfl

theorem queriedOn_query_bind (h : Hash) {α : Type} (q : Query)
    (k : BitVec 256 → OracleComp HashSpec α) :
    queriedOn h (HashSpec.query q >>= k) = q :: queriedOn h (k (h q)) := rfl

theorem queriedOn_bind (h : Hash) {α β : Type} (oa : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec β) :
    queriedOn h (oa >>= f) = queriedOn h oa ++ queriedOn h (f (evalWithAnswerFn h oa)) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [queriedOn]
  | query_bind q k ih =>
    change q :: queriedOn h (k (h q) >>= f) = (q :: queriedOn h (k (h q))) ++ _
    rw [ih (h q)]; rfl

/-- Two deterministic oracles that agree on every query `oa` actually issues (under the first)
    produce the same result. -/
theorem evalWithAnswerFn_congr_queriedOn {α : Type} {h1 h2 : Hash} {oa : OracleComp HashSpec α}
    (heq : ∀ q ∈ queriedOn h1 oa, h1 q = h2 q) :
    evalWithAnswerFn h1 oa = evalWithAnswerFn h2 oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    have hq : h1 q = h2 q := heq q (by
      change q ∈ q :: queriedOn h1 (k (h1 q)); exact List.mem_cons_self)
    change evalWithAnswerFn h1 (k (h1 q)) = evalWithAnswerFn h2 (k (h2 q))
    rw [← hq]
    exact ih (h1 q) (fun q' hq' => heq q' (by
      change q' ∈ q :: queriedOn h1 (k (h1 q)); exact List.mem_cons_of_mem _ hq'))

end ShrincsGolfCandidate.Lib.FiniteTable
