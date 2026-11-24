import ShrincsGolfCandidate.ShrincsSecurityFixedCount

/-! Evaluate each hash-only program and its exact path length under a fixed oracle, while retaining adversarial coins. -/
namespace ShrincsGolfCandidate.ShrincsSecurityFixedCosts
open ShrincsGolf OracleComp OracleSpec
open ShrincsSecurityFiniteTable (fixed)
open ShrincsSecurityFixedCount (count)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

abbrev run {α : Type} (h : Hash) (p : OracleComp World α) (u : Nat) : ProbComp (α × Nat) :=
  simulateQ (fixed h) (count p u)

theorem pure_run {α : Type} (h : Hash) (a : α) (u : Nat) : run h (pure a) u = pure (a,u) := rfl

theorem query_run {α : Type} (h : Hash) (q : World.Domain) (k : World.Range q → OracleComp World α) (u : Nat) :
    run h ((liftM (World.query q) : OracleComp World _) >>= k) u =
      fixed h q >>= fun v => run h (k v) (u + hashCost q) := by
  change simulateQ (fixed h) ((liftM (World.query q) : OracleComp World _) >>= _) = _
  rw [simulateQ_bind,simulateQ_spec_query]
  rfl

theorem bind_run {α β : Type} (h : Hash) (p : OracleComp World α) (k : α → OracleComp World β) (u : Nat) :
    run h (p >>= k) u = run h p u >>= fun r => run h (k r.1) r.2 := by
  induction p using OracleComp.inductionOn generalizing u with
  | pure a => simp [pure_run]
  | query_bind q f ih =>
    rw [bind_assoc,query_run,query_run,bind_assoc]
    exact bind_congr fun v => ih v _

/-- Count every raw request reached along the actual fixed-answer branch, including repeated requests. -/
def calls {α : Type} (h : Hash) (p : OracleComp HashSpec α) : Nat :=
  OracleComp.construct (fun _ => 0) (fun q _ next => 1+next (h q)) p

theorem lift_run {α : Type} (h : Hash) (p : OracleComp HashSpec α) (u : Nat) :
    run h (liftM p : OracleComp World α) u = pure (evalWithAnswerFn h p, u + calls h p) := by
  induction p using OracleComp.inductionOn generalizing u with
  | pure a => simp [calls,pure_run]
  | query_bind q k ih =>
    rw [liftM_bind, evalWithAnswerFn_bind]
    change run h ((liftM (World.query (.inr q)) : OracleComp World _) >>= _) u = pure (_,u+(1+calls h (k (h q))))
    rw [query_run]
    change (pure (h q) >>= _) = _
    rw [pure_bind,ih]
    simp [hashCost,Nat.add_assoc]
    rfl

theorem calls_bind {α β : Type} (h : Hash) (p : OracleComp HashSpec α) (k : α → OracleComp HashSpec β) :
    calls h (p >>= k) = calls h p + calls h (k (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [calls]
  | query_bind q f ih =>
    rw [bind_assoc,evalWithAnswerFn_bind]
    change 1+calls h (f (h q) >>= k) = (1+calls h (f (h q)))+calls h (k (evalWithAnswerFn h (f (h q))))
    rw [ih,Nat.add_assoc]

end ShrincsGolfCandidate.ShrincsSecurityFixedCosts
#print axioms ShrincsGolfCandidate.ShrincsSecurityFixedCosts.lift_run
