import ShrincsGolfCandidate.ShrincsSecurityQueryRisk

/-! Materialize the tagged public-call trace of an adaptive marked program.
It carries all responses implicitly through the existing interpreter. -/
namespace ShrincsGolfCandidate.ShrincsSecurityPublicTrace
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsSecurityDigestGame ShrincsSecurityQueryRisk
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.constructorNameAsVariable false

variable {σ : Type} (impl : QueryImpl Marked (StateT σ ProbComp))

def extend : Marked.Domain → List Query → List Query
  | .inl (.inr (.inl q)), l => q :: l
  | _, l => l

noncomputable def withTrace : QueryImpl Marked (StateT (σ × List Query) ProbComp) := fun q s =>
  (fun x => (x.1,x.2,extend q s.2)) <$> (impl q).run s.1

noncomputable def charge (f : Query → ENNReal) : Marked.Domain → σ → ENNReal
  | .inl (.inr (.inl q)), _ => f q
  | _, _ => 0

theorem law {α : Type} (f : Query → ENNReal) (p : Program α) (st : σ) (qs : List Query) :
    expectedValue ((simulateQ (withTrace impl) p).run (st,qs)) (fun r => (r.2.2.map f).sum) =
        sumRisk impl (charge f) p st + (qs.map f).sum := by
  induction p using OracleComp.inductionOn generalizing st qs with
  | pure a => simp [sumRisk,OracleComp.construct_pure]
  | query_bind q k ih =>
    rw [simulateQ_query_bind,StateT.run_bind]
    change expectedValue ((((fun x => (x.1,x.2,extend q qs)) <$> (impl q).run st) >>= fun x =>
      (simulateQ (withTrace impl) (k x.1)).run x.2)) _ = _
    rw [bind_map_left,expectedValue_bind]
    simp only [Function.comp_def,ih,expectedValue_add,expectedValue_const probFailure_eq_zero]
    change _ = ((charge f q st + expectedValue ((impl q).run st) (fun x => sumRisk impl (charge f) (k x.1) x.2)) + (qs.map f).sum)
    have count : ((extend q qs).map f).sum = charge f q st + (qs.map f).sum := by
      cases q with
      | inr row => simp [extend,charge]
      | inl w =>
        cases w with
        | inl coin => simp [extend,charge]
        | inr i => cases i <;> simp [extend,charge]
    rw [count]; ac_rfl

end ShrincsGolfCandidate.ShrincsSecurityPublicTrace
#print axioms ShrincsGolfCandidate.ShrincsSecurityPublicTrace.law
