import ShrincsGolfCandidate.BigRung.SecBase.QueryRisk
import ShrincsGolfCandidate.ShrincsQueryCutoff
import VCVio.EvalDist.Expectation
import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
import VCVio.OracleComp.QueryTracking.QueryBound
import VCVio.OracleComp.Constructions.SampleableType
import VCVio.OracleComp.HasQuery.Morphism
import VCVio.OracleComp.SimSemantics.StateT.StateProjection
/- Re-rooted copy of the reference module `ShrincsSecurityPublicTrace` (calc/infra/reroot.py); see big/PROGRESS-INFRA.md. -/

/-! Materialize the tagged public-call trace of an adaptive marked program.
It carries all responses implicitly through the existing interpreter. -/
namespace ShrincsGolfCandidate.BigRung.SecBase.PublicTrace
open LegacyGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.BigRung.SecBase.QueryRisk
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.constructorNameAsVariable false

-- generalised (re-rooting): the reference fixes the spec to `ShrincsSecurityDigestGame.Marked` and
-- selects its public calls by pattern matching; here `pick` selects them.
variable {ι : Type} {spec : OracleSpec ι} (pick : spec.Domain → Option Query)
variable {σ : Type} (impl : QueryImpl spec (StateT σ ProbComp))

def extend (q : spec.Domain) (l : List Query) : List Query :=
  match pick q with
  | some x => x :: l
  | none => l

noncomputable def withTrace : QueryImpl spec (StateT (σ × List Query) ProbComp) := fun q s =>
  (fun x => (x.1,x.2,extend pick q s.2)) <$> (impl q).run s.1

noncomputable def charge (f : Query → ENNReal) (q : spec.Domain) (_ : σ) : ENNReal :=
  match pick q with
  | some x => f x
  | none => 0

theorem law {α : Type} (f : Query → ENNReal) (p : OracleComp spec α) (st : σ) (qs : List Query) :
    expectedValue ((simulateQ (withTrace pick impl) p).run (st,qs)) (fun r => (r.2.2.map f).sum) =
        sumRisk impl (charge pick f) p st + (qs.map f).sum := by
  induction p using OracleComp.inductionOn generalizing st qs with
  | pure a => simp [sumRisk,OracleComp.construct_pure]
  | query_bind q k ih =>
    rw [simulateQ_query_bind,StateT.run_bind]
    change expectedValue ((((fun x => (x.1,x.2,extend pick q qs)) <$> (impl q).run st) >>= fun x =>
      (simulateQ (withTrace pick impl) (k x.1)).run x.2)) _ = _
    rw [bind_map_left,expectedValue_bind]
    simp only [Function.comp_def,ih,expectedValue_add,expectedValue_const probFailure_eq_zero]
    change _ = ((charge pick f q st + expectedValue ((impl q).run st) (fun x => sumRisk impl (charge pick f) (k x.1) x.2)) + (qs.map f).sum)
    have count : ((extend pick q qs).map f).sum = charge pick f q st + (qs.map f).sum := by
      cases h : pick q <;> simp [extend,charge,h]
    rw [count]; ac_rfl

end ShrincsGolfCandidate.BigRung.SecBase.PublicTrace
#print axioms ShrincsGolfCandidate.BigRung.SecBase.PublicTrace.law
