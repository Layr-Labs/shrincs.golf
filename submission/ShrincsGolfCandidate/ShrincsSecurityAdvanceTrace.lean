import ShrincsGolfCandidate.ShrincsSecurityDigestCharges
import ShrincsGolfCandidate.ShrincsSecurityPublicTrace

namespace ShrincsGolfCandidate.ShrincsSecurityAdvanceTrace
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsPrivateCoupling
open ShrincsSecurityDigestGame ShrincsSecurityDigestAdaptive ShrincsSecurityDigestCoupled
open ShrincsSecurityDigestCharges ShrincsSecurityPublicTrace ShrincsSecurityDomainRates
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option linter.constructorNameAsVariable false

private theorem eraseLedger {α : Type} (p : Program α) (st : St × List Query) :
    Prod.map id (fun s : St × List Query => (s.1.1,s.2)) <$>
      (simulateQ (withTrace impl) p).run st = (simulateQ (withTrace programmed) p).run (st.1.1,st.2) := by
  apply map_run_simulateQ_eq_of_query_map_eq
  intro q s
  simp only [withTrace,impl,StateT.run,Functor.map_map]
  rfl

theorem counted {α : Type} (p : Program α) :
    Pr[fun r => r.2.2=true | (simulateQ annotated p).run (∅,false)] ≤
      expectedValue ((simulateQ (withTrace programmed) p).run (∅,[])) (fun r => (r.2.2.map advanceRate).sum) := by
  rw [←eraseLedger p ((∅,[]),[]),expectedValue_map]
  change _ ≤ expectedValue ((simulateQ (withTrace impl) p).run ((∅,[]),[])) (fun r => (r.2.2.map advanceRate).sum)
  rw [law]
  simp only [List.map_nil,List.sum_nil,add_zero]
  have eq : (charge (σ:=St) advanceRate) = paid := by
    funext q s
    cases q with
    | inr row => rfl
    | inl w => cases w with
      | inl coin => rfl
      | inr i => cases i <;> rfl
  rw [eq]
  exact empty p

end ShrincsGolfCandidate.ShrincsSecurityAdvanceTrace
#print axioms ShrincsGolfCandidate.ShrincsSecurityAdvanceTrace.counted
