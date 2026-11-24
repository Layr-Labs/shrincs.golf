import ShrincsGolfCandidate.ShrincsSecurityCoverageCharges
import ShrincsGolfCandidate.ShrincsSecurityPublicTrace

namespace ShrincsGolfCandidate.ShrincsSecurityCoverageTrace
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsSecurityDigestGame ShrincsSecurityDigestCoverage ShrincsSecurityProgrammedCoverage
open ShrincsSecurityCoverageCharges ShrincsSecurityDomainRates ShrincsSecurityPublicTrace
set_option backward.isDefEq.respectTransparency false

noncomputable def perQuery (h : History) (q : Query) : ENNReal := if tag q=3 then density h else 0

theorem counted {α : Type} (h : History) (p : Program α) (s : St) :
    Pr[fun r => r.2.2=true | (simulateQ (mon h eligible) p).run (s,false)] ≤
      expectedValue ((simulateQ (withTrace ShrincsSecurityProgrammedCoverage.advance) p).run (s,[]))
        (fun r => (r.2.2.map (perQuery h)).sum) := by
  rw [law]
  simp only [List.map_nil,List.sum_nil,add_zero]
  have eq : (charge (σ:=St) (perQuery h)) = paid h := by
    funext q s
    cases q with
    | inr a => rfl
    | inl w => cases w with
      | inl coin => rfl
      | inr i => cases i <;> rfl
  rw [eq]
  exact bound h p s

end ShrincsGolfCandidate.ShrincsSecurityCoverageTrace
#print axioms ShrincsGolfCandidate.ShrincsSecurityCoverageTrace.counted
