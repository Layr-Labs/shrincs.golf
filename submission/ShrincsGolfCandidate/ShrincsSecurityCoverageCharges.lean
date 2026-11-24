import ShrincsGolfCandidate.ShrincsSecurityQueryRisk
import ShrincsGolfCandidate.ShrincsSecurityProgrammedCoverage

/-! Conditional FORS coverage risk on precisely the digest-domain public
queries of an adaptive run, even after observing its entire presampled tape. -/
namespace ShrincsGolfCandidate.ShrincsSecurityCoverageCharges
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsPrivateCoupling hiding flag
open ShrincsSecurityDigestGame ShrincsSecurityDigestBudget
open ShrincsSecurityDigestUniform ShrincsSecurityDigestCoverage ShrincsSecurityProgrammedCoverage
open ShrincsSecurityDomainRates ShrincsSecurityQueryRisk
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

def eligible (q : Query) : Bool := decide (tag q=3)
noncomputable def paid (h : History) : Marked.Domain → St → ENNReal
  | .inl (.inr (.inl q)), _ => if tag q=3 then density h else 0
  | _, _ => 0

private theorem single (h : History) (q : Marked.Domain) (s : St) :
    Pr[fun x => flag h eligible s.1 q x.1=true | (ShrincsSecurityProgrammedCoverage.advance q).run s] ≤ paid h q s := by
  classical
  obtain ⟨c,tape⟩ := s
  cases q with
  | inr key => simp [flag,paid]
  | inl w =>
    cases w with
    | inl coin => simp [flag,paid]
    | inr i =>
      cases i with
      | inr privateCall => simp [flag,paid]
      | inl q =>
        change Pr[(fun x => flag h eligible c (.inl (.inr (.inl q))) x.1=true) |
          ((fun x => (x.1,x.2,tape)) <$> (SplitSpec.randomOracle (.inl q)).run c)] ≤ _
        rw [probEvent_map,randomOracle.run_eq]
        by_cases ht : tag q=3
        · simp only [paid,ht,if_true]
          cases hc : c (.inl q) with
          | some value => simp [flag,hc,Function.comp_def]
          | none =>
            simp only [flag,hc,Function.comp_def,Option.isNone_none,Bool.true_and,eligible,ht,decide_true,
              Bool.and_true,decide_eq_true_eq,probEvent_bind_eq_tsum,probEvent_pure]
            refine le_trans ?_ (digest_probability_le h)
            rw [probEvent_eq_tsum_ite]
            apply ENNReal.tsum_le_tsum
            intro v
            by_cases hv : covered h (parse v) <;> simp [hv]
        · simp [flag,paid,eligible,Function.comp_def,ht]

/-- Every adaptive strategy and complete signing tape. The query count may
depend on that tape, while the transcript receives the tape-specific density. -/
theorem bound (h : History) {α : Type} (p : Program α) (s : St) :
    Pr[fun x => x.2.2=true | (simulateQ (ShrincsSecurityProgrammedCoverage.mon h eligible) p).run (s,false)] ≤
      sumRisk ShrincsSecurityProgrammedCoverage.advance (paid h) p s := by
  exact union ShrincsSecurityProgrammedCoverage.advance (fun q s => flag h eligible s.1 q) (paid h) p s
    (fun _ => True) trivial (fun _ _ _ _ _ => trivial) (fun q s _ => single h q s)

end ShrincsGolfCandidate.ShrincsSecurityCoverageCharges
#print axioms ShrincsGolfCandidate.ShrincsSecurityCoverageCharges.bound
