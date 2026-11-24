import ShrincsGolfCandidate.ShrincsSecurityBlindEvents
import ShrincsGolfCandidate.ShrincsSecurityBlindTerminal
import ShrincsGolfCandidate.ShrincsSecurityBlindAdvance
/-! Strong unforgeability of the reference program under an arbitrary adaptive adversary and a bound on all hash queries in the game. -/
namespace ShrincsGolfCandidate.ShrincsSecurityProof
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsSecurityBlindAllocation (Adv probability fee)
open ShrincsSecurityBlindEvents (keyHit advance coverage)
open ShrincsSecurityDomainRates (keyRate advanceRate bindingRate)
open ShrincsSecurityProgrammedCoverage (history)
open ShrincsSecurityCoverageTrace (perQuery)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

private theorem prequery (a : Adv) (Q n : Nat) :
    probability a Q n (fun _ => advance) ≤ fee a Q n (fun _ => advanceRate) := by
  have h := ShrincsSecurityBlindAdvance.law a Q n
  rw [probEvent_bind_eq_expectedValue,expectedValue_bind] at h
  exact h

theorem secure : ShrincsSecurityGame.Secure ShrincsSecurityGame.candidate := by
  intro a Q hp
  change _ ≤ (Q:ENNReal) / 2^127
  by_cases hm : Q ≤ 2^127
  · have terminal (t : List ShrincsSecurityLifetimeTape.Row) (ht : t.length=2^40) :
        ShrincsSecurityBlindEvents.Terminal a Q t := by
      intro g hi f key s gh hit good
      exact ShrincsSecurityBlindTerminal.terminal g hi f key a Q t s gh ht hit good
    apply (ShrincsSecurityBlindEvents.winning a Q (2^40) terminal).trans
    apply le_trans _ (ShrincsSecurityBlindAllocation.total a (2^40) Q le_rfl hp hm)
    exact add_le_add (add_le_add (add_le_add (ShrincsSecurityBlindAllocation.key a Q _)
      (prequery a Q _)) (ShrincsSecurityBlindEvents.covered a Q _)) le_rfl
  · exact probEvent_le_one.trans (ShrincsSecurityBlindAllocation.large_budget (Nat.le_of_lt (Nat.lt_of_not_ge hm)))

end ShrincsGolfCandidate.ShrincsSecurityProof
#print axioms ShrincsGolfCandidate.ShrincsSecurityProof.secure
