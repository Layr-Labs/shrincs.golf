import ShrincsGolfCandidate.ShrincsSecurityDomainRates
import ShrincsGolfCandidate.ShrincsPrivateHop
import VCVio.EvalDist.Expectation

/-! Charge the actual adaptive ideal transcript for public guesses in the two
private frames, retaining the expectation for combination with other events. -/
namespace ShrincsGolfCandidate.ShrincsSecurityClassifiedGuessing
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsPrivateEncoding ShrincsPrivateCoupling ShrincsPrivateGuessing
set_option backward.isDefEq.respectTransparency false

noncomputable def rate : Input → ENNReal
  | .inl q => ShrincsSecurityDomainRates.keyRate q
  | .inr _ => 0

theorem single (input : Input) :
    Pr[fun key : SecretKey => guessesKey key input = true | ($ᵗ SecretKey)] ≤ rate input := by
  cases input with
  | inl q => simpa only [guessesKey, decide_eq_true_eq, rate] using ShrincsSecurityDomainRates.key q
  | inr q => simp [guessesKey,rate]

theorem transcript (inputs : List Input) :
    Pr[fun key : SecretKey => hit key inputs = true | ($ᵗ SecretKey)] ≤ (inputs.map rate).sum := by
  induction inputs with
  | nil => simp [hit]
  | cons i inputs ih =>
    simp only [hit, List.any_cons, Bool.or_eq_true,List.map_cons,List.sum_cons] at *
    exact (probEvent_or_le _ _ _).trans (add_le_add (single i) ih)

theorem ideal_trace {α : Type} (program : OracleComp SplitWorld α) (cache : Cache) :
    Pr[fun result => result.2.2 = true | (($ᵗ SecretKey) >>= fun key =>
      (simulateQ (monitored false key) program).run (cache,false))] ≤
    expectedValue ((simulateQ logged program).run (cache,[])) (fun st => (st.2.2.map rate).sum) := by
  have projection (key : SecretKey) := logged_monitored key program (cache,[])
  simp only [hit,List.any_nil] at projection
  simp_rw [← projection,map_eq_bind_pure_comp]
  rw [probEvent_bind_bind_swap,probEvent_bind_eq_expectedValue]
  apply expectedValue_mono
  intro result
  change Pr[fun out : α × Cache × Bool => out.2.2 = true | (($ᵗ SecretKey) >>=
    (pure ∘ fun key => (result.1,result.2.1,hit key result.2.2)))] ≤ _
  rw [← map_eq_bind_pure_comp,probEvent_map]
  exact transcript _

/-- For any continuation event, the loss is paid on the ideal run's own
public requests. Arbitrary private coins, signing and verifier calls are included. -/
theorem event_jump {α : Type} (program : OracleComp SplitWorld α) (cache : Cache)
    (event : α × Cache → Prop) :
    Pr[event | (($ᵗ SecretKey) >>= fun key => (simulateQ (ordinary true key) program).run cache)] ≤
    Pr[event | (($ᵗ SecretKey) >>= fun key => (simulateQ (ordinary false key) program).run cache)] +
    expectedValue ((simulateQ logged program).run (cache,[])) (fun st => (st.2.2.map rate).sum) := by
  refine le_trans ?_ (add_le_add le_rfl (ideal_trace program cache))
  simp only [probEvent_bind_eq_tsum, ← ENNReal.tsum_add, ← mul_add]
  apply ENNReal.tsum_le_tsum
  intro k
  apply mul_le_mul' le_rfl
  simpa only [ShrincsPrivateHop.erase_event] using ShrincsPrivateHop.event_le k program cache event

end ShrincsGolfCandidate.ShrincsSecurityClassifiedGuessing
#print axioms ShrincsGolfCandidate.ShrincsSecurityClassifiedGuessing.event_jump
