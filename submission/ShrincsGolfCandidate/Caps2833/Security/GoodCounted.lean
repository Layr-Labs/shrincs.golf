import ShrincsGolfCandidate.Caps2833.Security.GoodPhysical

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.NoFailedSessions
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist GameLog SharedCoins F5_2871.SecTransfer
open F5_2871.SecPlanting F5Caps2833.OracleSites F5Caps2833.PublicOracle PacketHybrid JointCells CoinFamily LabelSession
open scoped Classical ENNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

attribute [local irreducible] LabelSession.domain CoinFamily.real CoinFamily.liftRate KeySwitch.payoff
open private physical done from ShrincsGolfCandidate.Caps2833.Security.GoodPhysical in
open private fresh_mean from ShrincsGolfCandidate.Caps2833.Security.SharedHybrid in
open private expectedValue_const from ShrincsGolfCandidate.Caps2833.Security.Ledger in
/-- The measured physical win is covered by a trial which gives the adversary
only successful signature replies and a single global all-message failure fee. -/
theorem physical_counted (cert:Runs) (a:Adversary sizes) (Q:Nat):
 Pr[fun z=>z.1=true ∧ z.2≤Q | submission.securityExperiment a] ≤
 expectedValue (sample a) (fun plan=>liftRate (KeySwitch.payoff (LabelSession.domain a) (cleanPlan plan) Q+invoice))+FAILURE:=by
 apply (counted_shared cert a Q).trans
 unfold publicExperiment
 rw [probEvent_bind_eq_expectedValue]
 calc _ ≤ expectedValue (sample a) (fun plan=>liftRate (KeySwitch.payoff (LabelSession.domain a) (cleanPlan plan) Q+invoice)+FAILURE) :=by
        apply expectedValue_mono;intro plan
        apply (per_plan (LabelSession.domain a) (domain_spec a).2.2.1 plan Q).trans
        apply add_le_add _ le_rfl
        refine (fresh_mean (LabelSession.domain a) (domain_spec a).2.1 (cleanPlan plan) Q).le.trans ?_
        exact lift_mono (KeySwitch.armed (LabelSession.domain a) (domain_spec a).2.1 (cleanPlan plan) Q)
      _ = _ :=by rw [expectedValue_add,expectedValue_const]

#print axioms physical_counted
end
end ShrincsGolfCandidate.Caps2833.Security.NoFailedSessions
