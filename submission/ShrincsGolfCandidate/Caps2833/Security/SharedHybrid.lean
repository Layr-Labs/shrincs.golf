import ShrincsGolfCandidate.Caps2833.Security.SharedScore
import ShrincsGolfCandidate.Caps2833.Security.SharedPhysical

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.SharedCoins
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist GameLog F5_2871.SecTransfer
open F5Caps2833.OracleSites F5Caps2833.PublicOracle PacketHybrid JointCells CoinFamily LabelSession
open scoped ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

private theorem mean_nonneg {A:Type} [Fintype A] (f:A→ℚ) (pos:∀a,0≤f a) : 0≤mean f :=
   div_nonneg (Finset.sum_nonneg (fun a _=>pos a)) (Nat.cast_nonneg _)

open private expectation_equiv from ShrincsGolfCandidate.Caps2833.Security.PhysicalEvent in
open private tableDraw tableSampler from ShrincsGolfCandidate.F5_2871.SecTransfer in
private theorem fresh_mean (D:Finset Query) (inc:∀k x,loc k x∈D) (plan:Plan) (Q:Nat) :
 Pr[fun z=>z.1=true ∧ z.2≤Q | (tableDraw D >>= fun t=> ($ᵗ SecretKey) >>= fun sk=>
    let h:=F5_2871.SecTransfer.extend D ∅ t
    (pure (trial h (GameLog.entries h (policy h verifier)) sk plan 0) : ProbComp (Bool×Nat)))] =
 liftRate (real D inc (eventCode plan Q) QueryLimit.answer) := by
  let f (t:D→Digest) (sk:SecretKey):=indicator (QueryLimit.answer (evalWithAnswerFn (PacketHybrid.extend D t)
    (eventCode plan Q (readSeeds D inc (Salt.halves sk) t,readFamily D inc (Salt.halves sk) t))))
  have ok t sk:0≤f t sk:=by unfold f indicator;split <;>decide
  have one (g:D→BitVec 256) (sk:SecretKey):
    let h:=F5_2871.SecTransfer.extend D ∅ g
    Pr[fun z=>z.1=true ∧ z.2≤Q | (pure (trial h (GameLog.entries h (policy h verifier)) sk plan 0):ProbComp _)]
      =liftRate (f (tableEquiv D g) sk) := by
       dsimp only
       rw [table_agree]
       let h:=PacketHybrid.extend D (tableEquiv D g)
       let y:=trial h (GameLog.entries h (policy h verifier)) sk plan 0
       have same:=score_point D inc sk (tableEquiv D g) plan Q
       change win Q y=_ at same
       change Pr[fun z=>z.1=true ∧ z.2≤Q | (pure y:ProbComp _)]=_
       unfold f;rw [←same]
       by_cases good:y.1=true ∧ y.2≤Q <;> simp [win,good,liftRate,indicator]
  simp only [probEvent_bind_eq_expectedValue,one]
  letI : SampleableType (D → BitVec 256) := tableSampler D
  unfold tableDraw
  rw [expectation_equiv (tableEquiv D) (fun t=>expectedValue ($ᵗ SecretKey) (fun sk=>liftRate (f t sk)))]
  rw [CoinFamily.flip]
  change expectedValue _ (fun sk=>expectedValue _ (fun t=>liftRate (f t sk)))=_
  have inn sk:=CoinFamily.uniform (fun t=>f t sk) (fun t=>ok t sk)
  simp only [inn]
  exact CoinFamily.uniform _ (fun sk=>mean_nonneg _ (fun t=>ok t sk))

private theorem switch (D:Finset Query) (inc:∀k x,loc k x∈D) (plan:Plan) (Q:Nat) :
  liftRate (real D inc (eventCode plan Q) QueryLimit.answer) ≤ liftRate (ideal D (eventCode plan Q) QueryLimit.answer+invoice) :=
  lift_mono (finite_joint D inc (fun z l=>eventCode plan Q (z,l)) QueryLimit.answer)

attribute [local irreducible] LabelSession.domain eventCode real ideal PacketHybrid.extend

/-- The measured physical win is bounded by the ideal publicly indexed
private-coin plan with genuine independent SHA/packet/salt labels and exact
private-probe charges. Each sampled plan is independent of every secret. -/
theorem counted_public_hybrid (cert:Runs) (a:Adversary sizes) (Q:Nat) :
  Pr[fun z=>z.1=true ∧ z.2≤Q | submission.securityExperiment a] ≤
    expectedValue (sample a) (fun plan=>liftRate (ideal (domain a) (eventCode plan Q) QueryLimit.answer+invoice)) := by
   apply (counted_shared cert a Q).trans
   unfold publicExperiment
   rw [probEvent_bind_eq_expectedValue]
   apply expectedValue_mono
   intro plan
   refine (fresh_mean (domain a) (domain_spec a).2.1 plan Q).le.trans ?_
   exact switch (LabelSession.domain a) (domain_spec a).2.1 plan Q

#print axioms counted_public_hybrid
end
end ShrincsGolfCandidate.Caps2833.Security.SharedCoins
