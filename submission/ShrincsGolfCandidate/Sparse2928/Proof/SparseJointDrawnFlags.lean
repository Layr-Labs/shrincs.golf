import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointFlagComparison
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointTargetsLegal
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointDrawnOutput

namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist JointSecurity V3 V3.Requests V3.BlindCore
open scoped ENNReal
set_option maxHeartbeats 350000
set_option maxRecDepth 9500
attribute [local irreducible] live inRun jointGame sampleTables

theorem table_event (E : Finset Query) (a : Adversary Images.sizes) (Q : Nat)
    (P : Tables E→Both GameValue→Prop) :
    Pr[fun z=>P z.1.1 z.1.2 | drawn E a Q] =
      expectedValue (sampleTables E) (fun t=>Pr[P t | forTables t a Q]) := by
  classical
  rw [←SecCoverage.mean_indicator]
  simp only [drawn,beforeKey,SecCoverage.mean_bind,expectedValue_map,Function.comp_def,SecCoverage.mean_const]
  simp only [SecCoverage.mean_indicator]
  have constant (t : Tables E) (z : Both GameValue) :
      Pr[fun _ : SecretKey=>P t z | $ᵗ SecretKey]=(if P t z then (1:ENNReal) else 0) := by
    by_cases hit:P t z <;> simp [hit]
  simp_rw [constant]
  exact congrArg (expectedValue (sampleTables E)) (funext (fun t=>SecCoverage.mean_indicator _ (P t)))

theorem split_binding (E : Finset Query) (a : Adversary Images.sizes) (Q : Nat) :
    Pr[bindingHit | drawn E a Q]≤
      expectedValue (sampleTables E) (fun t=>Pr[fun z=>z.2.2=true |
        inRun (jointLow t.lower t.upper) (jointHigh t.lower t.upper) (WordSecurity.eager E t.ordinary) a Q])+
      Pr[outputHit | drawn E a Q] := by
  let frame (_ : Tables E) (z : Both GameValue):=z.1.value.2.2=true
  let out (t : Tables E) (z : Both GameValue):=
    ∃q∈liveCredit z,OutputThreat (jointLow t.lower t.upper) (WordSecurity.eager E t.ordinary) q
  change Pr[fun z=>frame z.1.1 z.1.2 | drawn E a Q]≤_+Pr[fun z=>out z.1.1 z.1.2 | drawn E a Q]
  rw [table_event E a Q frame,table_event E a Q out,←expectedValue_add]
  apply expectedValue_mono;intro t
  apply flag_compare
  exact Targets.game a (jointHigh t.lower t.upper) Q

theorem rates_binding (E : Finset Query) (a : Adversary Images.sizes) (Q : Nat)
    (inside : wordFootprint a Q⊆E)
    (input : expectedValue (sampleTables E) (fun t=>Pr[fun z=>z.2.2=true |
        inRun (jointLow t.lower t.upper) (jointHigh t.lower t.upper) (WordSecurity.eager E t.ordinary) a Q])
      ≤expectedValue (drawn E a Q) (fun z=>((calls z).map inputFee).sum)) :
    Pr[bindingHit | drawn E a Q] ≤ expectedValue (drawn E a Q) (fun z=>((calls z).map UpperSecurity.circuitRate).sum) := by
  refine (split_binding E a Q).trans ((add_le_add input (drawn_output E a Q inside)).trans ?_)
  rw [←expectedValue_add]
  exact expectedValue_mono _ (fun z=>split_trace_fee (calls z))

end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.rates_binding
