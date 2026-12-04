import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointDrawnWords
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointOutputRate
namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist JointSecurity V3 V3.Requests V3.BlindCore
open scoped ENNReal
set_option maxHeartbeats 350000
set_option maxRecDepth 9500
attribute [local irreducible] live jointGame sampleTables beforeKey

def outputHit {E:Finset Query} (s:Sample E):Prop :=
  ∃q∈calls s,OutputThreat (jointLow s.1.1.lower s.1.1.upper) (WordSecurity.eager E s.1.1.ordinary) q

private def viewOutput (z:View):Prop :=
  ∃q∈liveCredit z.game,OutputThreat (jointLow z.lower z.upper) z.normal q

theorem drawn_output (E:Finset Query) (a:Adversary Images.sizes) (Q:Nat)
    (inside:wordFootprint a Q⊆E) :
    Pr[outputHit | drawn E a Q]≤expectedValue (drawn E a Q) (fun z=>((calls z).map outputFee).sum):=by
  classical
  let fee (z : View):=((liveCredit z.game).map outputFee).sum
  have dist:=sampled_view E a Q
  have p : Pr[outputHit | drawn E a Q]=Pr[viewOutput | selected E a Q] := by
    rw [←probEvent_evalSPMF (selected E a Q) viewOutput,←dist,probEvent_evalSPMF,probEvent_map];rfl
  have e : expectedValue (drawn E a Q) (fun z=>((calls z).map outputFee).sum)=
      expectedValue (selected E a Q) fee := by
    have eq:=expectedValue_congr (evalSPMF_ext_iff.mp dist) fee
    rwa [expectedValue_map] at eq
  have choose_form : selected E a Q =
      (($ᵗ SecretKey) >>= fun sk=>($ᵗ UpperWords) >>= fun uw=>($ᵗ LowerWords) >>= fun lw=>
        (fun z=>View.mk sk lw uw z.1 z.2) <$> normalTurn E (jointLow lw uw) (jointHigh lw uw) a Q) := by
    simp only [selected,map_eq_pure_bind]
  rw [p,e,choose_form]
  simp only [probEvent_bind_eq_expectedValue,SecCoverage.mean_bind,probEvent_map,expectedValue_map]
  apply expectedValue_mono;intro sk
  apply expectedValue_mono;intro uw
  apply expectedValue_mono;intro lw
  exact normal_output E a Q lw uw inside
end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.drawn_output
