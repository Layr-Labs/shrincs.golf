import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointOuter
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointCompareSign
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointProposalComparison
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointDrawnWords

namespace ShrincsGolfCandidate.Sparse2928.FullSecurity
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3 V3.Requests V3.BlindCore JointSecurity
open V3.SecPlanting (structuredQueries)
open scoped ENNReal
set_option maxHeartbeats 450000
set_option maxRecDepth 16000
attribute [local irreducible] fullSet JointFootprint.gameFootprint JointCost.wordFootprint
  JointCost.drawn JointCost.calls JointCost.bindingHit JointCoupling.Comparison JointCoupling.Tables.complete
  proposal separatedRun withPlanting JointVerify.Event

private noncomputable def additional (a : Adversary Images.sizes) (Q : Nat) : Finset Query :=
  (structuredQueries ∪ JointFootprint.gameFootprint a) ∪ JointCost.wordFootprint a Q

private theorem covers (a : Adversary Images.sizes) (Q : Nat) (more : Finset Query) :
    let E:=fullSet a (more ∪ additional a Q)
    structuredQueries⊆E ∧ JointFootprint.gameFootprint a⊆E ∧ JointCost.wordFootprint a Q⊆E := by
  intro E
  have big : additional a Q⊆E := by
    unfold E fullSet
    exact Finset.Subset.trans Finset.subset_union_right
      (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right)
  refine ⟨?_,?_,Finset.Subset.trans Finset.subset_union_right big⟩
  · exact Finset.Subset.trans Finset.subset_union_left (Finset.Subset.trans Finset.subset_union_left big)
  · exact Finset.Subset.trans Finset.subset_union_right (Finset.Subset.trans Finset.subset_union_left big)

def FrameBound : Prop :=
  ∀(E:Finset Query)(a:Adversary Images.sizes)(Q:Nat),JointCost.wordFootprint a Q⊆E →
    Pr[JointCost.bindingHit | JointCost.drawn E a Q] ≤ expectedValue (JointCost.drawn E a Q)
      (fun z=>((JointCost.calls z).map UpperSecurity.circuitRate).sum)

/-- Security of the submitted programs on the transmitted 2,926-byte signatures. The adversary is
    lifted to the internal 2,928-byte format, where the whole analysis takes place. -/
theorem security_of_frames (ref : NativeSigningVerification) (frame : FrameBound) :
    Images.publicSubmission.Security := by
  intro a0 Q _
  change Adversary Images.publicSizes at a0
  by_cases paid : 364031≤Q
  · by_cases small : Q<2^127
    · let a:=liftAdversary a0
      let extra:=publicFootprint a0 ∪ additional a Q
      let E:=fullSet a extra
      have cov:=covers a Q (publicFootprint a0)
      have all:structuredQueries⊆E:=cov.1
      have fields:JointCost.wordFootprint a Q⊆E:=cov.2.2
      have comparison (x:JointCost.Tables E) (sk:SecretKey) :=
        let t:=JointOuter.world all sk x
        JointVerify.compare_proposal t (fun {α}=>@JointCoupling.compare_sign E α t) Q a
          (JointFootprint.game_covers a E (JointVerify.pk t) cov.2.1)
      have physical:=physical_planted ref a0 (additional a Q) Q
      have split : Pr[JointOuter.Success Q | withPlanting a extra]=Pr[JointOuter.Success Q | separatedRun a extra] := by
        calc
          _ = probEvent (evalSPMF (withPlanting a extra)) (JointOuter.Success Q) := (probEvent_evalSPMF ..).symm
          _ = probEvent (evalSPMF (separatedRun a extra)) (JointOuter.Success Q) := congrArg (fun p=>probEvent p (JointOuter.Success Q)) (separated_law a extra)
          _ = _ := probEvent_evalSPMF ..
      have sep:=JointOuter.separated a extra Q paid all (fun _=>comparison)
      have fee:=JointCost.drawn_bad E a Q paid small (fun _=>0) (JointCost.drawn_word E a Q _ fields) (frame E a Q fields)
      exact physical.trans (le_of_eq split |>.trans (sep.trans fee))
    · refine probEvent_le_one.trans ?_
      rw [SECURITY_BITS,div_eq_mul_inv]
      have lower:(2:ENNReal)^(127:Nat)≤(Q:ENNReal):=by exact_mod_cast Nat.le_of_not_gt small
      have notZero:(2:ENNReal)^(127:Nat)≠0:=pow_ne_zero _ (by norm_num)
      have finite:(2:ENNReal)^(127:Nat)≠⊤:=ENNReal.pow_ne_top (by norm_num)
      exact (ENNReal.mul_inv_cancel notZero finite).ge.trans (mul_le_mul' lower le_rfl)
  · rw [below_keygen ref a0 Q (by omega)]
    exact zero_le

end ShrincsGolfCandidate.Sparse2928.FullSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.FullSecurity.security_of_frames
