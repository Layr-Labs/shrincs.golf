import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointIdealKey
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointIdealPost
namespace ShrincsGolfCandidate.Sparse2928.JointIdeal
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3 V3.Requests V3.Spec JointSecurity PublicSign PublicVerify
open V3.SecTransfer (calls)
open scoped ENNReal
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
set_option exponentiation.threshold 520
attribute [local irreducible] PublicSign.sign PublicVerify.verify PublicKeygen.keygen
open private specHandlers from ShrincsGolfCandidate.V3.SecTransfer
theorem score_from_spec (h : Hash) (sk : SecretKey) (a : V3Adversary) :
    winningScore <$> (SecTransfer.specGameWithKey h (JointSecurity.entries h) a sk).run 0 =
      (winningScore ∘ score) <$> idealRun h sk (proposal a (run h (PublicKeygen.keygen sk))) 364031 [] [] := by
  let pk:=run h (PublicKeygen.keygen sk)
  have proj:=idealRun_projection h sk (a pk) 364031 [] []
  simp only [List.reverse_nil,List.nil_append,id_map'] at proj
  rw [publicScore,idealScore,←proj,bind_map_left]
theorem ideal_event (h : Hash) (sk : SecretKey) (a : V3Adversary) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | (SecTransfer.specGameWithKey h (JointSecurity.entries h) a sk).run 0] =
      Pr[CutWin Won Q | idealRun h sk (proposal a (run h (PublicKeygen.keygen sk))) 364031 [] []] := by
  let event (r : Bool × Nat) := r.1 = true ∧ r.2 ≤ Q
  have unchanged (r : Bool × Nat) : event (winningScore r) ↔ event r := by
    rcases r with ⟨_ | _, u⟩ <;> simp [event, winningScore]
  rw [show Pr[event | (SecTransfer.specGameWithKey h (JointSecurity.entries h) a sk).run 0] =
      Pr[event | winningScore <$> (SecTransfer.specGameWithKey h (JointSecurity.entries h) a sk).run 0] by
    rw [probEvent_map]
    exact probEvent_ext (fun r _ => (unchanged r).symm)]
  rw [score_from_spec, probEvent_map]
  apply probEvent_ext
  intro z _
  exact (unchanged (score z)).trans (score_event Q z)


end ShrincsGolfCandidate.Sparse2928.JointIdeal
#print axioms ShrincsGolfCandidate.Sparse2928.JointIdeal.ideal_event
