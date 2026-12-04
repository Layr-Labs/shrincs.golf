import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointVerifierContinuation
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointInduction
namespace ShrincsGolfCandidate.Sparse2928.JointVerify
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist JointSecurity JointCoupling
open JointFootprint (QueryCover)
variable {E:Finset Query}
set_option maxHeartbeats 260000
set_option maxRecDepth 7500

theorem proposal_eq (t:Tables E) (a:Adversary Images.sizes):
    proposal a (pk t)=a (pk t) >>= continuation t:=by
  unfold proposal
  apply congrArg (fun f=>a (pk t) >>= f);funext x
  cases x with
  | none=>rfl
  | some f=>
    let ask:=liftPublic (PublicVerify.verify f.message (pk t) f.signature)
    let ret:Option Unit→JointIdeal.GameOutput:=fun v=>(some f,v.isSome)
    change (ask >>= fun v=>pure (ret v))=ret <$> ask
    exact (map_eq_pure_bind ..).symm

theorem compare_proposal (t:Tables E) (signing:SigningStep t) (Q:Nat) (a:Adversary Images.sizes)
    (cover:QueryCover E (proposal a (pk t))):
    Comparison t Q JointIdeal.Won (Event t) (proposal a (pk t)):=by
  rw [proposal_eq] at cover ⊢
  exact compare_bind t signing Q JointIdeal.Won (Event t) (includes t) (a (pk t)) (continuation t)
    (fun x c=>sharpen_comparison t Q x (weak_comparison t signing Q JointIdeal.Won _ c)) cover
end ShrincsGolfCandidate.Sparse2928.JointVerify
#print axioms ShrincsGolfCandidate.Sparse2928.JointVerify.compare_proposal
