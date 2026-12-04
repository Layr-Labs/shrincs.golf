import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignOwnersRow
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignRowsFold
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignFixedBound

namespace ShrincsGolfCandidate.Sparse2928.SignComplete
open ShrincsGolf V3 PublicVerify PublicSign

theorem bottom : SignMaster.Bottom := SignRowsFold.master SignOwnersRow.run

/-- On the submitted images the signer returns the transmitted form of the specified signature:
    the internal 2,928-byte wire without the two zero bytes above its 112-bit nonce. -/
theorem publicRole (h : Hash) (sk : SecretKey) (m : Message) :
    let p := sign sk m
    let native := Images.publicSubmission.run .sign (sk,m)
    let res := evalWithAnswerFn h native
    res.output = (run h p).map Wire.compact ∧ res.compressions = SignController.cost true h p ∧
      res.cycles < CYCLE_LIMIT ∧ Spec.hashCalls h native = Spec.hashCalls h p :=
  SignMaster.role_of bottom h sk m

theorem publicBounded (sk : SecretKey) (m : Message) :
    _root_.Sparse2928.CacheBounds.Fixed (Images.publicSubmission.run .sign (sk,m)) :=
  SignMaster.bounded_of bottom sk m

end ShrincsGolfCandidate.Sparse2928.SignComplete

#print axioms ShrincsGolfCandidate.Sparse2928.SignComplete.publicRole
#print axioms ShrincsGolfCandidate.Sparse2928.SignComplete.publicBounded
