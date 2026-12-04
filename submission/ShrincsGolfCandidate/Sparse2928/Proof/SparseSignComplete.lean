import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignOwnersRow
import ShrincsGolfCandidate.Sparse2928.Proof.SparseNativeFinal

namespace ShrincsGolfCandidate.Sparse2928.SignComplete
open ShrincsGolf V3 PublicVerify PublicSign

theorem bottom : SignMaster.Bottom := SignRowsFold.master SignOwnersRow.run

theorem role (h : Hash) (sk : SecretKey) (m : Message) :
    let p := sign sk m
    let native := Images.submission.run .sign (sk,m)
    let res := evalWithAnswerFn h native
    res.output = run h p ∧ res.compressions = SignController.cost true h p ∧
      res.cycles < CYCLE_LIMIT ∧ Spec.hashCalls h native = Spec.hashCalls h p :=
  SignMaster.role_of bottom h sk m

theorem bounded (sk : SecretKey) (m : Message) :
    _root_.Sparse2928.CacheBounds.Fixed (Images.submission.run .sign (sk,m)) :=
  SignMaster.bounded_of bottom sk m

theorem refined : PublicSign.CachePackage.EntryRefinement Images.layout Images.submission.image :=
  NativeFinal.refined SignOwnersRow.run

theorem completeness : Images.submission.Completeness := NativeFinal.complete SignOwnersRow.run

theorem compressionBudgets : Images.submission.CompressionBudgets :=
  NativeFinal.compressionBudgets SignOwnersRow.run

end ShrincsGolfCandidate.Sparse2928.SignComplete

#print axioms ShrincsGolfCandidate.Sparse2928.SignComplete.role
#print axioms ShrincsGolfCandidate.Sparse2928.SignComplete.bounded
#print axioms ShrincsGolfCandidate.Sparse2928.SignComplete.completeness
#print axioms ShrincsGolfCandidate.Sparse2928.SignComplete.compressionBudgets
