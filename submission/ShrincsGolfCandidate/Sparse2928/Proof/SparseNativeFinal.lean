import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignRowsFold
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyComplete
import ShrincsGolfCandidate.Sparse2928.Proof.SparseNativePackage

namespace ShrincsGolfCandidate.Sparse2928.NativeFinal
open ShrincsGolf V3 PublicSign PublicVerify
open _root_.Sparse2928.CacheBounds

theorem verifierRole : NativePackage.VerifierRole :=
  fun h m pk sig => (VerifyComplete.summary h m pk sig).1

theorem verifierBound : NativePackage.VerifierBound :=
  fun m pk sig => all_fixed (VerifyComplete.bounded m pk sig)

theorem refined (row : SignOwnersRow.Contract) :
    PublicSign.CachePackage.EntryRefinement Images.layout Images.submission.image :=
  NativePackage.refined (SignRowsFold.master row) verifierRole verifierBound

theorem complete (row : SignOwnersRow.Contract) : Images.submission.Completeness :=
  NativePackage.completeness (SignRowsFold.master row) verifierRole verifierBound

theorem compressionBudgets (row : SignOwnersRow.Contract) : Images.submission.CompressionBudgets :=
  NativePackage.compressionBudgets (SignRowsFold.master row) verifierRole verifierBound

end ShrincsGolfCandidate.Sparse2928.NativeFinal

#print axioms ShrincsGolfCandidate.Sparse2928.NativeFinal.refined
#print axioms ShrincsGolfCandidate.Sparse2928.NativeFinal.complete
#print axioms ShrincsGolfCandidate.Sparse2928.NativeFinal.compressionBudgets
