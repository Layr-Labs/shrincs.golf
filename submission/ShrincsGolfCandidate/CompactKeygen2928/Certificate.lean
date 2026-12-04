import ShrincsGolfCandidate.CompactKeygen2928.Refinement
import ShrincsGolfCandidate.Sparse2928.Proof.SparseRelease
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointCertified

/-! The compact key generator inherits the sparse scheme's certificate: it has the same output,
compressions and hash calls as the original key-generation image on every oracle and secret key,
and sign and verify are unchanged. -/

namespace ShrincsGolfCandidate.CompactKeygen2928.Certificate
open ShrincsGolf ShrincsGolfCandidate.Sparse2928

private theorem keygen_equivalent :
    Transfer.Equivalent Sparse2928.Images.submission Compact.keygenImage where
  output h sk := (Refinement.keygen_summary h sk).1.trans
    ((congrArg some (PublicKeygen.eval_keygen h sk)).symm.trans (KeygenComplete.summary h sk).1.symm)
  compressions h sk :=
    (Refinement.keygen_summary h sk).2.1.trans (KeygenComplete.summary h sk).2.1.symm
  calls h sk :=
    (Refinement.keygen_summary h sk).2.2.1.trans (KeygenComplete.summary h sk).2.2.1.symm

theorem certificate : Certificate Compact.submission 419435 :=
  Transfer.certificate keygen_equivalent (Release.certificate Final.security) Compact.admission
    (fun h sk => (Refinement.keygen_summary h sk).2.2.2)

end ShrincsGolfCandidate.CompactKeygen2928.Certificate
