import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointFullSecurity
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointFinalFees
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointNative
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSaltRelease

namespace ShrincsGolfCandidate.Sparse2928.Final
open ShrincsGolf

theorem security : Images.publicSubmission.Security :=
  FullSecurity.security_of_frames JointSecurity.native JointCost.drawn_frame

theorem certificate : Certificate Images.publicSubmission 419450 :=
  Release.certificate security

end ShrincsGolfCandidate.Sparse2928.Final
#print axioms ShrincsGolfCandidate.Sparse2928.Final.security
#print axioms ShrincsGolfCandidate.Sparse2928.Final.certificate
