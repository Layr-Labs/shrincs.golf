import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointFullSecurity
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointFinalFees

namespace ShrincsGolfCandidate.Sparse2928.Final
open ShrincsGolf

theorem security : Images.submission.Security :=
  FullSecurity.security_of_frames JointCost.drawn_frame

theorem certificate : Certificate Images.submission 419435 :=
  Release.certificate security

end ShrincsGolfCandidate.Sparse2928.Final
#print axioms ShrincsGolfCandidate.Sparse2928.Final.security
#print axioms ShrincsGolfCandidate.Sparse2928.Final.certificate
