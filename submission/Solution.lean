import ShrincsGolfCandidate.Sparse2928.Proof.SparseRelease
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointCertified

namespace ShrincsGolf.Challenge
open ShrincsGolfCandidate.Sparse2928

def submission : Submission := Images.submission
theorem signature_bytes : submission.sizes.signature = 2928 := rfl
theorem layout_offsets : submission.layout = {message:=48,secretKey:=0,publicKey:=32,signature:=80} := rfl
set_option maxRecDepth 18000 in
theorem algorithm_bytes : (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 17044 := by
  change Images.keygenImage.byteSize + Images.signImage.byteSize + Images.verifyImage.byteSize = 17044
  exact Images.image_bytes
theorem certificate : Certificate submission 419435 := Release.certificate ShrincsGolfCandidate.Sparse2928.Final.security
end ShrincsGolf.Challenge
