import ShrincsGolfCandidate.V3.Parent2942
import ShrincsGolfCandidate.V3.CompactCertificate
namespace ShrincsGolf.Challenge
open ShrincsGolfCandidate.V3
def submission : Submission := CompactImages.submission
theorem signature_bytes : submission.sizes.signature = 2940 := rfl
theorem layout_offsets : submission.layout = {message:=48,secretKey:=0,publicKey:=32,signature:=128} := rfl
set_option maxRecDepth 18000 in
theorem algorithm_bytes : (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 7984 := by
  change CompactImages.keygenImage.byteSize + Images.signImage.byteSize + Images.verifyImage.byteSize = 7984
  rw [CompactImages.keygen_bytes,Images.sign_bytes,Images.verify_bytes]
theorem certificate : Certificate submission 588000 := CompactCertificate.certificate Parent2942.certificate
end ShrincsGolf.Challenge

#print axioms ShrincsGolf.Challenge.signature_bytes
#print axioms ShrincsGolf.Challenge.layout_offsets
#print axioms ShrincsGolf.Challenge.algorithm_bytes
#print axioms ShrincsGolf.Challenge.certificate
