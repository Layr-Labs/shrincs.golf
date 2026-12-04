import ShrincsGolfCandidate.V3.Parent2942
namespace ShrincsGolf.Challenge
open ShrincsGolfCandidate.V3
def submission : Submission := Images.submission
theorem signature_bytes : submission.sizes.signature = 2940 := rfl
theorem layout_offsets : submission.layout = {message:=48,secretKey:=0,publicKey:=32,signature:=128} := rfl
set_option maxRecDepth 18000 in
theorem algorithm_bytes : (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 7992 := by
  change Images.keygenImage.byteSize + Images.signImage.byteSize + Images.verifyImage.byteSize = 7992
  rw [Images.keygen_bytes,Images.sign_bytes,Images.verify_bytes]
theorem certificate : Certificate submission 588000 := Parent2942.certificate
end ShrincsGolf.Challenge

#print axioms ShrincsGolf.Challenge.signature_bytes
#print axioms ShrincsGolf.Challenge.layout_offsets
#print axioms ShrincsGolf.Challenge.algorithm_bytes
#print axioms ShrincsGolf.Challenge.certificate
