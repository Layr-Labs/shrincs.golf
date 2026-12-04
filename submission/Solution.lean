import ShrincsGolfCandidate.CompactKeygen2928.Certificate

namespace ShrincsGolf.Challenge
open ShrincsGolfCandidate.CompactKeygen2928

def submission : Submission := Compact.submission
theorem signature_bytes : submission.sizes.signature = 2926 := rfl
theorem layout_offsets : submission.layout = {message:=48,secretKey:=0,publicKey:=32,signature:=80} := rfl
set_option maxRecDepth 18000 in
theorem algorithm_bytes : (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 15172 := by
  change Compact.keygenImage.byteSize + ShrincsGolfCandidate.Sparse2928.Images.signImage.byteSize +
    ShrincsGolfCandidate.Sparse2928.Images.verifyImage.byteSize = 15172
  rw [Compact.keygen_bytes, ShrincsGolfCandidate.Sparse2928.Images.sign_size,
    ShrincsGolfCandidate.Sparse2928.Images.verify_size]
theorem certificate : Certificate submission 419450 := Certificate.certificate
end ShrincsGolf.Challenge
