import ShrincsGolfCandidate.Bgs4.Certificate

namespace ShrincsGolf.Challenge

def submission : ShrincsGolf.Submission :=
  ShrincsGolfCandidate.Bgs4.Machine.Images.shortSubmission

theorem signature_bytes : submission.sizes.signature = 2981 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

set_option maxRecDepth 8000 in
theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 8864 := by
  unfold submission ShrincsGolfCandidate.Bgs4.Machine.Images.shortSubmission
  exact ShrincsGolfCandidate.Bgs4.Machine.Images.algorithm_bytes

theorem certificate : ShrincsGolf.Certificate submission 596200 :=
  ShrincsGolfCandidate.Bgs4.Certificate.certificate

end ShrincsGolf.Challenge
