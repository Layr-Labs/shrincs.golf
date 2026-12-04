import ShrincsGolf
import ShrincsGolfCandidate.Wct5.Machine.Images
import ShrincsGolfCandidate.Wct5.Certificate

namespace ShrincsGolf.Challenge

def submission : ShrincsGolf.Submission :=
  ShrincsGolfCandidate.Wct5.Machine.Images.submission

theorem signature_bytes : submission.sizes.signature = 3453 := by
  unfold submission
  exact ShrincsGolfCandidate.Wct5.Machine.Images.signature_bytes

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := by
  unfold submission
  exact ShrincsGolfCandidate.Wct5.Machine.Images.layout_offsets

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 5628 := by
  unfold submission
  exact ShrincsGolfCandidate.Wct5.Machine.Images.algorithm_bytes

theorem certificate : ShrincsGolf.Certificate submission 690600 := by
  unfold submission
  exact ShrincsGolfCandidate.Wct5.Certificate.certificate

end ShrincsGolf.Challenge
