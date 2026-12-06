import ShrincsGolf
import ShrincsGolfCandidate.F5_2871.Machine.Images
import ShrincsGolfCandidate.F5_2871.Certificate

namespace ShrincsGolf.Challenge

def submission : ShrincsGolf.Submission :=
  ShrincsGolfCandidate.F5_2871.Machine.Images.submission

theorem signature_bytes : submission.sizes.signature = 2850 := by
  unfold submission
  exact ShrincsGolfCandidate.F5_2871.Machine.Images.signature_bytes

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := by
  unfold submission
  exact ShrincsGolfCandidate.F5_2871.Machine.Images.layout_offsets

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 167420 := by
  unfold submission
  exact ShrincsGolfCandidate.F5_2871.Machine.Images.algorithm_bytes

theorem certificate : ShrincsGolf.Certificate submission 570000 := by
  unfold submission
  exact ShrincsGolfCandidate.F5_2871.Certificate.certificate

end ShrincsGolf.Challenge
