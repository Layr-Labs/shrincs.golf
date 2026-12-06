import ShrincsGolf
import ShrincsGolfCandidate.F139_2846.Machine.Images
import ShrincsGolfCandidate.F139_2846.Certificate

namespace ShrincsGolf.Challenge

def submission : ShrincsGolf.Submission :=
  ShrincsGolfCandidate.F139_2846.Machine.Images.submission

theorem signature_bytes : submission.sizes.signature = 2846 := by
  unfold submission
  exact ShrincsGolfCandidate.F139_2846.Machine.Images.signature_bytes

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := by
  unfold submission
  exact ShrincsGolfCandidate.F139_2846.Machine.Images.layout_offsets

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 156643 := by
  unfold submission
  exact ShrincsGolfCandidate.F139_2846.Machine.Images.algorithm_bytes

theorem certificate : ShrincsGolf.Certificate submission 569200 := by
  unfold submission
  exact ShrincsGolfCandidate.F139_2846.Certificate.certificate

end ShrincsGolf.Challenge
