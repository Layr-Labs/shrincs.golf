import ShrincsGolf
import ShrincsGolfCandidate.M167_2832.SmallKeygen.Certificate

namespace ShrincsGolf.Challenge

def submission : ShrincsGolf.Submission :=
  ShrincsGolfCandidate.M167_2832.SmallKeygen.compactSubmission

theorem signature_bytes : submission.sizes.signature = 2803 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 18210 := by decide +kernel

theorem certificate : ShrincsGolf.Certificate submission 560600 := by
  unfold submission
  exact ShrincsGolfCandidate.M167_2832.SmallKeygen.certificate

end ShrincsGolf.Challenge
