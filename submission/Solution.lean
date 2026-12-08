import ShrincsGolf
import ShrincsGolfCandidate.M167_2832.SmallKeygen.Certificate

namespace ShrincsGolf.Challenge

def submission : ShrincsGolf.Submission :=
  ShrincsGolfCandidate.M167_2832.SmallKeygen.compactSubmission

theorem signature_bytes : submission.sizes.signature = 2812 := by
  unfold submission
  exact ShrincsGolfCandidate.M167_2832.Machine.Images.signature_bytes

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := by
  unfold submission
  exact ShrincsGolfCandidate.M167_2832.Machine.Images.layout_offsets

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 18140 := by
  have h1 : (submission.image .keygen).byteSize = 532 :=
    ShrincsGolfCandidate.M167_2832.SmallKeygen.compactImage_byteSize
  have h2 : (submission.image .sign).byteSize = 10344 :=
    ShrincsGolfCandidate.M167_2832.Machine.Images.sign_byteSize
  have h3 : (submission.image .verify).byteSize = 7264 :=
    ShrincsGolfCandidate.M167_2832.Machine.Images.verify_byteSize
  omega

theorem certificate : ShrincsGolf.Certificate submission 562400 := by
  unfold submission
  exact ShrincsGolfCandidate.M167_2832.SmallKeygen.certificate

end ShrincsGolf.Challenge
