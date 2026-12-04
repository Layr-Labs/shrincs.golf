import ShrincsGolfCandidate.Bgs4.WidthCertificate
import ShrincsGolfCandidate.Bgs4.Machine.WidthSignComplete
import ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyComplete

namespace ShrincsGolf.Challenge

def submission : ShrincsGolf.Submission :=
  ShrincsGolfCandidate.Bgs4.Machine.WidthImages.submission

theorem signature_bytes : submission.sizes.signature = 2989 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

set_option maxRecDepth 80000 in
theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 28448 := by
  exact ShrincsGolfCandidate.Bgs4.Machine.WidthImages.algorithm_bytes

theorem certificate : ShrincsGolf.Certificate submission 597800 :=
  ShrincsGolfCandidate.Bgs4.WidthCertificate.of_roles
    ShrincsGolfCandidate.Bgs4.Machine.WidthSignComplete.joined_sign
    ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyComplete.joined_verify

end ShrincsGolf.Challenge
