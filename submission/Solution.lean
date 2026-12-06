import ShrincsGolfCandidate.Caps2833.PhysicalAssembly
import ShrincsGolfCandidate.Caps2833.Security.Adaptive

namespace ShrincsGolf.Challenge

def submission : ShrincsGolf.Submission := ShrincsGolfCandidate.Caps2833.submission

theorem signature_bytes : submission.sizes.signature = 2833 := rfl
theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 906972 :=
  ShrincsGolfCandidate.Caps2833.algorithmBytes

theorem certificate : ShrincsGolf.Certificate submission 566600 :=
  ShrincsGolfCandidate.Caps2833.PhysicalEndpoints.physical_certificate
    (ShrincsGolfCandidate.Caps2833.Security.Adaptive.security
      (ShrincsGolfCandidate.Caps2833.PhysicalEndpoints.countedRuns
        ShrincsGolfCandidate.Caps2833.PhysicalEndpoints.physical))

end ShrincsGolf.Challenge
