-- Hybrid signer and compact verifier adapted from altantosun, PR #849.
-- Key generator based on PR #848 with a shorter table and revised exit comparison.
import ShrincsGolf
import ShrincsGolfCandidate.Match.SkelSolution
import ShrincsGolfCandidate.Match.Machine.USearch

namespace ShrincsGolf.Challenge

def submission : ShrincsGolf.Submission := ShrincsGolfCandidate.S2769.Draft.wave2Submission69

theorem signature_bytes : submission.sizes.signature = 2756 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 21997 := by decide +kernel

theorem certificate : ShrincsGolf.Certificate submission 551200 :=
  ShrincsGolfCandidate.S2769.Draft.certificate_of_open ShrincsGolfCandidate.S2769.Machine.Sr.UO.msU

end ShrincsGolf.Challenge
