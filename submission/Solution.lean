-- Modified from Yukon 6d5b009a (jackylee0424). Updated the exact image sizes.
import ShrincsGolf
import ShrincsGolfCandidate.Match.SkelSolution

namespace ShrincsGolf.Challenge

open ShrincsGolfCandidate.S2769.Machine

def submission : ShrincsGolf.Submission := submission69

theorem signature_bytes : submission.sizes.signature = 2755 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 31222 := by
  have hk : (submission.image .keygen).byteSize = 5972 := keygen_byteSize
  have hs : (submission.image .sign).byteSize = 17337 := sign_byteSize
  have hv : (submission.image .verify).byteSize = 7913 := verify_byteSize
  rw [hk, hs, hv]

theorem certificate : ShrincsGolf.Certificate submission 551000 :=
  ShrincsGolfCandidate.S2769.Draft.certificate_of_open ShrincsGolfCandidate.J9.ideal_secure_j9

end ShrincsGolf.Challenge
