import ShrincsGolf
import ShrincsGolfCandidate.R2a.SolutionScaffold
import ShrincsGolfCandidate.V3.SignRefinement
import ShrincsGolfCandidate.V3.VerifyRefinement
import ShrincsGolfCandidate.R2a.SecFinish
import ShrincsGolfCandidate.CompactKeygenR2a.Certificate

namespace ShrincsGolf.Challenge

open ShrincsGolfCandidate.R2a
open ShrincsGolfCandidate.V3
open ShrincsGolfCandidate.CompactKeygenR2a

def submission : ShrincsGolf.Submission := Compact.submission

theorem signature_bytes : submission.sizes.signature = 2920 :=
  SolutionScaffold.signature_bytes

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 128 } :=
  SolutionScaffold.layout_offsets

set_option maxRecDepth 10000 in
theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 12252 := by
  change Compact.keygenImage.byteSize + ShrincsGolfCandidate.V3.Images.signImage.byteSize + ShrincsGolfCandidate.V3.Images.verifyImage.byteSize = _
  rw [Compact.keygen_bytes, ShrincsGolfCandidate.V3.Images.sign_bytes, ShrincsGolfCandidate.V3.Images.verify_bytes]

private theorem parent_certificate : ShrincsGolf.Certificate SolutionScaffold.submission 584000 :=
  SolutionScaffold.mkCertificateV3
    SignRefinement.sign_output
    SignRefinement.sign_compressions
    SignRefinement.sign_calls
    SignRefinement.sign_cycles
    SignRefinement.sign_queries_bounded
    VerifyRefinement.verify_output
    VerifyRefinement.verify_compressions
    VerifyRefinement.verify_calls
    VerifyRefinement.verify_cycles
    VerifyRefinement.verify_queries_bounded
    (fun href hcalls => SecFinish.r2a_security href hcalls)

theorem certificate : ShrincsGolf.Certificate submission 584000 :=
  ShrincsGolfCandidate.CompactKeygenR2a.Certificate.certificate parent_certificate

end ShrincsGolf.Challenge
