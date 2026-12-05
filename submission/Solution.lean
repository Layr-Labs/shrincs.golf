import ShrincsGolf
import ShrincsGolfCandidate.R2a.SolutionScaffold
import ShrincsGolfCandidate.V3.SignRefinement
import ShrincsGolfCandidate.V3.VerifyRefinement
import ShrincsGolfCandidate.R2a.SecFinish

namespace ShrincsGolf.Challenge

open ShrincsGolfCandidate.R2a
open ShrincsGolfCandidate.V3

def submission : ShrincsGolf.Submission := SolutionScaffold.submission

theorem signature_bytes : submission.sizes.signature = 2921 :=
  SolutionScaffold.signature_bytes

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 128 } :=
  SolutionScaffold.layout_offsets

set_option maxRecDepth 10000 in
theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 11364 :=
  SolutionScaffold.algorithm_bytes

theorem certificate : ShrincsGolf.Certificate submission 584200 :=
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

end ShrincsGolf.Challenge
