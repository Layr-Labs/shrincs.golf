import ShrincsGolf
import ShrincsGolfCandidate.V3.Images
import ShrincsGolfCandidate.V3.Budgets
import ShrincsGolfCandidate.V3.KeygenRefinement
import ShrincsGolfCandidate.V3.SignRefinement
import ShrincsGolfCandidate.V3.VerifyRefinement
import ShrincsGolfCandidate.V3.SecFinish

namespace ShrincsGolf.Compact2942Base

open ShrincsGolfCandidate.V3

def submission : ShrincsGolf.Submission := Images.submission

private theorem security_output_refines : Security.V3OutputRefines :=
  ⟨KeygenRefinement.keygen_output, SignRefinement.sign_output, VerifyRefinement.verify_output⟩

private theorem calls_lower_bound : Security.V3CallsLowerBound :=
  ⟨KeygenRefinement.keygen_calls, SignRefinement.sign_calls, VerifyRefinement.verify_calls⟩

theorem security_slack (slack : Nat) (hslack : 2 * slack + 1 ≤ Spec.KEYGEN_CALLS)
    (a : ShrincsGolf.Adversary submission.sizes) (Q : Nat) (enough : Spec.KEYGEN_CALLS ≤ Q) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q + slack | submission.securityExperiment a] ≤
      (Q : ENNReal) / 2 ^ SECURITY_BITS :=
  SecFinish.v3_security_slack security_output_refines calls_lower_bound slack hslack a Q enough

end ShrincsGolf.Compact2942Base
