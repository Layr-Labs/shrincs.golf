import ShrincsGolfCandidate.Caps2833.Security.JournalStrongForgery
import ShrincsGolfCandidate.Caps2833.Security.HmsgProbability

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Adaptive
open ShrincsGolf GameLog
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

/-- The probability of a fresh raw challenge covered by one independent pool
of accepted signing hashes controls the full benchmark adaptive experiment. -/
theorem security_of_pool (runs:LabelSession.Runs) (price:HmsgTape.PoolPrice):submission.Security:=by
 apply JournalSalt.security_of_probability runs
 intro a plan Q large
 exact HmsgTape.receipt_bound price (LabelSession.domain a) (NoFailedSessions.cleanPlan plan) Q

#print axioms security_of_pool
end
end ShrincsGolfCandidate.Caps2833.Security.Adaptive
