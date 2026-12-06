import ShrincsGolfCandidate.Caps2833.Security.AdaptivePrice
import ShrincsGolfCandidate.Caps2833.Occupancy.RPaidCoverage

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Adaptive
open ShrincsGolf GameLog F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

theorem security (runs:LabelSession.Runs):submission.Security:=
 security_of_pool runs (Tape.selected_price HmsgPool.pick (fun _ _=>List.Subset.refl _))

#print axioms security
end
end ShrincsGolfCandidate.Caps2833.Security.Adaptive
