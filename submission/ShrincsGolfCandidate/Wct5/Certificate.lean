import ShrincsGolfCandidate.Wct5.GroupedMachineCertificate
import ShrincsGolfCandidate.Wct5.GroupedCertificateBridge
import ShrincsGolfCandidate.Wct5.GroupedFastOutput
import ShrincsGolfCandidate.Wct5.Machine.BuildTree
import ShrincsGolfCandidate.Wct5.Machine.SignProof
import ShrincsGolfCandidate.Wct5.Machine.VerifyProof

namespace ShrincsGolfCandidate.Wct5.Certificate

open ShrincsGolf ShrincsGolfCandidate.Wct5
open Machine.Images Machine.BuildTree Machine.SignProof Machine.VerifyProof

/-- End-to-end certificate for the 3,449-byte H42 grouped-counter signature. -/
theorem certificate : ShrincsGolf.Certificate submission 689800 :=
  GroupedMachineCertificate.assemble
    GroupedIdeal.honest_expand GroupedFast.eval_fast_eq
    keygen_output sign_output verify_output
    keygen_calls sign_calls verify_calls
    keygen_compressions sign_compressions verify_compressions
    keygen_termination sign_termination verify_cycles

end ShrincsGolfCandidate.Wct5.Certificate
