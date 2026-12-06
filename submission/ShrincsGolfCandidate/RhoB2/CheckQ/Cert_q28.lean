import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q27
import ShrincsGolfCandidate.RhoB2.CheckQ.Core

namespace ShrincsGolfCandidate.RhoB2.CheckQ

private theorem checkQFast_28 : checkQFast 28 = true := by decide +kernel

theorem checkQ_28 : checkQ 28 = true := checkQ_of_fast checkQFast_28

end ShrincsGolfCandidate.RhoB2.CheckQ
