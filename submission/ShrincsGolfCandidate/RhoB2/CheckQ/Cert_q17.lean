import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q16
import ShrincsGolfCandidate.RhoB2.CheckQ.Core

namespace ShrincsGolfCandidate.RhoB2.CheckQ

private theorem checkQFast_17 : checkQFast 17 = true := by decide +kernel

theorem checkQ_17 : checkQ 17 = true := checkQ_of_fast checkQFast_17

end ShrincsGolfCandidate.RhoB2.CheckQ
