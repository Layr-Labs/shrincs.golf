import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q31
import ShrincsGolfCandidate.RhoB2.CheckQ.Core

namespace ShrincsGolfCandidate.RhoB2.CheckQ

private theorem checkQFast_32 : checkQFast 32 = true := by decide +kernel

theorem checkQ_32 : checkQ 32 = true := checkQ_of_fast checkQFast_32

end ShrincsGolfCandidate.RhoB2.CheckQ
