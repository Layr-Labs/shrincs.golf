import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q15
import ShrincsGolfCandidate.RhoB2.CheckQ.Core

namespace ShrincsGolfCandidate.RhoB2.CheckQ

private theorem checkQFast_16 : checkQFast 16 = true := by decide +kernel

theorem checkQ_16 : checkQ 16 = true := checkQ_of_fast checkQFast_16

end ShrincsGolfCandidate.RhoB2.CheckQ
