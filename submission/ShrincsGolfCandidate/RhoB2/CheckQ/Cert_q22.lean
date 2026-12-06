import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q21
import ShrincsGolfCandidate.RhoB2.CheckQ.Core

namespace ShrincsGolfCandidate.RhoB2.CheckQ

private theorem checkQFast_22 : checkQFast 22 = true := by decide +kernel

theorem checkQ_22 : checkQ 22 = true := checkQ_of_fast checkQFast_22

end ShrincsGolfCandidate.RhoB2.CheckQ
