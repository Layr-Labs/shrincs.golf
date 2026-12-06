import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q33
import ShrincsGolfCandidate.RhoB2.CheckQ.Core

namespace ShrincsGolfCandidate.RhoB2.CheckQ

private theorem checkQFast_34 : checkQFast 34 = true := by decide +kernel

theorem checkQ_34 : checkQ 34 = true := checkQ_of_fast checkQFast_34

end ShrincsGolfCandidate.RhoB2.CheckQ
