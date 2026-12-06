import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q24
import ShrincsGolfCandidate.RhoB2.CheckQ.Core

namespace ShrincsGolfCandidate.RhoB2.CheckQ

private theorem checkQFast_25 : checkQFast 25 = true := by decide +kernel

theorem checkQ_25 : checkQ 25 = true := checkQ_of_fast checkQFast_25

end ShrincsGolfCandidate.RhoB2.CheckQ
