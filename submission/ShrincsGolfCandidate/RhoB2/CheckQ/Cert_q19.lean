import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q18
import ShrincsGolfCandidate.RhoB2.CheckQ.Core

namespace ShrincsGolfCandidate.RhoB2.CheckQ

private theorem checkQFast_19 : checkQFast 19 = true := by decide +kernel

theorem checkQ_19 : checkQ 19 = true := checkQ_of_fast checkQFast_19

end ShrincsGolfCandidate.RhoB2.CheckQ
