import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q14
import ShrincsGolfCandidate.RhoB2.CheckQ.Core

namespace ShrincsGolfCandidate.RhoB2.CheckQ

private theorem checkQFast_15 : checkQFast 15 = true := by decide +kernel

theorem checkQ_15 : checkQ 15 = true := checkQ_of_fast checkQFast_15

end ShrincsGolfCandidate.RhoB2.CheckQ
