import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q29
import ShrincsGolfCandidate.RhoB2.CheckQ.Core

namespace ShrincsGolfCandidate.RhoB2.CheckQ

private theorem checkQFast_30 : checkQFast 30 = true := by decide +kernel

theorem checkQ_30 : checkQ 30 = true := checkQ_of_fast checkQFast_30

end ShrincsGolfCandidate.RhoB2.CheckQ
