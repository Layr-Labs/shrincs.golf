import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q20
import ShrincsGolfCandidate.RhoB2.CheckQ.Core

namespace ShrincsGolfCandidate.RhoB2.CheckQ

private theorem checkQFast_21 : checkQFast 21 = true := by decide +kernel

theorem checkQ_21 : checkQ 21 = true := checkQ_of_fast checkQFast_21

end ShrincsGolfCandidate.RhoB2.CheckQ
