import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q22
import ShrincsGolfCandidate.RhoB2.CheckQ.Core

namespace ShrincsGolfCandidate.RhoB2.CheckQ

private theorem checkQFast_23 : checkQFast 23 = true := by decide +kernel

theorem checkQ_23 : checkQ 23 = true := checkQ_of_fast checkQFast_23

end ShrincsGolfCandidate.RhoB2.CheckQ
