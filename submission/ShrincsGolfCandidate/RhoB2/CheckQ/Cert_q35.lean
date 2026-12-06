import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q34
import ShrincsGolfCandidate.RhoB2.CheckQ.Core

namespace ShrincsGolfCandidate.RhoB2.CheckQ

private theorem checkQFast_35 : checkQFast 35 = true := by decide +kernel

theorem checkQ_35 : checkQ 35 = true := checkQ_of_fast checkQFast_35

end ShrincsGolfCandidate.RhoB2.CheckQ
