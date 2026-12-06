import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q19
import ShrincsGolfCandidate.RhoB2.CheckQ.Core

namespace ShrincsGolfCandidate.RhoB2.CheckQ

private theorem checkQFast_20 : checkQFast 20 = true := by decide +kernel

theorem checkQ_20 : checkQ 20 = true := checkQ_of_fast checkQFast_20

end ShrincsGolfCandidate.RhoB2.CheckQ
