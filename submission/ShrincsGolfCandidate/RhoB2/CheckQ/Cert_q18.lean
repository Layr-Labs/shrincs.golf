import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q17
import ShrincsGolfCandidate.RhoB2.CheckQ.Core

namespace ShrincsGolfCandidate.RhoB2.CheckQ

private theorem checkQFast_18 : checkQFast 18 = true := by decide +kernel

theorem checkQ_18 : checkQ 18 = true := checkQ_of_fast checkQFast_18

end ShrincsGolfCandidate.RhoB2.CheckQ
