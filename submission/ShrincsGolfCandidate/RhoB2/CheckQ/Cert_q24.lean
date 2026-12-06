import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q23
import ShrincsGolfCandidate.RhoB2.CheckQ.Core

namespace ShrincsGolfCandidate.RhoB2.CheckQ

private theorem checkQFast_24 : checkQFast 24 = true := by decide +kernel

theorem checkQ_24 : checkQ 24 = true := checkQ_of_fast checkQFast_24

end ShrincsGolfCandidate.RhoB2.CheckQ
