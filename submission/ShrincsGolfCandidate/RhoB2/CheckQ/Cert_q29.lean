import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q28
import ShrincsGolfCandidate.RhoB2.CheckQ.Core

namespace ShrincsGolfCandidate.RhoB2.CheckQ

private theorem checkQFast_29 : checkQFast 29 = true := by decide +kernel

theorem checkQ_29 : checkQ 29 = true := checkQ_of_fast checkQFast_29

end ShrincsGolfCandidate.RhoB2.CheckQ
