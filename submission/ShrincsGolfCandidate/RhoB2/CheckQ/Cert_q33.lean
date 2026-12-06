import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q32
import ShrincsGolfCandidate.RhoB2.CheckQ.Core

namespace ShrincsGolfCandidate.RhoB2.CheckQ

private theorem checkQFast_33 : checkQFast 33 = true := by decide +kernel

theorem checkQ_33 : checkQ 33 = true := checkQ_of_fast checkQFast_33

end ShrincsGolfCandidate.RhoB2.CheckQ
