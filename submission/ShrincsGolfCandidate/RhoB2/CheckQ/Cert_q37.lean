import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q36
import ShrincsGolfCandidate.RhoB2.CheckQ.Core

namespace ShrincsGolfCandidate.RhoB2.CheckQ

private theorem checkQFast_37 : checkQFast 37 = true := by decide +kernel

theorem checkQ_37 : checkQ 37 = true := checkQ_of_fast checkQFast_37

end ShrincsGolfCandidate.RhoB2.CheckQ
