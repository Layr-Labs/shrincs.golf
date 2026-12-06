import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q30
import ShrincsGolfCandidate.RhoB2.CheckQ.Core

namespace ShrincsGolfCandidate.RhoB2.CheckQ

private theorem checkQFast_31 : checkQFast 31 = true := by decide +kernel

theorem checkQ_31 : checkQ 31 = true := checkQ_of_fast checkQFast_31

end ShrincsGolfCandidate.RhoB2.CheckQ
