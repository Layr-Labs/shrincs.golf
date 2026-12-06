import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q35
import ShrincsGolfCandidate.RhoB2.CheckQ.Core

namespace ShrincsGolfCandidate.RhoB2.CheckQ

private theorem checkQFast_36 : checkQFast 36 = true := by decide +kernel

theorem checkQ_36 : checkQ 36 = true := checkQ_of_fast checkQFast_36

end ShrincsGolfCandidate.RhoB2.CheckQ
