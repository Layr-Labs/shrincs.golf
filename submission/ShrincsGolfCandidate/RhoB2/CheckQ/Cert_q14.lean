import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_10_13
import ShrincsGolfCandidate.RhoB2.CheckQ.Core

namespace ShrincsGolfCandidate.RhoB2.CheckQ

private theorem checkQFast_14 : checkQFast 14 = true := by decide +kernel

theorem checkQ_14 : checkQ 14 = true := checkQ_of_fast checkQFast_14

end ShrincsGolfCandidate.RhoB2.CheckQ
