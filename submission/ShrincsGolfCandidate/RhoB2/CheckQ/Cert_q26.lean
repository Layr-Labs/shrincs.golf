import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q25
import ShrincsGolfCandidate.RhoB2.CheckQ.Core

namespace ShrincsGolfCandidate.RhoB2.CheckQ

private theorem checkQFast_26 : checkQFast 26 = true := by decide +kernel

theorem checkQ_26 : checkQ 26 = true := checkQ_of_fast checkQFast_26

end ShrincsGolfCandidate.RhoB2.CheckQ
