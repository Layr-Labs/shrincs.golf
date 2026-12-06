import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_q26
import ShrincsGolfCandidate.RhoB2.CheckQ.Core

namespace ShrincsGolfCandidate.RhoB2.CheckQ

private theorem checkQFast_27 : checkQFast 27 = true := by decide +kernel

theorem checkQ_27 : checkQ 27 = true := checkQ_of_fast checkQFast_27

end ShrincsGolfCandidate.RhoB2.CheckQ
