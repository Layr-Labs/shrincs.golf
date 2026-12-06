import ShrincsGolfCandidate.RhoB2.CheckQ.Cert_0_9
import ShrincsGolfCandidate.RhoB2.CheckQ.Core

namespace ShrincsGolfCandidate.RhoB2.CheckQ

private theorem checkQFast_range_10_13 : (List.range' 10 4).all checkQFast = true := by decide +kernel

theorem checkQ_10_13 {q : Nat} (hq1 : 10 ≤ q) (hq2 : q ≤ 13) : checkQ q = true :=
  checkQ_of_fast (List.all_eq_true.1 checkQFast_range_10_13 q (List.mem_range'.2 ⟨q - 10, by omega, by omega⟩))

end ShrincsGolfCandidate.RhoB2.CheckQ
