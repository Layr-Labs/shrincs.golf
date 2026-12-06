import ShrincsGolfCandidate.Fable.T1.RhoPqD180_9
import ShrincsGolfCandidate.RhoB2.CheckQ.Core

namespace ShrincsGolfCandidate.RhoB2.CheckQ

private theorem checkQFast_range_0_9 : (List.range 10).all checkQFast = true := by decide +kernel

theorem checkQ_0_9 {q : Nat} (hq : q ≤ 9) : checkQ q = true :=
  checkQ_of_fast (List.all_eq_true.1 checkQFast_range_0_9 q (List.mem_range.2 (by omega)))

end ShrincsGolfCandidate.RhoB2.CheckQ
