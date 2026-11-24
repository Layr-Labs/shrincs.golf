import ShrincsGolfCandidate.ShrincsSecurityBlindExposure
import ShrincsGolfCandidate.ShrincsSecurityCoverageTrace

/-! The public digest replies that allow reuse of all ten selected FORS leaves. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindCoverage
open ShrincsGolf ShrincsSecurityDigestCoverage ShrincsSecurityDigestUniform
open ShrincsSecurityBlindExposure (State)

def event (h : History) (s : State) : Prop :=
  ∃ q d, (q,d) ∈ s.freshDigests ∧ covered h (parse d)

theorem initial_clear (h : History) (t : List ShrincsSecurityLifetimeTape.Row) : ¬ event h (ShrincsSecurityBlindExposure.initial t) := by simp [event,ShrincsSecurityBlindExposure.initial]

end ShrincsGolfCandidate.ShrincsSecurityBlindCoverage
