import ShrincsGolfCandidate.V3.Compact2943.VerifyRole
import ShrincsGolfCandidate.V3.Compact2943.VerifyPrefix
namespace ShrincsGolfCandidate.V3.Compact2943.VerifyPublic
open ShrincsGolf OracleComp
theorem cycles : VerifyImage.submission.VerificationCycles 544400 := by
  rintro h ⟨m,pk,s⟩
  exact (VerifyRole.evaluated VerifyPrefix.recover h m pk s).2.1
theorem blocks (h : Hash) (input : Input VerifyImage.submission.sizes .verify) :
    (evalWithAnswerFn h (VerifyImage.submission.run .verify input)).compressions ≤ 2413 := by
  obtain ⟨m,pk,s⟩ := input
  exact (VerifyRole.evaluated VerifyPrefix.recover h m pk s).2.2.1
end ShrincsGolfCandidate.V3.Compact2943.VerifyPublic
#print axioms ShrincsGolfCandidate.V3.Compact2943.VerifyPublic.cycles
#print axioms ShrincsGolfCandidate.V3.Compact2943.VerifyPublic.blocks
