import ShrincsGolfCandidate.BigRung.GroupedMachine
import ShrincsGolfCandidate.BigRung.M.Main.TraceFacts

namespace ShrincsGolfCandidate.BigRung.GroupedCertificate
open ShrincsGolf

/-- The grouped signature size changes neither key loading nor the public-key buffer. -/
theorem keygen_run (sk : SecretKey) :
    submission.run .keygen sk = Skeleton.submission.run .keygen sk := rfl

theorem keygenFacts : ProgramFacts .keygen where
  output h sk := M.Main.keygenFacts.output h sk
  trace h sk := M.Main.keygenFacts.trace h sk
  termination h sk := M.Main.keygenFacts.termination h sk

end ShrincsGolfCandidate.BigRung.GroupedCertificate
