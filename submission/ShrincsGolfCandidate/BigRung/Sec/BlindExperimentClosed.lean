/-
The security obligation of the certificate, closed: `∃ E : Skeleton.BlindExperiment, Skeleton.BlindFacts E`
with no hypothesis. It is `ProofClosed.blind_experiment_open3` (the assembly of hops H1-H10 from the leaf
statements) applied to the three leaf theorems that were proved last:
`AssemblyInv.realWin`, `AssemblyRequests.requestsDigest`, `AssemblyVirtual.virtualHash`.
-/
import ShrincsGolfCandidate.BigRung.Sec.ProofClosed
import ShrincsGolfCandidate.BigRung.Sec.AssemblyInvRealWin
import ShrincsGolfCandidate.BigRung.Sec.AssemblyRequests
import ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual

namespace ShrincsGolfCandidate.BigRung.Sec.BlindExperimentClosed

open ShrincsGolfCandidate.BigRung

/-- **The blind experiment exists**: the statement of `Skeleton.blind_experiment`, proved. -/
theorem blind_experiment : ∃ E : Skeleton.BlindExperiment, Skeleton.BlindFacts E :=
  ProofClosed.blind_experiment_open3 AssemblyInv.realWin AssemblyRequests.requestsDigest
    AssemblyVirtual.virtualHash

end ShrincsGolfCandidate.BigRung.Sec.BlindExperimentClosed

#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindExperimentClosed.blind_experiment
