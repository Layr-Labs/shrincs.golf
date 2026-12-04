/-
GAME-F stream, relay 3: `Skeleton.blind_experiment` for the blind experiment E7 with every leaf statement that is
PROVED plugged in (workers MGA1-MGA5: `h1Cut`, `routedGame`, `logPerm`, `perOpHonest`, `perHash`, `bridgeB`,
`digestRequests`, `digestReplay`, `layerReplay`).

* **`blind_experiment_open3`**: `∃ E, BlindFacts E` under the THREE statements still open:
  `AssemblyStatements.RealWin`, `AssemblyTerminal.RequestsDigest`, `AssemblyTerminal.VirtualHash`.
* **`blind_experiment_open4`**: the same with `VirtualHash` replaced by `AssemblyReplay.HashBuild` and
  `AssemblyReplay.NoEvents` (`AssemblyReplay.virtualHash_of` with the proved replays and `perOpHonest`).
When the open statements are proved, either theorem applied to them IS `Skeleton.blind_experiment`.
-/
import ShrincsGolfCandidate.BigRung.Sec.Proof
import ShrincsGolfCandidate.BigRung.Sec.AssemblyCutProofs
import ShrincsGolfCandidate.BigRung.Sec.AssemblyHonestHash
import ShrincsGolfCandidate.BigRung.Sec.AssemblyBridge
import ShrincsGolfCandidate.BigRung.Sec.AssemblyInvRequests
import ShrincsGolfCandidate.BigRung.Sec.AssemblyReplayLayer

namespace ShrincsGolfCandidate.BigRung.Sec.ProofClosed

open ShrincsGolfCandidate.BigRung
open ShrincsGolfCandidate.BigRung.Sec.AssemblyStatements

/-- **`Skeleton.blind_experiment` under the three open statements.** -/
theorem blind_experiment_open3 (hRW : RealWin) (hRD : AssemblyTerminal.RequestsDigest)
    (hVH : AssemblyTerminal.VirtualHash) : ∃ E : Skeleton.BlindExperiment, Skeleton.BlindFacts E :=
  Proof.blind_experiment_closed' AssemblyCutProofs.h1Cut AssemblyHonest.perHash AssemblyCutProofs.routedGame
    AssemblyBridge.bridgeB AssemblyCutProofs.logPerm hVH hRW AssemblyInv.digestRequests hRD

/-- **`Skeleton.blind_experiment` under the four open statements** (`VirtualHash` split into the hash function
of the final state and the exclusion of the events). -/
theorem blind_experiment_open4 (hRW : RealWin) (hRD : AssemblyTerminal.RequestsDigest)
    (hHB : AssemblyReplay.HashBuild) (hNE : AssemblyReplay.NoEvents) :
    ∃ E : Skeleton.BlindExperiment, Skeleton.BlindFacts E :=
  blind_experiment_open3 hRW hRD
    (AssemblyReplay.virtualHash_of hHB AssemblyReplay.digestReplay AssemblyReplay.layerReplay
      AssemblyHonest.perOpHonest hNE)

end ShrincsGolfCandidate.BigRung.Sec.ProofClosed

#print axioms ShrincsGolfCandidate.BigRung.Sec.ProofClosed.blind_experiment_open3
#print axioms ShrincsGolfCandidate.BigRung.Sec.ProofClosed.blind_experiment_open4
