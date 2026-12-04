import ShrincsGolfCandidate.V3.Selective2933Game

namespace ShrincsGolfCandidate.V3.Selective2933Game
open ShrincsGolf OracleComp OracleSpec Requests

open private tableDraw from ShrincsGolfCandidate.V3.SecTransfer in
/-- Expand only the signed/forged values on a fixed eager oracle. The sampling
domain is the physical short submission's footprint plus the caller's extra
queries, so the change of wire cannot alter an auxiliary oracle coordinate. -/
theorem public_eager (a : Adversary Images.submission.sizes) (extra : Finset Query) :
    SecTransfer.idealExperiment Images.submission Security.publicEntries a extra=
      (do let E:=SecTransfer.footprint (SecTransfer.count (Images.submission.game a) 0) ∪ extra
          let draws←tableDraw E
          let h:=SecTransfer.extend E ∅ draws
          let sk←$ᵗ SecretKey
          (SecTransfer.specGameWithKey h (Security.entries h) (liftAdversary a) sk).run 0) := by
  unfold SecTransfer.idealExperiment
  simp_rw [fixed]
  simp only [SecTransfer.specGame_run_key]

end ShrincsGolfCandidate.V3.Selective2933Game
#print axioms ShrincsGolfCandidate.V3.Selective2933Game.public_eager
