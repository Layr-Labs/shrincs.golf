import ShrincsGolfCandidate.Match.RedMain
import ShrincsGolfCandidate.Match.J9Table92

namespace ShrincsGolfCandidate.J9

open S2769.Red S2795.Transfer
export Salt92 (winBillJ8_of_windows)

section
variable (sim : J7.Simulation)
include sim

/-- The window bounds and a simulation imply security for the new programs. -/
theorem ideal_secure_j9_of_sim : IdealSecure (sizes := Sizes69) idealProgram :=
  J8.ideal_secure_j8 sim (capOf Salt92.windows) winBillJ9

end

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2769.Security (Q_KEYGEN Q_MIN ofQ)
open ShrincsGolfCandidate.S2795.Transfer

section
variable
  (smallPairs : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_KEYGEN ≤ Q → Q < Q_MIN →
    PairReplay (J6.noSignAdv adv) Q)
  (largePairs : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_MIN ≤ Q → Q ≤ 2^127 →
    PairReplay adv Q)

include smallPairs largePairs

theorem ideal_secure_j9_of_replay : IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure_j9_of_sim (simulation_of_replay smallPairs largePairs)

end

section
open Gate38.Joint (Coupled)
variable
  (small : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_KEYGEN ≤ Q → Q < Q_MIN →
    Coupled (J6.noSignAdv adv) Q)
  (large : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_MIN ≤ Q → Q ≤ 2^127 →
    Coupled adv Q)

include small large

theorem ideal_secure_j9_of_coupling : IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure_j9_of_sim (simulation_of_coupling small large)

end

/-- Security for the quarter-nonce programs at every positive budget. -/
theorem ideal_secure_j9 : IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure_j9_of_sim S2769.Red.sim

end ShrincsGolfCandidate.J9
