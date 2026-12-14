import ShrincsGolfCandidate.Match.RedBillLaw3
import ShrincsGolfCandidate.Match.RedPkI
import ShrincsGolfCandidate.Match.RedPkK

namespace ShrincsGolfCandidate.S2769.Red
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2769.Security (Q_KEYGEN ofQ)
open ShrincsGolfCandidate.S2795.Transfer
open scoped ENNReal

theorem trees_fail_tight :
    Pr[fun w : Plant => ¬ TreesOk w.vals w.sr | $ᵗ Plant] ≤ ofQ (1 / 2 ^ 136) :=
  PkI.trees_fail_tight

theorem trees_fail :
    Pr[fun w : Plant => ¬ TreesOk w.vals w.sr | $ᵗ Plant] ≤ ofQ (33 / 10 / 2 ^ 130) :=
  PkI.trees_fail

theorem security_below_keygen (adv : Adversary Sizes69) (Q : Nat) (hQ : Q < Q_KEYGEN) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] = 0 :=
  PkK.security_below_keygen adv Q hQ

end ShrincsGolfCandidate.S2769.Red
