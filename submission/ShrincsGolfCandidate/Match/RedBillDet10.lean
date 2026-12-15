import ShrincsGolfCandidate.Match.RedBillDet9
import ShrincsGolfCandidate.Match.J9Table92

/-! Assemble the detached simulation at the two budget ranges. The small
range pays no disclosure tail. The larger range uses both tier tails and
the checked Salt92 windows. -/
namespace ShrincsGolfCandidate.S2769.Red
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2769.Security (Q_KEYGEN Q_MIN ofQ)
open ShrincsGolfCandidate.S2795.Transfer
open J8.Extra (first disclosure)
open scoped ENNReal

section
variable
  (guard : PkF.GuardBound)
  (game_le : GameBound)
  (smallPairs : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_KEYGEN ≤ Q → Q < Q_MIN →
    PairReplay (J6.noSignAdv adv) Q)
  (largePairs : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_MIN ≤ Q → Q ≤ 2^127 →
    PairReplay adv Q)
  (points : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_MIN ≤ Q → Q ≤ 2^127 →
    Pr[first manyPoints | detExp Q adv] ≤ ofQ disclosure + J7.tierTail)
  (projects : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_MIN ≤ Q → Q ≤ 2^127 →
    J7.Projects openAns adv Q)

include smallPairs in
theorem small_replay (adv : Adversary Sizes69) (Q : Nat) (hl : Q_KEYGEN ≤ Q) (hh : Q < Q_MIN) :
    J8.Extra.Replay openAns (J6.noSignAdv adv) Q 0 :=
  (smallPairs adv Q hl hh).noSign

include largePairs points in
theorem large_replay (adv : Adversary Sizes69) (Q : Nat) (hl : Q_MIN ≤ Q) (hh : Q ≤ 2^127) :
    J8.Extra.Replay openAns adv Q J7.tierTail :=
  (largePairs adv Q hl hh).full (points adv Q hl hh)

include guard game_le smallPairs

theorem small_bound (adv : Adversary Sizes69) (Q : Nat) (hq : Q < Q_MIN) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤ (Q : ℝ≥0∞) / 2^127 := by
  by_cases h : Q_KEYGEN ≤ Q
  · exact J6.security_below_two_keygen openAns J8.R1.openView (guesses_guard guard)
      (small_replay smallPairs) (reduction game_le) adv Q h hq
  · rw [security_below_keygen adv Q (lt_of_not_ge h)]
    exact bot_le

include largePairs points projects

theorem simulation : J7.Simulation :=
  ⟨guesses_guard guard, reduction game_le, small_replay smallPairs,
    large_replay largePairs points, projects⟩

theorem ideal_secure_of_bounds : IdealSecure (sizes := Sizes69) idealProgram :=
  J8.ideal_secure_j8 (simulation guard game_le smallPairs largePairs points projects)
    (J9.capOf J9.Salt92.windows) J9.winBillJ9

end
end ShrincsGolfCandidate.S2769.Red
