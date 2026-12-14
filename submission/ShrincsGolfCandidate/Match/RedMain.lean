import ShrincsGolfCandidate.Match.RedPkReplay

/-! The comparison exchanges canonical, unexamined HT leaf cells with
the detached table. The physical replay bound charges the first unbilled
guess of a hidden pair or unpublished F top in both budget ranges. -/
namespace ShrincsGolfCandidate.S2769.Red
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2769.Security (Q_KEYGEN Q_MIN ofQ)
open ShrincsGolfCandidate.S2795.Transfer

theorem guess_laws : J8.GuessLaws := guesses_guard PkF.Reset.guard

section
variable
  (smallPairs : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_KEYGEN ≤ Q → Q < Q_MIN →
    PairReplay (J6.noSignAdv adv) Q)
  (largePairs : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_MIN ≤ Q → Q ≤ 2^127 →
    PairReplay adv Q)

include smallPairs largePairs

theorem simulation_of_replay : J7.Simulation :=
  ⟨guess_laws, PkJ.reduction, small_replay smallPairs,
    large_replay largePairs (fun adv Q _ hi => points adv Q hi),
    fun adv Q _ _ => PkJ.projects adv Q⟩

end

section
open Gate38.Joint (Coupled paid)
variable
  (small : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_KEYGEN ≤ Q → Q < Q_MIN →
    Coupled (J6.noSignAdv adv) Q)
  (large : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_MIN ≤ Q → Q ≤ 2^127 →
    Coupled adv Q)

include small large

theorem simulation_of_coupling : J7.Simulation :=
  simulation_of_replay (fun adv Q lo hi => paid (small adv Q lo hi))
    (fun adv Q lo hi => paid (large adv Q lo hi))

end

/-- The same physical replay works with and without signing queries. -/
theorem pair_replay (adv : Adversary Sizes69) (Q : Nat) : PairReplay adv Q :=
  Gate38.Joint.Deal.Upper.of_replay adv Q Gate38.Joint.Deal.replay_law

theorem sim : J7.Simulation :=
  simulation_of_replay (fun adv Q _ _ => pair_replay (J6.noSignAdv adv) Q)
    (fun adv Q _ _ => pair_replay adv Q)

end ShrincsGolfCandidate.S2769.Red
