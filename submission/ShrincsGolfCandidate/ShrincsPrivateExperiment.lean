import ShrincsGolfCandidate.ShrincsPrivateGame
import ShrincsGolfCandidate.ShrincsPrivateHop
import ShrincsGolfCandidate.ShrincsSplitExperiment

/-! The combined private-PRF hop for the complete counted security experiment. -/
namespace ShrincsGolfCandidate.ShrincsPrivateExperiment
open ShrincsGolf OracleComp OracleSpec
open ShrincsPrivateEncoding ShrincsPrivateCoupling ShrincsPrivateGuessing
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Realizing a split query and then consulting the shared raw oracle is
exactly the raw handler used by the cache-coupling proof. -/
theorem shared_realize (key : SecretKey) :
    QueryImpl.compose ShrincsTranscript.shared (ShrincsPrivateGame.realize key) =
      ShrincsPrivateRawBridge.raw key := by
  funext q
  cases q with
  | inl coin =>
    change simulateQ ShrincsTranscript.shared
      (liftM (World.query (.inl coin)) : OracleComp World _) = _
    rw [simulateQ_spec_query]
    rfl
  | inr input =>
    change simulateQ ShrincsTranscript.shared
      (liftM (World.query (.inr (wire key input))) : OracleComp World _) = _
    rw [simulateQ_spec_query]
    rfl

/-- Private coins cost zero and both kinds of split hash requests cost one. -/
theorem realize_cut {α : Type} (key : SecretKey)
    (program : OracleComp SplitWorld α) (budget : Nat) :
    simulateQ (ShrincsPrivateGame.realize key)
      (ShrincsQueryCutoff.cut charge program budget) =
    ShrincsQueryCutoff.cut hashCost
      (simulateQ (ShrincsPrivateGame.realize key) program) budget := by
  induction program using OracleComp.inductionOn generalizing budget with
  | pure value => simp [ShrincsQueryCutoff.cut_pure]
  | query_bind q next ih =>
    rw [ShrincsQueryCutoff.cut_query]
    cases q with
    | inl coin =>
      simp only [charge, Nat.zero_le, if_true, Nat.sub_zero,
        simulateQ_bind, simulateQ_spec_query]
      change ((liftM (World.query (.inl coin)) : OracleComp World _) >>= _) =
        ShrincsQueryCutoff.cut hashCost
          ((liftM (World.query (.inl coin)) : OracleComp World _) >>= _) budget
      rw [ShrincsQueryCutoff.cut_query]
      simp only [hashCost, Nat.zero_le, if_true, Nat.sub_zero]
      exact bind_congr fun answer => ih answer budget
    | inr input =>
      simp only [charge]
      simp only [simulateQ_bind, simulateQ_spec_query]
      split
      · rename_i hb
        simp only [simulateQ_bind, simulateQ_spec_query]
        change ((liftM (World.query (.inr (wire key input))) : OracleComp World _) >>= _) =
          ShrincsQueryCutoff.cut hashCost
            ((liftM (World.query (.inr (wire key input))) : OracleComp World _) >>= _) budget
        rw [ShrincsQueryCutoff.cut_query]
        simp only [hashCost, hb, if_true]
        exact bind_congr fun answer => ih answer (budget - 1)
      · rename_i hb
        simp only [simulateQ_pure]
        change pure none = ShrincsQueryCutoff.cut hashCost
          ((liftM (World.query (.inr (wire key input))) : OracleComp World _) >>= _) budget
        rw [ShrincsQueryCutoff.cut_query]
        simp [hashCost, hb]

/-- Exact distributional equality at the shared-oracle boundary. -/
theorem realized_simulation {α : Type} (key : SecretKey)
    (program : OracleComp SplitWorld α) :
    (simulateQ ShrincsTranscript.shared
      (simulateQ (ShrincsPrivateGame.realize key) program)).run' ∅ =
    (simulateQ (ordinary true key) program).run' ∅ := by
  rw [← QueryImpl.simulateQ_compose, shared_realize]
  exact ShrincsPrivateRawBridge.empty_cache_simulation key program

/-- This equality uses the contract's own countedOracle, including honest
hash calls and repeated requests that are already cached. -/
theorem realized_budget_event (key : SecretKey)
    (program : OracleComp SplitWorld Bool) (budget : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ budget |
      (simulateQ countedOracle (simulateQ (ShrincsPrivateGame.realize key) program)).run.run' ∅] =
    Pr[fun result => result = some true |
      (simulateQ (ordinary true key) (ShrincsQueryCutoff.cut charge program budget)).run' ∅] := by
  rw [← ShrincsSecurityCutoff.win_within_budget]
  have h := congrArg (fun computation => Pr[fun result => result = some true | computation])
    (ShrincsSplitExperiment.shared_output (ShrincsQueryCutoff.cut hashCost
      (simulateQ (ShrincsPrivateGame.realize key) program) budget) ∅)
  simp only [probEvent_map, Function.comp_def] at h
  rw [h, ← realize_cut, realized_simulation]

/-- The independent oracle game contains no secret key. The budget counts
all hash requests from keygen, signing, the adversary and final verification. -/
noncomputable def ideal (adversary : Adversary ShrincsPrivateGame.sizes) (budget : Nat) :
    ProbComp (Option Bool × Cache) :=
  (simulateQ (ordinary false 0)
    (ShrincsQueryCutoff.cut charge (ShrincsPrivateGame.game adversary) budget)).run ∅

/-- Replacing both keyed PRFs costs at most Q / 2^128 in the contract's
actual-run budget event. No global adversarial query cap is assumed. -/
theorem functional_hop (adversary : Adversary ShrincsPrivateGame.sizes) (budget : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ budget |
      ShrincsSecurityGame.experiment (ShrincsContract.program ShrincsMachine.publicSeed) adversary] ≤
    Pr[fun r => r.1 = some true | ideal adversary budget] +
      (budget : ENNReal) * ((2 : ENNReal) ^ (128 : Nat))⁻¹ := by
  rw [ShrincsSplitExperiment.experiment_samples_secret]
  have h := ShrincsPrivateHop.ordinary_cut_event_le
    (ShrincsPrivateGame.game adversary) ∅ budget (fun r => r.1 = some true)
  have he (key : SecretKey) :
      Pr[fun r => r.1 = true ∧ r.2 ≤ budget |
        (simulateQ countedOracle (ShrincsPrivateGame.rawGame key adversary)).run.run' ∅] =
      Pr[fun r => r.1 = some true |
        (simulateQ (ordinary true key)
          (ShrincsQueryCutoff.cut charge (ShrincsPrivateGame.game adversary) budget)).run ∅] := by
    rw [← ShrincsPrivateGame.realize_game, realized_budget_event]
    simp only [StateT.run'_eq, probEvent_map, Function.comp_def]
  simp only [probEvent_bind_eq_tsum] at h ⊢
  change (∑' key : SecretKey, Pr[= key | $ᵗ SecretKey] *
    Pr[fun r => r.1 = true ∧ r.2 ≤ budget |
      (simulateQ countedOracle (ShrincsPrivateGame.rawGame key adversary)).run.run' ∅]) ≤ _
  simp only [he]
  refine le_trans h (add_le_add ?_ le_rfl)
  apply tsum_probOutput_mul_le_of_le ($ᵗ SecretKey)
  intro key
  rw [ideal_ignores_key key 0]
  exact le_rfl

end ShrincsGolfCandidate.ShrincsPrivateExperiment
#print axioms ShrincsGolfCandidate.ShrincsPrivateExperiment.realized_budget_event
#print axioms ShrincsGolfCandidate.ShrincsPrivateExperiment.functional_hop
