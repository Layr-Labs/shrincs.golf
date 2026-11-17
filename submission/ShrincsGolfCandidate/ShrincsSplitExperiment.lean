import ShrincsGolfCandidate.ShrincsSplitGame
import ShrincsGolfCandidate.ShrincsRandomizerHop
import ShrincsGolfCandidate.ShrincsSecurityCutoff

/-! Connect the split randomizer game to the contract's shared, counted oracle. -/
namespace ShrincsGolfCandidate.ShrincsSplitExperiment

open ShrincsGolf OracleComp OracleSpec
open ShrincsRandomizerEncoding ShrincsRandomizerCoupling ShrincsRandomizerGuessing
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false

/-- Realizing a split query and then consulting the shared raw oracle is
exactly the raw handler used by the cache-coupling proof. -/
theorem shared_realize (key : BitVec 128) :
    QueryImpl.compose ShrincsTranscript.shared (ShrincsSplitGame.realize key) =
      ShrincsRandomizerRawBridge.raw key := by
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
theorem realize_cut {α : Type} (key : BitVec 128)
    (program : OracleComp SplitWorld α) (budget : Nat) :
    simulateQ (ShrincsSplitGame.realize key)
      (ShrincsQueryCutoff.cut charge program budget) =
    ShrincsQueryCutoff.cut hashCost
      (simulateQ (ShrincsSplitGame.realize key) program) budget := by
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
theorem realized_simulation {α : Type} (key : BitVec 128)
    (program : OracleComp SplitWorld α) :
    (simulateQ ShrincsTranscript.shared
      (simulateQ (ShrincsSplitGame.realize key) program)).run' ∅ =
    (simulateQ (ordinary true key) program).run' ∅ := by
  rw [← QueryImpl.simulateQ_compose, shared_realize]
  exact ShrincsRandomizerRawBridge.empty_cache_simulation key program

theorem shared_output {α : Type} (program : OracleComp World α)
    (cache : QueryCache HashSpec) :
    Prod.fst <$> ShrincsQueryCutoff.run ShrincsTranscript.shared hashCost program cache =
      (simulateQ ShrincsTranscript.shared program).run' cache := by
  induction program using OracleComp.inductionOn generalizing cache with
  | pure value => simp [ShrincsQueryCutoff.run_pure]
  | query_bind q next ih =>
    rw [ShrincsQueryCutoff.run_query, simulateQ_query_bind]
    simp only [StateT.run'_eq, StateT.run_bind, map_bind, Functor.map_map]
    apply bind_congr
    intro step
    exact ih step.1 step.2

/-- This equality uses the contract's own countedOracle, including honest
hash calls and repeated requests that are already cached. -/
theorem realized_budget_event (key : BitVec 128)
    (program : OracleComp SplitWorld Bool) (budget : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ budget |
      (simulateQ countedOracle (simulateQ (ShrincsSplitGame.realize key) program)).run.run' ∅] =
    Pr[fun result => result = some true |
      (simulateQ (ordinary true key) (ShrincsQueryCutoff.cut charge program budget)).run' ∅] := by
  rw [← ShrincsSecurityCutoff.win_within_budget]
  have h := congrArg (fun computation => Pr[fun result => result = some true | computation])
    (shared_output (ShrincsQueryCutoff.cut hashCost
      (simulateQ (ShrincsSplitGame.realize key) program) budget) ∅)
  simp only [probEvent_map, Function.comp_def] at h
  rw [h, ← realize_cut, realized_simulation]

/-- The fixed-seed functional signing game satisfies the proved randomizer
hop against every adaptive adversary. Only the independent randomizer half
is averaged here; the first secret half is arbitrary. -/
theorem fixed_seed_hop (publicSeed : ShrincsSha2.Node) (seed : BitVec 128)
    (adversary : Adversary ShrincsSplitGame.sizes) (budget : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ budget |
      (($ᵗ BitVec 128) >>= fun key =>
        (simulateQ countedOracle
          (ShrincsSplitGame.rawGame publicSeed (ShrincsSecretSampling.join seed key) adversary)).run.run' ∅)] ≤
    Pr[fun r => r.1 = some true |
      (($ᵗ BitVec 128) >>= fun key =>
        (simulateQ (ordinary false key)
          (ShrincsQueryCutoff.cut charge (ShrincsSplitGame.game publicSeed seed adversary) budget)).run ∅)] +
      (budget : ENNReal) * ((2 : ENNReal) ^ (128 : Nat))⁻¹ := by
  have h := ShrincsRandomizerHop.ordinary_cut_event_le
    (ShrincsSplitGame.game publicSeed seed adversary) ∅ budget (fun r => r.1 = some true)
  simp only [probEvent_bind_eq_tsum] at h ⊢
  have he (key : BitVec 128) :
      Pr[fun r => r.1 = true ∧ r.2 ≤ budget |
        (simulateQ countedOracle
          (ShrincsSplitGame.rawGame publicSeed (ShrincsSecretSampling.join seed key) adversary)).run.run' ∅] =
      Pr[fun r => r.1 = some true |
        (simulateQ (ordinary true key)
          (ShrincsQueryCutoff.cut charge (ShrincsSplitGame.game publicSeed seed adversary) budget)).run ∅] := by
    rw [← ShrincsSplitGame.realize_game, realized_budget_event]
    simp only [StateT.run'_eq, probEvent_map, Function.comp_def]
  simpa only [he] using h

/-- Initial private coins leave both the cache and the exact call count unchanged. -/
theorem run_coins_bind {α β : Type} (coins : ProbComp α)
    (next : α → OracleComp World β) (cache : QueryCache HashSpec) :
    ShrincsQueryCutoff.run ShrincsTranscript.shared hashCost
      ((liftM coins : OracleComp World α) >>= next) cache =
    (coins >>= fun value => ShrincsQueryCutoff.run ShrincsTranscript.shared hashCost
      (next value) cache) := by
  induction coins using OracleComp.inductionOn with
  | pure value => simp
  | query_bind q rest ih =>
    simp only [liftM_bind, bind_assoc]
    change ShrincsQueryCutoff.run ShrincsTranscript.shared hashCost
      ((liftM (World.query (.inl q)) : OracleComp World _) >>= _) cache = _
    rw [ShrincsQueryCutoff.run_query]
    change ((do let value ← query (spec := unifSpec) q; pure (value, cache)) >>= _) = _
    simp only [bind_assoc, pure_bind, hashCost, Nat.zero_add]
    apply bind_congr
    intro value
    change id <$> _ = _
    rw [id_map]
    exact ih value

theorem counted_coins_bind {α β : Type} (coins : ProbComp α)
    (next : α → OracleComp World β) (cache : QueryCache HashSpec) :
    (simulateQ countedOracle ((liftM coins : OracleComp World α) >>= next)).run.run' cache =
      (coins >>= fun value => (simulateQ countedOracle (next value)).run.run' cache) := by
  simp only [← ShrincsSecurityCutoff.run_counted, run_coins_bind, map_bind]

theorem experiment_samples_secret (publicSeed : ShrincsSha2.Node)
    (adversary : Adversary ShrincsSplitGame.sizes) :
    ShrincsSecurityGame.experiment (ShrincsContract.program publicSeed) adversary =
      (($ᵗ SecretKey) >>= fun secret =>
        (simulateQ countedOracle (ShrincsSplitGame.rawGame publicSeed secret adversary)).run.run' ∅) := by
  rw [ShrincsSecurityGame.experiment, ShrincsSplitGame.contract_samples_secret,
    counted_coins_bind]

/-- Uniformly sampled 256-bit secrets are two independent 128-bit samples,
with the same ordering of halves used by the executable signer. -/
theorem sample_halves {α : Type} (next : SecretKey → ProbComp α) :
    𝒮[(($ᵗ SecretKey) >>= next)] =
    𝒮[(($ᵗ BitVec 128) >>= fun seed => ($ᵗ BitVec 128) >>= fun key =>
      next (ShrincsSecretSampling.join seed key))] := by
  have h := ShrincsSecretSampling.uniform_halves
  have hj (secret : SecretKey) :
      ShrincsSecretSampling.join (ShrincsRawSecurity.splitAnswer secret).1
        (ShrincsRawSecurity.splitAnswer secret).2 = secret :=
    ShrincsRawSecurity.splitAnswer.symm_apply_apply secret
  calc
    _ = 𝒮[((ShrincsRawSecurity.splitAnswer <$> ($ᵗ SecretKey)) >>= fun halves =>
        next (ShrincsSecretSampling.join halves.1 halves.2))] := by
      simp only [bind_map_left, hj]
    _ = 𝒮[(($ᵗ (BitVec 128 × BitVec 128)) >>= fun halves =>
        next (ShrincsSecretSampling.join halves.1 halves.2))] := by
      rw [evalSPMF_bind, evalSPMF_bind, h]
    _ = _ := by rfl

theorem sample_halves_event {α : Type} (next : SecretKey → ProbComp α) (event : α → Prop) :
    Pr[event | (($ᵗ SecretKey) >>= next)] =
    Pr[event | (($ᵗ BitVec 128) >>= fun seed => ($ᵗ BitVec 128) >>= fun key =>
      next (ShrincsSecretSampling.join seed key))] := by
  simp only [probEvent_def]
  rw [sample_halves]

/-- The randomizer hop for the complete functional security experiment,
including its actual uniform secret sampling and counted shared oracle. -/
theorem functional_hop (publicSeed : ShrincsSha2.Node)
    (adversary : Adversary ShrincsSplitGame.sizes) (budget : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ budget |
      ShrincsSecurityGame.experiment (ShrincsContract.program publicSeed) adversary] ≤
    Pr[fun r => r.1 = some true |
      (($ᵗ BitVec 128) >>= fun seed => ($ᵗ BitVec 128) >>= fun key =>
        (simulateQ (ordinary false key)
          (ShrincsQueryCutoff.cut charge (ShrincsSplitGame.game publicSeed seed adversary) budget)).run ∅)] +
      (budget : ENNReal) * ((2 : ENNReal) ^ (128 : Nat))⁻¹ := by
  rw [experiment_samples_secret, sample_halves_event]
  rw [probEvent_bind_eq_tsum, probEvent_bind_eq_tsum]
  calc
    _ ≤ ∑' seed : BitVec 128, Pr[= seed | $ᵗ BitVec 128] *
        (Pr[fun r => r.1 = some true |
          (($ᵗ BitVec 128) >>= fun key =>
            (simulateQ (ordinary false key)
              (ShrincsQueryCutoff.cut charge (ShrincsSplitGame.game publicSeed seed adversary) budget)).run ∅)] +
          (budget : ENNReal) * ((2 : ENNReal) ^ (128 : Nat))⁻¹) := by
      apply ENNReal.tsum_le_tsum
      intro seed
      exact mul_le_mul' le_rfl (fixed_seed_hop publicSeed seed adversary budget)
    _ ≤ _ := by
      simp only [mul_add, ENNReal.tsum_add]
      exact add_le_add le_rfl (tsum_probOutput_mul_le_of_le ($ᵗ BitVec 128) (fun _ => le_rfl))

end ShrincsGolfCandidate.ShrincsSplitExperiment

#print axioms ShrincsGolfCandidate.ShrincsSplitExperiment.realize_cut
#print axioms ShrincsGolfCandidate.ShrincsSplitExperiment.realized_simulation

#print axioms ShrincsGolfCandidate.ShrincsSplitExperiment.fixed_seed_hop

#print axioms ShrincsGolfCandidate.ShrincsSplitExperiment.functional_hop
