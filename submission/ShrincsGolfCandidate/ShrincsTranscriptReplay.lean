import ShrincsGolfCandidate.ShrincsTranscript

/-! Replay a supported oracle execution using any deterministic hash agreeing
with its recorded answers. This bridges concrete functional extraction and
lazy-oracle traces without assuming a globally injective hash. -/
namespace ShrincsGolfCandidate.ShrincsTranscriptReplay

open ShrincsGolf OracleComp OracleSpec

set_option backward.isDefEq.respectTransparency false

abbrev RawLog := QueryLog HashSpec

def Agrees (hash : Hash) (log : RawLog) : Prop :=
  ∀ entry ∈ log, hash entry.1 = entry.2

theorem logged_query {α σ : Type} (impl : QueryImpl HashSpec (StateT σ ProbComp))
    (q : Query) (next : BitVec 256 → OracleComp HashSpec α) (state : σ) :
    (simulateQ impl.withLogging ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= next)).run.run state =
      ((impl q).run state >>= fun step =>
        (fun suffix => ((suffix.1.1, (⟨q, step.1⟩ : (q : HashSpec.Domain) × HashSpec.Range q) :: suffix.1.2), suffix.2)) <$>
          (simulateQ impl.withLogging (next step.1)).run.run step.2) := by
  simp only [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind,
    QueryImpl.run_withLogging_apply, StateT.run_bind, StateT.run_map,
    bind_assoc, pure_bind]
  rfl

/-- The entire adaptive functional execution is determined by its logged
answers. The deterministic hash need only agree on queries actually made. -/
theorem replay {α σ : Type} (impl : QueryImpl HashSpec (StateT σ ProbComp))
    (program : OracleComp HashSpec α) (state : σ) (result : (α × RawLog) × σ)
    (supported : result ∈ support ((simulateQ impl.withLogging program).run.run state))
    (hash : Hash) (agrees : Agrees hash result.1.2) :
    simulateQ hash program = result.1.1 := by
  induction program using OracleComp.inductionOn generalizing state result with
  | pure value =>
    simp only [simulateQ_pure, WriterT.run_pure, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl
  | query_bind q next ih =>
    rw [logged_query, mem_support_bind_iff] at supported
    obtain ⟨step, _, hs⟩ := supported
    rw [support_map, Set.mem_image] at hs
    obtain ⟨suffix, hs, rfl⟩ := hs
    have answer : hash q = step.1 := agrees ⟨q, step.1⟩ (List.mem_cons_self ..)
    have tail : Agrees hash suffix.1.2 := fun entry he => agrees entry (List.mem_cons_of_mem _ he)
    simp only [simulateQ_bind, simulateQ_spec_query]
    change simulateQ hash (next (hash q)) = suffix.1.1
    rw [answer]
    exact ih step.1 step.2 suffix hs tail

theorem cache_step (cache : QueryCache HashSpec) (q : Query)
    (step : BitVec 256 × QueryCache HashSpec)
    (supported : step ∈ support ((HashSpec.randomOracle q).run cache)) :
    (∀ request value, cache request = some value → step.2 request = some value) ∧
      step.2 q = some step.1 := by
  rw [randomOracle.run_eq] at supported
  cases hc : cache q with
  | some value =>
    simp only [hc, support_pure, Set.mem_singleton_iff] at supported
    subst step
    exact ⟨fun _ _ h => h, hc⟩
  | none =>
    simp only [hc, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
    obtain ⟨value, _, he⟩ := supported
    subst step
    exact ⟨fun _ _ h => QueryCache.le_cacheQuery cache hc h, QueryCache.cacheQuery_self ..⟩

/-- Every recorded answer remains in the final cache, and prior cache entries
are preserved throughout the adaptive run. -/
theorem final_cache {α : Type} (program : OracleComp HashSpec α)
    (cache : QueryCache HashSpec) (result : (α × RawLog) × QueryCache HashSpec)
    (supported : result ∈ support ((simulateQ HashSpec.randomOracle.withLogging program).run.run cache)) :
    (∀ request value, cache request = some value → result.2 request = some value) ∧
      (∀ entry ∈ result.1.2, result.2 entry.1 = some entry.2) := by
  induction program using OracleComp.inductionOn generalizing cache result with
  | pure value =>
    simp only [simulateQ_pure, WriterT.run_pure, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact ⟨fun _ _ h => h, by simp⟩
  | query_bind q next ih =>
    rw [logged_query, mem_support_bind_iff] at supported
    obtain ⟨step, hstep, hs⟩ := supported
    rw [support_map, Set.mem_image] at hs
    obtain ⟨suffix, hs, rfl⟩ := hs
    obtain ⟨kept, contains⟩ := cache_step cache q step hstep
    obtain ⟨preserved, coherent⟩ := ih step.1 step.2 suffix hs
    refine ⟨fun request value h => preserved request value (kept request value h), ?_⟩
    intro entry he
    rcases List.mem_cons.mp he with he | he
    · subst entry
      exact preserved q step.1 contains
    · exact coherent entry he

/-- A deterministic total hash completing the final cache. Its arbitrary
values on unqueried inputs are irrelevant to replay. -/
def complete (cache : QueryCache HashSpec) : Hash := fun q => (cache q).getD 0

theorem replay_final_cache {α : Type} (program : OracleComp HashSpec α)
    (cache : QueryCache HashSpec) (result : (α × RawLog) × QueryCache HashSpec)
    (supported : result ∈ support ((simulateQ HashSpec.randomOracle.withLogging program).run.run cache)) :
    simulateQ (complete result.2) program = result.1.1 := by
  apply replay HashSpec.randomOracle program cache result supported
  intro entry he
  simp only [complete, (final_cache program cache result supported).2 entry he, Option.getD_some]

/-- Replay preserves the entire ordered transcript, not merely the final
result. Thus query membership established for a deterministic computation
transfers to its actual lazy-oracle execution. -/
theorem replay_log {α σ : Type} (impl : QueryImpl HashSpec (StateT σ ProbComp))
    (program : OracleComp HashSpec α) (state : σ) (result : (α × RawLog) × σ)
    (supported : result ∈ support ((simulateQ impl.withLogging program).run.run state))
    (hash : Hash) (agrees : Agrees hash result.1.2) :
    (simulateQ hash.withLogging program).run = result.1 := by
  induction program using OracleComp.inductionOn generalizing state result with
  | pure value =>
    simp only [simulateQ_pure, WriterT.run_pure, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl
  | query_bind q next ih =>
    rw [logged_query, mem_support_bind_iff] at supported
    obtain ⟨step, _, hs⟩ := supported
    rw [support_map, Set.mem_image] at hs
    obtain ⟨suffix, hs, rfl⟩ := hs
    have answer : hash q = step.1 := agrees ⟨q, step.1⟩ (List.mem_cons_self ..)
    have tail : Agrees hash suffix.1.2 := fun entry he => agrees entry (List.mem_cons_of_mem _ he)
    simp only [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind,
      QueryImpl.run_withLogging_apply]
    change ((simulateQ hash.withLogging (next (hash q))).run.1,
      ⟨q, hash q⟩ :: (simulateQ hash.withLogging (next (hash q))).run.2) = _
    rw [answer, ih step.1 step.2 suffix hs tail]

theorem replay_final_log {α : Type} (program : OracleComp HashSpec α)
    (cache : QueryCache HashSpec) (result : (α × RawLog) × QueryCache HashSpec)
    (supported : result ∈ support ((simulateQ HashSpec.randomOracle.withLogging program).run.run cache)) :
    (simulateQ (complete result.2).withLogging program).run = result.1 := by
  apply replay_log HashSpec.randomOracle program cache result supported
  intro entry he
  simp only [complete, (final_cache program cache result supported).2 entry he, Option.getD_some]

end ShrincsGolfCandidate.ShrincsTranscriptReplay

#print axioms ShrincsGolfCandidate.ShrincsTranscriptReplay.replay

#print axioms ShrincsGolfCandidate.ShrincsTranscriptReplay.replay_final_cache

#print axioms ShrincsGolfCandidate.ShrincsTranscriptReplay.replay_final_log
