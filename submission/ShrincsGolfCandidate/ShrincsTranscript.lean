import ShrincsGolfCandidate.LegacyGolf

/-!
# A transcript for the contract's shared oracle

This is internal proof instrumentation. It is not given to the adversary.
Entries record the actual query and answer, including private coins. Projecting
away the transcript preserves the base computation. Summing `hashCost` over it
gives exactly the contract's counter, not an upper bound or a fresh-query count.
-/

namespace ShrincsGolfCandidate.ShrincsTranscript

open LegacyGolf OracleComp OracleSpec

set_option backward.isDefEq.respectTransparency false

abbrev Transcript := QueryLog World

def tally (log : Transcript) : Nat :=
  (log.map fun entry => hashCost entry.1).sum

@[simp] theorem tally_nil : tally [] = 0 := rfl

@[simp] theorem tally_cons (entry : (q : World.Domain) × World.Range q)
    (log : Transcript) :
    tally (entry :: log) = hashCost entry.1 + tally log := rfl

@[simp] theorem tally_append (left right : Transcript) :
    tally (left ++ right) = tally left + tally right := by
  simp [tally]

/-- The same random-oracle cache is used by every hash request, including
requests inside key generation, signing and final verification. -/
def shared : QueryImpl World (StateT (QueryCache HashSpec) ProbComp) :=
  unifFwdImpl HashSpec + HashSpec.randomOracle

def traced : QueryImpl World (WriterT Transcript (StateT (QueryCache HashSpec) ProbComp)) :=
  shared.withLogging

/-- This algebraic equality holds for every handler, hence also for cached
handlers and for adaptive continuations that depend on the full answer. -/
theorem tally_simulate {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl World m) {α : Type} (program : OracleComp World α) :
    (fun result => (result.1, Multiplicative.ofAdd (tally result.2))) <$>
      (simulateQ impl.withLogging program).run =
      (simulateQ (impl.withAddCost hashCost) program).run := by
  induction program using OracleComp.inductionOn with
  | pure value => simp [tally]
  | query_bind q next ih =>
      rw [simulateQ_query_bind, simulateQ_query_bind]
      change (fun result => (result.1, Multiplicative.ofAdd (tally result.2))) <$>
        (impl.withLogging q >>= fun u => simulateQ impl.withLogging (next u)).run =
        (impl.withAddCost hashCost q >>=
          fun u => simulateQ (impl.withAddCost hashCost) (next u)).run
      simp only [WriterT.run_bind', WriterT.run_bind, QueryImpl.run_withLogging_apply,
        QueryImpl.withAddCost_apply, AddWriterT.run_addTell, WriterT.run_liftM,
        map_bind, bind_assoc, pure_bind, Functor.map_map, bind_map_left]
      congr 1
      funext answer
      rw [← ih answer]
      simp [Functor.map_map, tally, Function.comp_def]

/-- Erasing the internal transcript preserves both observable output and
the shared cache; no independence assumptions on queries are needed. -/
theorem erase {α : Type} (program : OracleComp World α) :
    Prod.fst <$> (simulateQ traced program).run = simulateQ shared program :=
  QueryImpl.fst_map_run_withLogging shared program

/-- Exact counter preservation before discarding the final cache. -/
theorem counted {α : Type} (program : OracleComp World α) :
    (fun result => (result.1, Multiplicative.ofAdd (tally result.2))) <$>
      (simulateQ traced program).run = (simulateQ countedOracle program).run :=
  tally_simulate shared program

def run {α : Type} (program : OracleComp World α) : ProbComp (α × Transcript) :=
  (simulateQ traced program).run.run' ∅

/-- The equality used at the security experiment boundary, with the same
initial empty cache as the contract. -/
theorem run_counted {α : Type} (program : OracleComp World α) :
    (fun result => (result.1, tally result.2)) <$> run program =
      (simulateQ countedOracle program).run.run' ∅ := by
  have h := congrArg (fun computation => computation.run' ∅) (counted program)
  simp only [run, StateT.run'_eq, StateT.run_map, Functor.map_map] at h ⊢
  exact h

theorem run_erases {α : Type} (program : OracleComp World α) :
    Prod.fst <$> run program = (simulateQ shared program).run' ∅ := by
  have h := congrArg (fun computation => computation.run' ∅) (erase program)
  simpa only [run, StateT.run'_eq, StateT.run_map, Functor.map_map] using h

theorem counted_step (q : World.Domain) :
    (countedOracle q).run =
      (fun answer => (answer, Multiplicative.ofAdd (hashCost q))) <$> shared q := by
  simp [countedOracle, shared, QueryImpl.withAddCost_apply, WriterT.run_bind,
    AddWriterT.run_addTell, WriterT.run_liftM, Functor.map_map]

/-- Cached calls return their earlier answer but still consume one unit. -/
theorem cached_hash (cache : QueryCache HashSpec) (request : Query) (answer : BitVec 256)
    (cached : cache request = some answer) :
    (countedOracle (.inr request)).run.run cache =
      pure ((answer, Multiplicative.ofAdd 1), cache) := by
  rw [counted_step, StateT.run_map]
  change (fun result => ((result.1, Multiplicative.ofAdd 1), result.2)) <$>
    (HashSpec.randomOracle request).run cache = _
  rw [randomOracle.run_eq, cached]
  rw [map_pure]

/-- Fresh and cached requests have the same unit charge. Fresh answers are
sampled once and inserted into the shared cache. -/
theorem fresh_hash (cache : QueryCache HashSpec) (request : Query)
    (fresh : cache request = none) :
    (countedOracle (.inr request)).run.run cache =
      (do let answer ← $ᵗ BitVec 256
          pure ((answer, Multiplicative.ofAdd 1), cache.cacheQuery request answer)) := by
  rw [counted_step, StateT.run_map]
  change (fun result => ((result.1, Multiplicative.ofAdd 1), result.2)) <$>
    (HashSpec.randomOracle request).run cache = _
  rw [randomOracle.run_eq, fresh]
  simp only [map_bind, map_pure]

theorem free_coin (cache : QueryCache HashSpec) (coin : unifSpec.Domain) :
    (countedOracle (.inl coin)).run.run cache =
      (do let answer ← query (spec := unifSpec) coin
          pure ((answer, Multiplicative.ofAdd 0), cache)) := by
  rw [counted_step, StateT.run_map]
  change (fun result => ((result.1, Multiplicative.ofAdd 0), result.2)) <$>
    (do let answer ← query (spec := unifSpec) coin; pure (answer, cache)) = _
  simp only [map_bind, map_pure, pure_bind]

end ShrincsGolfCandidate.ShrincsTranscript

#print axioms ShrincsGolfCandidate.ShrincsTranscript.tally_simulate
#print axioms ShrincsGolfCandidate.ShrincsTranscript.erase
#print axioms ShrincsGolfCandidate.ShrincsTranscript.counted
#print axioms ShrincsGolfCandidate.ShrincsTranscript.run_counted
#print axioms ShrincsGolfCandidate.ShrincsTranscript.cached_hash
#print axioms ShrincsGolfCandidate.ShrincsTranscript.fresh_hash
#print axioms ShrincsGolfCandidate.ShrincsTranscript.free_coin
