import ShrincsGolfCandidate.ShrincsRandomizerEncoding
import VCVio.ProgramLogic.Relational.SimulateQ.Epsilon

/-!
# Randomizer-oracle comparison up to an exact key guess

This compares two proof interfaces. One caches internal message-PRF requests
separately; the other identifies them with the exact public raw requests
containing the hidden key. They agree until a public request names that key.
All raw answers retain their full 256 bits, repeated requests use the cache,
and the bad flag is private proof instrumentation.

`ShrincsRandomizerRawBridge` supplies the single-raw-oracle correspondence.
`ShrincsSplitGame` expresses the adaptive functional game through this interface
and proves exact realization, including its signing log and freshness check. `ShrincsRandomizerGuessing` bounds the ideal and merged
bad-event probabilities for an independent uniform key, both after a query
cutoff and on the original execution’s actual-run budget event.
-/

namespace ShrincsGolfCandidate.ShrincsRandomizerCoupling

open ShrincsGolf OracleComp OracleSpec
open ShrincsRandomizerEncoding

set_option backward.isDefEq.respectTransparency false

abbrev SplitSpec := Input →ₒ BitVec 256
abbrev SplitWorld := unifSpec + SplitSpec
abbrev Cache := QueryCache SplitSpec

/-- `merged = true` shares internal/external aliases. `false` is the ideal
separate-cache model and its answer distribution does not use `key`. -/
noncomputable def ordinary (merged : Bool) (key : BitVec 128) :
    QueryImpl SplitWorld (StateT Cache ProbComp)
  | .inl coin => fun cache => do
      let answer ← query (spec := unifSpec) coin
      pure (answer, cache)
  | .inr input => SplitSpec.randomOracle
      (if merged then canonicalize key input else input)

theorem ordinary_coin (merged : Bool) (key : BitVec 128) (coin : unifSpec.Domain)
    (cache : Cache) :
    (ordinary merged key (.inl coin)).run cache =
      (do let answer ← query (spec := unifSpec) coin; pure (answer, cache)) := rfl

theorem ordinary_hash (merged : Bool) (key : BitVec 128) (input : Input) :
    ordinary merged key (.inr input) = SplitSpec.randomOracle
      (if merged then canonicalize key input else input) := rfl

noncomputable def flag (key : BitVec 128) : SplitWorld.Domain → Bool
  | .inl _ => false
  | .inr input => guessesKey key input

noncomputable def monitored (merged : Bool) (key : BitVec 128) :
    QueryImpl SplitWorld (StateT (Cache × Bool) ProbComp) :=
  fun q state =>
    (fun step => (step.1, step.2, state.2 || flag key q)) <$>
      (ordinary merged key q).run state.1

theorem ideal_ignores_key (key key' : BitVec 128) :
    ordinary false key = ordinary false key' := by
  funext q
  cases q with
  | inl coin => rfl
  | inr input =>
      rw [ordinary_hash, ordinary_hash]
      apply congrArg (β := StateT Cache ProbComp (BitVec 256))
        (fun input : Input => SplitSpec.randomOracle input)
      exact (if_neg (by decide : ¬ (false = true))).trans
        (if_neg (by decide : ¬ (false = true))).symm

/-- Erasing the flag leaves the complete output/cache computation unchanged. -/
theorem monitored_erases {α : Type} (merged : Bool) (key : BitVec 128)
    (program : OracleComp SplitWorld α) (cache : Cache) (bad : Bool) :
    Prod.map id Prod.fst <$>
      (simulateQ (monitored merged key) program).run (cache, bad) =
        (simulateQ (ordinary merged key) program).run cache := by
  apply map_run_simulateQ_eq_of_query_map_eq
  intro q state
  simp only [monitored, StateT.run, Functor.map_map]
  change id <$> ordinary merged key q state.1 = ordinary merged key q state.1
  exact id_map _

theorem flag_monotone (merged : Bool) (key : BitVec 128)
    (q : SplitWorld.Domain) (state : Cache × Bool) (h : state.2 = true) :
    ∀ result ∈ support ((monitored merged key q).run state), result.2.2 = true := by
  intro result hr
  change result ∈ support ((fun step => (step.1, step.2, state.2 || flag key q)) <$>
    (ordinary merged key q).run state.1) at hr
  rw [support_map, Set.mem_image] at hr
  obtain ⟨step, _, rfl⟩ := hr
  simp [h]

theorem ordinary_agrees (key : BitVec 128) (q : SplitWorld.Domain)
    (h : flag key q = false) :
    ordinary true key q = ordinary false key q := by
  cases q with
  | inl coin => rfl
  | inr input =>
      have he := canonicalize_of_no_guess key input h
      rw [ordinary_hash, ordinary_hash]
      exact congrArg (β := StateT Cache ProbComp (BitVec 256))
        (fun input : Input => SplitSpec.randomOracle input) he

theorem good_step (key : BitVec 128) (q : SplitWorld.Domain) (cache nextCache : Cache)
    (answer : SplitWorld.Range q) :
    Pr[= (answer, nextCache, false) | (monitored false key q).run (cache, false)] =
    Pr[= (answer, nextCache, false) | (monitored true key q).run (cache, false)] := by
  cases h : flag key q with
  | false =>
      simp only [monitored, StateT.run, ordinary_agrees key q h]
  | true =>
      have hz (merged : Bool) :
          Pr[= (answer, nextCache, false) |
            (monitored merged key q).run (cache, false)] = 0 := by
        apply probOutput_eq_zero_of_not_mem_support
        change (answer, nextCache, false) ∉ support
          ((fun step => (step.1, step.2, false || flag key q)) <$>
            (ordinary merged key q).run cache)
        simp only [support_map, Set.mem_image]
        rintro ⟨step, _, he⟩
        have hb := congrArg (fun result => result.2.2) he
        simp only [h, Bool.false_or, Bool.true_eq_false] at hb
      rw [hz, hz]

/-- Exact equality of the probability that the first key guess occurs. -/
theorem bad_probability_eq {α : Type} (key : BitVec 128)
    (program : OracleComp SplitWorld α) (cache : Cache) :
    Pr[fun result => result.2.2 = true |
      (simulateQ (monitored false key) program).run (cache, false)] =
    Pr[fun result => result.2.2 = true |
      (simulateQ (monitored true key) program).run (cache, false)] :=
  ProgramLogic.Relational.probEvent_output_bad_eq'
    (monitored false key) (monitored true key)
    (fun q s u s' => good_step key q s s' u)
    (flag_monotone false key) (flag_monotone true key) program cache

/-- Joint output/cache comparison. A later state-dependent verification
continuation is covered by including it in `program`. -/
theorem distance_le_key_guess {α : Type} (key : BitVec 128)
    (program : OracleComp SplitWorld α) (cache : Cache) :
    tvDist ((simulateQ (monitored false key) program).run (cache, false))
      ((simulateQ (monitored true key) program).run (cache, false)) ≤
    Pr[fun result => result.2.2 = true |
      (simulateQ (monitored false key) program).run (cache, false)].toReal :=
  ProgramLogic.Relational.tvDist_simulateQ_run_le_probEvent_output_bad
    (monitored false key) (monitored true key) program cache
    (fun q s u s' => good_step key q s s' u)
    (flag_monotone false key) (flag_monotone true key)

end ShrincsGolfCandidate.ShrincsRandomizerCoupling

#print axioms ShrincsGolfCandidate.ShrincsRandomizerCoupling.ideal_ignores_key
#print axioms ShrincsGolfCandidate.ShrincsRandomizerCoupling.monitored_erases
#print axioms ShrincsGolfCandidate.ShrincsRandomizerCoupling.bad_probability_eq
#print axioms ShrincsGolfCandidate.ShrincsRandomizerCoupling.distance_le_key_guess
