/-
GAME stream, hop H2 of `big/HOPS.md` (the secret key), file 2 of 3: identical until a key guess.

A program over the split interface `SplitWorld` (coins, and one hash oracle on
`Input = Query ⊕ PrivateInput`: public calls with their oracle input, private calls named without the key)
is run in two worlds:

* `ordinary true sk`, the game with the shared oracle: a lazy random oracle on canonical forms, so a
  public call that names a private input of `sk` gets the answer of that private call;
* `ordinary false sk`, the game with private tables: a lazy random oracle on the calls themselves, so a
  private call is answered from a table indexed by the private input and a public call that names a
  private input is answered as any other public call. Nothing in this world reads the key
  (`ideal_ignores_key`).

(`ordinary_private`, `ordinary_alias`, `ordinary_public`: which table entry each call reads; the two
worlds are told apart by a private call followed by the public call on its request, see the checks at the
end of the file.)

`monitored merged sk` runs the same world and raises a flag at every public call that names a private
input of `sk` (`flag`); the flag changes no answer (`monitored_erases`). The two monitored worlds are
identical until the flag (`good_step`, `flag_monotone`):

* `bad_probability_eq`: the flag has the same probability in both worlds;
* `distance_le_key_guess`: the joint laws of (result, final table, flag) of the two worlds are within that
  probability in total variation;
* `good_output`, `unflagged_event_eq`, `flagged_event_eq`: the two worlds give the same probability to every
  unflagged endpoint, to every event "E and no flag" and to every event "E or flag";
* `shared_le_private`: an event of the result and the final table holds under the shared oracle at most as
  often as "the event or the flag" under private tables (`shared_le_private_add`: at most as often as
  under private tables, plus the probability of the flag).

`ordinary true sk` is the contract's lazy oracle asked at the oracle input each call stands for
(`shared_eq_raw`: same law of results from related tables; `realized_eq_shared`: the program with its calls
replaced by hash calls on their oracle inputs, run with the oracle of `ShrincsGolf.countedOracle`, has the
law of results of `ordinary true sk`).

What is NOT in this file: the bound on the probability of the flag (`Sec/PrivateRate`), and the
instantiation in the security game, that is, the scheme's programs written over `SplitWorld` with the
signer's secret-key calls marked as private inputs, and the flag carried through the later hops.

No module of the reference certificate is imported. This is its `ShrincsPrivateCoupling` for the `request` of
`Sec/PrivateEncoding`, with the event forms of its `ShrincsPrivateHop` (`good_output`, `event_le`,
`erase_event`) and its `ShrincsPrivateRawBridge`.
-/
import ShrincsGolfCandidate.BigRung.Sec.PrivateEncoding
import VCVio.ProgramLogic.Relational.SimulateQ.Epsilon

namespace ShrincsGolfCandidate.BigRung.Sec.PrivateCoupling

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.BigRung.Sec.PrivateEncoding

set_option backward.isDefEq.respectTransparency false

/-! ### The two worlds -/

/-- The hash oracle of the split interface: every call, public or private, returns 256 bits. -/
abbrev SplitSpec := PrivateEncoding.Input →ₒ BitVec 256

/-- The oracles of a program over the split interface: private coins and the split hash oracle. -/
abbrev SplitWorld := unifSpec + SplitSpec

/-- The table of a lazy oracle on the split interface. -/
abbrev Cache := QueryCache SplitSpec

/-- One of the two worlds. `merged = true`, the shared oracle: a call is looked up at its canonical form,
so a public call that names a private input of `sk` and that private call share one answer.
`merged = false`, private tables: every call is looked up at itself, and the key is not used. Coins are
forwarded. -/
def ordinary (merged : Bool) (sk : SecretKey) : QueryImpl SplitWorld (StateT Cache ProbComp)
  | .inl coin => fun cache => do
      let answer ← query (spec := unifSpec) coin
      pure (answer, cache)
  | .inr input => SplitSpec.randomOracle (if merged then canonicalize sk input else input)

theorem ordinary_coin (merged : Bool) (sk : SecretKey) (coin : unifSpec.Domain) (cache : Cache) :
    (ordinary merged sk (.inl coin)).run cache =
      (do let answer ← query (spec := unifSpec) coin; pure (answer, cache)) := rfl

theorem ordinary_hash (merged : Bool) (sk : SecretKey) (input : PrivateEncoding.Input) :
    ordinary merged sk (.inr input) =
      SplitSpec.randomOracle (if merged then canonicalize sk input else input) := rfl

/-- A private call is looked up at its own entry, in both worlds. -/
theorem ordinary_private (merged : Bool) (sk : SecretKey) (x : PrivateInput) :
    ordinary merged sk (.inr (.inr x)) = SplitSpec.randomOracle (.inr x) := by
  rw [ordinary_hash]
  exact congrArg (β := StateT Cache ProbComp (BitVec 256))
    (fun input : PrivateEncoding.Input => SplitSpec.randomOracle input) (by cases merged <;> rfl)

/-- Under the shared oracle, the public call on the request of the private input `x` is looked up at
the entry of the private call `x`. -/
theorem ordinary_alias (sk : SecretKey) (x : PrivateInput) :
    ordinary true sk (.inr (.inl (request sk x))) = SplitSpec.randomOracle (.inr x) := by
  rw [ordinary_hash]
  exact congrArg (β := StateT Cache ProbComp (BitVec 256))
    (fun input : PrivateEncoding.Input => SplitSpec.randomOracle input)
    ((if_pos rfl).trans (alias_request sk x))

/-- Under private tables, a public call is looked up at its own entry, whatever it names. -/
theorem ordinary_public (sk : SecretKey) (q : Query) :
    ordinary false sk (.inr (.inl q)) = SplitSpec.randomOracle (.inl q) := by
  rw [ordinary_hash]
  exact congrArg (β := StateT Cache ProbComp (BitVec 256))
    (fun input : PrivateEncoding.Input => SplitSpec.randomOracle input) (if_neg (by decide))

/-- The world with private tables does not depend on the key. -/
theorem ideal_ignores_key (sk sk' : SecretKey) : ordinary false sk = ordinary false sk' := by
  funext q
  cases q with
  | inl coin => rfl
  | inr input =>
    rw [ordinary_hash, ordinary_hash]
    apply congrArg (β := StateT Cache ProbComp (BitVec 256))
      (fun input : PrivateEncoding.Input => SplitSpec.randomOracle input)
    exact (if_neg (by decide : ¬ (false = true))).trans (if_neg (by decide : ¬ (false = true))).symm

/-! ### The flag -/

/-- A call raises the flag when it is a public call that names a private input of `sk`. Coins and private
calls never do. -/
def flag (sk : SecretKey) : SplitWorld.Domain → Bool
  | .inl _ => false
  | .inr input => guessesKey sk input

/-- The flag is raised exactly by a public call on the request of a private input under `sk`. -/
theorem flag_eq_true_iff (sk : SecretKey) (q : SplitWorld.Domain) :
    flag sk q = true ↔ ∃ x, q = .inr (.inl (request sk x)) := by
  rcases q with coin | q | y
  · simp [flag]
  · simp only [flag, guessesKey_inl]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, h⟩
      cases h
      exact ⟨x, rfl⟩
  · simp [flag]

/-- A world with the flag: the answers and the table are those of `ordinary merged sk`; the flag is raised
by `flag sk` and stays up. -/
def monitored (merged : Bool) (sk : SecretKey) :
    QueryImpl SplitWorld (StateT (Cache × Bool) ProbComp) :=
  fun q state =>
    (fun step => (step.1, step.2, state.2 || flag sk q)) <$> (ordinary merged sk q).run state.1

/-- Erasing the flag from a monitored run leaves the run of the world: same results, same final table. -/
theorem monitored_erases {α : Type} (merged : Bool) (sk : SecretKey)
    (program : OracleComp SplitWorld α) (cache : Cache) (bad : Bool) :
    Prod.map id Prod.fst <$> (simulateQ (monitored merged sk) program).run (cache, bad) =
      (simulateQ (ordinary merged sk) program).run cache := by
  apply map_run_simulateQ_eq_of_query_map_eq
  intro q state
  simp only [monitored, StateT.run, Functor.map_map]
  change id <$> ordinary merged sk q state.1 = ordinary merged sk q state.1
  exact id_map _

/-- A raised flag stays raised through one call. -/
theorem flag_monotone (merged : Bool) (sk : SecretKey) (q : SplitWorld.Domain)
    (state : Cache × Bool) (h : state.2 = true) :
    ∀ result ∈ support ((monitored merged sk q).run state), result.2.2 = true := by
  intro result hr
  change result ∈ support ((fun step => (step.1, step.2, state.2 || flag sk q)) <$>
    (ordinary merged sk q).run state.1) at hr
  rw [support_map, Set.mem_image] at hr
  obtain ⟨step, _, rfl⟩ := hr
  simp [h]

/-- A call that does not raise the flag is answered in the same way in the two worlds. -/
theorem ordinary_agrees (sk : SecretKey) (q : SplitWorld.Domain) (h : flag sk q = false) :
    ordinary true sk q = ordinary false sk q := by
  cases q with
  | inl coin => rfl
  | inr input =>
    have he := canonicalize_of_no_guess sk input h
    rw [ordinary_hash, ordinary_hash]
    exact congrArg (β := StateT Cache ProbComp (BitVec 256))
      (fun input : PrivateEncoding.Input => SplitSpec.randomOracle input) he

/-- One call from an unflagged state: the two monitored worlds give the same probability to every
unflagged outcome (answer and next table). -/
theorem good_step (sk : SecretKey) (q : SplitWorld.Domain) (cache nextCache : Cache)
    (answer : SplitWorld.Range q) :
    Pr[= (answer, nextCache, false) | (monitored false sk q).run (cache, false)] =
      Pr[= (answer, nextCache, false) | (monitored true sk q).run (cache, false)] := by
  cases h : flag sk q with
  | false => simp only [monitored, StateT.run, ordinary_agrees sk q h]
  | true =>
    have hz (merged : Bool) :
        Pr[= (answer, nextCache, false) | (monitored merged sk q).run (cache, false)] = 0 := by
      apply probOutput_eq_zero_of_not_mem_support
      change (answer, nextCache, false) ∉ support
        ((fun step => (step.1, step.2, false || flag sk q)) <$> (ordinary merged sk q).run cache)
      simp only [support_map, Set.mem_image]
      rintro ⟨step, _, he⟩
      have hb := congrArg (fun result => result.2.2) he
      simp only [h, Bool.false_or, Bool.true_eq_false] at hb
    rw [hz, hz]

/-! ### Identical until the flag -/

/-- **The flag has the same probability in the two worlds**: for every program over the split interface
and every initial table, a public call names a private input of `sk` with the same probability under
private tables and under the shared oracle. -/
theorem bad_probability_eq {α : Type} (sk : SecretKey) (program : OracleComp SplitWorld α)
    (cache : Cache) :
    Pr[fun result => result.2.2 = true |
        (simulateQ (monitored false sk) program).run (cache, false)] =
      Pr[fun result => result.2.2 = true |
        (simulateQ (monitored true sk) program).run (cache, false)] :=
  ProgramLogic.Relational.probEvent_output_bad_eq' (monitored false sk) (monitored true sk)
    (fun q s u s' => good_step sk q s s' u) (flag_monotone false sk) (flag_monotone true sk)
    program cache

/-- **Identical until a key guess.** For every program over the split interface and every initial table,
the joint laws of (result, final table, flag) under private tables and under the shared oracle are, in
total variation, within the probability that a public call names a private input of `sk` (measured
under private tables; by `bad_probability_eq` it is the same under the shared oracle). A later
continuation that reads the final table is covered by making it part of `program`. -/
theorem distance_le_key_guess {α : Type} (sk : SecretKey) (program : OracleComp SplitWorld α)
    (cache : Cache) :
    tvDist ((simulateQ (monitored false sk) program).run (cache, false))
        ((simulateQ (monitored true sk) program).run (cache, false)) ≤
      Pr[fun result => result.2.2 = true |
        (simulateQ (monitored false sk) program).run (cache, false)].toReal :=
  ProgramLogic.Relational.tvDist_simulateQ_run_le_probEvent_output_bad
    (monitored false sk) (monitored true sk) program cache
    (fun q s u s' => good_step sk q s s' u) (flag_monotone false sk) (flag_monotone true sk)

/-! ### The comparison on events -/

/-- A raised flag stays raised to the end of the run. -/
theorem flag_stays_true {α : Type} (merged : Bool) (sk : SecretKey)
    (program : OracleComp SplitWorld α) (state : Cache × Bool) (h : state.2 = true) :
    ∀ result ∈ support ((simulateQ (monitored merged sk) program).run state),
      result.2.2 = true := by
  induction program using OracleComp.inductionOn generalizing state with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff]
    intro result hr
    subst result
    exact h
  | query_bind q next ih =>
    rw [simulateQ_query_bind]
    change ∀ result ∈ support ((monitored merged sk q).run state >>= fun step =>
      (simulateQ (monitored merged sk) (next step.1)).run step.2), _
    intro result hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨step, hs, ht⟩ := hr
    exact ih step.1 step.2 (flag_monotone merged sk q state h step hs) result ht

/-- The two monitored worlds give the same probability to every unflagged endpoint (result and final
table) of a run from an unflagged state. -/
theorem good_output {α : Type} (sk : SecretKey) (program : OracleComp SplitWorld α)
    (cache finalCache : Cache) (answer : α) :
    Pr[= (answer, finalCache, false) |
        (simulateQ (monitored false sk) program).run (cache, false)] =
      Pr[= (answer, finalCache, false) |
        (simulateQ (monitored true sk) program).run (cache, false)] := by
  induction program using OracleComp.inductionOn generalizing cache with
  | pure a => rfl
  | query_bind q rest ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind]
    rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
    apply tsum_congr
    rintro ⟨value, nextCache, bad⟩
    cases bad with
    | false => rw [good_step, ih]
    | true =>
      have hz (merged : Bool) :
          Pr[= (answer, finalCache, false) |
            (simulateQ (monitored merged sk) (rest value)).run (nextCache, true)] = 0 := by
        apply probOutput_eq_zero_of_not_mem_support
        intro h
        have hb := flag_stays_true merged sk (rest value) (nextCache, true) rfl
          (answer, finalCache, false) h
        cases hb
      rw [hz false, hz true]
      simp

/-- An event of the result and the final table, together with "no flag", has the same probability in
the two worlds. -/
theorem unflagged_event_eq {α : Type} (sk : SecretKey) (program : OracleComp SplitWorld α)
    (cache : Cache) (event : α × Cache → Prop) :
    Pr[fun r => event (r.1, r.2.1) ∧ r.2.2 = false |
        (simulateQ (monitored false sk) program).run (cache, false)] =
      Pr[fun r => event (r.1, r.2.1) ∧ r.2.2 = false |
        (simulateQ (monitored true sk) program).run (cache, false)] := by
  classical
  rw [probEvent_eq_tsum_ite, probEvent_eq_tsum_ite]
  apply tsum_congr
  rintro ⟨a, c, b⟩
  cases b <;> simp [good_output]

/-- "The event or the flag" has the same probability in the two worlds. -/
theorem flagged_event_eq {α : Type} (sk : SecretKey) (program : OracleComp SplitWorld α)
    (cache : Cache) (event : α × Cache → Prop) :
    Pr[fun r => event (r.1, r.2.1) ∨ r.2.2 = true |
        (simulateQ (monitored false sk) program).run (cache, false)] =
      Pr[fun r => event (r.1, r.2.1) ∨ r.2.2 = true |
        (simulateQ (monitored true sk) program).run (cache, false)] := by
  classical
  have split (mx : ProbComp (α × Cache × Bool)) :
      Pr[fun r => event (r.1, r.2.1) ∨ r.2.2 = true | mx] =
        Pr[fun r => event (r.1, r.2.1) ∧ r.2.2 = false | mx] +
          Pr[fun r => r.2.2 = true | mx] := by
    rw [probEvent_eq_tsum_ite, probEvent_eq_tsum_ite, probEvent_eq_tsum_ite, ← ENNReal.tsum_add]
    apply tsum_congr
    rintro ⟨a, c, b⟩
    cases b <;> simp
  rw [split, split, unflagged_event_eq, bad_probability_eq]

/-- Removing the flag preserves every event of the result and the final table. -/
theorem erase_event {α : Type} (merged : Bool) (sk : SecretKey)
    (program : OracleComp SplitWorld α) (cache : Cache) (bad : Bool) (event : α × Cache → Prop) :
    Pr[fun r => event (r.1, r.2.1) | (simulateQ (monitored merged sk) program).run (cache, bad)] =
      Pr[event | (simulateQ (ordinary merged sk) program).run cache] := by
  have h := congrArg (fun computation => Pr[event | computation])
    (monitored_erases merged sk program cache bad)
  simpa only [probEvent_map, Function.comp_def, Prod.map, id_eq] using h

/-- **The hop on events.** For every program over the split interface, every initial table and every
event of the result and the final table: the event holds under the shared oracle at most as often as
"the event holds or a public call named a private input of `sk`" under private tables. -/
theorem shared_le_private {α : Type} (sk : SecretKey) (program : OracleComp SplitWorld α)
    (cache : Cache) (event : α × Cache → Prop) :
    Pr[event | (simulateQ (ordinary true sk) program).run cache] ≤
      Pr[fun r => event (r.1, r.2.1) ∨ r.2.2 = true |
        (simulateQ (monitored false sk) program).run (cache, false)] := by
  rw [← erase_event true sk program cache false event, flagged_event_eq]
  exact probEvent_mono'' fun r h => Or.inl h

/-- The hop on events, additive form: the event holds under the shared oracle at most as often as under
private tables, plus the probability that a public call names a private input of `sk` under private
tables. -/
theorem shared_le_private_add {α : Type} (sk : SecretKey) (program : OracleComp SplitWorld α)
    (cache : Cache) (event : α × Cache → Prop) :
    Pr[event | (simulateQ (ordinary true sk) program).run cache] ≤
      Pr[event | (simulateQ (ordinary false sk) program).run cache] +
        Pr[fun r => r.2.2 = true |
          (simulateQ (monitored false sk) program).run (cache, false)] := by
  refine (shared_le_private sk program cache event).trans ((probEvent_or_le _ _ _).trans ?_)
  rw [erase_event]

/-! ### The shared oracle is the contract's lazy oracle on the wire -/

/-- The contract's lazy oracle, asked at the oracle input that each call of the split interface stands
for under `sk`. Coins are forwarded. -/
def raw (sk : SecretKey) : QueryImpl SplitWorld (StateT (QueryCache HashSpec) ProbComp)
  | .inl coin => fun cache => do
      let answer ← query (spec := unifSpec) coin
      pure (answer, cache)
  | .inr input => HashSpec.randomOracle (wire sk input)

/-- A table of the contract's oracle and a table of the shared oracle hold the same answers: the oracle
input of a call is cached in the first exactly as the canonical form of the call is in the second. -/
def Related (sk : SecretKey) (rawCache : QueryCache HashSpec) (splitCache : Cache) : Prop :=
  ∀ input, rawCache (wire sk input) = splitCache (canonicalize sk input)

theorem related_empty (sk : SecretKey) : Related sk ∅ ∅ := fun _ => rfl

/-- Caching the same answer for a call on both sides keeps the tables related. -/
theorem related_update (sk : SecretKey) (rawCache : QueryCache HashSpec) (splitCache : Cache)
    (h : Related sk rawCache splitCache) (input : PrivateEncoding.Input) (answer : BitVec 256) :
    Related sk (rawCache.cacheQuery (wire sk input) answer)
      (splitCache.cacheQuery (canonicalize sk input) answer) := by
  intro other
  by_cases he : canonicalize sk other = canonicalize sk input
  · have hw := (canonicalize_eq_iff sk other input).1 he
    rw [hw, he]
    exact (QueryCache.cacheQuery_self rawCache _ answer).trans
      (QueryCache.cacheQuery_self splitCache _ answer).symm
  · have hw : wire sk other ≠ wire sk input :=
      fun hwire => he ((canonicalize_eq_iff sk other input).2 hwire)
    rw [QueryCache.cacheQuery_of_ne _ _ hw, QueryCache.cacheQuery_of_ne _ _ he]
    exact h other

private theorem run'_query {ι α σ : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (q : spec.Domain)
    (next : spec.Range q → OracleComp spec α) (state : σ) :
    (simulateQ impl ((liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)) >>= next)).run'
        state =
      ((impl q).run state >>= fun step => (simulateQ impl (next step.1)).run' step.2) := by
  simp [StateT.run'_eq, StateT.run_bind, map_bind]

/-- **The shared oracle is the contract's oracle.** For every program over the split interface, running
it against the contract's lazy oracle through `wire sk` and running it in the world `ordinary true sk`
give the same law of results, from related tables. -/
theorem shared_eq_raw {α : Type} (sk : SecretKey) (program : OracleComp SplitWorld α)
    (rawCache : QueryCache HashSpec) (splitCache : Cache)
    (related : Related sk rawCache splitCache) :
    (simulateQ (raw sk) program).run' rawCache =
      (simulateQ (ordinary true sk) program).run' splitCache := by
  induction program using OracleComp.inductionOn generalizing rawCache splitCache with
  | pure value => simp
  | query_bind q next ih =>
    rw [run'_query, run'_query]
    cases q with
    | inl coin =>
      change ((do let answer ← query (spec := unifSpec) coin
                  pure (answer, rawCache)) >>= fun step =>
        (simulateQ (raw sk) (next step.1)).run' step.2) =
        ((do let answer ← query (spec := unifSpec) coin
             pure (answer, splitCache)) >>= fun step =>
        (simulateQ (ordinary true sk) (next step.1)).run' step.2)
      simp only [bind_assoc, pure_bind]
      exact bind_congr fun answer => ih answer _ _ related
    | inr input =>
      change ((HashSpec.randomOracle (wire sk input)).run rawCache >>= fun step =>
        (simulateQ (raw sk) (next step.1)).run' step.2) =
        ((SplitSpec.randomOracle (canonicalize sk input)).run splitCache >>= fun step =>
        (simulateQ (ordinary true sk) (next step.1)).run' step.2)
      rw [randomOracle.run_eq, randomOracle.run_eq, ← related input]
      cases hc : rawCache (wire sk input) with
      | some answer =>
        simp only [pure_bind]
        exact ih answer _ _ related
      | none =>
        simp only [bind_assoc, pure_bind]
        apply bind_congr
        intro answer
        exact ih answer _ _ (related_update sk _ _ related input answer)

/-- The shared oracle is the contract's oracle, from empty tables. -/
theorem shared_eq_raw_empty {α : Type} (sk : SecretKey) (program : OracleComp SplitWorld α) :
    (simulateQ (raw sk) program).run' ∅ = (simulateQ (ordinary true sk) program).run' ∅ :=
  shared_eq_raw sk program ∅ ∅ (related_empty sk)

/-- A program over the split interface as a program over the contract's oracles: coins are forwarded and
each call becomes the hash call on the oracle input it stands for under `sk`. -/
def realize (sk : SecretKey) : QueryImpl SplitWorld (OracleComp World)
  | .inl coin => liftM (World.query (.inl coin))
  | .inr input => liftM (World.query (.inr (wire sk input)))

/-- Realizing a call and answering it with the contract's shared oracle (`ShrincsGolf.countedOracle`
without its call counter) is `raw sk`. -/
theorem compose_realize (sk : SecretKey) :
    QueryImpl.compose (unifFwdImpl HashSpec + HashSpec.randomOracle) (realize sk) = raw sk := by
  funext q
  cases q with
  | inl coin =>
    change simulateQ (unifFwdImpl HashSpec + HashSpec.randomOracle)
      (liftM (World.query (.inl coin)) : OracleComp World _) = _
    rw [simulateQ_spec_query]
    rfl
  | inr input =>
    change simulateQ (unifFwdImpl HashSpec + HashSpec.randomOracle)
      (liftM (World.query (.inr (wire sk input))) : OracleComp World _) = _
    rw [simulateQ_spec_query]
    rfl

/-- **The world `ordinary true sk` is the contract's shared oracle on the realized program**: for every
program over the split interface, the realized program run with the contract's lazy oracle (one table
for all hash calls, coins forwarded) from the empty table has the law of results of the world
`ordinary true sk` from the empty table. -/
theorem realized_eq_shared {α : Type} (sk : SecretKey) (program : OracleComp SplitWorld α) :
    (simulateQ (unifFwdImpl HashSpec + HashSpec.randomOracle)
        (simulateQ (realize sk) program)).run' ∅ =
      (simulateQ (ordinary true sk) program).run' ∅ := by
  rw [← QueryImpl.simulateQ_compose, compose_realize]
  exact shared_eq_raw_empty sk program

/-! ### Checks: the two worlds differ exactly at a public call that names a private input -/

section Checks

/-- A private call followed by the public call on its request: are the two answers equal? -/
private def aliasProbe (sk : SecretKey) (x : PrivateInput) : OracleComp SplitWorld Bool := do
  let a ← (liftM (SplitWorld.query (.inr (.inr x))) : OracleComp SplitWorld (BitVec 256))
  let b ← (liftM (SplitWorld.query (.inr (.inl (request sk x)))) : OracleComp SplitWorld (BitVec 256))
  pure (a == b)

/-- Under the shared oracle the two answers are always equal. -/
example (sk : SecretKey) (x : PrivateInput) :
    ∀ r ∈ support ((simulateQ (ordinary true sk) (aliasProbe sk x)).run' ∅), r = true := by
  intro r hr
  simp only [aliasProbe, StateT.run'_eq, run_simulateQ_query_bind, ordinary_private,
    ordinary_alias, randomOracle.run_eq] at hr
  simp [QueryCache.cacheQuery_self] at hr
  exact hr

/-- Under private tables they can differ. -/
example (sk : SecretKey) (x : PrivateInput) :
    false ∈ support ((simulateQ (ordinary false sk) (aliasProbe sk x)).run' ∅) := by
  simp only [aliasProbe, StateT.run'_eq, run_simulateQ_query_bind, ordinary_private,
    ordinary_public, randomOracle.run_eq]
  simp
  exact ⟨0, 1, (by decide : (0 : BitVec 256) ≠ 1)⟩

end Checks

end ShrincsGolfCandidate.BigRung.Sec.PrivateCoupling

#print axioms ShrincsGolfCandidate.BigRung.Sec.PrivateCoupling.ideal_ignores_key
#print axioms ShrincsGolfCandidate.BigRung.Sec.PrivateCoupling.monitored_erases
#print axioms ShrincsGolfCandidate.BigRung.Sec.PrivateCoupling.bad_probability_eq
#print axioms ShrincsGolfCandidate.BigRung.Sec.PrivateCoupling.distance_le_key_guess
#print axioms ShrincsGolfCandidate.BigRung.Sec.PrivateCoupling.flagged_event_eq
#print axioms ShrincsGolfCandidate.BigRung.Sec.PrivateCoupling.shared_le_private
#print axioms ShrincsGolfCandidate.BigRung.Sec.PrivateCoupling.shared_le_private_add
#print axioms ShrincsGolfCandidate.BigRung.Sec.PrivateCoupling.shared_eq_raw
#print axioms ShrincsGolfCandidate.BigRung.Sec.PrivateCoupling.realized_eq_shared
