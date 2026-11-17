import ShrincsGolfCandidate.ShrincsRawSecurity
import VCVio.EvalDist.Expectation

/-!
# Adaptive search for a fixed oracle event

The rule can depend on a history sampled before the search. All 256 response
bits remain visible and a cached call costs one, as in the contest. Neither
this module nor the occupancy calculation couples the ideal history to the
actual signing game; that remains a separate security obligation.
-/

namespace ShrincsGolfCandidate.ShrincsOracleEvent

open ShrincsGolf OracleComp OracleSpec
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false

structure EventState where
  cache : QueryCache HashSpec
  hit : Bool
  calls : Nat

def monitored (rule : Query → BitVec 256 → Bool) : QueryImpl World (StateT EventState ProbComp)
  | .inl coin => fun state => do
      let answer ← query (spec := unifSpec) coin
      pure (answer, state)
  | .inr request => fun state =>
      (match state.cache request with
      | some answer => pure (answer, { state with calls := state.calls + 1 })
      | none => do
          let answer ← $ᵗ BitVec 256
          pure (answer, {
            cache := state.cache.cacheQuery request answer
            hit := state.hit || rule request answer
            calls := state.calls + 1 }))

theorem monitored_coin (rule : Query → BitVec 256 → Bool) (coin : unifSpec.Domain) (state : EventState) :
    (monitored rule (.inl coin)).run state =
      (do let answer ← query (spec := unifSpec) coin; pure (answer, state)) := rfl

theorem monitored_hash (rule : Query → BitVec 256 → Bool) (request : Query) (state : EventState) :
    (monitored rule (.inr request)).run state =
      (match state.cache request with
      | some answer => pure (answer, { state with calls := state.calls + 1 })
      | none => do
          let answer ← $ᵗ BitVec 256
          pure (answer, {
            cache := state.cache.cacheQuery request answer
            hit := state.hit || rule request answer
            calls := state.calls + 1 })) := rfl

theorem calls_nondecreasing {α : Type} (rule : Query → BitVec 256 → Bool) (program : OracleComp World α)
    (state : EventState) :
    ∀ result ∈ support ((simulateQ (monitored rule) program).run state),
      state.calls ≤ result.2.calls := by
  induction program using OracleComp.inductionOn generalizing state with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff]
      intro result h
      subst result
      exact le_rfl
  | query_bind q next ih =>
      rw [simulateQ_query_bind]
      change ∀ result ∈ support ((monitored rule q).run state >>= fun result =>
        (simulateQ (monitored rule) (next result.1)).run result.2), _
      intro result hr
      rw [mem_support_bind_iff] at hr
      obtain ⟨step, hstep, hrest⟩ := hr
      have hmono := ih step.1 step.2 result hrest
      apply le_trans _ hmono
      cases q with
      | inl coin =>
          rw [monitored_coin, mem_support_bind_iff] at hstep
          obtain ⟨answer, _, ha⟩ := hstep
          simp only [support_pure, Set.mem_singleton_iff] at ha
          subst step
          exact le_rfl
      | inr request =>
          rw [monitored_hash] at hstep
          cases hc : state.cache request with
          | some answer =>
              simp only [hc, support_pure, Set.mem_singleton_iff] at hstep
              subst step
              exact Nat.le_succ _
          | none =>
              simp only [hc, mem_support_bind_iff] at hstep
              obtain ⟨answer, _, ha⟩ := hstep
              simp only [support_pure, Set.mem_singleton_iff] at ha
              subst step
              exact Nat.le_succ _

/-- For a fixed rule whose density at every fresh request is at most `ε`,
adaptive search has success at most `budget * ε`. Cached calls still cost one;
coins cost zero. The budget restricts the actual run, including branches whose
length depends on earlier answers. -/
theorem adaptive_event {α : Type} (rule : Query → BitVec 256 → Bool) (program : OracleComp World α)
    (ε : ENNReal) (density : ∀ request,
      Pr[fun answer => rule request answer = true | ($ᵗ BitVec 256)] ≤ ε)
    (budget used : Nat) (cache : QueryCache HashSpec) :
    Pr[fun result => result.2.hit = true ∧ result.2.calls ≤ used + budget |
      (simulateQ (monitored rule) program).run ⟨cache, false, used⟩] ≤
        (budget : ENNReal) * ε := by
  induction program using OracleComp.inductionOn generalizing budget used cache with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, probEvent_pure, Bool.false_eq_true,
        false_and, if_false]
      exact zero_le
  | query_bind q next ih =>
      rw [simulateQ_query_bind]
      change Pr[fun result => result.2.hit = true ∧ result.2.calls ≤ used + budget |
        (monitored rule q).run ⟨cache, false, used⟩ >>= fun result =>
          (simulateQ (monitored rule) (next result.1)).run result.2] ≤ _
      cases q with
      | inl coin =>
          rw [monitored_coin]
          simp only [bind_assoc, pure_bind]
          apply probEvent_bind_le_of_forall_le
          intro answer _
          exact ih answer budget used cache
      | inr request =>
          rw [monitored_hash]
          dsimp only
          cases hc : cache request with
          | some answer =>
              simp only [pure_bind]
              cases budget with
              | zero =>
                  rw [probEvent_eq_zero]
                  · simp
                  · intro result hr event
                    have hn := calls_nondecreasing rule (next answer) _ result hr
                    dsimp at hn
                    omega
              | succ budget =>
                  simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm,
                    Nat.add_left_comm] using
                    (ih answer budget (used + 1) cache).trans
                      (mul_le_mul' (by exact_mod_cast Nat.le_succ budget) le_rfl)
          | none =>
              simp only [bind_assoc, pure_bind, Bool.false_or]
              cases budget with
              | zero =>
                  apply probEvent_bind_le_of_forall_le
                  intro answer _
                  rw [probEvent_eq_zero]
                  · simp
                  · intro result hr event
                    have hn := calls_nondecreasing rule (next answer) _ result hr
                    dsimp at hn
                    omega
              | succ budget =>
                  calc
                    _ ≤ Pr[fun answer : BitVec 256 =>
                          rule request answer = true | ($ᵗ BitVec 256)] +
                        (budget : ENNReal) * ε := by
                      apply probEvent_bind_le_probEvent_add
                      intro answer _ miss
                      have hm : rule request answer = false := Bool.eq_false_iff.mpr miss
                      simp only [hm]
                      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm,
                        Nat.add_left_comm] using ih answer budget (used + 1) _
                    _ ≤ ε + (budget : ENNReal) * ε :=
                      add_le_add (density request) le_rfl
                    _ = (budget.succ : ENNReal) * ε := by
                      rw [← one_add_mul, Nat.cast_succ, add_comm]

/-- Empty-cache form with the contract's actual-run budget event. -/
theorem fresh_event_budget {α : Type} (rule : Query → BitVec 256 → Bool)
    (program : OracleComp World α) (ε : ENNReal)
    (density : ∀ request,
      Pr[fun answer => rule request answer = true | ($ᵗ BitVec 256)] ≤ ε) (Q : Nat) :
    Pr[fun result => result.2.hit = true ∧ result.2.calls ≤ Q |
      (simulateQ (monitored rule) program).run ⟨∅, false, 0⟩] ≤ (Q : ENNReal) * ε := by
  simpa only [Nat.zero_add] using adaptive_event rule program ε density Q 0 ∅

def ordinary : QueryImpl World (StateT (QueryCache HashSpec) ProbComp)
  | .inl coin => unifFwdImpl HashSpec coin
  | .inr request => HashSpec.randomOracle request

/-- Erasure preserves the actual shared oracle, including cached answers. -/
theorem monitored_erases {α : Type} (rule : Query → BitVec 256 → Bool)
    (program : OracleComp World α) (state : EventState) :
    Prod.map id EventState.cache <$> (simulateQ (monitored rule) program).run state =
      (simulateQ ordinary program).run state.cache := by
  apply map_run_simulateQ_eq_of_query_map_eq
  intro q state
  cases q with
  | inl coin =>
      rw [monitored_coin]
      simp [ordinary, unifFwdImpl]
  | inr request =>
      rw [monitored_hash]
      change _ = (HashSpec.randomOracle request).run state.cache
      rw [randomOracle.run_eq]
      cases state.cache request <;> simp [map_pure]

/-- The searcher may know the entire sampled history and choose all later
queries adaptively. Only the average density of that history is charged. The
history must precede the search; this theorem does not assume or prove that an
adaptive signing transcript can be moved before it. -/
theorem sampled_rule_budget {H α : Type} (sample : ProbComp H)
    (rule : H → Query → BitVec 256 → Bool) (program : H → OracleComp World α)
    (ε : H → ENNReal) (density : ∀ h request,
      Pr[fun answer => rule h request answer = true | ($ᵗ BitVec 256)] ≤ ε h) (Q : Nat) :
    Pr[fun result => result.2.hit = true ∧ result.2.calls ≤ Q |
      (sample >>= fun h => (simulateQ (monitored (rule h)) (program h)).run ⟨∅, false, 0⟩)] ≤
        (Q : ENNReal) * EvalDist.expectedValue sample ε := by
  rw [probEvent_bind_eq_tsum, EvalDist.expectedValue, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro h
  calc
    _ ≤ Pr[= h | sample] * ((Q : ENNReal) * ε h) :=
      mul_le_mul' le_rfl (fresh_event_budget (rule h) (program h) (ε h) (density h) Q)
    _ = _ := by ac_rfl

end ShrincsGolfCandidate.ShrincsOracleEvent

#print axioms ShrincsGolfCandidate.ShrincsOracleEvent.fresh_event_budget
#print axioms ShrincsGolfCandidate.ShrincsOracleEvent.monitored_erases
#print axioms ShrincsGolfCandidate.ShrincsOracleEvent.sampled_rule_budget
