import ShrincsGolfCandidate.ShrincsRandomizerCoupling
import ShrincsGolfCandidate.ShrincsQueryCutoff

/-!
# Adaptive guessing of the independent message-randomizer key

The ideal split oracle does not depend on the hidden key. Its entire adaptive
query transcript can therefore be sampled before that key. A union bound over
that transcript charges at most one key guess per raw call. Private coins and
internal message-PRF calls do not reveal the key.
-/

namespace ShrincsGolfCandidate.ShrincsRandomizerGuessing

open ShrincsGolf OracleComp OracleSpec
open ShrincsRandomizerEncoding ShrincsRandomizerCoupling
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false

noncomputable def hit (key : BitVec 128) (inputs : List Input) : Bool :=
  inputs.any (guessesKey key)

theorem input_guess (input : Input) :
    Pr[fun key : BitVec 128 => guessesKey key input = true | ($ᵗ BitVec 128)] ≤
      ((2 : ENNReal) ^ (128 : Nat))⁻¹ := by
  cases input with
  | inl q => simpa only [guessesKey, decide_eq_true_eq] using uniform_key_guess q
  | inr message => simp [guessesKey]

/-- The list may contain repeats, malformed raw requests, and internal calls. -/
theorem transcript_guess (inputs : List Input) :
    Pr[fun key : BitVec 128 => hit key inputs = true | ($ᵗ BitVec 128)] ≤
      (inputs.length : ENNReal) * ((2 : ENNReal) ^ (128 : Nat))⁻¹ := by
  induction inputs with
  | nil => simp [hit]
  | cons input inputs ih =>
      simp only [hit, List.any_cons, Bool.or_eq_true] at *
      calc
        _ ≤ Pr[fun key : BitVec 128 => guessesKey key input = true | ($ᵗ BitVec 128)] +
            Pr[fun key : BitVec 128 => inputs.any (guessesKey key) = true | ($ᵗ BitVec 128)] :=
          probEvent_or_le _ _ _
        _ ≤ ((2 : ENNReal) ^ (128 : Nat))⁻¹ +
            (inputs.length : ENNReal) * ((2 : ENNReal) ^ (128 : Nat))⁻¹ :=
          add_le_add (input_guess input) ih
        _ = _ := by simp [Nat.cast_add, add_mul, add_comm]

abbrev TraceState := Cache × List Input

/-- This trace records hash calls only; the answers and cache are the existing
ideal oracle. In particular, neither the handler nor its log uses the key. -/
noncomputable def logged : QueryImpl SplitWorld (StateT TraceState ProbComp) :=
  fun q state =>
    (fun step => (step.1, step.2, match q with
      | .inl _ => state.2
      | .inr input => input :: state.2)) <$>
      (ordinary false 0 q).run state.1

/-- Projection to the existing bad-event monitor is exact, including the cache. -/
theorem logged_monitored {α : Type} (key : BitVec 128)
    (program : OracleComp SplitWorld α) (state : TraceState) :
    Prod.map id (fun st : TraceState => (st.1, hit key st.2)) <$>
      (simulateQ logged program).run state =
        (simulateQ (monitored false key) program).run (state.1, hit key state.2) := by
  apply map_run_simulateQ_eq_of_query_map_eq
  intro q st
  simp only [logged, monitored, StateT.run, Functor.map_map]
  rw [ideal_ignores_key 0 key]
  apply congrArg (fun f => f <$> ordinary false key q st.1)
  funext step
  cases q <;> simp [hit, flag, Bool.or_comm]

/-- A uniform key remains independent of an adaptively generated ideal trace.
The support bound is on the entire run, not on a predetermined query list. -/
theorem ideal_guess_of_trace_bound {α : Type} (program : OracleComp SplitWorld α)
    (cache : Cache) (budget : Nat)
    (bounded : ∀ result ∈ support ((simulateQ logged program).run (cache, [])),
      result.2.2.length ≤ budget) :
    Pr[fun result => result.2.2 = true |
      (($ᵗ BitVec 128) >>= fun key =>
        (simulateQ (monitored false key) program).run (cache, false))] ≤
      (budget : ENNReal) * ((2 : ENNReal) ^ (128 : Nat))⁻¹ := by
  have projection (key : BitVec 128) := logged_monitored key program (cache, [])
  simp only [hit, List.any_nil] at projection
  simp_rw [← projection]
  simp_rw [map_eq_bind_pure_comp]
  rw [probEvent_bind_bind_swap]
  apply probEvent_bind_le_of_forall_le
  intro result hr
  change Pr[fun out : α × Cache × Bool => out.2.2 = true |
    (($ᵗ BitVec 128) >>= (pure ∘ fun key => (result.1, result.2.1, hit key result.2.2)))] ≤ _
  rw [← map_eq_bind_pure_comp, probEvent_map]
  change Pr[fun key : BitVec 128 => hit key result.2.2 = true | ($ᵗ BitVec 128)] ≤ _
  exact (transcript_guess result.2.2).trans
    (mul_le_mul' (by exact_mod_cast bounded result hr) le_rfl)

/-- Every split hash call corresponds to one raw call; coins are free. -/
def charge : SplitWorld.Domain → Nat
  | .inl _ => 0
  | .inr _ => 1

theorem trace_length {α : Type} (program : OracleComp SplitWorld α)
    (budget : Nat) (state : TraceState)
    (bounded : IsQueryBound program budget
      (fun q b => charge q ≤ b) (fun q b => b - charge q)) :
    ∀ result ∈ support ((simulateQ logged program).run state),
      result.2.2.length ≤ state.2.length + budget := by
  induction program using OracleComp.inductionOn generalizing budget state with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff]
      intro result hr
      subst result
      change state.2.length ≤ state.2.length + budget
      omega
  | query_bind q next ih =>
      change charge q ≤ budget ∧ ∀ answer,
        IsQueryBound (next answer) (budget - charge q)
          (fun q b => charge q ≤ b) (fun q b => b - charge q) at bounded
      rw [simulateQ_query_bind]
      change ∀ result ∈ support ((logged q).run state >>= fun step =>
        (simulateQ logged (next step.1)).run step.2), _
      intro result hr
      rw [mem_support_bind_iff] at hr
      obtain ⟨step, hs, ht⟩ := hr
      have hb := ih step.1 (budget - charge q) step.2 (bounded.2 step.1) result ht
      have hl : step.2.2.length = state.2.length + charge q := by
        simp only [logged, StateT.run, support_map, Set.mem_image] at hs
        obtain ⟨x, _, rfl⟩ := hs
        cases q <;> simp [charge]
      omega

/-- No query-bound premise is needed on the adaptive program: the cutoff
establishes the bound and stops before exceeding it. -/
theorem ideal_cut_guess {α : Type} (program : OracleComp SplitWorld α)
    (cache : Cache) (budget : Nat) :
    Pr[fun result => result.2.2 = true |
      (($ᵗ BitVec 128) >>= fun key =>
        (simulateQ (monitored false key)
          (ShrincsQueryCutoff.cut charge program budget)).run (cache, false))] ≤
      (budget : ENNReal) * ((2 : ENNReal) ^ (128 : Nat))⁻¹ := by
  apply ideal_guess_of_trace_bound
  intro result hr
  simpa only [List.length_nil, Nat.zero_add] using
    trace_length (ShrincsQueryCutoff.cut charge program budget) budget (cache, [])
      (ShrincsQueryCutoff.cut_bound charge program budget) result hr

/-- The merged oracle has exactly the same first-guess probability, so the
bound also holds when internal and public keyed requests share their cache. -/
theorem merged_cut_guess {α : Type} (program : OracleComp SplitWorld α)
    (cache : Cache) (budget : Nat) :
    Pr[fun result => result.2.2 = true |
      (($ᵗ BitVec 128) >>= fun key =>
        (simulateQ (monitored true key)
          (ShrincsQueryCutoff.cut charge program budget)).run (cache, false))] ≤
      (budget : ENNReal) * ((2 : ENNReal) ^ (128 : Nat))⁻¹ := by
  have bound := ideal_cut_guess program cache budget
  rw [probEvent_bind_eq_tsum] at bound ⊢
  simpa only [bad_probability_eq] using bound

/-- Cost instrumentation does not alter answers or the handler state. -/
theorem erase_cost {α σ : Type} (impl : QueryImpl SplitWorld (StateT σ ProbComp))
    (program : OracleComp SplitWorld α) (state : σ) :
    (fun result => (result.1, result.2.2)) <$>
      ShrincsQueryCutoff.run impl charge program state =
        (simulateQ impl program).run state := by
  induction program using OracleComp.inductionOn generalizing state with
  | pure value => simp [ShrincsQueryCutoff.run_pure]
  | query_bind q next ih =>
      rw [ShrincsQueryCutoff.run_query, simulateQ_query_bind]
      change _ = ((impl q).run state >>= fun step =>
        (simulateQ impl (next step.1)).run step.2)
      simp only [map_bind, Functor.map_map]
      apply bind_congr
      intro step
      exact ih step.1 step.2

/-- The actual-run version: unrestricted adaptive programs are charged only
on executions that stay within the budget. No bounded-path hypothesis is
assumed, and both split and merged caches are covered. -/
theorem guess_within_budget {α : Type} (merged : Bool)
    (program : OracleComp SplitWorld α) (cache : Cache) (budget : Nat) :
    Pr[fun result => result.2.2.2 = true ∧ result.2.1 ≤ budget |
      (($ᵗ BitVec 128) >>= fun key =>
        ShrincsQueryCutoff.run (monitored merged key) charge program (cache, false))] ≤
      (budget : ENNReal) * ((2 : ENNReal) ^ (128 : Nat))⁻¹ := by
  calc
    _ ≤ Pr[fun result => result.2.2 = true |
        (($ᵗ BitVec 128) >>= fun key =>
          (simulateQ (monitored merged key)
            (ShrincsQueryCutoff.cut charge program budget)).run (cache, false))] := by
      rw [probEvent_bind_eq_tsum, probEvent_bind_eq_tsum]
      apply ENNReal.tsum_le_tsum
      intro key
      apply mul_le_mul' le_rfl
      rw [← ShrincsQueryCutoff.cut_event (monitored merged key) charge program budget
        (cache, false) (fun _ _ state => state.2 = true)]
      rw [← erase_cost, probEvent_map]
      apply probEvent_mono''
      intro result hr
      cases h : result.1 <;> simp_all
    _ ≤ _ := by
      cases merged
      · exact ideal_cut_guess program cache budget
      · exact merged_cut_guess program cache budget

end ShrincsGolfCandidate.ShrincsRandomizerGuessing

#print axioms ShrincsGolfCandidate.ShrincsRandomizerGuessing.ideal_cut_guess

#print axioms ShrincsGolfCandidate.ShrincsRandomizerGuessing.merged_cut_guess

#print axioms ShrincsGolfCandidate.ShrincsRandomizerGuessing.guess_within_budget
