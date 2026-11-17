import ShrincsGolfCandidate.ShrincsRawSecurity
import ShrincsGolfCandidate.ShrincsSecurityCutoff

/-! Attach targets chosen from the past transcript to the contract's raw
queries. This makes the timing requirement of the fresh-target bound explicit. -/
namespace ShrincsGolfCandidate.ShrincsAdaptiveTargets

open ShrincsGolf OracleComp OracleSpec
open ShrincsRawSecurity
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false

abbrev History := List (Query × BitVec 256)
abbrev TargetRule := History → Query → BitVec 128

/-- Targets can use all earlier hash answers, but not the answer to the
query currently being annotated. Coin queries are forwarded unchanged. -/
def annotate {α : Type} (choose : TargetRule) (program : OracleComp World α)
    (history : History) : OracleComp ProbeWorld α :=
  OracleComp.construct (fun value _ => pure value)
    (fun q _ recur history => match q with
      | .inl coin => (query (spec := ProbeWorld) (.inl coin)) >>= fun answer => recur answer history
      | .inr request => (query (spec := ProbeWorld) (.inr (request, choose history request))) >>=
          fun answer => recur answer ((request, answer) :: history)) program history

theorem annotate_hash {α : Type} (choose : TargetRule) (request : Query)
    (next : BitVec 256 → OracleComp World α) (history : History) :
    annotate choose ((liftM (World.query (.inr request)) : OracleComp World _) >>= next) history =
      ((query (spec := ProbeWorld) (.inr (request, choose history request))) >>= fun answer =>
        annotate choose (next answer) ((request, answer) :: history)) := rfl

/-- Neither annotation nor the hit monitor changes the original answers.
The projection retains the final cache and the exact call count. -/
theorem counted_projection {α : Type} (choose : TargetRule) (program : OracleComp World α)
    (history : History) (cache : QueryCache HashSpec) (bad : Bool) (used : Nat) :
    (fun result => (result.1, result.2.calls, result.2.cache)) <$>
      (simulateQ monitored (annotate choose program history)).run ⟨cache, bad, used⟩ =
    (fun result : α × Nat × QueryCache HashSpec => (result.1, used + result.2.1, result.2.2)) <$>
      ShrincsQueryCutoff.run ShrincsTranscript.shared hashCost program cache := by
  induction program using OracleComp.inductionOn generalizing history cache bad used with
  | pure value => simp [annotate, ShrincsQueryCutoff.run_pure]
  | query_bind q next ih =>
    cases q with
    | inl coin =>
      change (fun result => (result.1, result.2.calls, result.2.cache)) <$>
        (simulateQ monitored ((query (spec := ProbeWorld) (.inl coin)) >>= _)).run _ = _
      rw [simulateQ_bind, simulateQ_HasQuery_query, StateT.run_bind, monitored_coin,
        ShrincsQueryCutoff.run_query]
      change _ = (fun result : α × Nat × QueryCache HashSpec => (result.1, used + result.2.1, result.2.2)) <$>
        ((do let answer ← query (spec := unifSpec) coin; pure (answer, cache)) >>= _)
      simp only [map_bind, bind_assoc, pure_bind, Functor.map_map, hashCost, Nat.zero_add]
      apply bind_congr
      intro answer
      exact ih answer history cache bad used
    | inr request =>
      rw [annotate_hash]
      rw [simulateQ_bind, simulateQ_HasQuery_query, StateT.run_bind, monitored_hash,
        ShrincsQueryCutoff.run_query]
      change _ = (fun result : α × Nat × QueryCache HashSpec => (result.1, used + result.2.1, result.2.2)) <$>
        ((HashSpec.randomOracle request).run cache >>= _)
      rw [randomOracle.run_eq]
      cases hc : cache request with
      | some answer =>
        simp only [hc, pure_bind, Functor.map_map, hashCost]
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ih answer ((request, answer) :: history) cache bad (used + 1)
      | none =>
        simp only [hc, map_bind, bind_assoc, pure_bind, Functor.map_map, hashCost]
        apply bind_congr
        intro answer
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ih answer ((request, answer) :: history) (cache.cacheQuery request answer)
            (bad || decide (answer.extractLsb' 0 128 = choose history request)) (used + 1)

/-- Exact agreement with the competition's counter, not an expected or
fresh-query count. Cache hits still count as one call. -/
theorem contract_projection {α : Type} (choose : TargetRule) (program : OracleComp World α) :
    (fun result => (result.1, result.2.calls)) <$>
      (simulateQ monitored (annotate choose program [])).run ⟨∅, false, 0⟩ =
      (simulateQ countedOracle program).run.run' ∅ := by
  have h := congrArg (fun computation => (fun result => (result.1, result.2.1)) <$> computation)
    (counted_projection choose program [] ∅ false 0)
  simp only [Functor.map_map, Nat.zero_add] at h
  exact h.trans (ShrincsSecurityCutoff.run_counted program ∅)

/-- A target-selection reduction which only uses past answers pays at
most Q / 2^128 for a fresh low-half hit in a Q-call execution. -/
theorem adaptive_targets_bound {α : Type} (choose : TargetRule)
    (program : OracleComp World α) (budget : Nat) :
    Pr[fun result => result.2.hit = true ∧ result.2.calls ≤ budget |
      (simulateQ monitored (annotate choose program [])).run ⟨∅, false, 0⟩] ≤
      (budget : ENNReal) / (2 : ENNReal) ^ (128 : Nat) :=
  fresh_hit_budget (annotate choose program []) budget

/-- Transfer the fresh-target bound to an original-program event once an
online detector has been proved to flag that event. The detection premise
is an explicit remaining reduction obligation, not an assumption about the hash. -/
theorem event_bound_of_detected {α : Type} (choose : TargetRule)
    (program : OracleComp World α) (budget : Nat) (event : α → Prop)
    (detected : ∀ result ∈ support
      ((simulateQ monitored (annotate choose program [])).run ⟨∅, false, 0⟩),
      event result.1 → result.2.calls ≤ budget → result.2.hit = true) :
    Pr[fun result => event result.1 ∧ result.2 ≤ budget |
      (simulateQ countedOracle program).run.run' ∅] ≤
      (budget : ENNReal) / (2 : ENNReal) ^ (128 : Nat) := by
  rw [← contract_projection choose program, probEvent_map]
  apply le_trans _ (adaptive_targets_bound choose program budget)
  apply probEvent_mono
  intro result hr he
  exact ⟨detected result hr he.1 he.2, he.2⟩

end ShrincsGolfCandidate.ShrincsAdaptiveTargets

#print axioms ShrincsGolfCandidate.ShrincsAdaptiveTargets.contract_projection
#print axioms ShrincsGolfCandidate.ShrincsAdaptiveTargets.adaptive_targets_bound

#print axioms ShrincsGolfCandidate.ShrincsAdaptiveTargets.event_bound_of_detected
