import ShrincsGolfCandidate.ShrincsRandomizerGuessing

/-! Probability loss for replacing the keyed randomizer by an independent oracle. -/
namespace ShrincsGolfCandidate.ShrincsRandomizerHop

open ShrincsGolf OracleComp OracleSpec
open ShrincsRandomizerEncoding ShrincsRandomizerCoupling ShrincsRandomizerGuessing
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false

theorem flag_stays_true {α : Type} (merged : Bool) (key : BitVec 128)
    (program : OracleComp SplitWorld α) (state : Cache × Bool) (h : state.2 = true) :
    ∀ result ∈ support ((simulateQ (monitored merged key) program).run state),
      result.2.2 = true := by
  induction program using OracleComp.inductionOn generalizing state with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff]
    intro result hr
    subst result
    exact h
  | query_bind q next ih =>
    rw [simulateQ_query_bind]
    change ∀ result ∈ support ((monitored merged key q).run state >>= fun step =>
      (simulateQ (monitored merged key) (next step.1)).run step.2), _
    intro result hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨step, hs, ht⟩ := hr
    exact ih step.1 step.2 (flag_monotone merged key q state h step hs) result ht

theorem good_output {α : Type} (key : BitVec 128)
    (program : OracleComp SplitWorld α) (cache finalCache : Cache) (answer : α) :
    Pr[= (answer, finalCache, false) |
      (simulateQ (monitored false key) program).run (cache, false)] =
    Pr[= (answer, finalCache, false) |
      (simulateQ (monitored true key) program).run (cache, false)] := by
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
            (simulateQ (monitored merged key) (rest value)).run (nextCache, true)] = 0 := by
        apply probOutput_eq_zero_of_not_mem_support
        intro h
        have hb := flag_stays_true merged key (rest value)
          (nextCache, true) rfl (answer, finalCache, false) h
        cases hb
      rw [hz false, hz true]
      simp

/-- The success event may inspect the complete output and final oracle cache. -/
theorem event_le {α : Type} (key : BitVec 128)
    (program : OracleComp SplitWorld α) (cache : Cache) (event : α × Cache → Prop) :
    Pr[fun result => event (result.1, result.2.1) |
      (simulateQ (monitored true key) program).run (cache, false)] ≤
    Pr[fun result => event (result.1, result.2.1) |
      (simulateQ (monitored false key) program).run (cache, false)] +
    Pr[fun result => result.2.2 = true |
      (simulateQ (monitored false key) program).run (cache, false)] := by
  classical
  let real := (simulateQ (monitored true key) program).run (cache, false)
  let ideal := (simulateQ (monitored false key) program).run (cache, false)
  have hg :
      Pr[fun r => event (r.1, r.2.1) ∧ r.2.2 = false | real] =
      Pr[fun r => event (r.1, r.2.1) ∧ r.2.2 = false | ideal] := by
    rw [probEvent_eq_tsum_ite, probEvent_eq_tsum_ite]
    apply tsum_congr
    rintro ⟨a, c, b⟩
    cases b <;> simp [real, ideal, good_output]
  calc
    _ ≤ Pr[fun r => (event (r.1, r.2.1) ∧ r.2.2 = false) ∨ r.2.2 = true | real] := by
      apply probEvent_mono''
      intro r hr
      cases h : r.2.2 <;> simp [hr]
    _ ≤ Pr[fun r => event (r.1, r.2.1) ∧ r.2.2 = false | real] +
        Pr[fun r => r.2.2 = true | real] := probEvent_or_le _ _ _
    _ = Pr[fun r => event (r.1, r.2.1) ∧ r.2.2 = false | ideal] +
        Pr[fun r => r.2.2 = true | ideal] := by
      rw [hg, ← bad_probability_eq]
    _ ≤ _ := add_le_add (probEvent_mono'' fun r hr => hr.1) le_rfl

/-- Averaging the independent hidden key gives a loss of at most Q / 2^128.
The cutoff counts all hash calls, including internal signing and verification. -/
theorem cut_event_le {α : Type} (program : OracleComp SplitWorld α)
    (cache : Cache) (budget : Nat) (event : Option α × Cache → Prop) :
    Pr[fun result => event (result.1, result.2.1) |
      (($ᵗ BitVec 128) >>= fun key =>
        (simulateQ (monitored true key)
          (ShrincsQueryCutoff.cut charge program budget)).run (cache, false))] ≤
    Pr[fun result => event (result.1, result.2.1) |
      (($ᵗ BitVec 128) >>= fun key =>
        (simulateQ (monitored false key)
          (ShrincsQueryCutoff.cut charge program budget)).run (cache, false))] +
      (budget : ENNReal) * ((2 : ENNReal) ^ (128 : Nat))⁻¹ := by
  have h := ideal_cut_guess program cache budget
  refine le_trans ?_ (add_le_add le_rfl h)
  simp only [probEvent_bind_eq_tsum, ← ENNReal.tsum_add, ← mul_add]
  apply ENNReal.tsum_le_tsum
  intro key
  exact mul_le_mul' le_rfl (event_le key _ cache event)

/-- Removing the private bad flag preserves every output/cache event. -/
theorem erase_event {α : Type} (merged : Bool) (key : BitVec 128)
    (program : OracleComp SplitWorld α) (cache : Cache) (event : α × Cache → Prop) :
    Pr[fun r => event (r.1, r.2.1) |
      (simulateQ (monitored merged key) program).run (cache, false)] =
    Pr[event | (simulateQ (ordinary merged key) program).run cache] := by
  have h := congrArg (fun computation => Pr[event | computation])
    (monitored_erases merged key program cache false)
  simpa only [probEvent_map, Function.comp_def, Prod.map, id_eq] using h

/-- The game-hop bound on the actual output/cache distributions, without
any proof-only flag in either game. -/
theorem ordinary_cut_event_le {α : Type} (program : OracleComp SplitWorld α)
    (cache : Cache) (budget : Nat) (event : Option α × Cache → Prop) :
    Pr[event | (($ᵗ BitVec 128) >>= fun key =>
      (simulateQ (ordinary true key)
        (ShrincsQueryCutoff.cut charge program budget)).run cache)] ≤
    Pr[event | (($ᵗ BitVec 128) >>= fun key =>
      (simulateQ (ordinary false key)
        (ShrincsQueryCutoff.cut charge program budget)).run cache)] +
      (budget : ENNReal) * ((2 : ENNReal) ^ (128 : Nat))⁻¹ := by
  have h := cut_event_le program cache budget event
  simp only [probEvent_bind_eq_tsum, erase_event] at h ⊢
  exact h

/-- Translate a cutoff success event to the original execution's measured budget. -/
theorem cutoff_probability {α : Type} (merged : Bool) (key : BitVec 128)
    (program : OracleComp SplitWorld α) (cache : Cache) (budget : Nat)
    (event : α × Cache → Prop) :
    Pr[(fun r => match r.1 with
        | none => False
        | some a => event (a, r.2)) |
      (simulateQ (ordinary merged key)
        (ShrincsQueryCutoff.cut charge program budget)).run cache] =
    Pr[fun r => event (r.1, r.2.2) ∧ r.2.1 ≤ budget |
      ShrincsQueryCutoff.run (ordinary merged key) charge program cache] := by
  rw [← ShrincsQueryCutoff.cut_event (ordinary merged key) charge program budget cache
    (fun a _ c => event (a, c))]
  have h := congrArg (fun computation =>
    Pr[(fun r => match r.1 with | none => False | some a => event (a, r.2)) | computation])
    (erase_cost (ordinary merged key) (ShrincsQueryCutoff.cut charge program budget) cache)
  simp only [probEvent_map, Function.comp_def] at h
  rw [← h]
  congr 1

/-- No global query-bound premise: compare success on runs whose actual
hash-call count is within the budget, as required by the security experiment. -/
theorem within_budget_event_le {α : Type} (program : OracleComp SplitWorld α)
    (cache : Cache) (budget : Nat) (event : α × Cache → Prop) :
    Pr[fun r => event (r.1, r.2.2) ∧ r.2.1 ≤ budget |
      (($ᵗ BitVec 128) >>= fun key =>
        ShrincsQueryCutoff.run (ordinary true key) charge program cache)] ≤
    Pr[fun r => event (r.1, r.2.2) ∧ r.2.1 ≤ budget |
      (($ᵗ BitVec 128) >>= fun key =>
        ShrincsQueryCutoff.run (ordinary false key) charge program cache)] +
      (budget : ENNReal) * ((2 : ENNReal) ^ (128 : Nat))⁻¹ := by
  have h := ordinary_cut_event_le program cache budget
    (fun r => match r.1 with | none => False | some a => event (a, r.2))
  simpa only [probEvent_bind_eq_tsum, cutoff_probability] using h

end ShrincsGolfCandidate.ShrincsRandomizerHop

#print axioms ShrincsGolfCandidate.ShrincsRandomizerHop.cut_event_le

#print axioms ShrincsGolfCandidate.ShrincsRandomizerHop.ordinary_cut_event_le

#print axioms ShrincsGolfCandidate.ShrincsRandomizerHop.within_budget_event_le
