import ShrincsGolfCandidate.ShrincsTranscript
import VCVio.OracleComp.QueryTracking.QueryBound

/-!
# A query cutoff preserving the actual-run budget event

Game hops with a structural query bound must first be connected to the
contract's event `win ∧ calls ≤ Q`. This cutoff aborts before an over-budget
query; it does not replace that query's answer with a default value.
Zero-cost queries remain unrestricted.
-/

namespace ShrincsGolfCandidate.ShrincsQueryCutoff

open ShrincsGolf OracleComp OracleSpec

set_option backward.isDefEq.respectTransparency false

variable {ι α σ : Type} {spec : OracleSpec ι}

/-- Stop before the first query whose charge exceeds the remaining budget. -/
def cut (charge : spec.Domain → Nat) (program : OracleComp spec α) :
    Nat → OracleComp spec (Option α) :=
  OracleComp.construct
    (fun value _ => pure (some value))
    (fun q _ recur budget =>
      if charge q ≤ budget then (liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)) >>= fun answer => recur answer (budget - charge q)
      else pure none) program

@[simp] theorem cut_pure (charge : spec.Domain → Nat) (value : α) (budget : Nat) :
    cut charge (pure value) budget = pure (some value) := rfl

theorem cut_query (charge : spec.Domain → Nat) (q : spec.Domain)
    (next : spec.Range q → OracleComp spec α) (budget : Nat) :
    cut charge ((liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)) >>= next) budget =
      if charge q ≤ budget then (liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)) >>= fun answer => cut charge (next answer) (budget - charge q)
      else pure none := rfl

/-- Every branch obeys the structural budget, without a hypothesis on the
original adaptive program. -/
theorem cut_bound (charge : spec.Domain → Nat) (program : OracleComp spec α) (budget : Nat) :
    IsQueryBound (cut charge program budget) budget
      (fun q b => charge q ≤ b) (fun q b => b - charge q) := by
  induction program using OracleComp.inductionOn generalizing budget with
  | pure value => simp
  | query_bind q next ih =>
      rw [cut_query]
      split
      · exact ⟨‹charge q ≤ budget›, fun answer => ih answer _⟩
      · simp

/-- Unwrap the ordinary additive writer while retaining the handler state. -/
def run (impl : QueryImpl spec (StateT σ ProbComp)) (charge : spec.Domain → Nat)
    (program : OracleComp spec α) (state : σ) : ProbComp (α × Nat × σ) :=
  (fun result => (result.1.1, Multiplicative.toAdd result.1.2, result.2)) <$>
    ((simulateQ (impl.withAddCost charge) program).run).run state

@[simp] theorem run_pure (impl : QueryImpl spec (StateT σ ProbComp))
    (charge : spec.Domain → Nat) (value : α) (state : σ) :
    run impl charge (pure value) state = pure (value, 0, state) := by
  simp [run]

theorem run_query (impl : QueryImpl spec (StateT σ ProbComp))
    (charge : spec.Domain → Nat) (q : spec.Domain)
    (next : spec.Range q → OracleComp spec α) (state : σ) :
    run impl charge ((liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)) >>= next) state =
      ((impl q).run state >>= fun step =>
        (fun result => (result.1, charge q + result.2.1, result.2.2)) <$>
          run impl charge (next step.1) step.2) := by
  simp [run, QueryImpl.withAddCost_apply,
    WriterT.run_bind, AddWriterT.run_addTell,
    WriterT.run_liftM, StateT.run_bind, StateT.run_map,
    bind_assoc, map_bind, Functor.map_map]

/-- The cutoff's measured cost is bounded on every possible run, even on an
aborted branch. The handler may have arbitrary internal state and cached replies. -/
theorem cut_cost (impl : QueryImpl spec (StateT σ ProbComp))
    (charge : spec.Domain → Nat) (program : OracleComp spec α) (budget : Nat) (state : σ) :
    ∀ result ∈ support (run impl charge (cut charge program budget) state),
      result.2.1 ≤ budget := by
  induction program using OracleComp.inductionOn generalizing budget state with
  | pure value =>
      simp only [cut_pure, run_pure, support_pure, Set.mem_singleton_iff]
      intro result hr
      subst result
      exact Nat.zero_le _
  | query_bind q next ih =>
      rw [cut_query]
      split
      · rename_i hc
        rw [run_query]
        intro result hr
        rw [mem_support_bind_iff] at hr
        obtain ⟨step, _, hrest⟩ := hr
        rw [support_map, Set.mem_image] at hrest
        obtain ⟨suffix, hs, he⟩ := hrest
        have hn := ih step.1 (budget - charge q) step.2 suffix hs
        subst result
        dsimp only
        omega
      · simp only [run_pure, support_pure, Set.mem_singleton_iff]
        intro result hr
        subst result
        exact Nat.zero_le _

/-- A successful bounded execution has exactly the same probability as the
corresponding original event within budget. The observation can depend on the
answer, the cost and the entire final handler state. -/
theorem cut_event (impl : QueryImpl spec (StateT σ ProbComp))
    (charge : spec.Domain → Nat) (program : OracleComp spec α)
    (budget : Nat) (state : σ) (event : α → Nat → σ → Prop) :
    Pr[(fun result => match result.1 with
        | none => False
        | some value => event value result.2.1 result.2.2) |
      run impl charge (cut charge program budget) state] =
    Pr[fun result => event result.1 result.2.1 result.2.2 ∧ result.2.1 ≤ budget |
      run impl charge program state] := by
  classical
  induction program using OracleComp.inductionOn generalizing budget state event with
  | pure value => simp [run_pure]
  | query_bind q next ih =>
      rw [cut_query]
      split
      · rename_i hc
        rw [run_query, run_query, probEvent_bind_eq_tsum, probEvent_bind_eq_tsum]
        apply tsum_congr
        intro step
        congr 1
        simp only [probEvent_map]
        have h := ih step.1 (budget - charge q) step.2
          (fun value cost finalState => event value (charge q + cost) finalState)
        convert h using 1
        · congr 1
        · congr 1
          funext result
          apply propext
          constructor <;> rintro ⟨he, hn⟩ <;> refine ⟨he, ?_⟩ <;>
            simp only at hn ⊢ <;> omega
      · rename_i hc
        rw [run_pure, run_query]
        simp only [probEvent_pure, if_false]
        symm
        apply probEvent_eq_zero
        intro result hr he
        rw [mem_support_bind_iff] at hr
        obtain ⟨step, _, hs⟩ := hr
        rw [support_map, Set.mem_image] at hs
        obtain ⟨suffix, _, rfl⟩ := hs
        dsimp only at he
        omega

end ShrincsGolfCandidate.ShrincsQueryCutoff

#print axioms ShrincsGolfCandidate.ShrincsQueryCutoff.cut_bound
#print axioms ShrincsGolfCandidate.ShrincsQueryCutoff.cut_cost
#print axioms ShrincsGolfCandidate.ShrincsQueryCutoff.cut_event
