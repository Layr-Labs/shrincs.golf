import ShrincsGolfCandidate.ShrincsSecuritySignerDigest
import ShrincsGolfCandidate.ShrincsPrivateGuessing

/-! Derive the cache hypotheses of the first-signing comparison from the
existing ideal-game query log, including actual costs and private coin calls. -/
namespace ShrincsGolfCandidate.ShrincsSecurityDigestHistory
open ShrincsGolf OracleComp OracleSpec ShrincsPrivateEncoding ShrincsPrivateCoupling ShrincsPrivateGuessing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def Covers (cache : Cache) (history : List Input) : Prop :=
  ∀ q, cache q ≠ none → q ∈ history

private theorem update {c : Cache} {history : List Input} (cover : Covers c history)
    (q : Input) (answer : BitVec 256) : Covers (c.cacheQuery q answer) (q :: history) := by
  intro t ht
  by_cases he : t = q
  · exact List.mem_cons.mpr (Or.inl he)
  · exact List.mem_cons.mpr (Or.inr (cover t (by simpa only [QueryCache.cacheQuery_of_ne _ _ he] using ht)))

private theorem step {q : SplitWorld.Domain} {s : TraceState} (cover : Covers s.1 s.2)
    {r : SplitWorld.Range q × TraceState} (hr : r ∈ support ((logged q).run s)) : Covers r.2.1 r.2.2 := by
  obtain ⟨c,h⟩ := s
  cases q with
  | inl coin =>
    simp only [logged, StateT.run, ordinary_coin, support_map, Set.mem_image, bind_pure_comp] at hr
    obtain ⟨r',hr',rfl⟩ := hr
    change r' ∈ support ((do let x ← query (spec := unifSpec) coin; pure (x,c)) : ProbComp _) at hr'
    rw [mem_support_bind_iff] at hr'
    obtain ⟨x,_,hx⟩ := hr'
    simp only [support_pure, Set.mem_singleton_iff] at hx
    subst r'
    exact cover
  | inr q =>
    simp only [logged, StateT.run, support_map, Set.mem_image] at hr
    obtain ⟨r',hr',rfl⟩ := hr
    change r' ∈ support ((SplitSpec.randomOracle q).run c) at hr'
    rw [randomOracle.run_eq] at hr'
    cases hc : c q with
    | some answer =>
      simp only [hc, support_pure, Set.mem_singleton_iff] at hr'
      subst r'
      exact fun t ht => List.mem_cons.mpr (Or.inr (cover t ht))
    | none =>
      simp only [hc, mem_support_bind_iff] at hr'
      obtain ⟨answer,_,ha⟩ := hr'
      simp only [support_pure, Set.mem_singleton_iff] at ha
      subst r'
      exact update cover q answer

/-- Holds for every adaptive program, so it applies to every intermediate
prefix of a real interaction of the ideal private game. -/
theorem trace_covers {α : Type} (program : OracleComp SplitWorld α) (state : TraceState)
    (cover : Covers state.1 state.2) : ∀ result ∈ support ((simulateQ logged program).run state),
      Covers result.2.1 result.2.2 := by
  induction program using OracleComp.inductionOn generalizing state with
  | pure value => simpa only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff, forall_eq] using cover
  | query_bind q next ih =>
    rw [simulateQ_query_bind]
    change ∀ result ∈ support ((logged q).run state >>= fun st => (simulateQ logged (next st.1)).run st.2), _
    intro result hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨st,hs,ht⟩ := hr
    exact ih st.1 st.2 (step cover hs) result ht

def rawHistory (h : List Input) : List Query := h.filterMap fun input => match input with
  | .inl q => some q
  | .inr _ => none

theorem raw_logged {c : Cache} {h : List Input} (cover : Covers c h) :
    ∀ q, c (.inl q) ≠ none → q ∈ rawHistory h := by
  intro q hq
  exact List.mem_filterMap.mpr ⟨.inl q, cover _ hq, rfl⟩

theorem fresh_message {c : Cache} {h : List Input} (cover : Covers c h) (m : Message)
    (first : (.inr (.inr m) : Input) ∉ h) : c (.inr (.inr m)) = none := by
  by_contra hn
  exact first (cover _ hn)

theorem empty_start {α : Type} (program : OracleComp SplitWorld α) :
    ∀ r ∈ support ((simulateQ logged program).run (∅,[])), Covers r.2.1 r.2.2 :=
  trace_covers program (∅,[]) (by intro q h; exact (h rfl).elim)

/-- Sum all candidate advance-digest guesses over distinct messages in the
full log of any structurally bounded adaptive ideal-game execution. Includes
cache hits and honest queries in the outer bound, exactly as the contract does. -/
theorem total_prior_budget {α : Type} (program : OracleComp SplitWorld α) (budget : Nat)
    (bound : IsQueryBound program budget (fun q b => charge q ≤ b) (fun q b => b - charge q))
    (root : ShrincsSha2.Node) (messages : Finset Message) :
    ∀ r ∈ support ((simulateQ logged program).run (∅,[])),
      (∑ m ∈ messages, ShrincsSecurityDigestPrior.priorCount root m (rawHistory r.2.2)) ≤ budget := by
  intro r hr
  apply (ShrincsSecurityDigestPrior.total_count root messages (rawHistory r.2.2)).trans
  apply (List.length_filterMap_le _ r.2.2).trans
  simpa only [List.length_nil, Nat.zero_add] using trace_length program budget (∅,[]) bound r hr

end ShrincsGolfCandidate.ShrincsSecurityDigestHistory
#print axioms ShrincsGolfCandidate.ShrincsSecurityDigestHistory.empty_start
#print axioms ShrincsGolfCandidate.ShrincsSecurityDigestHistory.total_prior_budget
