import ShrincsGolfCandidate.ShrincsSecurityKeygenHead
import ShrincsGolfCandidate.ShrincsSecurityPublicTrace

/-! In every history of the actual cut game, the public query trace is
strictly shorter than the full positive measured budget. -/
namespace ShrincsGolfCandidate.ShrincsSecurityPublicBudget
open ShrincsGolf OracleComp OracleSpec ShrincsPrivateCoupling ShrincsSecurityDigestGame ShrincsSecurityDigestBudget
open ShrincsSecurityPublicTrace ShrincsSecurityKeygenHead
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

private theorem extend_le (q : Marked.Domain) (qs : List Query) :
    (extend q qs).length ≤ qs.length + ShrincsSecurityDigestBudget.charge q := by
  cases q with
  | inr key => simp [extend,ShrincsSecurityDigestBudget.charge]
  | inl w => cases w with
    | inl coin => simp [extend,ShrincsSecurityDigestBudget.charge,splitCharge,ShrincsPrivateGuessing.charge]
    | inr i => cases i <;> simp [extend,ShrincsSecurityDigestBudget.charge,splitCharge,ShrincsPrivateGuessing.charge]

private theorem internal_cost (q : Marked.Domain) (hq : internal q) (qs : List Query) :
    extend q qs = qs ∧ ShrincsSecurityDigestBudget.charge q=1 := by
  cases q with
  | inr p => cases hq
  | inl w => cases w with
    | inl coin => cases hq
    | inr i => cases i with
      | inl raw => cases hq
      | inr privateCall => cases privateCall with
        | inl a => exact ⟨rfl,rfl⟩
        | inr m => cases hq

variable {σ : Type} (impl : QueryImpl Marked (StateT σ ProbComp))

theorem length_bound {α : Type} (p : Program α) (Q : Nat) (s : σ) (qs : List Query) :
    ∀ r ∈ support ((simulateQ (withTrace impl) (ShrincsQueryCutoff.cut ShrincsSecurityDigestBudget.charge p Q)).run (s,qs)),
        r.2.2.length ≤ qs.length + Q := by
  induction p using OracleComp.inductionOn generalizing s qs Q with
  | pure a => simp
  | query_bind q k ih =>
    rw [ShrincsQueryCutoff.cut_query]
    by_cases hb : ShrincsSecurityDigestBudget.charge q ≤ Q
    · rw [if_pos hb,simulateQ_query_bind,StateT.run_bind]
      change ∀ r ∈ support ((((fun x => (x.1,x.2,extend q qs)) <$> (impl q).run s) >>= fun st =>
        (simulateQ (withTrace impl) (ShrincsQueryCutoff.cut ShrincsSecurityDigestBudget.charge (k st.1) (Q-ShrincsSecurityDigestBudget.charge q))).run st.2)), _
      rw [bind_map_left]
      intro r hr
      rw [mem_support_bind_iff] at hr
      obtain ⟨x,_,hx⟩ := hr
      have h := ih x.1 (Q-ShrincsSecurityDigestBudget.charge q) x.2 (extend q qs) r hx
      have le := extend_le q qs
      omega
    · simp [hb]

/-- This holds under all choices of actual oracle interpreter and all
private coins, including failure, mismatched-cache and over-lifetime runs. -/
theorem candidate (a : Adversary ShrincsPrivateGame.sizes) (Q : Nat) (hQ : 0 < Q) (s : σ) :
    ∀ r ∈ support ((simulateQ (withTrace impl) (ShrincsQueryCutoff.cut ShrincsSecurityDigestBudget.charge
      (ShrincsSecurityDigestGame.game a) Q)).run (s,[])), r.2.2.length < Q := by
  obtain ⟨q,hq,next,he⟩ := keygen
  obtain ⟨hc,charge⟩ := internal_cost q hq []
  have fits : ShrincsSecurityDigestBudget.charge q ≤ Q := by omega
  rw [ShrincsSecurityDigestGame.game,he,bind_assoc,ShrincsQueryCutoff.cut_query,if_pos fits,simulateQ_query_bind,StateT.run_bind]
  intro r hr
  rw [mem_support_bind_iff] at hr
  obtain ⟨x,hx,hr⟩ := hr
  change x ∈ support ((withTrace impl q).run (s,[])) at hx
  simp only [withTrace,StateT.run,support_map,Set.mem_image] at hx
  obtain ⟨v,_,rfl⟩ := hx
  rw [hc] at hr
  have hh := length_bound impl _ (Q-ShrincsSecurityDigestBudget.charge q) v.2 [] r hr
  simp only [List.length_nil,Nat.zero_add] at hh
  omega

end ShrincsGolfCandidate.ShrincsSecurityPublicBudget
#print axioms ShrincsGolfCandidate.ShrincsSecurityPublicBudget.candidate
