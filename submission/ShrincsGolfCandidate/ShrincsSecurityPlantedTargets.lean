import ShrincsGolfCandidate.ShrincsSecurityPlantedTable
import ShrincsGolfCandidate.ShrincsAdaptiveTargets

/-! Bound output collisions against the honest coordinate of an addressed
hash circuit, including honest coordinates not previously queried online. -/
namespace ShrincsGolfCandidate.ShrincsSecurityPlantedTargets
open ShrincsGolf OracleComp OracleSpec ShrincsSecurityPlantedTable
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {D A : Type} [Fintype D] [DecidableEq D] [SampleableType (D → BitVec 256)]

/-- Answer canonical coordinates from the stored circuit. At all other
coordinates, test the fresh low half against the single honest output at the
requested address. Unusual encodings still reach the ordinary raw oracle. -/
def against {γ : Type} (decode : Query → Option D) (addr : D → A) (gold : Cache D)
    (target : A → BitVec 128) (p : OracleComp World γ) : OracleComp ShrincsRawSecurity.ProbeWorld γ :=
  OracleComp.construct (fun x => pure x) (fun q _ rec => match q with
    | .inl coin => query (spec := ShrincsRawSecurity.ProbeWorld) (.inl coin) >>= fun y => rec y
    | .inr wire => match decode wire with
      | none => query (spec := ShrincsRawSecurity.ProbeWorld) (.inr (wire,0)) >>= fun y => rec y
      | some d => match gold d with
        | some y => rec y
        | none => query (spec := ShrincsRawSecurity.ProbeWorld) (.inr (wire,target (addr d))) >>= fun y => rec y) p

omit [Fintype D] [DecidableEq D] [SampleableType (D → BitVec 256)] in
theorem collision {γ : Type} (decode : Query → Option D) (addr : D → A) (gold : Cache D)
    (target : A → BitVec 128) (p : OracleComp World γ) (Q : Nat) :
    Pr[fun x => x.2.hit = true ∧ x.2.calls ≤ Q |
      (simulateQ ShrincsRawSecurity.monitored (against decode addr gold target p)).run ⟨∅,false,0⟩] ≤
      (Q : ENNReal) / 2^128 := ShrincsRawSecurity.fresh_hit_budget _ Q

omit [Fintype D] [SampleableType (D → BitVec 256)] in
/-- Precomputing an arbitrary addressed honest circuit costs no factor
proportional to the size of its tree, because a raw call names only one address. -/
theorem circuit {β γ : Type} (honest : OracleComp (Spec D) β) (decode : Query → Option D)
    (addr : D → A) (target : β → Cache D → A → BitVec 128)
    (p : β → OracleComp World γ) (Q : Nat) :
    Pr[fun x => x.2.hit = true ∧ x.2.calls ≤ Q | ((simulateQ (Spec D).randomOracle honest).run ∅ >>= fun st =>
      (simulateQ ShrincsRawSecurity.monitored (against decode addr st.2 (target st.1 st.2) (p st.1))).run ⟨∅,false,0⟩)] ≤
      (Q : ENNReal) / 2^128 := by
  apply probEvent_bind_le_of_forall_le
  intro st _
  exact collision decode addr st.2 (target st.1 st.2) (p st.1) Q

/-- Forwarding the planted coordinates produces exactly the original online
program under the overlaid raw oracle, for every residual table. -/
def probeFixed (g : Hash) : QueryImpl ShrincsRawSecurity.ProbeWorld ProbComp
  | .inl coin => query (spec := unifSpec) coin
  | .inr (wire,_) => pure (g wire)

def overlayRaw (decode : Query → Option D) (gold : Cache D) (g : Hash) : Hash := fun wire =>
  ((decode wire).bind gold).getD (g wire)

omit [Fintype D] [DecidableEq D] [SampleableType (D → BitVec 256)] in
theorem simulate_fixed {γ : Type} (decode : Query → Option D) (addr : D → A) (gold : Cache D)
    (target : A → BitVec 128) (p : OracleComp World γ) (g : Hash) :
    simulateQ (probeFixed g) (against decode addr gold target p) =
      simulateQ (ShrincsSecurityFiniteTable.fixed (overlayRaw decode gold g)) p := by
  induction p using OracleComp.inductionOn with
  | pure x => simp [against]
  | query_bind q k ih =>
    rw [simulateQ_query_bind]
    cases q with
    | inl coin =>
      change simulateQ (probeFixed g) (query (spec := ShrincsRawSecurity.ProbeWorld) (.inl coin) >>= _) = _
      rw [simulateQ_bind, simulateQ_HasQuery_query]
      exact bind_congr ih
    | inr wire =>
      change simulateQ (probeFixed g) (match decode wire with
        | none => query (spec := ShrincsRawSecurity.ProbeWorld) (.inr (wire,0)) >>= fun y => against decode addr gold target (k y)
        | some d => match gold d with
          | some y => against decode addr gold target (k y)
          | none => query (spec := ShrincsRawSecurity.ProbeWorld) (.inr (wire,target (addr d))) >>= fun y => against decode addr gold target (k y)) =
        (pure (overlayRaw decode gold g wire) >>= fun y => simulateQ (ShrincsSecurityFiniteTable.fixed (overlayRaw decode gold g)) (k y))
      cases hd : decode wire with
      | none => simp only [simulateQ_bind, simulateQ_HasQuery_query, probeFixed, pure_bind, overlayRaw, hd, Option.bind, Option.getD_none]; exact ih _
      | some d =>
        cases hy : gold d <;> simp only [simulateQ_bind, simulateQ_HasQuery_query, probeFixed, pure_bind, overlayRaw, hd, Option.bind, hy, Option.getD_none, Option.getD_some] <;> exact ih _

end ShrincsGolfCandidate.ShrincsSecurityPlantedTargets
#print axioms ShrincsGolfCandidate.ShrincsSecurityPlantedTargets.circuit
#print axioms ShrincsGolfCandidate.ShrincsSecurityPlantedTargets.simulate_fixed
