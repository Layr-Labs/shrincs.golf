import ShrincsGolfCandidate.ShrincsSecurityFiniteTable

/-! Record the contract's exact hash cost inside a world program so fixed-hash
comparisons transfer through the lazy random oracle even when query orders differ. -/
namespace ShrincsGolfCandidate.ShrincsSecurityFixedCount
open ShrincsGolf OracleComp OracleSpec ShrincsSecurityFiniteTable
set_option backward.isDefEq.respectTransparency false

/-- Free coins leave `used` unchanged. Every raw hash call consumes one unit. -/
def count {α : Type} (program : OracleComp World α) : Nat → OracleComp World (α × Nat) :=
  OracleComp.construct (fun value used => pure (value,used)) (fun q _ recur used =>
    (liftM (World.query q) : OracleComp World (World.Range q)) >>= fun answer =>
      recur answer (used + hashCost q)) program

/-- The instrumented result and count exactly match the additive writer used by the contract. -/
theorem project {α : Type} (program : OracleComp World α) (cache : QueryCache HashSpec) (used : Nat) :
    (simulateQ ShrincsTranscript.shared (count program used)).run' cache =
      (fun result : α × Nat × QueryCache HashSpec => (result.1, used + result.2.1)) <$>
        ShrincsQueryCutoff.run ShrincsTranscript.shared hashCost program cache := by
  induction program using OracleComp.inductionOn generalizing cache used with
  | pure value => simp [count]
  | query_bind q next ih =>
    change (simulateQ ShrincsTranscript.shared ((liftM (World.query q) : OracleComp World (World.Range q)) >>= _)).run' cache = _
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind,
      ShrincsQueryCutoff.run_query, map_bind]
    apply bind_congr
    intro step
    rw [Functor.map_map]
    change (simulateQ ShrincsTranscript.shared (count (next step.1) (used + hashCost q))).run' step.2 = _
    simpa only [Function.comp_apply, Nat.add_assoc] using ih step.1 step.2 (used + hashCost q)

/-- Pointwise fixed-hash equality of instrumented laws suffices for equality of
complete experiment laws, including the actual total hash count. -/
theorem counted_ext {α : Type} (p q : OracleComp World α)
    (eq : ∀ h, 𝒮[simulateQ (fixed h) (count p 0)] = 𝒮[simulateQ (fixed h) (count q 0)]) :
    𝒮[(simulateQ countedOracle p).run.run' ∅] = 𝒮[(simulateQ countedOracle q).run.run' ∅] := by
  have pc (r : OracleComp World α) : (simulateQ ShrincsTranscript.shared (count r 0)).run' ∅ =
    (simulateQ countedOracle r).run.run' ∅ := by
    simpa only [project, Nat.zero_add] using ShrincsSecurityCutoff.run_counted r ∅
  rw [← pc p, ← pc q]
  exact shared_ext _ _ eq

/-- A machine may perform a different number of raw calls. To transfer the
security bound it suffices to dominate its winning budget event for each fixed hash. -/
theorem counted_event_le {α β : Type} (p : OracleComp World α) (q : OracleComp World β)
    (ep : α × Nat → Prop) (eq : β × Nat → Prop)
    (hle : ∀ h, Pr[ep | simulateQ (fixed h) (count p 0)] ≤
      Pr[eq | simulateQ (fixed h) (count q 0)]) :
    Pr[ep | (simulateQ countedOracle p).run.run' ∅] ≤ Pr[eq | (simulateQ countedOracle q).run.run' ∅] := by
  classical
  have pc {γ : Type} (r : OracleComp World γ) : (simulateQ ShrincsTranscript.shared (count r 0)).run' ∅ =
    (simulateQ countedOracle r).run.run' ∅ := by
    simpa only [project, Nat.zero_add] using ShrincsSecurityCutoff.run_counted r ∅
  let D := footprint (count p 0) ∪ footprint (count q 0)
  rw [← pc p, ← pc q, ← probEvent_evalSPMF, ← probEvent_evalSPMF (p := eq),
    shared_eager (count p 0) D Finset.subset_union_left,
    shared_eager (count q 0) D Finset.subset_union_right,
    probEvent_evalSPMF, probEvent_evalSPMF, probEvent_bind_eq_tsum, probEvent_bind_eq_tsum]
  exact ENNReal.tsum_le_tsum fun g => mul_le_mul' le_rfl (hle _)

/-- Security transfer for the actual SHA2 entry points and the stated adversary,
lifetime, strong freshness, and budget, using fixed-hash event domination. -/
theorem candidate_security (secure : ShrincsSecurityGame.Secure ShrincsSecurityGame.candidate)
    (transfer : ∀ (adversary : Adversary ShrincsMachine.submission.sizes) (Q : Nat), 1 ≤ Q → ∀ h,
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q | simulateQ (fixed h) (count (ShrincsMachine.submission.game adversary) 0)] ≤
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q | simulateQ (fixed h)
        (count (ShrincsSecurityGame.game ShrincsSecurityGame.candidate adversary) 0)]) :
    ShrincsMachine.submission.Security := by
  intro adversary Q hQ
  exact (counted_event_le _ _ _ _ (transfer adversary Q hQ)).trans (secure adversary Q hQ)

end ShrincsGolfCandidate.ShrincsSecurityFixedCount
#print axioms ShrincsGolfCandidate.ShrincsSecurityFixedCount.counted_ext
#print axioms ShrincsGolfCandidate.ShrincsSecurityFixedCount.candidate_security
