import ShrincsGolfCandidate.ShrincsSecuritySeededOracle
/-! A pointwise event bound on a common deterministic residual hash transfers to the shared lazy oracle. -/
namespace ShrincsGolfCandidate.ShrincsSecurityFixedEvent
open ShrincsGolf OracleComp OracleSpec ShrincsSecurityOracleEmbedding ShrincsSecurityOracleExt
open ShrincsSecurityPlantedTable (Cache)
set_option backward.isDefEq.respectTransparency false

private theorem world {α β : Type} (p : OracleComp World α) (q : OracleComp World β)
    (a : α → Prop) (b : β → Prop)
    (h : ∀ f, Pr[a | simulateQ (ShrincsSecurityFiniteTable.fixed f) p] ≤
      Pr[b | simulateQ (ShrincsSecurityFiniteTable.fixed f) q]) :
    Pr[a | (simulateQ ShrincsTranscript.shared p).run' ∅] ≤ Pr[b | (simulateQ ShrincsTranscript.shared q).run' ∅] := by
  classical
  let ds := ShrincsSecurityFiniteTable.footprint p ∪ ShrincsSecurityFiniteTable.footprint q
  rw [probEvent_def,probEvent_def,ShrincsSecurityFiniteTable.shared_eager p ds Finset.subset_union_left,
    ShrincsSecurityFiniteTable.shared_eager q ds Finset.subset_union_right,←probEvent_def,←probEvent_def,
    probEvent_bind_eq_tsum,probEvent_bind_eq_tsum]
  exact ENNReal.tsum_le_tsum fun f => mul_le_mul_right (h _) _

theorem shared {D α β : Type} [DecidableEq D] [Countable D] (p : OracleComp (Model D) α)
    (q : OracleComp (Model D) β) (a : α → Prop) (b : β → Prop)
    (h : ∀ f, Pr[a | simulateQ (fixed f) p] ≤ Pr[b | simulateQ (fixed f) q]) :
    Pr[a | (simulateQ (ShrincsSecurityOracleEmbedding.shared D) p).run' ∅] ≤
    Pr[b | (simulateQ (ShrincsSecurityOracleEmbedding.shared D) q).run' ∅] := by
  rw [←renamed p,←renamed q]
  apply world
  intro f
  have hf : ShrincsSecurityFiniteTable.fixed f = fixed f := by funext w; cases w <;> rfl
  rw [hf,rename_fixed,rename_fixed]; exact h _

theorem seeded {D α β : Type} [DecidableEq D] [Countable D] (seed : Cache D) (p : OracleComp (Model D) α)
    (q : OracleComp (Model D) β) (a : α → Prop) (b : β → Prop)
    (h : ∀ f, Pr[a | simulateQ (fixed fun u => (seed u).getD (f u)) p] ≤ Pr[b | simulateQ (fixed f) q]) :
    Pr[a | (simulateQ (ShrincsSecurityOracleEmbedding.shared D) p).run' seed] ≤
    Pr[b | (simulateQ (ShrincsSecurityOracleEmbedding.shared D) q).run' ∅] := by
  rw [ShrincsSecuritySeededOracle.eliminate]
  apply shared
  intro f; rw [ShrincsSecuritySeededOracle.against]; exact h f

end ShrincsGolfCandidate.ShrincsSecurityFixedEvent
#print axioms ShrincsGolfCandidate.ShrincsSecurityFixedEvent.seeded
