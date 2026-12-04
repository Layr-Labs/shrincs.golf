import ShrincsGolfCandidate.BigRung.SecBase.FiniteTable
import ShrincsGolfCandidate.ShrincsQueryCutoff
import VCVio.EvalDist.Expectation
import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
import VCVio.OracleComp.QueryTracking.QueryBound
import VCVio.OracleComp.Constructions.SampleableType
import VCVio.OracleComp.HasQuery.Morphism
import VCVio.OracleComp.SimSemantics.StateT.StateProjection
/- Re-rooted copy of the reference module `ShrincsSecurityPlantedTable` (calc/infra/reroot.py); see big/PROGRESS-INFRA.md. -/

/-! Exact joint sampling of the honest hash circuit and the complete table
seen by a later adaptive computation. -/
namespace ShrincsGolfCandidate.BigRung.SecBase.PlantedTable
open LegacyGolf OracleComp OracleSpec
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {D : Type} [Fintype D] [DecidableEq D] [SampleableType (D → BitVec 256)]
abbrev Spec (D : Type) := D →ₒ BitVec 256
abbrev Cache (D : Type) := QueryCache (Spec D)
abbrev Table (D : Type) := D → BitVec 256

def overlay (c : Cache D) (g : Table D) : Table D := fun q => (c q).getD (g q)

omit [Fintype D] [SampleableType (D → BitVec 256)] in
private theorem update (c : Cache D) (g : Table D) (q : D) (y : BitVec 256) (fresh : c q = none) :
    overlay (c.cacheQuery q y) g = overlay c (Function.update g q y) := by
  funext t
  by_cases ht : t = q
  · subst t
    simp [overlay, fresh]
  · simp [overlay, QueryCache.cacheQuery_of_ne _ _ ht, Function.update_of_ne ht]

private theorem absorb {β : Type} (q : D) (k : Table D → ProbComp β) :
    𝒮[do let y ← $ᵗ BitVec 256; let base ← $ᵗ Table D; k (Function.update base q y)] =
      𝒮[($ᵗ Table D) >>= k] := by
  have h := evalSPMF_uniformSample_bind_update (R := BitVec 256) q
  have he := congrArg (fun m => m >>= fun t => 𝒮[k t]) h
  simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using he

/-- An adaptive honest circuit may run first against a lazy oracle. Once
its chosen coordinates and values have been recorded, filling every other
coordinate independently preserves the joint law of its result and the
complete oracle supplied to any subsequent computation. -/
theorem plant {α β : Type} (p : OracleComp (Spec D) α) (c : Cache D)
    (k : α → Table D → ProbComp β) :
    𝒮[(simulateQ (Spec D).randomOracle p).run c >>= fun st =>
      ($ᵗ Table D) >>= fun g => k st.1 (overlay st.2 g)] =
    𝒮[($ᵗ Table D) >>= fun g => k (evalWithAnswerFn (overlay c g) p) (overlay c g)] := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure x => simp
  | query_bind q next ih =>
    rw [simulateQ_query_bind, StateT.run_bind]
    change 𝒮[(((Spec D).randomOracle q).run c >>= fun st => (simulateQ (Spec D).randomOracle (next st.1)).run st.2) >>= _] = _
    have head (g : Table D) : evalWithAnswerFn (overlay c g) (liftM ((Spec D).query q) : OracleComp (Spec D) _) = overlay c g q := rfl
    rw [randomOracle.run_eq]
    cases hc : c q with
    | some v =>
      simp only [pure_bind]
      have hv (g : Table D) : overlay c g q = v := by simp [overlay,hc]
      simpa only [evalWithAnswerFn_bind, head, hv] using ih v c
    | none =>
      simp only [bind_assoc, pure_bind]
      let h : Table D → ProbComp β := fun g => k (evalWithAnswerFn (overlay c g) (next (overlay c g q))) (overlay c g)
      trans 𝒮[do let y ← $ᵗ BitVec 256; let g ← $ᵗ Table D; h (Function.update g q y)]
      · apply evalSPMF_bind_congr' _
        intro y
        rw [ih]
        apply evalSPMF_bind_congr' _
        intro g
        have he : overlay c (Function.update g q y) q = y := by simp [overlay,hc]
        simp only [h, he, update c g q y hc]
      · simpa only [h, evalWithAnswerFn_bind, head] using absorb q h

/-- On a circuit with distinct honest addresses on each path, its sampled
outputs form fresh independent rows, regardless of all previously used data.
The hypothesis is checked along paths and depends only on the circuit itself. -/
def Fresh {α : Type} (p : OracleComp (Spec D) α) : Cache D → Prop :=
  OracleComp.construct (fun _ _ => True) (fun q _ rec c => c q = none ∧ ∀ y, rec y (c.cacheQuery q y)) p

noncomputable def rows : QueryImpl (Spec D) (StateT (Cache D) ProbComp) := fun q c =>
  (fun y => (y,c.cacheQuery q y)) <$> ($ᵗ BitVec 256)

omit [Fintype D] [SampleableType (D → BitVec 256)] in
theorem independent {α : Type} (p : OracleComp (Spec D) α) (c : Cache D) (unique : Fresh p c) :
    (simulateQ (Spec D).randomOracle p).run c = (simulateQ rows p).run c := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure x => simp
  | query_bind q next ih =>
    change c q = none ∧ ∀ y, Fresh (next y) (c.cacheQuery q y) at unique
    rw [simulateQ_query_bind, simulateQ_query_bind, StateT.run_bind, StateT.run_bind]
    change (((Spec D).randomOracle q).run c >>= fun st => (simulateQ (Spec D).randomOracle (next st.1)).run st.2) =
      ((rows q).run c >>= fun st => (simulateQ rows (next st.1)).run st.2)
    rw [randomOracle.run_eq, unique.1]
    simp only [rows, StateT.run, bind_map_left, bind_assoc, pure_bind]
    apply bind_congr
    intro y
    exact ih y _ (unique.2 y)

end ShrincsGolfCandidate.BigRung.SecBase.PlantedTable
#print axioms ShrincsGolfCandidate.BigRung.SecBase.PlantedTable.plant
#print axioms ShrincsGolfCandidate.BigRung.SecBase.PlantedTable.independent
