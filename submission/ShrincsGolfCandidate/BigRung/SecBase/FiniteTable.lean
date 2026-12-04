import ShrincsGolfCandidate.BigRung.SecBase.Cutoff
import ShrincsGolfCandidate.ShrincsQueryCutoff
import VCVio.EvalDist.Expectation
import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
import VCVio.OracleComp.QueryTracking.QueryBound
import VCVio.OracleComp.Constructions.SampleableType
import VCVio.OracleComp.HasQuery.Morphism
import VCVio.OracleComp.SimSemantics.StateT.StateProjection
/- Re-rooted copy of the reference module `ShrincsSecurityFiniteTable` (calc/infra/reroot.py); see big/PROGRESS-INFRA.md. -/

/-! A finite adaptive world program only reads finitely many coordinates of the
shared hash, even when local coins change all later queries. -/
namespace ShrincsGolfCandidate.BigRung.SecBase.FiniteTable
open LegacyGolf OracleComp OracleSpec
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 800000

/-- All hash requests on all branches, including branches selected by private coins. -/
noncomputable def footprint {α : Type} (program : OracleComp World α) : Finset Query := by
  classical
  letI : DecidableEq Query := Classical.decEq Query
  exact OracleComp.construct (fun _ => ∅) (fun q _ tails =>
    let rest := Finset.univ.biUnion tails
    match q with
    | .inl _ => rest
    | .inr r => insert r rest) program

private theorem tail_mem {α : Type} (q : World.Domain) (k : World.Range q → OracleComp World α)
    (x : World.Range q) : footprint (k x) ⊆ footprint ((liftM (World.query q) : OracleComp World _) >>= k) := by
  classical
  letI : DecidableEq Query := Classical.decEq Query
  cases q with
  | inl coin =>
    change footprint (k x) ⊆ Finset.univ.biUnion (fun v => footprint (k v))
    intro r hr
    exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,hr⟩
  | inr r =>
    change footprint (k x) ⊆ insert r (Finset.univ.biUnion (fun v => footprint (k v)))
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_biUnion]
    exact Or.inr ⟨x,Finset.mem_univ _,ht⟩

private theorem head_mem {α : Type} (q : Query) (k : World.Range (.inr q) → OracleComp World α) :
    q ∈ footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>= k) := by
  classical
  letI : DecidableEq Query := Classical.decEq Query
  change q ∈ insert q (Finset.univ.biUnion fun v => footprint (k v))
  simp only [Finset.mem_insert, true_or]

/-- Fill the unanswered coordinates in a finite set from the eager table. -/
noncomputable def extend (D : Finset Query) (c : QueryCache HashSpec) (g : D → BitVec 256) : Hash :=
  fun r => (c r).getD (if h : r ∈ D then g ⟨r,h⟩ else 0)

private theorem extend_update (D : Finset Query) (c : QueryCache HashSpec) (g : D → BitVec 256)
    (q : Query) (hq : q ∈ D) (hc : c q = none) (v : BitVec 256) :
    extend D (c.cacheQuery q v) g = extend D c (Function.update g ⟨q,hq⟩ v) := by
  classical
  funext r
  by_cases e : q = r
  · subst r
    simp [extend, QueryCache.cacheQuery, hc, hq]
  · by_cases hr : r ∈ D
    · have hn : (⟨r,hr⟩ : D) ≠ ⟨q,hq⟩ := fun he => e (congrArg Subtype.val he).symm
      simp [extend, QueryCache.cacheQuery, Function.update_of_ne (Ne.symm e), hr, Function.update_of_ne hn]
    · simp [extend, QueryCache.cacheQuery, Function.update_of_ne (Ne.symm e), hr]

/-- Keep the adversary's private coin semantics and install one deterministic hash. -/
def fixed (hash : Hash) : QueryImpl World ProbComp
  | .inl coin => query (spec := unifSpec) coin
  | .inr q => pure (hash q)

private theorem absorb {D : Type} [Fintype D] [DecidableEq D] [SampleableType (D → BitVec 256)] {α : Type}
    (q : D) (f : (D → BitVec 256) → ProbComp α) :
    𝒮[do let v ← $ᵗ BitVec 256; let g ← $ᵗ (D → BitVec 256); f (Function.update g q v)] =
      𝒮[($ᵗ (D → BitVec 256)) >>= f] := by
  have h := evalSPMF_uniformSample_bind_update (R := BitVec 256) q
  have he := congrArg (fun m => m >>= fun t => 𝒮[f t]) h
  simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using he

private noncomputable def tableSampler (D : Finset Query) : SampleableType (D → BitVec 256) := inferInstance
private noncomputable def tableDraw (D : Finset Query) : ProbComp (D → BitVec 256) := @uniformSample _ (tableSampler D)
attribute [local irreducible] footprint tableSampler tableDraw extend

/-- A random-oracle world execution has the law of a single finite table sampled
before execution. The table covers every hash query the program could make. -/
theorem shared_eager {α : Type} (program : OracleComp World α) (D : Finset Query)
    (all : footprint program ⊆ D) (c : QueryCache HashSpec) :
    𝒮[(simulateQ ShrincsTranscript.shared program).run' c] =
      𝒮[do let g ← tableDraw D; simulateQ (fixed (extend D c g)) program] := by
  classical
  induction program using OracleComp.inductionOn generalizing c with
  | pure a =>
    apply evalSPMF_ext
    intro y
    -- repair (re-rooting): the reference's bare `simp [simulateQ_pure, tableDraw]` depends on its import set
    have h1 : (simulateQ ShrincsTranscript.shared (pure a : OracleComp World α)).run' c =
        (pure a : ProbComp α) := by simp
    have h2 : Pr[⊥ | tableDraw D] = 0 := by
      unfold tableDraw
      exact @probFailure_uniformSample _ (tableSampler D)
    rw [h1]
    simp only [simulateQ_pure]
    rw [probOutput_bind_const, h2, tsub_zero, one_mul]
  | query_bind q k ih =>
    have htail (x : World.Range q) := (tail_mem q k x).trans all
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]
    change 𝒮[(ShrincsTranscript.shared q).run c >>= fun u => (simulateQ ShrincsTranscript.shared (k u.1)).run' u.2] = _
    cases q with
    | inl coin =>
      change 𝒮[((do let v ← query (spec := unifSpec) coin; pure (v,c)) : ProbComp _) >>= _] = _
      simp only [bind_assoc, pure_bind]
      trans 𝒮[do let v ← query (spec := unifSpec) coin; let g ← tableDraw D; simulateQ (fixed (extend D c g)) (k v)]
      · apply evalSPMF_bind_congr' _
        intro v
        exact ih v (htail v) c
      · rw [evalSPMF_bind_bind_swap]
        apply evalSPMF_bind_congr' _
        intro g
        rw [simulateQ_bind, simulateQ_spec_query]
        rfl
    | inr q =>
      have hq : q ∈ D := by
        apply all
        apply head_mem
      change 𝒮[(HashSpec.randomOracle q).run c >>= _] = _
      rw [randomOracle.run_eq]
      simp only [simulateQ_bind, simulateQ_spec_query, fixed, pure_bind]
      cases hc : c q with
      | some v =>
        simp only [pure_bind]
        have h (g : D → BitVec 256) : extend D c g q = v := by simp [extend, hc]
        simp_rw [h]
        exact ih v (htail v) c
      | none =>
        simp only [bind_assoc, pure_bind]
        let f : (D → BitVec 256) → ProbComp α := fun g => simulateQ (fixed (extend D c g)) (k (extend D c g q))
        trans 𝒮[do let v ← $ᵗ BitVec 256; let g ← tableDraw D; f (Function.update g ⟨q,hq⟩ v)]
        · apply evalSPMF_bind_congr' _
          intro v
          rw [ih v (htail v) (c.cacheQuery q v)]
          apply evalSPMF_bind_congr' _
          intro g
          have hval : extend D c (Function.update g ⟨q,hq⟩ v) q = v := by
            simp [extend, hc, hq]
          simp only [f, hval, extend_update D c g q hq hc v]
        · letI : SampleableType (D → BitVec 256) := tableSampler D
          unfold tableDraw
          exact @absorb D _ _ (tableSampler D) α ⟨q,hq⟩ f

/-- Equality under every fixed hash transfers to equality of laws under the actual
shared random oracle, with the same independent private coins. -/
theorem shared_ext {α : Type} (p q : OracleComp World α)
    (eq : ∀ hash, 𝒮[simulateQ (fixed hash) p] = 𝒮[simulateQ (fixed hash) q]) :
    𝒮[(simulateQ ShrincsTranscript.shared p).run' ∅] =
      𝒮[(simulateQ ShrincsTranscript.shared q).run' ∅] := by
  classical
  let D := footprint p ∪ footprint q
  rw [shared_eager p D Finset.subset_union_left, shared_eager q D Finset.subset_union_right]
  exact evalSPMF_bind_congr' _ fun g => eq _

end ShrincsGolfCandidate.BigRung.SecBase.FiniteTable
#print axioms ShrincsGolfCandidate.BigRung.SecBase.FiniteTable.shared_ext
