import ShrincsGolfCandidate.BigRung.SecBase.PlantedTable
import ShrincsGolfCandidate.BigRung.SecBase.FiniteTable
import ShrincsGolfCandidate.ShrincsQueryCutoff
import VCVio.EvalDist.Expectation
import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
import VCVio.OracleComp.QueryTracking.QueryBound
import VCVio.OracleComp.Constructions.SampleableType
import VCVio.OracleComp.HasQuery.Morphism
import VCVio.OracleComp.SimSemantics.StateT.StateProjection
/- Re-rooted copy of the reference module `ShrincsSecurityOracleEmbedding` (calc/infra/reroot.py); see big/PROGRESS-INFRA.md. -/
/-! An injective renaming preserves an adaptive program's result and all cache entries through private coin draws. -/
namespace ShrincsGolfCandidate.BigRung.SecBase.OracleEmbedding
open LegacyGolf OracleComp OracleSpec
open ShrincsGolfCandidate.BigRung.SecBase.PlantedTable (Spec Cache)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000

abbrev Model (D : Type) := unifSpec + Spec D
variable {A B : Type} [DecidableEq A] [DecidableEq B]

def shared (D : Type) [DecidableEq D] : QueryImpl (Model D) (StateT (Cache D) ProbComp) :=
  unifFwdImpl (Spec D) + (Spec D).randomOracle

def wiring (e : A ↪ B) : QueryImpl (Model A) (OracleComp (Model B))
  | .inl n => query (spec := Model B) (.inl n)
  | .inr a => query (spec := Model B) (.inr (e a))

noncomputable def replace (e : A ↪ B) (a : Cache A) (b : Cache B) : Cache B := fun v => Function.extend e (fun u => a u : A → Option (BitVec 256)) (fun w => b w : B → Option (BitVec 256)) v

theorem at_index (e : A ↪ B) (a : Cache A) (b : Cache B) (u : A) : replace e a b (e u) = a u := Function.Injective.extend_apply (γ := Option (BitVec 256)) e.injective a b u

theorem outside (e : A ↪ B) (a : Cache A) (b : Cache B) {v : B} (h : ¬ ∃ u, e u = v) : replace e a b v = b v :=
  Function.extend_apply' (γ := Option (BitVec 256)) (f := (e : A → B)) a b v h

theorem replace_step (e : A ↪ B) (a : Cache A) (b : Cache B) (u : A) (y : BitVec 256) :
    (replace e a b).cacheQuery (e u) y = replace e (a.cacheQuery u y) b := by
  funext v
  by_cases hv : ∃ t, e t = v
  · obtain ⟨t,rfl⟩ := hv
    rw [at_index]
    by_cases h : t = u
    · subst t; simp
    · rw [QueryCache.cacheQuery_of_ne _ _ (fun z => h (e.injective z)),at_index,QueryCache.cacheQuery_of_ne _ _ h]
  · have ne : v ≠ e u := fun he => hv ⟨u,he.symm⟩
    rw [QueryCache.cacheQuery_of_ne _ _ ne,outside e _ _ hv,outside e _ _ hv]

theorem replace_empty (e : A ↪ B) : replace e (∅ : Cache A) (∅ : Cache B) = ∅ := by
  funext v
  by_cases h : ∃ u, e u = v
  · obtain ⟨u,rfl⟩ := h; exact at_index ..
  · exact outside _ _ _ h

/-- A lazy suboracle and its enclosing oracle can be coupled with exactly the same answers, including queries after repeats. -/
theorem joint {α : Type} (e : A ↪ B) (p : OracleComp (Model A) α) (a : Cache A) (b : Cache B) :
    (simulateQ (shared B) (simulateQ (wiring e) p)).run (replace e a b) =
    (fun s => (s.1,replace e s.2 b)) <$> (simulateQ (shared A) p).run a := by
  induction p using OracleComp.inductionOn generalizing a with
  | pure x => simp
  | query_bind q k ih =>
    rw [simulateQ_query_bind,simulateQ_bind,StateT.run_bind,simulateQ_query_bind,StateT.run_bind,map_bind]
    cases q with
    | inl n =>
      change (simulateQ (shared B) (query (spec := Model B) (.inl n))).run (replace e a b) >>= _ = _
      rw [simulateQ_HasQuery_query]
      change ((query (spec := unifSpec) n >>= fun y => pure (y,replace e a b)) >>= _) =
        ((query (spec := unifSpec) n >>= fun y => pure (y,a)) >>= _)
      simp only [bind_assoc,pure_bind]; apply bind_congr; exact fun y => ih y a
    | inr u =>
      change (simulateQ (shared B) (query (spec := Model B) (.inr (e u)))).run (replace e a b) >>= _ = _
      rw [simulateQ_HasQuery_query]
      change (((Spec B).randomOracle (e u)).run (replace e a b) >>= _) = (((Spec A).randomOracle u).run a >>= _)
      rw [randomOracle.run_eq,randomOracle.run_eq,at_index]
      cases h : a u with
      | none =>
        simp only [bind_assoc,pure_bind,replace_step]
        apply bind_congr; exact fun y => ih y (a.cacheQuery u y)
      | some y => simp only [pure_bind]; apply ih

def raw (D : Type) : QueryImpl (Spec D) (OracleComp (Model D)) := fun u => query (spec := Model D) (.inr u)

theorem erase_raw {α : Type} (p : OracleComp (Spec A) α) (a : Cache A) :
    (simulateQ (shared A) (simulateQ (raw A) p)).run a = (simulateQ (Spec A).randomOracle p).run a := by
  induction p using OracleComp.inductionOn generalizing a with
  | pure x => simp
  | query_bind q k ih =>
    rw [simulateQ_query_bind,simulateQ_bind,StateT.run_bind,simulateQ_query_bind,StateT.run_bind]
    change ((simulateQ (shared A) (query (spec := Model A) (.inr q))).run a >>= _) = _
    rw [simulateQ_HasQuery_query]; apply bind_congr; exact fun s => ih s.1 s.2

theorem raw_joint {α : Type} (e : A ↪ B) (p : OracleComp (Spec A) α) (a : Cache A) (b : Cache B) :
    (simulateQ (shared B) (simulateQ (wiring e) (simulateQ (raw A) p))).run (replace e a b) =
      (fun st => (st.1,replace e st.2 b)) <$> (simulateQ (Spec A).randomOracle p).run a := by rw [joint,erase_raw]

end ShrincsGolfCandidate.BigRung.SecBase.OracleEmbedding
#print axioms ShrincsGolfCandidate.BigRung.SecBase.OracleEmbedding.raw_joint
