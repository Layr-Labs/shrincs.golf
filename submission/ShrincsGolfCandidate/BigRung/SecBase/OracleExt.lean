import ShrincsGolfCandidate.BigRung.SecBase.OracleEmbedding
import Mathlib.Data.Countable.Basic
import ShrincsGolfCandidate.ShrincsQueryCutoff
import VCVio.EvalDist.Expectation
import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
import VCVio.OracleComp.QueryTracking.QueryBound
import VCVio.OracleComp.Constructions.SampleableType
import VCVio.OracleComp.HasQuery.Morphism
import VCVio.OracleComp.SimSemantics.StateT.StateProjection
/- Re-rooted copy of the reference module `ShrincsSecurityOracleExt` (calc/infra/reroot.py); see big/PROGRESS-INFRA.md. -/
/-! Extensionality and cache warmup for a countable address space with independent private coins. -/
namespace ShrincsGolfCandidate.BigRung.SecBase.OracleExt
open LegacyGolf OracleComp OracleSpec ShrincsGolfCandidate.BigRung.SecBase.OracleEmbedding
open ShrincsGolfCandidate.BigRung.SecBase.PlantedTable (Cache Spec)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 10000

variable {A B : Type} [DecidableEq A] [DecidableEq B]

def fixed (f : A → BitVec 256) : QueryImpl (Model A) ProbComp
  | .inl n => query (spec := unifSpec) n
  | .inr u => pure (f u)

theorem rename_fixed {α : Type} (e : A ↪ B) (h : B → BitVec 256) (p : OracleComp (Model A) α) :
    simulateQ (fixed h) (simulateQ (wiring e) p) = simulateQ (fixed (h ∘ e)) p := by
  induction p using OracleComp.inductionOn with
  | pure x => simp
  | query_bind q k ih =>
    rw [simulateQ_query_bind,simulateQ_bind,simulateQ_query_bind]
    cases q <;> simp only [wiring,simulateQ_HasQuery_query,fixed,ih] <;> rfl

def into {α : Type} (e : A ↪ B) (p : OracleComp (Spec A) α) : OracleComp (Model B) α :=
  simulateQ (wiring e) (simulateQ (raw A) p)

theorem raw_fixed {α : Type} (h : A → BitVec 256) (p : OracleComp (Spec A) α) :
    simulateQ (fixed h) (simulateQ (raw A) p) = pure (evalWithAnswerFn h p) := by
  induction p using OracleComp.inductionOn with
  | pure x => simp
  | query_bind q k ih =>
    rw [simulateQ_query_bind,simulateQ_bind]
    simp only [raw,simulateQ_HasQuery_query,fixed,pure_bind,evalWithAnswerFn_bind,ih]; rfl

theorem into_fixed {α : Type} (e : A ↪ B) (h : B → BitVec 256) (p : OracleComp (Spec A) α) :
    simulateQ (fixed h) (into e p) = pure (evalWithAnswerFn (h ∘ e) p) := by rw [into,rename_fixed,raw_fixed]

noncomputable def code (A : Type) [Countable A] : A ↪ Query :=
  let h := Countable.exists_injective_nat A
  ⟨fun a => ⟨h.choose a,0⟩,fun _ _ eq => h.choose_spec (congrArg Sigma.fst eq)⟩

theorem renamed {α : Type} [Countable A] (p : OracleComp (Model A) α) :
    (simulateQ ShrincsTranscript.shared (simulateQ (wiring (code A)) p)).run' ∅ = (simulateQ (shared A) p).run' ∅ := by
  change (simulateQ (shared Query) (simulateQ (wiring (code A)) p)).run' ∅ = _
  rw [StateT.run'_eq,←replace_empty (code A),joint,Functor.map_map,StateT.run'_eq]

theorem shared_ext {α : Type} [Countable A] (p q : OracleComp (Model A) α)
    (he : ∀ h : A → BitVec 256, 𝒮[simulateQ (fixed h) p] = 𝒮[simulateQ (fixed h) q]) :
    𝒮[(simulateQ (shared A) p).run' ∅] = 𝒮[(simulateQ (shared A) q).run' ∅] := by
  rw [←renamed p,←renamed q]
  apply ShrincsGolfCandidate.BigRung.SecBase.FiniteTable.shared_ext
  intro h
  have hf : ShrincsGolfCandidate.BigRung.SecBase.FiniteTable.fixed h = fixed h := by funext u; cases u <;> rfl
  rw [hf,rename_fixed,rename_fixed]; exact he _

end ShrincsGolfCandidate.BigRung.SecBase.OracleExt
#print axioms ShrincsGolfCandidate.BigRung.SecBase.OracleExt.shared_ext
