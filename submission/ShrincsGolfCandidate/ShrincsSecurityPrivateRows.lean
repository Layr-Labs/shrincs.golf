import ShrincsGolfCandidate.ShrincsSecurityCircuitLabels
import ShrincsGolfCandidate.ShrincsSecurityOracleEmbedding
/-! Reading the private circuit addresses creates one uniform secret-label table and its exact populated cache. -/
namespace ShrincsGolfCandidate.ShrincsSecurityPrivateRows
open ShrincsGolf OracleComp OracleSpec
open ShrincsSecurityHashSites ShrincsSecurityCircuitLabels
open ShrincsSecurityPlantedTable (Spec Cache Table)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 10000

variable {D : Type} [DecidableEq D]
def read : List D → Table D → OracleComp (Spec D) (Table D)
  | [], a => pure a
  | u::us,a => do let y ← query (spec := Spec D) u; read us (Function.update a u y)

def capture : List D → Table D → Cache D → OracleComp (Spec D) (Table D × Cache D)
  | [],a,c => pure (a,c)
  | u::us,a,c => do let y ← query (spec := Spec D) u; capture us (Function.update a u y) (c.cacheQuery u y)

private theorem write {c : Cache D} {u : D} {v : BitVec 256} (hc : c u = some v) : c.cacheQuery u v = c := by
  funext w
  by_cases e : w = u
  · subst w; rw [QueryCache.cacheQuery_self,hc]
  · exact QueryCache.cacheQuery_of_ne _ _ e

theorem captured (us : List D) (a : Table D) (c : Cache D) :
    (simulateQ (Spec D).randomOracle (read us a)).run c =
      (simulateQ (Spec D).randomOracle (capture us a c)).run' c := by
  induction us generalizing a c with
  | nil => simp [read,capture]
  | cons u us ih =>
    simp only [read,capture,simulateQ_bind,simulateQ_HasQuery_query,StateT.run'_eq,StateT.run_bind,map_bind]
    change (((Spec D).randomOracle u).run c >>= _) = (((Spec D).randomOracle u).run c >>= _)
    rw [randomOracle.run_eq]
    cases hc : c u with
    | none => simp only [bind_assoc,pure_bind]; apply bind_congr; exact fun y => ih _ _
    | some v => simp only [pure_bind,write hc]; exact ih _ _

theorem fixed (g : Table D) (us : List D) (a : Table D) (c : Cache D)
    (ha : ∀ w, w ∉ us → a w = g w) (hc : ∀ w, w ∉ us → c w = some (g w)) :
    evalWithAnswerFn g (capture us a c) = (g,fun w => some (g w)) := by
  induction us generalizing a c with
  | nil => exact Prod.ext (funext (fun w => ha w (by simp))) (funext (fun w => hc w (by simp)))
  | cons u us ih =>
    change evalWithAnswerFn g (capture us (Function.update a u (g u)) (c.cacheQuery u (g u))) = _
    apply ih
    · intro w hw; by_cases e : w = u
      · subst w; simp
      · rw [Function.update_of_ne e]; exact ha _ (by simp [e,hw])
    · intro w hw; by_cases e : w = u
      · subst w; simp
      · rw [QueryCache.cacheQuery_of_ne _ _ e]; exact hc _ (by simp [e,hw])

variable [Fintype D] [SampleableType (D → BitVec 256)]
noncomputable def all : List D := (Finset.univ : Finset D).toList

theorem sampled {α : Type} (k : Table D × Cache D → ProbComp α) :
    𝒮[(simulateQ (Spec D).randomOracle (read all (fun _ => 0))).run ∅ >>= k] =
      𝒮[($ᵗ Table D) >>= fun g => k (g,fun w => some (g w))] := by
  rw [captured,StateT.run'_eq,bind_map_left]
  let p := capture (all : List D) (fun _ => 0) (∅ : Cache D)
  have hp := ShrincsSecurityPlantedTable.plant p ∅ (fun st _ => k st)
  change 𝒮[(simulateQ (Spec D).randomOracle p).run ∅ >>= fun st => k st.1] = _
  trans 𝒮[(simulateQ (Spec D).randomOracle p).run ∅ >>= fun st => ($ᵗ Table D) >>= fun _ => k st.1]
  · apply evalSPMF_bind_congr' _; intro st; apply evalSPMF_ext; intro y
    simp only [probOutput_bind_const,probFailure_eq_zero,tsub_zero,one_mul]
  · rw [hp]; apply evalSPMF_bind_congr' _; intro g
    change 𝒮[k (evalWithAnswerFn g (capture all _ _))] = _
    rw [fixed g all _ _ (by simp [all]) (by simp [all])]

end ShrincsGolfCandidate.ShrincsSecurityPrivateRows
#print axioms ShrincsGolfCandidate.ShrincsSecurityPrivateRows.sampled
