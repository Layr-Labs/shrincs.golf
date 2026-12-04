import VCVio.EvalDist.Expectation
import ShrincsGolfCandidate.ShrincsQueryCutoff
import ShrincsGolfCandidate.BigRung.SecBase.Only
import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
import VCVio.OracleComp.QueryTracking.QueryBound
import VCVio.OracleComp.Constructions.SampleableType
import VCVio.OracleComp.HasQuery.Morphism
import VCVio.OracleComp.SimSemantics.StateT.StateProjection
/- Re-rooted copy of the reference module `ShrincsSecurityCoupledKernel` (calc/infra/reroot.py); see big/PROGRESS-INFRA.md. -/
/-! A lossless, adaptive marked program can be compared query by query
using a silent absorbing bad event and exact coupling on the good paths. -/
namespace ShrincsGolfCandidate.BigRung.SecBase.CoupledKernel
open LegacyGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung.SecBase.Only (Only)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option linter.constructorNameAsVariable false

variable {I S T : Type} {spec : OracleSpec I}
variable (real : QueryImpl spec (StateT S ProbComp)) (ideal : QueryImpl spec (StateT T ProbComp))
variable (accessible : I → Prop) (rel : S → T → Prop) (bad : T → Prop)

def Lifts {α : Type} (mx : ProbComp (α × S)) (my : ProbComp (α × T)) :=
  ∀ (f : α × S → ENNReal) (g : α × T → ENNReal), (∀ x,f x≤1) → (∀ x,bad x.2 → g x=1) →
    (∀ a s t, rel s t → f (a,s)≤g (a,t)) → expectedValue mx f ≤ expectedValue my g

theorem pure_good {α : Type} (v : α) (s : S) (my : ProbComp (α × T))
    (good : ∀ y ∈ support my, ¬bad y.2 → y.1=v ∧ rel s y.2) : Lifts rel bad (pure (v,s)) my := by
  classical
  intro f g hf hg comp
  rw [expectedValue_pure,←expectedValue_const (mx:=my) probFailure_eq_zero (f (v,s))]
  apply expectedValue_mono_of_support; intro y hy
  by_cases h : bad y.2
  · rw [hg y h]; exact hf _
  · obtain ⟨hv,hr⟩ := good y hy h; rcases y with ⟨w,t⟩; subst v; exact comp w s t hr

theorem mapped {α γ : Type} (mx : ProbComp γ) (l : γ → α × S) (r : γ → α × T)
    (good : ∀ z, ¬bad (r z).2 → (l z).1=(r z).1 ∧ rel (l z).2 (r z).2) :
    Lifts rel bad (l <$> mx) (r <$> mx) := by
  classical
  intro f g hf hg comp; rw [expectedValue_map,expectedValue_map]; apply expectedValue_mono
  intro z; change f (l z) ≤ g (r z)
  by_cases h : bad (r z).2
  · rw [hg _ h]; exact hf _
  · obtain ⟨eq,hr⟩ := good z h
    have hh := comp (l z).1 (l z).2 (r z).2 hr
    calc f (l z) ≤ g ((l z).1,(r z).2) := hh
         _ = g (r z) := by rw [eq]

private theorem persists {α : Type} (p : OracleComp spec α) (s : T) (hs : bad s)
    (sticky : ∀ q s,bad s → ∀ z ∈ support ((ideal q).run s),bad z.2) :
    ∀ z ∈ support ((simulateQ ideal p).run s),bad z.2 := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simpa using hs
  | query_bind q next ih =>
    rw [run_simulateQ_query_bind]; intro z hz; rw [mem_support_bind_iff] at hz
    obtain ⟨y,hy,hz⟩ := hz; exact ih y.1 _ (sticky _ _ hs y hy) _ hz

theorem program {α : Type} (p : OracleComp spec α) (allowed : Only accessible p) (sr : S) (si : T) (initial : rel sr si)
    (sticky : ∀ q s,bad s → ∀ z ∈ support ((ideal q).run s),bad z.2)
    (one : ∀ q,accessible q → ∀ x y,rel x y → Lifts rel bad ((real q).run x) ((ideal q).run y)) :
    Lifts rel bad ((simulateQ real p).run sr) ((simulateQ ideal p).run si) := by
  classical
  induction p using OracleComp.inductionOn generalizing sr si with
  | pure v => intro f g hf hg comp; simp; exact comp _ _ _ initial
  | query_bind q next ih =>
    intro f g hf hg comp
    rw [run_simulateQ_query_bind,run_simulateQ_query_bind,expectedValue_bind,expectedValue_bind]
    apply one q allowed.1 sr si initial
    · intro z; have h := expectedValue_mono ((simulateQ real (next z.1)).run z.2) hf
      simpa only [expectedValue_const probFailure_eq_zero] using h
    · intro z hz
      have h := persists ideal bad (next z.1) z.2 hz sticky
      rw [←expectedValue_const (mx:=(simulateQ ideal (next z.1)).run z.2) probFailure_eq_zero 1]
      apply le_antisymm <;> apply expectedValue_mono_of_support <;> intro x hx <;> rw [hg x (h x hx)]
    · intro a x y hr; exact ih a (allowed.2 a) x y hr f g hf hg comp

theorem event {α : Type} {mx : ProbComp (α × S)} {my : ProbComp (α × T)} (lift : Lifts rel bad mx my)
    (e : α × S → Prop) (event : α × T → Prop) (flags : ∀ x,bad x.2 → event x) (closed : ∀ a s t,rel s t → e (a,s) → event (a,t)) :
    Pr[e | mx] ≤ Pr[event | my] := by
  classical
  have indicator {X : Type} (mu : ProbComp X) (E : X → Prop) : Pr[E | mu] = expectedValue mu (fun x => if E x then 1 else 0) := by
    rw [probEvent_eq_tsum_ite,expectedValue_def]; apply tsum_congr; intro x; by_cases h : E x <;> simp [h]
  rw [indicator,indicator]
  apply lift
  · intro x; by_cases h : e x <;> simp [h]
  · intro x h; simp [flags x h]
  · intro a s t h; by_cases he : e (a,s)
    · simp [he,closed _ _ _ h he]
    · simp [he]

end ShrincsGolfCandidate.BigRung.SecBase.CoupledKernel
#print axioms ShrincsGolfCandidate.BigRung.SecBase.CoupledKernel.program
