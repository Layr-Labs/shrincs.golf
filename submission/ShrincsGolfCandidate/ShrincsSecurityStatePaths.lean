import ShrincsGolfCandidate.ShrincsQueryCutoff
import ShrincsGolfCandidate.ShrincsSecurityQueryPath
/-! Relational paths preserve the exact states and answers on every successful budgeted oracle execution. -/
namespace ShrincsGolfCandidate.ShrincsSecurityStatePaths
open OracleComp OracleSpec ShrincsGolf
variable {ι σ α β : Type} {spec : OracleSpec ι}
abbrev Step (spec : OracleSpec ι) (σ : Type) := (q : spec.Domain) → σ → spec.Range q → σ → Prop

def Path (step : Step spec σ) (p : OracleComp spec α) (s : σ) (x : α) (t : σ) : Prop :=
  OracleComp.construct (fun val st => val=x ∧ st=t) (fun q _ recur st => ∃ y mid, step q st y mid ∧ recur y mid) p s

theorem bind_iff (step : Step spec σ) (p : OracleComp spec α) (k : α → OracleComp spec β) (s t : σ) (y : β) :
    Path step (p >>= k) s y t ↔ ∃ x m, Path step p s x m ∧ Path step (k x) m y t := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x => change Path step (k x) s y t ↔ ∃ z m, (x=z ∧ s=m) ∧ Path step (k z) m y t; simp
  | query_bind q f ih =>
    rw [bind_assoc]
    change (∃ z u, step q s z u ∧ Path step (f z >>= k) u y t) ↔ ∃ x m, (∃ z u, step q s z u ∧ Path step (f z) u x m) ∧ Path step (k x) m y t
    constructor
    · rintro ⟨z,u,h,hk⟩; obtain ⟨x,m,hp,ht⟩ := (ih z u).mp hk; exact ⟨x,m,⟨z,u,h,hp⟩,ht⟩
    · rintro ⟨x,m,⟨z,u,h,hp⟩,ht⟩; exact ⟨z,u,h,(ih z u).mpr ⟨x,m,hp,ht⟩⟩

theorem query_iff (step : Step spec σ) (q : spec.Domain) (s t : σ) (y : spec.Range q) : Path step (query (spec:=spec) q : OracleComp spec _) s y t ↔ step q s y t := by
  change (∃ a m, step q s a m ∧ a=y ∧ m=t) ↔ _; simp

theorem pure_iff (step : Step spec σ) (x y : α) (s t : σ) : Path step (pure x : OracleComp spec _) s y t ↔ x=y ∧ s=t := Iff.rfl

theorem mapped (step : Step spec σ) (p : OracleComp spec α) (f : α → β) (s t : σ) (y : β) : Path step (f <$> p) s y t ↔ ∃ x,Path step p s x t ∧ f x=y := by
  rw [map_eq_pure_bind,bind_iff]; simp only [pure_iff]; constructor
  · rintro ⟨x,m,hx,hy,rfl⟩; exact ⟨x,hx,hy⟩
  · rintro ⟨x,hx,hy⟩; exact ⟨x,t,hx,hy,rfl⟩

theorem cut (step : Step spec σ) (charge : ι → Nat) (p : OracleComp spec α) (b : Nat) (s t : σ) (x : α) :
    Path step (ShrincsQueryCutoff.cut charge p b) s (some x) t → Path step p s x t := by
  induction p using OracleComp.inductionOn generalizing s b with
  | pure a => rintro ⟨ha,hs⟩; exact ⟨Option.some.inj ha,hs⟩
  | query_bind q k ih =>
    rw [ShrincsQueryCutoff.cut_query]; split
    · rintro ⟨y,m,hstep,tail⟩; exact ⟨y,m,hstep,ih y _ _ tail⟩
    · rintro ⟨no,_⟩; contradiction

theorem support_iff (impl : QueryImpl spec (StateT σ ProbComp)) (p : OracleComp spec α) (s t : σ) (x : α) :
    (x,t) ∈ support ((simulateQ impl p).run s) ↔ Path (fun q s y t => (y,t) ∈ support ((impl q).run s)) p s x t := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp only [simulateQ_pure,StateT.run_pure,mem_support_pure_iff,pure_iff,Prod.mk.injEq]; aesop
  | query_bind q k ih =>
    rw [simulateQ_query_bind,StateT.run_bind,mem_support_bind_iff]
    change (∃ z, z ∈ _ ∧ _) ↔ ∃ y m, (y,m) ∈ _ ∧ _
    constructor
    · rintro ⟨⟨y,m⟩,hq,ht⟩; exact ⟨y,m,hq,(ih y m).mp ht⟩
    · rintro ⟨y,m,hq,ht⟩; exact ⟨(y,m),hq,(ih y m).mpr ht⟩

/-- Lift a smaller oracle into the larger program, substituting the exact underlying step relation. -/
theorem simulate {δ : Type} {dst : OracleSpec δ} (step : Step dst σ) (impl : QueryImpl spec (OracleComp dst)) (p : OracleComp spec α) (s t : σ) (x : α) :
    Path step (simulateQ impl p) s x t ↔ Path (fun q a y b => Path step (impl q) a y b) p s x t := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => rfl
  | query_bind q k ih => rw [simulateQ_query_bind,bind_iff]; simp only [ih]; rfl
end ShrincsGolfCandidate.ShrincsSecurityStatePaths
#print axioms ShrincsGolfCandidate.ShrincsSecurityStatePaths.cut
#print axioms ShrincsGolfCandidate.ShrincsSecurityStatePaths.support_iff
