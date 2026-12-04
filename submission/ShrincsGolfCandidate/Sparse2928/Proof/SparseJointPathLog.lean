import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointReplyDomains
namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec JointSecurity V3 V3.BlindCore
open V3.SparseAdvance (TapeSpec)
set_option maxHeartbeats 250000
set_option maxRecDepth 6200

/-- The accumulator is the history in reverse chronological order, as in the
    public credit record. Each probe can emit several queries in forward order. -/
def LogLaw {ι α : Type} {spec : OracleSpec ι} (emit : spec.Domain → List Query)
    (p : OracleComp spec α) (P : α → List Query → Prop) : List Query → Prop :=
  OracleComp.construct (fun a qs => P a qs)
    (fun q _ next qs => ∀ y,next y ((emit q).reverse ++ qs)) p

theorem log_pure {ι α : Type} {spec : OracleSpec ι}
    (e : spec.Domain → List Query) (x : α) (P : α → List Query → Prop) (qs : List Query) :
    LogLaw e (pure x) P qs ↔ P x qs := Iff.rfl

theorem log_step {ι α : Type} {spec : OracleSpec ι}
    (e : spec.Domain → List Query) (q : spec.Domain) (k : spec.Range q → OracleComp spec α)
    (P : α → List Query → Prop) (qs : List Query) :
    LogLaw e (spec.query q >>= k) P qs ↔ ∀ y,LogLaw e (k y) P ((e q).reverse++qs) := Iff.rfl

theorem log_bind {ι α β : Type} {spec : OracleSpec ι} (e : spec.Domain → List Query)
    (p : OracleComp spec α) (k : α → OracleComp spec β) (P : β → List Query → Prop) (qs : List Query) :
    LogLaw e (p >>= k) P qs ↔ LogLaw e p (fun x t => LogLaw e (k x) P t) qs := by
  induction p using OracleComp.inductionOn generalizing qs with
  | pure x => rw [pure_bind];rfl
  | query_bind q f ih => simp only [bind_assoc,log_step,ih]

theorem log_mono {ι α : Type} {spec : OracleSpec ι} (e : spec.Domain → List Query) (p : OracleComp spec α)
    {A B : α → List Query → Prop} {qs : List Query} (start : LogLaw e p A qs) (next : ∀x t,A x t→B x t) :
    LogLaw e p B qs := by
  induction p using OracleComp.inductionOn generalizing qs with
  | pure x => exact next _ _ start
  | query_bind q k ih => exact fun y => ih y (start y)

def jointProbe : JointSpec.Domain → List Query
  | .inl q => SparseCoverageMonitor.probes q
  | .inr _ => []

private theorem coins {α : Type} (p : ProbComp α) (P : α → List Query → Prop) (qs : List Query)
    (ok : ∀x,P x qs) : LogLaw SparseCoverageMonitor.probes (liftM p : OracleComp TapeSpec α) P qs := by
  induction p using OracleComp.inductionOn with
  | pure x => simpa only [liftM_pure,log_pure] using ok x
  | query_bind q k ih =>
    rw [liftM_bind]
    change LogLaw SparseCoverageMonitor.probes (TapeSpec.query (.inl (.inl q)) >>= _) _ _
    exact fun y=>ih y

theorem project_path {α : Type} (g : Table Site) (normal : Hash) (p : OracleComp JointSpec α)
    (s : Monitor) (P : α → List Query → Prop) (qs : List Query) (yes : LogLaw jointProbe p P qs) :
    LogLaw SparseCoverageMonitor.probes (project g normal p s) (fun z t=>P z.1 t) qs := by
  induction p using OracleComp.inductionOn generalizing s qs with
  | pure x=>simp only [project,simulateQ_pure,StateT.run_pure,log_pure];exact yes
  | query_bind q k ih=>
    rw [project,run_simulateQ_query_bind]
    change LogLaw SparseCoverageMonitor.probes ((toTape g normal q).run s >>= _) _ qs
    rw [log_bind]
    cases q with
    | inl q=>
      change LogLaw SparseCoverageMonitor.probes ((TapeSpec.query q) >>= fun y=>pure (y,s)) _ qs
      exact fun y=>ih y s _ (yes y)
    | inr q=>
      apply coins
      rintro ⟨y,t⟩;exact ih y t _ (yes y)

theorem observe_path {α : Type} (hist : List SampleTape.Fields) (p : OracleComp TapeSpec α)
    (s : SparseCoverageMonitor.TapeState) (z : SparseCoverageMonitor.Observed α) (qs : List Query)
    (P : α → List Query → Prop) (yes : LogLaw SparseCoverageMonitor.probes p P qs)
    (ran : z∈support (SparseCoverageMonitor.observe hist p s)) : P z.value (z.calls.reverse++qs) := by
  induction p using OracleComp.inductionOn generalizing s z qs with
  | pure x=>
    have val : z=⟨x,s,[],false⟩:=by simpa only [SparseCoverageMonitor.observe,construct_pure,mem_support_pure_iff] using ran
    subst z;exact yes
  | query_bind q k ih=>
    simp only [SparseCoverageMonitor.observe,construct_query_bind,mem_support_bind_iff,support_map] at ran
    obtain ⟨⟨y,t⟩,_,endState,tail,rfl⟩:=ran
    have result:=ih y t endState ((SparseCoverageMonitor.probes q).reverse++qs) (yes y) tail
    simpa only [SparseCoverageMonitor.record,List.reverse_append,List.append_assoc] using result

end ShrincsGolfCandidate.Sparse2928.JointCost
