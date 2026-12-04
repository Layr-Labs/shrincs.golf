import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointProjection

namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec JointSecurity V3 V3.BlindCore
open V3.SparseAdvance (TapeSpec)
set_option maxHeartbeats 320000
set_option maxRecDepth 6200

/-- Universally quantified answers expose a simple pathwise charged-call
    invariant before the signing/digest oracle and private coin laws are sampled. -/
def Law {ι α : Type} {spec : OracleSpec ι} (charge : spec.Domain → Nat)
    (p : OracleComp spec α) (P : α → Nat → Prop) : Nat → Prop :=
  OracleComp.construct (fun a n => P a n)
    (fun q _ next n => ∀ y,next y (n + charge q)) p

@[simp] theorem law_pure {ι α : Type} {spec : OracleSpec ι}
    (w : spec.Domain → Nat) (x : α) (P : α → Nat → Prop) (n : Nat) :
    Law w (pure x) P n ↔ P x n := Iff.rfl

@[simp] theorem law_step {ι α : Type} {spec : OracleSpec ι}
    (w : spec.Domain → Nat) (q : spec.Domain) (k : spec.Range q → OracleComp spec α)
    (P : α → Nat → Prop) (n : Nat) :
    Law w (spec.query q >>= k) P n ↔ ∀ y,Law w (k y) P (n+w q) := Iff.rfl

theorem law_bind {ι α β : Type} {spec : OracleSpec ι} (w : spec.Domain → Nat)
    (p : OracleComp spec α) (k : α → OracleComp spec β) (P : β → Nat → Prop) (n : Nat) :
    Law w (p >>= k) P n ↔ Law w p (fun x m => Law w (k x) P m) n := by
  induction p using OracleComp.inductionOn generalizing n with
  | pure x => rw [pure_bind];rfl
  | query_bind q f ih => simp only [bind_assoc,law_step,ih]

theorem law_mono {ι α : Type} {spec : OracleSpec ι} (w : spec.Domain → Nat) (p : OracleComp spec α)
    {A B : α → Nat → Prop} {n : Nat} (start : Law w p A n) (next : ∀x m,A x m→B x m) :
    Law w p B n := by
  induction p using OracleComp.inductionOn generalizing n with
  | pure x => exact next _ _ start
  | query_bind q k ih => exact fun y => ih y (start y)

def tapeWeight (q : TapeSpec.Domain) := (SparseCoverageMonitor.probes q).length
def jointWeight : JointSpec.Domain → Nat
  | .inl q => tapeWeight q
  | .inr _ => 0

private theorem coin_free {α : Type} (p : ProbComp α) (P : α → Nat → Prop) (n : Nat)
    (ok : ∀ x,P x n) : Law tapeWeight (liftM p : OracleComp TapeSpec α) P n := by
  induction p using OracleComp.inductionOn with
  | pure x => simpa only [liftM_pure,law_pure] using ok x
  | query_bind q k ih =>
    rw [liftM_bind]
    change Law tapeWeight (TapeSpec.query (.inl (.inl q)) >>= _) P n
    exact fun y => ih y

theorem project_law {α : Type} (g : Table Site) (normal : Hash) (p : OracleComp JointSpec α)
    (s : Monitor) (P : α → Nat → Prop) (n : Nat) (within : Law jointWeight p P n) :
    Law tapeWeight (project g normal p s) (fun z m=>P z.1 m) n := by
  induction p using OracleComp.inductionOn generalizing s n with
  | pure x => simp only [project,simulateQ_pure,StateT.run_pure,law_pure];exact within
  | query_bind q k ih =>
    rw [project,run_simulateQ_query_bind]
    change Law tapeWeight ((toTape g normal q).run s >>= _) _ n
    rw [law_bind]
    cases q with
    | inl q =>
      change Law tapeWeight ((TapeSpec.query q) >>= fun y=>pure (y,s)) _ n
      exact fun y=>ih y s _ (within y)
    | inr q =>
      apply coin_free
      rintro ⟨y,t⟩
      exact ih y t _ (within y)

theorem observe_law {α : Type} (hist : List SampleTape.Fields) (p : OracleComp TapeSpec α)
    (s : SparseCoverageMonitor.TapeState) (z : SparseCoverageMonitor.Observed α) (n : Nat)
    (P : α → Nat → Prop) (within : Law tapeWeight p P n)
    (ran : z∈support (SparseCoverageMonitor.observe hist p s)) : P z.value (n+z.calls.length) := by
  induction p using OracleComp.inductionOn generalizing s z n with
  | pure x =>
    have val : z=⟨x,s,[],false⟩:=by simpa only [SparseCoverageMonitor.observe,construct_pure,mem_support_pure_iff] using ran
    subst z;exact within
  | query_bind q k ih =>
    simp only [SparseCoverageMonitor.observe,construct_query_bind,mem_support_bind_iff,support_map] at ran
    obtain ⟨⟨y,t⟩,_,endState,tail,rfl⟩:=ran
    have result:=ih y t endState (n+tapeWeight q) (within y) tail
    simpa only [SparseCoverageMonitor.record,List.length_append,tapeWeight,Nat.add_assoc] using result

end ShrincsGolfCandidate.Sparse2928.JointCost
