import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointRateAllocation

namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist JointSecurity V3 V3.Requests V3.BlindCore
open scoped ENNReal
open SparseAdvance (TapeSpec Row)
set_option maxHeartbeats 410000
set_option maxRecDepth 7200
attribute [local instance] Classical.propDecidable

abbrev Both (α : Type) := SparseCoverageMonitor.Observed α × Bool

def advanceMark (s : SparseAdvance.State) : (q : TapeSpec.Domain) → TapeSpec.Range q → Prop
  | .inr m, r=>s.signed m=none ∧ SparseAdvance.advance s m r
  | _,_=>False

noncomputable def attach {α : Type} (q : TapeSpec.Domain) (x : TapeSpec.Range q)
    (s : SparseAdvance.State) (z : SparseAdvance.AdvanceObserved α) : SparseAdvance.AdvanceObserved α :=
  {z with calls:=SparseCoverageMonitor.probes q++z.calls,hit:=decide (advanceMark s q x)||z.hit}

noncomputable def markBoth {α : Type} (hist : List SampleTape.Fields) (s : SparseCoverageMonitor.TapeState)
    (q : TapeSpec.Domain) (x : TapeSpec.Range q) (z : Both α) : Both α :=
  (SparseCoverageMonitor.record hist s q x z.1,decide (advanceMark s.1 q x)||z.2)

noncomputable def monitor {α : Type} (hist : List SampleTape.Fields) (p : OracleComp TapeSpec α) :
    SparseCoverageMonitor.TapeState → ProbComp (Both α) :=
  OracleComp.construct (fun a s=>pure (⟨a,s,[],false⟩,false)) (fun q _ rec s=>do
    let (y,t)←SparseCoverageMonitor.step q s
    markBoth hist s q y <$> rec y t) p

/-- The same preselected tape drives both flags. -/
noncomputable def advanceFrom {α : Type} (p : OracleComp TapeSpec α) :
    SparseCoverageMonitor.TapeState → ProbComp (SparseAdvance.AdvanceObserved α) :=
  OracleComp.construct (fun a s=>pure ⟨a,s.1,[],false⟩) (fun q _ rec s=>do
    let (y,t)←SparseCoverageMonitor.step q s
    attach q y s.1 <$> rec y t) p

def firstView {α : Type} (z : Both α) : SparseAdvance.AdvanceObserved α :=
  ⟨z.1.value,z.1.state.1,z.1.calls,z.2⟩

theorem observe_coverage {α : Type} (hist : List SampleTape.Fields) (p : OracleComp TapeSpec α)
    (s : SparseCoverageMonitor.TapeState) :
    Prod.fst <$> monitor hist p s=SparseCoverageMonitor.observe hist p s := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x=>simp [monitor,SparseCoverageMonitor.observe]
  | query_bind q k ih=>
    rw [monitor,SparseCoverageMonitor.observe,construct_query_bind,construct_query_bind,map_bind]
    apply bind_congr
    rintro ⟨y,t⟩
    change Prod.fst <$> (markBoth hist s q y <$> monitor hist (k y) t) =
      SparseCoverageMonitor.record hist s q y <$> SparseCoverageMonitor.observe hist (k y) t
    rw [Functor.map_map,←ih y t,Functor.map_map];rfl

theorem observe_advance {α : Type} (hist : List SampleTape.Fields) (p : OracleComp TapeSpec α)
    (s : SparseCoverageMonitor.TapeState) : firstView <$> monitor hist p s=advanceFrom p s := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x=>simp [monitor,advanceFrom,firstView]
  | query_bind q k ih=>
    rw [monitor,advanceFrom,construct_query_bind,construct_query_bind,map_bind]
    apply bind_congr
    rintro ⟨y,t⟩
    change firstView <$> (markBoth hist s q y <$> monitor hist (k y) t) =
      attach q y s.1 <$> advanceFrom (k y) t
    rw [Functor.map_map,←ih y t,Functor.map_map];rfl

private theorem map_through {α β : Type} (n : Nat) (p : List Row→ProbComp α) (d : ProbComp α) (f : α→β)
    (eq : 𝒮[SparseAdvance.sample n >>= p]=𝒮[d]) :
    𝒮[SparseAdvance.sample n >>= fun t=>f <$> p t]=𝒮[f <$> d] := by
  rw [←map_bind,evalSPMF_map,eq,evalSPMF_map]

private theorem from_ordinary {α : Type} (w : World.Domain) (k : World.Range w→OracleComp TapeSpec α)
    (s : SparseAdvance.State) (t : List Row) :
    advanceFrom (TapeSpec.query (.inl w) >>= k) (s,t)=
      ((SparseAdvance.ordinary w).run s >>= fun z=>attach (.inl w) z.1 s <$> advanceFrom (k z.1) (z.2,t)) := by
  simp only [advanceFrom,construct_query_bind,SparseCoverageMonitor.step,bind_map_left]

open private advanceObserved_query from ShrincsGolfCandidate.Sparse2928.Proof.SparseAdvance in
private theorem advance_step' {α : Type} (q : TapeSpec.Domain) (k : TapeSpec.Range q→OracleComp TapeSpec α)
    (s : SparseAdvance.State) :
    SparseAdvance.advanceObserved (TapeSpec.query q >>= k) s =
      ((SparseAdvance.programmed q).run s >>= fun z=>attach q z.1 s <$> SparseAdvance.advanceObserved (k z.1) z.2) := by
  rw [advanceObserved_query]
  rcases q with ((n|h)|m) <;> rfl

theorem advance_presample {α : Type} (p : OracleComp TapeSpec α) (s : SparseAdvance.State) (n : Nat) :
    𝒮[SparseAdvance.sample n >>= fun t=>advanceFrom p (s,t)]=𝒮[SparseAdvance.advanceObserved p s] := by
  induction p using OracleComp.inductionOn generalizing s n with
  | pure a=>
    change 𝒮[SparseAdvance.sample n >>= fun _=>pure ⟨a,s,[],false⟩]=𝒮[(pure ⟨a,s,[],false⟩ : ProbComp (SparseAdvance.AdvanceObserved α))]
    apply evalSPMF_ext
    intro x;rw [probOutput_bind_const,probFailure_eq_zero,tsub_zero,one_mul]
  | query_bind q k ih=>
    rw [advance_step']
    cases q with
    | inl w=>
      simp only [from_ordinary]
      change 𝒮[SparseAdvance.sample n >>= fun t=>(SparseAdvance.ordinary w).run s >>= fun z=>
        attach (.inl w) z.1 s <$> advanceFrom (k z.1) (z.2,t)] =
        𝒮[(SparseAdvance.ordinary w).run s >>= fun z=>attach (.inl w) z.1 s <$> SparseAdvance.advanceObserved (k z.1) z.2]
      rw [evalSPMF_bind_bind_swap]
      exact evalSPMF_bind_congr' _ fun z=>map_through n _ _ _ (ih z.1 z.2 n)
    | inr m=>
      change 𝒮[SparseAdvance.sample n >>= fun t=>SparseAdvance.signFrom s m t >>= fun z=>
        attach (.inr m) z.1 s <$> advanceFrom (k z.1) (z.2.1,z.2.2)] =
        𝒮[(fun z=>(z.1,z.2.1)) <$> SparseAdvance.signFrom s m [] >>= fun z=>
          attach (.inr m) z.1 s <$> SparseAdvance.advanceObserved (k z.1) z.2]
      cases prev:s.signed m with
      | some row=>
        simp only [SparseAdvance.signFrom,prev,pure_bind,map_pure]
        exact map_through n _ _ _ (ih row s n)
      | none=>
        simp only [SparseAdvance.signFrom,prev,Functor.map_map,bind_map_left]
        cases n with
        | zero=>
          simp only [SparseAdvance.sample,pure_bind,bind_map_left]
          exact evalSPMF_bind_congr' _ fun r=>by
            simpa only [SparseAdvance.sample,pure_bind] using map_through 0 _ _ (attach (.inr m) (SparseAdvance.effective s m r) s) (ih (SparseAdvance.effective s m r) (SparseAdvance.install s m (SparseAdvance.effective s m r)) 0)
        | succ n=>
          simp only [SparseAdvance.sample,bind_assoc,pure_bind]
          exact evalSPMF_bind_congr' _ fun r=>map_through n _ _ _ (ih (SparseAdvance.effective s m r) (SparseAdvance.install s m (SparseAdvance.effective s m r)) n)

end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.advance_presample
