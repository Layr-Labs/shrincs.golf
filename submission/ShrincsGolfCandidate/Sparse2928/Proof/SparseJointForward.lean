import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointActualRates
namespace ShrincsGolfCandidate.Sparse2928.JointForward
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist JointSecurity V3.Requests V3.BlindCore V3.SparseAdvance
open V3
open private advance_step' from ShrincsGolfCandidate.Sparse2928.Proof.SparseJointObserved
open scoped ENNReal
set_option maxRecDepth 6200
set_option maxHeartbeats 300000
attribute [local instance] Classical.propDecidable

abbrev Driver := SparseAdvance.State × Bool

noncomputable def drive : QueryImpl TapeSpec (StateT Driver ProbComp) :=
  fun q st=>do
    let z←(programmed q).run st.1
    pure (z.1,z.2,st.2 || decide (JointCost.advanceMark st.1 q z.1))

def dropTrace {α : Type} (flag : Bool) (z : AdvanceObserved α) : α×Driver :=
  (z.output,z.state,flag || z.hit)

theorem drive_law {α : Type} (p : OracleComp TapeSpec α) (st : SparseAdvance.State) (a : Bool) :
    (simulateQ drive p).run (st,a)=dropTrace a <$> advanceObserved p st := by
  induction p using OracleComp.inductionOn generalizing st a with
  | pure x=>simp [advanceObserved,dropTrace,StateT.run_pure]
  | query_bind q k ih=>
    rw [run_simulateQ_query_bind]
    rw [advance_step']
    have drv : (drive q).run (st,a)=((programmed q).run st >>= fun x=>pure (x.1,x.2,a||decide (JointCost.advanceMark st q x.1))) := rfl
    rw [drv]
    simp only [bind_assoc,pure_bind,map_bind]
    apply bind_congr
    rintro ⟨x,d⟩
    rw [ih,Functor.map_map]
    apply map_congr
    intro z
    simp only [dropTrace,JointCost.attach,Function.comp_apply,Bool.or_assoc]

abbrev Combined := Monitor × Driver

noncomputable def run {α : Type} (g : Table Site) (base : Hash) (p : OracleComp JointSpec α)
    (s : Combined) : ProbComp ((α×Monitor)×Driver) :=
  (simulateQ drive (project g base p s.1)).run s.2

theorem run_pure {α : Type} (g : Table Site) (base : Hash) (x : α) (s : Combined) :
    run g base (pure x) s=pure ((x,s.1),s.2) := by
  simp only [run,project,simulateQ_pure,StateT.run_pure]

theorem run_bind {α β : Type} (g : Table Site) (base : Hash) (p : OracleComp JointSpec α)
    (k : α→OracleComp JointSpec β) (s : Combined) :
    run g base (p >>= k) s=run g base p s >>= fun z=>run g base (k z.1.1) (z.1.2,z.2) := by
  simp only [run,project,simulateQ_bind,StateT.run_bind]

theorem tape_query (g : Table Site) (base : Hash) (q : TapeSpec.Domain) (s : Combined) :
    run g base (JointSpec.query (.inl q)) s = (drive q).run s.2 >>= fun z=>pure ((z.1,s.1),z.2) := by
  simp only [run,project,simulateQ_spec_query,toTape,StateT.run]
  rw [simulateQ_bind,simulateQ_spec_query]
  simp only [StateT.bind,simulateQ_pure,StateT.run_pure]
  rfl

theorem blind_project {α : Type} (g : Table Site) (base : Hash) (p : OracleComp (Blind Site) α) (r : Monitor) :
    project g base (inBlind p) r=liftM ((simulateQ (fixedMonitor g base) p).run r) := by
  induction p using OracleComp.inductionOn generalizing r with
  | pure x=>simp only [inBlind,project,simulateQ_pure,StateT.run_pure,liftM_pure]
  | query_bind q k ih=>
    simp only [inBlind,simulateQ_bind,simulateQ_spec_query]
    change (simulateQ (toTape g base) (JointSpec.query (.inr q) >>= fun y=>inBlind (k y))).run r=_
    rw [run_simulateQ_query_bind,StateT.run_bind,liftM_bind]
    apply bind_congr
    rintro ⟨y,u⟩
    exact ih y u

theorem run_lift {α : Type} (p : ProbComp α) (s : Driver) :
    (simulateQ drive (liftM p : OracleComp TapeSpec α)).run s=(fun x=>(x,s)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure x=>simp [StateT.run_pure]
  | query_bind q k ih=>
    rw [liftM_bind]
    change (simulateQ drive (TapeSpec.query (.inl (.inl q)) >>= _)).run s=_
    rw [run_simulateQ_query_bind,map_bind]
    change ((drive (.inl (.inl q))).run s >>= _) = _
    simp only [drive,programmed,ordinary,StateT.run,bind_map_left,pure_bind,bind_assoc]
    apply bind_congr
    intro x
    have no : ¬JointCost.advanceMark s.1 (.inl (.inl q)) x:=fun h=>h
    have zero := @decide_eq_false (JointCost.advanceMark s.1 (.inl (.inl q)) x) (Classical.propDecidable _) no
    rw [zero,Bool.or_false];exact ih x

theorem blind_run {α : Type} (g : Table Site) (base : Hash) (p : OracleComp (Blind Site) α) (s : Combined) :
    run g base (inBlind p) s=(fun z=>(z,s.2)) <$> (simulateQ (fixedMonitor g base) p).run s.1 := by
  rw [run,blind_project,run_lift]

end ShrincsGolfCandidate.Sparse2928.JointForward
#print axioms ShrincsGolfCandidate.Sparse2928.JointForward.drive_law
#print axioms ShrincsGolfCandidate.Sparse2928.JointForward.blind_run
