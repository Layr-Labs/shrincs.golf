import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointActualRates
import ShrincsGolfCandidate.Sparse2928.Proof.SparseWordTraceJoin

namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist JointSecurity V3 V3.Requests V3.BlindCore
open SparseAdvance (TapeSpec Row)
set_option maxHeartbeats 330000
set_option maxRecDepth 6000

private theorem fixed_coins {α : Type} (h : Hash) (p : ProbComp α) :
    simulateQ (SecTransfer.fixed h) (liftM p : OracleComp World α)=p := by
  induction p using OracleComp.inductionOn with
  | pure a=>simp only [liftM_pure,simulateQ_pure]
  | query_bind q k ih=>
    simp only [liftM_bind,simulateQ_bind,ih]
    rfl

/-- Turn exactly the residual-dependent part of the blind handler into actual
    World reads; the fixed normal oracle is never accessible by any other means. -/
noncomputable def fetch (g : Table Site) (q : (Blind Site).Domain) (s : Monitor) :
    OracleComp World ((Blind Site).Range q × Monitor) := do
  let value←match underlying q with
    | none => pure (0 : BitVec 256)
    | some key=>liftM (World.query (.inr key))
  liftM ((fixedMonitor g (fun _=>value) q).run s)

theorem fetch_fixed (g : Table Site) (h : Hash) (q : (Blind Site).Domain) (s : Monitor) :
    simulateQ (SecTransfer.fixed h) (fetch g q s)=(fixedMonitor g h q).run s := by
  rcases q with (((n|r)|(d|t))|⟨q,t⟩) <;>
    simp only [fetch,underlying,pure_bind,simulateQ_bind,simulateQ_spec_query,SecTransfer.fixed,
      fixed_coins,pure_bind] <;> rfl

private theorem monitor_coins {α β : Type} (hist : List SampleTape.Fields) (p : ProbComp α)
    (k : α→OracleComp TapeSpec β) (ts : SparseCoverageMonitor.TapeState) :
    monitor hist ((liftM p : OracleComp TapeSpec α) >>= k) ts=(p >>= fun x=>monitor hist (k x) ts) := by
  induction p using OracleComp.inductionOn generalizing ts with
  | pure a=>simp only [liftM_pure,pure_bind]
  | query_bind q f ih=>
    simp only [liftM_bind,bind_assoc]
    change monitor hist (TapeSpec.query (.inl (.inl q)) >>= _) ts=_
    rw [monitor,construct_query_bind]
    simp only [SparseCoverageMonitor.step,SparseAdvance.ordinary,StateT.run,
      bind_map_left,Function.comp_def]
    apply bind_congr
    intro y
    change markBoth hist ts (.inl (.inl q)) y <$> monitor hist ((liftM (f y) : OracleComp TapeSpec _) >>= k) ts=_
    rw [ih]
    have no (z : Both β) : markBoth hist ts (.inl (.inl q)) y z=z:=by
      rcases z with ⟨⟨v,s,c,b⟩,a⟩
      simp [markBoth,SparseCoverageMonitor.record,SparseCoverageMonitor.probes,SparseCoverageMonitor.marked,advanceMark]
      exact ⟨fun h=>False.elim (@of_decide_eq_true (SparseCoverageMonitor.marked hist ts (.inl (.inl q)) y) (Classical.propDecidable _) h),
        fun h=>False.elim (@of_decide_eq_true (advanceMark ts.1 (.inl (.inl q)) y) (Classical.propDecidable _) h)⟩
    have same : markBoth hist ts (.inl (.inl q)) y=id:=funext no
    rw [same,id_map]

private theorem left_step {α : Type} (g : Table Site) (normal : Hash) (q : TapeSpec.Domain)
    (k : TapeSpec.Range q→OracleComp JointSpec α) (s : Monitor) :
    project g normal (JointSpec.query (.inl q) >>= k) s =
      ((liftM (TapeSpec.query q) : OracleComp TapeSpec _) >>= fun x=>project g normal (k x) s) := by
  rw [project,run_simulateQ_query_bind]
  simp only [toTape,StateT.run,bind_assoc,pure_bind,project]

private theorem right_step {α : Type} (g : Table Site) (normal : Hash) (q : (Blind Site).Domain)
    (k : (Blind Site).Range q→OracleComp JointSpec α) (s : Monitor) :
    project g normal (JointSpec.query (.inr q) >>= k) s =
      ((liftM ((fixedMonitor g normal q).run s) : OracleComp TapeSpec _) >>= fun x=>project g normal (k x.1) x.2) := by
  rw [project,run_simulateQ_query_bind]
  rfl

noncomputable def compile {α : Type} (g : Table Site) (hist : List SampleTape.Fields)
    (p : OracleComp JointSpec α) : Monitor→SparseCoverageMonitor.TapeState→OracleComp World (Both (α×Monitor)) :=
  OracleComp.construct (fun a s ts=>pure (⟨(a,s),ts,[],false⟩,false)) (fun q _ rec s ts=>
    match q with
    | .inl q=>do
      let (y,next)←(liftM (SparseCoverageMonitor.step q ts) : OracleComp World _)
      markBoth hist ts q y <$> rec y s next
    | .inr q=>do let (y,next)←fetch g q s;rec y next ts) p

theorem compile_fixed {α : Type} (g : Table Site) (h : Hash) (hist : List SampleTape.Fields)
    (p : OracleComp JointSpec α) (s : Monitor) (ts : SparseCoverageMonitor.TapeState) :
    simulateQ (SecTransfer.fixed h) (compile g hist p s ts)=monitor hist (project g h p s) ts := by
  induction p using OracleComp.inductionOn generalizing s ts with
  | pure a=>simp only [compile,construct_pure,simulateQ_pure,project,StateT.run_pure,monitor,construct_pure]
  | query_bind q f ih=>
    cases q with
    | inl q=>
      rw [left_step,monitor,construct_query_bind,compile,construct_query_bind,simulateQ_bind,fixed_coins]
      apply bind_congr
      rintro ⟨y,t⟩
      change simulateQ (SecTransfer.fixed h) (markBoth hist ts q y <$> compile g hist (f y) s t)=
        markBoth hist ts q y <$> monitor hist (project g h (f y) s) t
      rw [simulateQ_map,ih]
    | inr q=>
      rw [right_step,monitor_coins,compile,construct_query_bind,simulateQ_bind,fetch_fixed]
      apply bind_congr
      rintro ⟨y,t⟩
      exact ih y t ts

noncomputable def residualProgram (g : Table Site) (hi : SparseBlindGame.HighTable Site)
    (a : Adversary Images.sizes) (Q : Nat) : OracleComp World (Both GameValue) := do
  let t←(liftM (SparseAdvance.sample (2^40)) : OracleComp World _)
  compile g (SampleTape.signingHistory t) (jointGame a hi Q) ((fun _=>none),false) (SparseAdvance.initial,t)

theorem program_fixed (g : Table Site) (hi : SparseBlindGame.HighTable Site) (h : Hash)
    (a : Adversary Images.sizes) (Q : Nat) :
    simulateQ (SecTransfer.fixed h) (residualProgram g hi a Q)=live g hi h a Q := by
  rw [residualProgram,simulateQ_bind,fixed_coins,live]
  exact bind_congr (fun t=>compile_fixed g h _ _ _ _)

end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.program_fixed
