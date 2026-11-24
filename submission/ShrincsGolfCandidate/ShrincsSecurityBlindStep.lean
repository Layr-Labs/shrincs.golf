import ShrincsGolfCandidate.ShrincsSecurityBlindCoupling
/-! Coupling of signing rows, private coins, honest disclosures and arbitrary
public queries to the common planted exposed candidate interpreter. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindStep
open ShrincsGolf OracleComp OracleSpec
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityBlindExposure (State Program)
open ShrincsSecurityBlindHandler (Ghost Valid)
open ShrincsSecurityDisclosureReceipt (Answer receipt)
open ShrincsSecurityBlindFixed (project baseHash warm read fixed_read fixed_coins blind_coins)
open ShrincsSecurityBlindCoupling (agrees bad honest full BlindState Coherent)
open ShrincsSecurityExposure (Exposed Disclosure)
open ShrincsSecurityLifetimeTape (Row draw)
open ShrincsSecurityReifiedTape (Shadow setRow)
open ShrincsSecurityCoupledKernel (Lifts pure_good mapped)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 14000
set_option maxHeartbeats 850000
set_option linter.constructorNameAsVariable false

private theorem monitor_pair (f : Answer) (key : SecretKey) (k : ShrincsSha2.Node × Message) (s : State) :
    (honest f key (.inl (.inr k))).run (project s) = (fun x => (x.1,x.2,s.keyHit)) <$>
      simulateQ (ShrincsSecurityOracleExt.fixed f) (ShrincsSecurityReifiedTape.handler (.inr k) s.shadow) := by
  simp only [honest,ShrincsSecurityFixedShadow.monitored,ShrincsSecurityFixedShadow.step,StateT.run,project,ShrincsSecurityMarkedTransfer.setter,Bool.or_false]

private theorem full_eq (g hi : Half) (f : Answer) (key : SecretKey) (q : Exposed.Domain) (s : State) (b : Bool) :
    (full g hi f key q).run (s,s.engine.seen,b) = (fun z => (z.1.1,z.1.2,z.2)) <$>
      ShrincsSecurityBlindFixed.run g f ((ShrincsSecurityBlindExposure.handle hi key q).run s) s b := by rw [map_eq_pure_bind]; rfl

private theorem shadow_ext (x y : Shadow) (tab : x.table=y.table) (rs : x.tape=y.tape) (ff : x.flagged=y.flagged) : x=y := by cases x; cases y; simp_all

attribute [local irreducible] ShrincsSecurityPreplantHalves.oracle ShrincsSecurityDigestPrior.request ShrincsSecurityBlindExposure.raw ShrincsSecurityBlindHandler.request ShrincsSecurityBlindFixed.read

private theorem old_pair (g hi : Half) (f : Answer) (key : SecretKey) (k : ShrincsSha2.Node × Message) (s : State) (b : Bool)
    (valid : Valid g (baseHash f) s.engine) (r : BitVec 256) (hr : s.shadow.table (.inr (.inr k.2))=some r) :
    Lifts (agrees g f) bad ((honest (warm g hi f) key (.inl (.inr k))).run (project s)) ((full g hi f key (.inl (.inr k))).run (s,s.engine.seen,b)) := by
  let q := ShrincsSecurityDigestPrior.request k.1 k.2 r
  let val := read (warm g hi f) (.inl q) s.shadow.table
  let rstate : ShrincsSecurityFixedShadow.State := ({s.shadow with table:=val.2},s.keyHit)
  have he : (honest (warm g hi f) key (.inl (.inr k))).run (project s) = pure ((r,val.1),rstate) := by
    rw [monitor_pair]; simp only [ShrincsSecurityReifiedTape.handler,hr,simulateQ_bind,simulateQ_pure,fixed_read,pure_bind,map_pure]; rfl
  rw [he]; apply pure_good
  rw [full_eq,support_map]; rintro _ ⟨z,hz,rfl⟩ good
  change z ∈ support (ShrincsSecurityBlindFixed.run g f (ShrincsSecurityBlindExposure.row hi k s) s b) at hz
  simp only [ShrincsSecurityBlindFixed.run,ShrincsSecurityBlindExposure.row,hr,simulateQ_bind,simulateQ_pure,StateT.run_bind,StateT.run_pure,mem_support_bind_iff,mem_support_pure_iff] at hz
  obtain ⟨raw,hraw,rfl⟩ := hz
  obtain ⟨_,ans,rs,flag,kh,gh,valid'⟩ := ShrincsSecurityBlindFixed.raw_good g hi f false q s b valid raw hraw (Bool.eq_false_iff.mpr good)
  exact ⟨congrArg (fun d => (r,d)) (congrArg Prod.fst ans),Prod.ext (shadow_ext _ _ (congrArg Prod.snd ans) rs flag) kh,gh,valid'⟩

private theorem fresh_pair (g hi : Half) (f : Answer) (key : SecretKey) (k : ShrincsSha2.Node × Message) (s : State) (b : Bool)
    (valid : Valid g (baseHash f) s.engine) (hr : s.shadow.table (.inr (.inr k.2))=none) :
    Lifts (agrees g f) bad ((honest (warm g hi f) key (.inl (.inr k))).run (project s)) ((full g hi f key (.inl (.inr k))).run (s,s.engine.seen,b)) := by
  rw [monitor_pair,full_eq]; change Lifts _ _ _ (_ <$> ShrincsSecurityBlindFixed.run g f (ShrincsSecurityBlindExposure.row hi k s) s b)
  cases hh : s.shadow.tape with
  | cons v vs =>
    simp only [ShrincsSecurityReifiedTape.handler,hr,hh,simulateQ_pure,map_pure,ShrincsSecurityBlindFixed.run,ShrincsSecurityBlindExposure.row,StateT.run_pure]
    apply pure_good; intro y he good; rw [mem_support_pure_iff] at he; subst y; exact ⟨rfl,rfl,rfl,valid⟩
  | nil =>
    simp only [ShrincsSecurityReifiedTape.handler,hr,hh,simulateQ_bind,simulateQ_pure,fixed_coins,ShrincsSecurityBlindFixed.run,ShrincsSecurityBlindExposure.row,simulateQ_map,StateT.run_map,blind_coins,map_bind,pure_bind,bind_pure_comp,Functor.map_map]
    apply mapped; intro row good; exact ⟨rfl,rfl,rfl,valid⟩

private theorem coin (g hi : Half) (f : Answer) (key : SecretKey) (n : unifSpec.Domain) (s : State) (b : Bool) (valid : Valid g (baseHash f) s.engine) :
    Lifts (agrees g f) bad ((honest (warm g hi f) key (.inl (.inl (.inl n)))).run (project s)) ((full g hi f key (.inl (.inl (.inl n)))).run (s,s.engine.seen,b)) := by
  have h : (honest (warm g hi f) key (.inl (.inl (.inl n)))).run (project s) = (fun v => (v,project s)) <$> (query (spec:=unifSpec) n : ProbComp _) := by
    simp only [honest,ShrincsSecurityFixedShadow.monitored,ShrincsSecurityFixedShadow.step,StateT.run,ShrincsSecurityReifiedTape.handler,simulateQ_bind,simulateQ_pure,simulateQ_HasQuery_query,ShrincsSecurityOracleExt.fixed,ShrincsSecurityMarkedTransfer.setter,ShrincsPrivateCoupling.flag,Bool.or_false,bind_pure_comp,Functor.map_map,project]; rfl
  rw [h,full_eq]
  change Lifts _ _ _ (_ <$> (simulateQ (ShrincsSecurityBlindHandler.fixed g (baseHash f)) (ShrincsSecurityBlindExposure.coin n >>= fun v => pure (v,s))).run _)
  simp only [ShrincsSecurityBlindExposure.coin,simulateQ_bind,simulateQ_HasQuery_query,simulateQ_pure,StateT.run_bind,StateT.run_pure,ShrincsSecurityBlindHandler.fixed,StateT.run,bind_map_left,bind_pure_comp,Functor.map_map]
  change Lifts _ _ ((fun v => (v,project s)) <$> (query (spec:=unifSpec) n : ProbComp _)) ((fun v => (v,s,s.engine.seen,b)) <$> (query (spec:=unifSpec) n : ProbComp _))
  exact mapped _ _ (query (spec:=unifSpec) n : ProbComp _) _ _ (fun v good => ⟨rfl,rfl,rfl,valid⟩)

private theorem reveal (g hi : Half) (f : Answer) (key : SecretKey) (d : Disclosure) (s : State) (b : Bool) (valid : Valid g (baseHash f) s.engine) :
    Lifts (agrees g f) bad ((honest (warm g hi f) key (.inr d)).run (project s)) ((full g hi f key (.inr d)).run (s,s.engine.seen,b)) := by
  have h := ShrincsSecurityBlindCoupling.reveal g hi f key d s b
  rw [h]; apply pure_good; intro y hy good; rw [mem_support_pure_iff] at hy; subst y
  exact ⟨rfl,rfl,rfl,ShrincsSecurityReadProgram.valid valid _⟩

theorem one (g hi : Half) (f : Answer) (key : SecretKey) (q : Exposed.Domain) (accessible : ShrincsSecurityExposureInterface.accessible q)
    (s : ShrincsSecurityFixedShadow.State) (z : BlindState) (rel : agrees g f s z) :
    Lifts (agrees g f) bad ((honest (warm g hi f) key q).run s) ((full g hi f key q).run z) := by
  rcases z with ⟨st,seen,b⟩
  change project st=s ∧ seen=st.engine.seen ∧ Valid g (baseHash f) st.engine at rel
  obtain ⟨hp,hr,valid⟩ := rel; subst s; subst seen
  cases q with
  | inr d => exact reveal g hi f key d st b valid
  | inl q => cases q with
    | inr k => cases h : st.shadow.table (.inr (.inr k.2)) with
      | some r => exact old_pair g hi f key k st b valid r h
      | none => exact fresh_pair g hi f key k st b valid h
    | inl w => cases w with
      | inl n => exact coin g hi f key n st b valid
      | inr i => cases i with
        | inr _ => cases accessible
        | inl q =>
          rw [show (honest (warm g hi f) key (.inl (.inl (.inr (.inl q))))).run (project st) = _ from ShrincsSecurityBlindFixed.real_raw (warm g hi f) key q st]
          apply pure_good; intro y hy good; exact (ShrincsSecurityBlindCoupling.raw g hi f key q st b valid y hy good).2

end ShrincsGolfCandidate.ShrincsSecurityBlindStep
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindStep.one
