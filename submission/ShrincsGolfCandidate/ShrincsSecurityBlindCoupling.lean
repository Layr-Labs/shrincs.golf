import ShrincsGolfCandidate.ShrincsSecurityBlindFixed
import ShrincsGolfCandidate.ShrincsSecurityCoupledKernel
/-! The fixed selective interpreter preserves the planted experiment on good
steps. Independent private coins and exhausted tape draws are shared exactly. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindCoupling
open ShrincsGolf OracleComp OracleSpec
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityDisclosureReceipt (Answer receipt)
open ShrincsSecurityExposure (Disclosure Exposed HonestSpec)
open ShrincsSecurityBlindExposure (State Program)
open ShrincsSecurityBlindHandler (Ghost Valid)
open ShrincsSecurityBlindFixed (project baseHash warm read fixed_read fixed_coins blind_coins)
open ShrincsSecurityLifetimeTape (Row draw)
open ShrincsSecurityReifiedTape (Shadow setRow)
open ShrincsSecurityCoupledKernel (Lifts)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 14000
set_option linter.constructorNameAsVariable false

abbrev Real := ShrincsSecurityFixedShadow.State
abbrev BlindState := State × Ghost

def Coherent (g : Half) (f : Answer) (z : BlindState) : Prop := z.2.1=z.1.engine.seen ∧ Valid g (baseHash f) z.1.engine
def agrees (g : Half) (f : Answer) (s : Real) (z : BlindState) : Prop := project z.1=s ∧ Coherent g f z

def bad (z : BlindState) : Prop := z.2.2=true

noncomputable def honest (f : Answer) (key : SecretKey) : QueryImpl Exposed (StateT Real ProbComp)
  | .inl q => ShrincsSecurityFixedShadow.monitored f key q
  | .inr d => fun s => pure ((receipt f d).1,s)

noncomputable def full (g hi : Half) (f : Answer) (key : SecretKey) : QueryImpl Exposed (StateT BlindState ProbComp) := fun q st => do
  let z ← (simulateQ (ShrincsSecurityBlindHandler.fixed g (baseHash f)) ((ShrincsSecurityBlindExposure.handle hi key q).run st.1)).run st.2
  return (z.1.1,z.1.2,z.2)

theorem flatten {α : Type} (g hi : Half) (f : Answer) (key : SecretKey) (p : ShrincsSecurityExposure.ExposedProgram α) (s : BlindState) :
    (simulateQ (full g hi f key) p).run s = (fun x => (x.1.1,x.1.2,x.2)) <$>
      (simulateQ (ShrincsSecurityBlindHandler.fixed g (baseHash f)) ((simulateQ (ShrincsSecurityBlindExposure.handle hi key) p).run s.1)).run s.2 := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind q k ih =>
    rw [run_simulateQ_query_bind,run_simulateQ_query_bind,simulateQ_bind,StateT.run_bind,map_bind]
    simp only [full,StateT.run]
    change ((_ >>= fun z : (Exposed.Range q × State) × Ghost => pure (z.1.1,z.1.2,z.2)) >>= _) = _
    rw [bind_assoc]; apply bind_congr; intro z; rw [pure_bind]; exact ih z.1.1 (z.1.2,z.2)

private theorem preserves {α : Type} (g : Half) (f : Answer) (p : Program α) (gs : Ghost) (h : gs.2=true) :
    ∀ z ∈ support ((simulateQ (ShrincsSecurityBlindHandler.fixed g (baseHash f)) p).run gs),z.2.2=true := by
  induction p using OracleComp.inductionOn generalizing gs with
  | pure a => simpa using h
  | query_bind q k ih =>
    rw [run_simulateQ_query_bind]; intro z hz; rw [mem_support_bind_iff] at hz
    obtain ⟨step,hs,hz⟩ := hz; apply ih step.1 _ _ z hz
    rcases gs with ⟨seen,b⟩; change b=true at h; subst b
    cases q with
    | inr pq => cases pq; simp [ShrincsSecurityBlindHandler.fixed,StateT.run] at hs; exact hs ▸ rfl
    | inl w => cases w with
      | inr t => cases t <;> simp [ShrincsSecurityBlindHandler.fixed,StateT.run] at hs <;> exact hs ▸ rfl
      | inl a => cases a with
        | inr r => simp [ShrincsSecurityBlindHandler.fixed,StateT.run] at hs; exact hs ▸ rfl
        | inl n => change step ∈ support ((fun y => (y,seen,true)) <$> query (spec:=unifSpec) n) at hs; rw [support_map] at hs; obtain ⟨_,_,rfl⟩ := hs; rfl

theorem sticky (g hi : Half) (f : Answer) (key : SecretKey) (q : Exposed.Domain) (s : BlindState) (h : bad s) :
    ∀ z ∈ support ((full g hi f key q).run s), bad z.2 := by
  intro z hz; simp only [full,StateT.run,mem_support_bind_iff] at hz
  obtain ⟨step,hs,hz⟩ := hz; rw [mem_support_pure_iff] at hz; subst z; exact preserves g f _ s.2 h step hs

private theorem full_map (g hi : Half) (f : Answer) (key : SecretKey) (q : Exposed.Domain) (s : State) (gs : Ghost) :
    (full g hi f key q).run (s,gs) = (fun z => (z.1.1,z.1.2,z.2)) <$>
      (simulateQ (ShrincsSecurityBlindHandler.fixed g (baseHash f)) ((ShrincsSecurityBlindExposure.handle hi key q).run s)).run gs := by rw [map_eq_pure_bind]; rfl

theorem reveal (g hi : Half) (f : Answer) (key : SecretKey) (d : Disclosure) (s : State) (b : Bool) :
    let finish := ShrincsSecurityReadProgram.finish g s.engine (ShrincsSecurityQueryPath.path (ShrincsSecurityWireDisclosure.table g) (ShrincsSecurityWireDisclosure.code d))
    (full g hi f key (.inr d)).run (s,s.engine.seen,b) = pure ((receipt (warm g hi f) d).1,{s with engine:=finish},finish.seen,b) := by
  dsimp only; rw [full_map]
  change _ <$> (simulateQ (ShrincsSecurityBlindHandler.fixed g (baseHash f)) (ShrincsSecurityReadProgram.run (ShrincsSecurityWireDisclosure.code d) s.engine >>= fun x => pure (x.1,{s with engine:=x.2}))).run _ = _
  rw [simulateQ_bind,StateT.run_bind,ShrincsSecurityReadProgram.fixed,pure_bind,simulateQ_pure,StateT.run_pure,map_pure]
  rw [←ShrincsSecurityWireDisclosure.answer (ShrincsSecurityHonestLabels.warmed g hi f) d]
  change _ = pure ((ShrincsSecurityDisclosureReceipt.fixed (warm g hi f) (ShrincsSecurityDisclosureReceipt.source d)).1,_,_,_)
  rw [ShrincsSecurityDisclosureReceipt.value]

theorem raw (g hi : Half) (f : Answer) (key : SecretKey) (q : Query) (s : State) (b : Bool) (valid : Valid g (baseHash f) s.engine) :
    let z := read (warm g hi f) (.inl q) s.shadow.table
    let old := (z.1,{s.shadow with table:=z.2},s.keyHit || ShrincsPrivateEncoding.guessesKey key (.inl q))
    ∀ y ∈ support ((full g hi f key (.inl (.inl (.inr (.inl q))))).run (s,s.engine.seen,b)), ¬bad y.2 →
      b=false ∧ y.1=old.1 ∧ agrees g f old.2 y.2 := by
  dsimp only; rw [full_map,support_map]
  rintro _ ⟨z,hz,rfl⟩ hgood
  let s' := {s with keyHit:=s.keyHit || ShrincsPrivateEncoding.guessesKey key (.inl q)}
  have e := ShrincsSecurityBlindFixed.raw_good g hi f true q s' b valid z hz (Bool.eq_false_iff.mpr hgood)
  obtain ⟨hp,ans,tape,flag,keyhit,gh,va⟩ := e
  have hv := congrArg Prod.fst ans; have ht := congrArg Prod.snd ans
  refine ⟨hp,hv,?_,gh,va⟩
  apply Prod.ext _ keyhit
  have he (x y : Shadow) (tab : x.table=y.table) (rs : x.tape=y.tape) (ff : x.flagged=y.flagged) : x=y := by cases x; cases y; simp_all
  exact he _ _ ht tape flag

end ShrincsGolfCandidate.ShrincsSecurityBlindCoupling
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindCoupling.sticky
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindCoupling.raw
