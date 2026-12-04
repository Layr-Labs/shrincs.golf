import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointVerifierEvent
namespace ShrincsGolfCandidate.Sparse2928.JointVerify
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3 V3.Requests PublicVerify JointSecurity JointCoupling
open scoped ENNReal
variable {E:Finset Query}
set_option maxHeartbeats 350000
set_option maxRecDepth 8000

def carry {α β:Type} (f:α→β) (x:Option α×Running):Option β×Running:=(x.1.map f,x.2)

theorem play_map {α β:Type} (hi:SparseBlindGame.HighTable Site) (f:α→β) (p:OracleComp Play α) (s:Running):
    play hi (f <$> p) s=carry f <$> (play hi p s):=by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x=>simp only [map_pure,play,construct_pure];rfl
  | query_bind q k ih=>
    simp only [map_bind,play,construct_query_bind]
    apply bind_congr
    rintro ⟨o,st⟩
    cases o with
    | none=>simp only [map_pure];rfl
    | some y=>exact ih y st

noncomputable def continuation (t:Tables E) : Option (Forgery Images.sizes)→OracleComp Play JointIdeal.GameOutput
  | none=>pure (none,false)
  | some f=>(fun x:Option Unit=>(some f,x.isSome)) <$> liftPublic (verify f.message (pk t) f.signature)

def OutputPrize (z:Outcome JointIdeal.GameOutput):Prop:=
    ∃v,z.1.1.1=some v ∧ JointIdeal.Won v z.1.1.2.log

def Weak (t:Tables E) (z:Outcome JointIdeal.GameOutput):Prop:=
  Sticky.Hit t.key z.1.1.2 (z.1.2,z.2) ∨ OutputPrize z

theorem sharpen (t:Tables E) (memo:QueryCache HashSpec) (d:SparseAdvance.State) (s:Running)
    (links:Links t memo d s) (x:Option (Forgery Images.sizes)) (z:Outcome JointIdeal.GameOutput)
    (physical:z∈support (exec t (continuation t x) s d)) (win:Weak t z):Event t z:=by
  classical
  rcases win with hit|⟨v,returned,f,proposed,yes,fresh⟩
  · exact .inl hit
  cases x with
  | none=>
    change z∈support (JointForward.run t.lo t.normal (play t.hi (pure (none,false)) s) _) at physical
    rw [play,construct_pure,JointForward.run_pure,mem_support_pure_iff] at physical
    subst z;cases returned;cases proposed
  | some candidate=>
    let post:=fun res:Option Unit=>(some candidate,res.isSome)
    let physicalVerifier:=play t.hi (liftPublic (verify candidate.message (pk t) candidate.signature)) s
    have converted:exec t (continuation t (some candidate)) s d=
        (fun o:Outcome (Option Unit)=>((carry post o.1.1,o.1.2),o.2)) <$>
          JointForward.run t.lo t.normal physicalVerifier (startAt s d):=by
      unfold exec continuation
      rw [play_map,map_eq_pure_bind,JointForward.run_bind]
      simp only [JointForward.run_pure];rw [map_eq_pure_bind]
    rw [converted,support_map] at physical
    obtain ⟨⟨⟨⟨opt,out⟩,mz⟩,dz⟩,ran,rfl⟩:=physical
    change opt.map post=some v at returned
    obtain ⟨sig,got,hv⟩:=Option.map_eq_some_iff.mp returned
    subst opt
    obtain rfl:=hv.symm
    change some candidate=some f at proposed
    obtain rfl:=Option.some.inj proposed
    cases sig with
    | none=>cases yes
    | some u=>
      cases u
      by_cases hit:mz.2=true
      · exact .inl (.inr (.inl hit))
      have clear:mz.2=false:=by cases eq:mz.2 <;> simp_all
      obtain ⟨p,y,phase,_⟩:=accepted t memo d s links candidate.message (pk t) candidate.signature out mz dz false false ran clear
      exact phase_event t memo d s candidate.message candidate.signature _ out mz dz p y phase fresh

theorem sharpen_comparison (t:Tables E) (Q:Nat) (x:Option (Forgery Images.sizes))
    (weak:Comparison t Q JointIdeal.Won (Weak t) (continuation t x)):
    Comparison t Q JointIdeal.Won (Event t) (continuation t x):=by
  intro memo d used s tr links room
  exact (weak memo d used s tr links room).trans (probEvent_mono (fun z hz hz'=>sharpen t memo d s links x z hz hz'))

end ShrincsGolfCandidate.Sparse2928.JointVerify
#print axioms ShrincsGolfCandidate.Sparse2928.JointVerify.sharpen_comparison
