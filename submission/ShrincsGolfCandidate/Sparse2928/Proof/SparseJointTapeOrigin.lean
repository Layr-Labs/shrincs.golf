import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointRowCount
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointActualRates
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointCoupling
namespace ShrincsGolfCandidate.Sparse2928.TapeOrigin
open ShrincsGolf OracleComp OracleSpec V3 V3.Requests V3.BlindCore V3.SparseBlindGame
open JointCost JointSecurity
open SparseAdvance (TapeSpec Row)
set_option maxRecDepth 8900
set_option maxHeartbeats 550000

private theorem available {α : Type} (p : OracleComp TapeSpec α) (n : Nat)
    (good : Law RowCount.tape p (fun _ k=>k≤LIFETIME) n) : n≤LIFETIME := by
  induction p using OracleComp.inductionOn generalizing n with
  | pure x=>exact good
  | query_bind q k ih=>
    have ex : Nonempty (TapeSpec.Range q) := by
      rcases q with (⟨coin|addr⟩|msg) <;> exact inferInstance
    obtain ⟨y⟩:=ex
    exact (Nat.le_add_right _ _).trans (ih y _ (good y))

private def Origin (all : List Row) (st : SparseCoverageMonitor.TapeState) (n : Nat) : Prop :=
  InTape all st.1 ∧ st.2⊆all ∧ LIFETIME≤n+st.2.length

private theorem next (all : List Row) (st : SparseCoverageMonitor.TapeState) (n : Nat) (q : TapeSpec.Domain)
    (z : TapeSpec.Range q × SparseCoverageMonitor.TapeState)
    (ran : z∈support (SparseCoverageMonitor.step q st))
    (here : Origin all st n) (enough : n+RowCount.tape q≤LIFETIME) :
    Origin all z.2 (n+RowCount.tape q) := by
  rcases q with (⟨coin|addr⟩|msg)
  · change z∈support ((fun x=>(x,st)) <$> query (spec:=unifSpec) coin) at ran
    rw [support_map] at ran
    obtain ⟨_,_,rfl⟩:=ran;exact here
  · change z∈support ((fun x : BitVec 256 × SparseAdvance.State=>(x.1,x.2,st.2)) <$> SparseAdvance.raw addr st.1) at ran
    rw [support_map] at ran
    obtain ⟨v,hr,rfl⟩:=ran
    have eq:=raw_keeps_signed st.1 addr v hr
    exact ⟨fun m r assigned=>here.1 m r (by rwa [eq]),here.2⟩
  · have left:=here.2.2
    change n+1≤LIFETIME at enough
    have room : st.2≠[] := by
      intro nil;rw [nil,List.length_nil,Nat.add_zero] at left;omega
    obtain ⟨_,inside,sub,kept,_⟩:=signFrom_origin all st.2 st.1 here.1 here.2.1 msg (fun _=>room) z ran
    exact ⟨inside,sub,by change LIFETIME≤(n+1)+z.2.2.length;omega⟩

theorem observe {α : Type} (all : List Row) (p : OracleComp TapeSpec α) (st : SparseCoverageMonitor.TapeState) (n : Nat)
    (budget : Law RowCount.tape p (fun _ k=>k≤LIFETIME) n) (start : Origin all st n)
    (z : SparseCoverageMonitor.Observed α)
    (ran : z∈support (SparseCoverageMonitor.observe (SampleTape.signingHistory all) p st)) : InTape all z.state.1 := by
  induction p using OracleComp.inductionOn generalizing st n z with
  | pure x=>
    simp only [SparseCoverageMonitor.observe,construct_pure,mem_support_pure_iff] at ran
    subst z;exact start.1
  | query_bind q k ih=>
    simp only [SparseCoverageMonitor.observe,construct_query_bind,mem_support_bind_iff,support_map] at ran
    obtain ⟨⟨y,st'⟩,step,rest,tail,rfl⟩:=ran
    have room:=available (k y) _ (budget y)
    exact ih y st' _ (budget y) (next all st n q (y,st') step start room) rest tail

theorem actual (g : Table Site) (hi : HighTable Site) (base : Hash) (a : Adversary Images.sizes) (Q : Nat)
    (rows : List Row) (length : rows.length=2^40) (z : _)
    (ran : z∈support (SparseCoverageMonitor.observe (SampleTape.signingHistory rows)
      (projectedGame g hi base a Q) (SparseAdvance.initial,rows))) : InTape rows z.state.1 := by
  have beginState : Origin rows (SparseAdvance.initial,rows) 0 :=
    by
      refine ⟨?_,fun _ mem=>mem,?_⟩
      · intro m r impossible
        cases impossible
      · change LIFETIME≤0+rows.length
        rw [length]
        decide +kernel
  exact observe rows _ _ 0 (RowCount.game g hi base a Q) beginState z ran

theorem live (g : Table Site) (hi : HighTable Site) (base : Hash) (a : Adversary Images.sizes) (Q : Nat)
    (z : Both GameValue) (ran : z∈support (JointCost.live g hi base a Q)) :
    ∃ rows : List Row, rows.length=2^40 ∧ InTape rows z.1.state.1 ∧
      (z.1.hit=false → SparseAdvance.Coherent z.1.state.1 ∧ CertifiedDigestCache (SampleTape.signingHistory rows) z.1.state.1) := by
  rw [JointCost.live,mem_support_bind_iff] at ran
  obtain ⟨rows,sampled,observed⟩:=ran
  have member : z.1∈support (Prod.fst <$> monitor (SampleTape.signingHistory rows)
      (projectedGame g hi base a Q) (SparseAdvance.initial,rows)) := by
    rw [support_map];exact ⟨z,observed,rfl⟩
  rw [observe_coverage] at member
  have count:=SparseAdvance.sample_length sampled
  exact ⟨rows,count,actual g hi base a Q rows count _ member,fun clear=>(actual_clear_cache g hi base a Q rows _ member clear).2⟩

/-- Both origins and the clear-cache assertion use one and the same sampled signing tape. -/
theorem fields (rows : List Row) (d : SparseAdvance.State) (inside : InTape rows d)
    (hist : List SampleTape.Fields)
    (origins : ∀v∈hist,∃m r,d.signed m=some r ∧ SampleTape.acceptedField r=some v) :
    hist⊆SampleTape.signingHistory rows := by
  intro v hv
  obtain ⟨m,r,got,field⟩:=origins v hv
  exact List.mem_filterMap.mpr ⟨r,inside m r got,field⟩

theorem ownCache (g : Table Site) (hi : HighTable Site) (base : Hash) (a : Adversary Images.sizes) (Q : Nat)
    (z : Both GameValue) (ran : z∈support (JointCost.live g hi base a Q))
    (noHit : z.1.hit=false) (origins : JointCoupling.Origins z.1.state.1 z.1.value.1.2) :
    CertifiedDigestCache z.1.value.1.2.hist.1 z.1.state.1 := by
  obtain ⟨rows,_,inside,cert⟩:=live g hi base a Q z ran
  have sub:=fields rows z.1.state.1 inside _ origins
  exact fun q y tag cached listed=>(cert noHit).2 q y tag cached (SampleTape.list_mono sub y listed)

end ShrincsGolfCandidate.Sparse2928.TapeOrigin
#print axioms ShrincsGolfCandidate.Sparse2928.TapeOrigin.live
#print axioms ShrincsGolfCandidate.Sparse2928.TapeOrigin.fields

#print axioms ShrincsGolfCandidate.Sparse2928.TapeOrigin.ownCache
