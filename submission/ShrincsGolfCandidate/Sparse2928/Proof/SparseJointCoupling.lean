import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointForward
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointStableLog
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointIdeal
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointFootprint
namespace ShrincsGolfCandidate.Sparse2928.JointCoupling
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3 V3.Requests V3.BlindCore V3.SparseBlindGame JointSecurity PublicSign PublicVerify
open V3.SecPlanting (Words structuredQueries)
open V3.SecTransfer (extend)
open scoped ENNReal
set_option maxHeartbeats 330000
set_option maxRecDepth 8500
set_option exponentiation.threshold 530
attribute [local irreducible] PublicSign.sign PublicVerify.verify PublicKeygen.keygen

structure Tables (E : Finset Query) where
  key : SecretKey
  lower : LowerWords
  upper : UpperWords
  normal : Hash
  all : structuredQueries⊆E
variable {E : Finset Query}
abbrev Tables.lo (t : Tables E) := jointLow t.lower t.upper
abbrev Tables.hi (t : Tables E) := jointHigh t.lower t.upper
noncomputable def Tables.base (t : Tables E) := hybrid (Frames.seed t.key) t.lower t.upper t.normal
noncomputable def Tables.complete (t : Tables E) (memo : QueryCache HashSpec) (w : Words E) :=
  splitHash t.key t.base (extend E memo w)

def Issued (t : Tables E) (memo : QueryCache HashSpec) (d : SparseAdvance.State) (s : Running) : Prop :=
  ∀ m r,d.signed m=some r → ∀w : Words E,⟨m,run (t.complete memo w) (PublicSign.sign t.key m)⟩∈s.log

def Origins (d : SparseAdvance.State) (s : Running) : Prop :=
  ∀ v∈s.hist.1,∃m r,d.signed m=some r ∧ SampleTape.acceptedField r=some v

structure Links (t : Tables E) (memo : QueryCache HashSpec) (d : SparseAdvance.State) (s : Running) : Prop where
  memo_agrees : JointOpening.DigestMemo t.key memo d
  digestOK : SparseAdvance.Coherent d
  safe : SafeCache t.key s.shadow
  matched : DigestCache s.shadow d
  circuit : ∀ dig : Hash, Coherent JointSecurity.registered t.lo (plainResidual t.normal dig d) s.shadow
  synced : Synchronized (asPast s.hist.1) s.hist.2 s.shadow.seen
  recorded : ∀ w : Words E, UpperSecurity.Recorded (UpperSecurity.signedTable (t.complete memo w) t.key) s.hist.2
  issued : Issued t memo d s
  origins : Origins d s

noncomputable def initial (t : Tables E) (q : Nat) : Running :=
  ⟨⟨stored t.lo (asPast []) [],∅⟩,([],[]),⟨q,[]⟩,[]⟩

theorem links_start (t : Tables E) (q : Nat) : Links t ∅ SparseAdvance.initial (initial t q) := by
  refine ⟨JointOpening.DigestMemo.initial _,SparseAdvance.initial_coherent,?_,?_,?_,?_,?_,?_,?_⟩
  · intro addr y eq;cases eq
  · intro addr y _ eq;cases eq
  · intro dig;exact (start_coherent t.lo _).1
  · exact (start_coherent t.lo t.normal).2
  · intro w;exact UpperSecurity.recorded_empty _
  · intro m r eq;cases eq
  · intro v hv;cases hv

theorem same_log (t : Tables E) (m₁ m₂ : QueryCache HashSpec) (d₁ d₂ : SparseAdvance.State) (s : Running)
    (old : Links t m₁ d₁ s) (coh : SparseAdvance.Coherent d₂) (inv : JointOpening.DigestMemo t.key m₂ d₂)
    (m : Message) (r : SparseAdvance.Row) (a : d₁.signed m=some r) (b : d₂.signed m=some r)
    (w : Words E) : ⟨m,run (t.complete m₂ w) (PublicSign.sign t.key m)⟩∈s.log := by
  have eq:=row_signature_stable t.key t.lower t.upper t.normal E m r d₁ d₂ old.digestOK coh m₁ m₂
    old.memo_agrees inv w w a b
  exact (congrArg (fun sig=>Sigma.mk (β:=(SigningSpec Images.sizes).Range) m sig) eq) ▸ (old.issued m r a w)

theorem same_table (t : Tables E) (m₁ m₂ : QueryCache HashSpec) (w z : Words E) :
    UpperSecurity.signedTable (t.complete m₁ w) t.key=UpperSecurity.signedTable (t.complete m₂ z) t.key :=
  table_stable t.key t.lower t.upper t.normal (extend E m₁ w) (extend E m₂ z)

theorem raw_state (q : Query) (d : SparseAdvance.State) (z : BitVec 256×SparseAdvance.State)
    (hz : z∈support (SparseAdvance.raw q d)) : z.2=digestState d q z.1 := by
  rw [SparseAdvance.raw,support_map] at hz
  obtain ⟨⟨v,c⟩,ran,rfl⟩:=hz
  rw [randomOracle.run_eq] at ran
  cases h:d.cache q with
  | some y=>
    simp only [h,mem_support_pure_iff,Prod.mk.injEq] at ran
    obtain ⟨rfl,rfl⟩:=ran
    unfold digestState;rw [cache_same _ _ _ h]
  | none=>
    simp only [h,mem_support_bind_iff,mem_support_pure_iff,Prod.mk.injEq] at ran
    obtain ⟨_,_,rfl,rfl⟩:=ran;rfl

def rawNext (s : Running) (q : Query) (y : BitVec 256) : Running :=
  {s with shadow:=digestShadow s.shadow q y,credit:=spend q s.credit}

theorem links_digest (t : Tables E) (memo : QueryCache HashSpec) (d : SparseAdvance.State) (s : Running)
    (links : Links t memo d s) (q : Query) (tag : _root_.Sparse2928.tag q=3) (z : BitVec 256×SparseAdvance.State)
    (hz : z∈support (SparseAdvance.raw q d)) : Links t (memo.cacheQuery q z.1) z.2 (rawNext s q z.1) := by
  have shape:=raw_state q d z hz
  have ext:=(SparseAdvance.raw_extends d q z hz).1
  have same : z.2.signed=d.signed:=by rw [shape];rfl
  have coh : SparseAdvance.Coherent z.2 := fun m r got i act=>ext _ _ (links.digestOK m r (same ▸ got) i act)
  have inv : JointOpening.DigestMemo t.key (memo.cacheQuery q z.1) z.2:=shape.symm ▸ links.memo_agrees.raw q tag z.1
  have after (dig : Hash):=digest_step t.key t.lo t.normal dig d s.shadow q tag z.1 links.safe links.matched (links.circuit dig)
  refine ⟨inv,coh,(after t.normal).1,?_,?_,links.synced,?_,?_,?_⟩
  · rw [shape];exact (after t.normal).2.1
  · intro dig;rw [shape];exact (after dig).2.2
  · intro w;rw [←same_table t memo _ w w];exact links.recorded w
  · intro m r assigned w;exact same_log t memo _ d _ s links coh inv m r (same ▸ assigned) assigned w
  · intro v hv;obtain ⟨m,r,entry,h⟩:=links.origins v hv;exact ⟨m,r,same.symm ▸ entry,h⟩

end ShrincsGolfCandidate.Sparse2928.JointCoupling
#print axioms ShrincsGolfCandidate.Sparse2928.JointCoupling.links_digest
