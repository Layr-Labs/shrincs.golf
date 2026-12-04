import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointEagerReply
namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf OracleComp OracleSpec V3 V3.Requests V3.SparseBlindGame V3.BlindCore V3.SparseSignedCache
set_option maxHeartbeats 330000
set_option maxRecDepth 7200

theorem read_other (q addr : Query) (ne : addr≠q) (d : Option Site) (s : State Site)
    (z : BitVec 256 × State Site) (ran : z∈support (readResidual q d s)) : z.2.cache addr=s.cache addr := by
  cases d <;> simp only [readResidual,mem_support_bind_iff,mem_support_pure_iff] at ran <;>
    obtain ⟨v,_,rfl⟩:=ran <;> exact QueryCache.cacheQuery_of_ne _ _ ne

theorem request_other (hi : HighTable Site) (q addr : Query) (ne : addr≠q) (s : State Site)
    (z : BitVec 256 × State Site) (ran : z∈support (request registered hi q s)) :
    z.2.cache addr=s.cache addr := by
  cases hc:s.cache q with
  | some y =>
    simp only [request,hc,mem_support_pure_iff] at ran;rw [ran]
  | none =>
    cases hf:registered q with
    | none=>exact read_other q addr ne _ s _ (by simpa only [request,hc,hf] using ran)
    | some f=>
      cases he:inspect s.seen f.inputs with
      | known=>
        simp only [request,hc,hf,he,mem_support_bind_iff,mem_support_pure_iff] at ran
        obtain ⟨_,_,rfl⟩:=ran;rfl
      | different=>exact read_other q addr ne _ s _ (by simpa only [request,hc,hf,he] using ran)
      | guess d x=>
        simp only [request,hc,hf,he,mem_support_bind_iff] at ran
        obtain ⟨_,_,rest⟩:=ran;exact read_other q addr ne _ s _ rest

def SafeCache (sk : SecretKey) (s : State Site) : Prop :=
  ∀ q y,s.cache q=some y → ¬UpperSecurity.SecretHit sk q

theorem safe_after (sk : SecretKey) (hi : HighTable Site) (q : Query) (s : State Site)
    (safe : SafeCache sk s) (noHit : ¬UpperSecurity.SecretHit sk q)
    (z : BitVec 256×State Site) (ran : z∈support (request registered hi q s)) : SafeCache sk z.2 := by
  intro addr y cached
  by_cases eq:addr=q
  · exact eq ▸ noHit
  · exact safe addr y ((request_other hi q addr eq s z ran).symm.trans cached)

theorem ordinary_step (sk : SecretKey) (lw : LowerWords) (uw : UpperWords) (normal dig : Hash)
    (st : SparseAdvance.State) (old : Histories) (s : State Site) (q : Query)
    (off : _root_.Sparse2928.tag q≠3) (noHit : ¬UpperSecurity.SecretHit sk q)
    (safe : SafeCache sk s) (matched : DigestCache s st)
    (ok : Coherent registered (jointLow lw uw) (plainResidual normal dig st) s)
    (sync : Synchronized (asPast old.1) old.2 s.seen) (bad : Bool)
    (z : (BitVec 256×State Site)×(Record Site×Bool))
    (ran : z∈support ((simulateQ (fixedMonitor (jointLow lw uw) normal)
      (request registered (jointHigh lw uw) q s)).run (s.seen,bad))) (clear : z.2.2=false) :
    let signed:=signedHash (splitHash sk normal dig) sk st
    let h:=hybrid (Frames.seed sk) lw uw signed
    z.1.1=h q ∧ z.2.1=z.1.2.seen ∧ SafeCache sk z.1.2 ∧ DigestCache z.1.2 st ∧
      Coherent registered (jointLow lw uw) (plainResidual normal dig st) z.1.2 ∧
      Synchronized (asPast old.1) old.2 z.1.2.seen := by
  intro signed h
  let res:=seedResidual (Frames.seed sk) lw uw signed
  let g:=jointLow lw uw
  have cmp (p : Query) (miss : ¬UpperSecurity.SecretHit sk p) : @Eq (BitVec 256) (res p) (plainResidual normal dig st p) :=
    secret_free sk lw uw normal dig st p miss
  have qeq : @Eq (BitVec 256) (normal q) (res q):=by
    rw [cmp q noHit,plainResidual,if_neg off]
  have real := request_cell g (jointHigh lw uw) normal res q qeq s bad
  rw [real] at ran
  have ro : Coherent registered g res s :=
    replace_residual g _ _ s ok (fun p y atp=>(cmp p (safe p y atp)).symm)
  obtain ⟨_,ans,record,valid,_⟩:=request_agrees registered g (jointHigh lw uw) res q s bad ro z ran clear
  have support:=fixed_supported g res _ _ z ran
  have safe':=safe_after sk _ q s safe noHit z.1 support
  have value : z.1.1=h q:=by
    change z.1.1=(hybrid (Frames.seed sk) lw uw signed) q
    rw [as_reference]
    exact ans
  refine ⟨value,record,safe',?_,replace_residual g _ _ _ valid (fun p y atp=>cmp p (safe' p y atp)),?_⟩
  · intro p y tag atp
    have diff : p≠q:=by rintro rfl;exact off tag
    exact matched p y tag ((request_other _ q p diff s z.1 support).symm.trans atp)
  · exact request_synchronized _ q s _ _ sync z.1 support

end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.ordinary_step
