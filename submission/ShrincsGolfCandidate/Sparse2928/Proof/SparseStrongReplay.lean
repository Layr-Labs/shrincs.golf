import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerEquality
import ShrincsGolfCandidate.Sparse2928.Proof.SparseDigestReplay
import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperStrong

namespace ShrincsGolfCandidate.Sparse2928
open ShrincsGolf OracleComp V3.Requests PublicVerify PublicSign
open V3.SecFinish (queryTrace)
set_option maxHeartbeats 20000
set_option maxRecDepth 8300

def ActualLower (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) (p : Wire.Decoded) : Prop :=
  ∀ j : Fin 180,j.val<60 → p.nodes j=(run h (forestSign sk t)).2.getD j.val zero

def ActualRows (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) (p : Wire.Decoded) : Prop :=
  UpperSecurity.CanonicalRows h sk p t (run h (forest t p)) 4

def SearchEnded (h : Hash) (m : Message) (p : Wire.Decoded) (t : SampleTape.Fields) : Prop :=
  run h (search (fun k=>_root_.Sparse2928.digestQ k p.nonce m)
    SampleTape.decode (_root_.Sparse2928.trialCount none) 0)=some (p.forest.toNat,t)

private theorem old_facts (h : Hash) (sk : SecretKey) (m : Message) (s : Wire.Signature) (p : Wire.Decoded)
    (decode : Wire.decodeNodes s=some p) (old : run h (sign sk m)=some s) :
    ∃ t,SearchEnded h m p t ∧ ActualRows h sk t p ∧ ActualLower h sk t p := by
  obtain ⟨p0,t,found,_,search,rows,lower⟩:=UpperSecurity.returned_signature h sk m s old
  have eq : p0=p:=Option.some.inj (found.symm.trans decode)
  exact eq ▸ (show ∃t,SearchEnded h m p0 t ∧ ActualRows h sk t p0 ∧ ActualLower h sk t p0
    from ⟨t,search,rows,lower⟩)

private theorem same_lower (h : Hash) (sk : SecretKey) (p p' : Wire.Decoded) (t : SampleTape.Fields)
    (a : ActualLower h sk t p) (b : ActualLower h sk t p') :
    ∀ j : Fin 180,j.val<60 → p.nodes j=p'.nodes j := fun j hj=>(a j hj).trans (b j hj).symm

private theorem same_bytes (h : Hash) (sk : SecretKey) (s s' : Wire.Signature)
    (p p' : Wire.Decoded) (t : SampleTape.Fields) (dp : Wire.decodeNodes s=some p)
    (dp' : Wire.decodeNodes s'=some p') (a : ActualRows h sk t p) (b : ActualRows h sk t p')
    (lo : ActualLower h sk t p) (lo' : ActualLower h sk t p')
    (nonce : p.nonce=p'.nonce) (retry : p.forest=p'.forest) : s=s' :=
  UpperSecurity.submitted_wire_unique h sk s s' p p' dp dp' t t _ _ a b rfl
    nonce retry (same_lower h sk p p' t lo lo')

theorem replay_from_facts (h : Hash) (sk : SecretKey) (m m' : Message)
    (s s' : Wire.Signature) (p p' : Wire.Decoded) (dp : Wire.decodeNodes s=some p)
    (dp' : Wire.decodeNodes s'=some p') (t : SampleTape.Fields) (i : Nat) (within : i≤p'.forest.toNat)
    (seen : UpperSecurity.msgQuery m p=_root_.Sparse2928.digestQ i p'.nonce m')
    (old : run h (sign sk m')=some s') (ok : SampleTape.decode (h (UpperSecurity.msgQuery m p))=some t)
    (rows : ActualRows h sk t p) (lo : ActualLower h sk t p) : m=m' ∧ s=s' := by
  obtain ⟨t',search,rows',lo'⟩:=old_facts h sk m' s' p' dp' old
  obtain ⟨message,nonce,retry,route⟩:=UpperSecurity.prior_prefix_copy h m m' p p' t t' i within search seen ok
  exact ⟨message,same_bytes h sk s s' p p' t dp dp' rows (route ▸ rows') lo (route ▸ lo') nonce retry⟩

private noncomputable def dispatch (m : Message) (pk : PublicKey) : Option Wire.Decoded → M (Option Unit)
  | none => pure none
  | some p => verifyDecoded m pk p

private theorem parse_dispatch (m : Message) (pk : PublicKey) (s : Wire.Signature) :
    verify m pk s=dispatch m pk (Wire.decodeNodes s) := rfl

private theorem verify_value (h : Hash) (m : Message) (pk : PublicKey) (x : Option Wire.Decoded)
    (p : Wire.Decoded) (d : x=some p) :
    run h (dispatch m pk x)=run h (verifyDecoded m pk p) := by cases d;rfl

private theorem verifier_parsed (h : Hash) (m : Message) (pk : PublicKey) (s : Wire.Signature) (p : Wire.Decoded)
    (dp : Wire.decodeNodes s=some p) : run h (verify m pk s)=run h (verifyDecoded m pk p) :=
  (congrArg (run h) (parse_dispatch m pk s)).trans (verify_value h m pk (Wire.decodeNodes s) p dp)

private theorem sound_facts (h : Hash) (sk : SecretKey) (m : Message) (p : Wire.Decoded) (calls : List Query)
    (upper : ∃ t,SampleTape.decode (h (UpperSecurity.msgQuery m p))=some t ∧
      run h (forest t p)=(run h (forestSign sk t)).1 ∧ ActualRows h sk t p ∧
      ∀ q∈queryTrace h (forest t p),q∈calls)
    (low : ∀ t,SampleTape.decode (h (UpperSecurity.msgQuery m p))=some t →
      ∃ scope,LowerSecurity.Guarded h p.nodes (LowerSecurity.genuine h sk t p).nodes scope calls (LowerSecurity.forestTree t)) :
    ∃ t,SampleTape.decode (h (UpperSecurity.msgQuery m p))=some t ∧ ActualRows h sk t p ∧ ActualLower h sk t p := by
  obtain ⟨t,ok,root,rows,inside⟩:=upper
  obtain ⟨scope,clear⟩:=low t ok
  exact ⟨t,ok,rows,LowerSecurity.clear_lower_bytes h sk t p scope calls root inside clear⟩

/-- When an accepting wire reuses any raw digest from a previously returned
    signature's counter search, clearing its public hash sites forces exactly
    the previous message and the full byte string. -/
theorem prior_signature_replay (w : V3.SecPlanting.Words UpperSecurity.Site) (base : Hash) (sk : SecretKey)
    (hist : List UpperSecurity.Issued) (h : Hash) (hh : h=UpperSecurity.plantRef (Frames.seed sk) w base)
    (m m' : Message) (s s' : Wire.Signature) (p p' : Wire.Decoded)
    (dp : Wire.decodeNodes s=some p) (dp' : Wire.decodeNodes s'=some p')
    (old : run h (sign sk m')=some s') (i : Nat) (within : i≤p'.forest.toNat)
    (seen : UpperSecurity.msgQuery m p=_root_.Sparse2928.digestQ i p'.nonce m')
    (up : UpperSecurity.Guarded h (UpperSecurity.lowTable w) hist
      (queryTrace h (verifyDecoded m (run h (PublicKeygen.keygen sk)) p)))
    (recorded : UpperSecurity.Recorded (UpperSecurity.signedTable h sk) hist)
    (word : ∀q∈queryTrace h (verifyDecoded m (run h (PublicKeygen.keygen sk)) p),¬UpperSecurity.WordThreat h sk q)
    (low : ∀t,SampleTape.decode (h (UpperSecurity.msgQuery m p))=some t →
      ∃ scope,LowerSecurity.Guarded h p.nodes (LowerSecurity.genuine h sk t p).nodes scope
        (queryTrace h (verifyDecoded m (run h (PublicKeygen.keygen sk)) p)) (LowerSecurity.forestTree t))
    (accepted : run h (verify m (run h (PublicKeygen.keygen sk)) s)=some ()) :
    m=m' ∧ s=s' := by
  have yes:=(verifier_parsed h m _ s p dp).symm.trans accepted
  have upper:=UpperSecurity.accepted_forest w base sk hist m p h hh up recorded word yes
  obtain ⟨t,ok,rows,authentic⟩:=sound_facts h sk m p _ upper low
  exact replay_from_facts h sk m m' s s' p p' dp dp' t i within seen old ok rows authentic

end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.prior_signature_replay
