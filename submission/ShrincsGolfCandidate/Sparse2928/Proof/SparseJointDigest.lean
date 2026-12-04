import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointDomains
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignedCache
namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.SparseSignedCache PublicSign PublicVerify
set_option maxHeartbeats 310000
set_option maxRecDepth 7200

noncomputable def rowResult (row : V3.SparseAdvance.Row) : Option (Nat × SampleTape.Fields) :=
  (V3.SparseAdvance.stop row).bind (fun c=>(SampleTape.decode (row.2 (Fin.ofNat _ c))).map (fun t=>(c,t)))

noncomputable def selected (h : Hash) (sk : SecretKey) (m : Message) : Option (Nat × SampleTape.Fields) :=
  run h (search (fun i=>_root_.Sparse2928.digestQ i (UpperSecurity.salt h sk m) m)
    SampleTape.decode (_root_.Sparse2928.trialCount none) 0)

theorem hybrid_row (l : LowerWords) (u : UpperWords) (base : Hash) (sk : SecretKey)
    (st : V3.SparseAdvance.State) (coh : V3.SparseAdvance.Coherent st) (m : Message)
    (row : V3.SparseAdvance.Row) (entry : st.signed m=some row) :
    let h:=hybrid (Frames.seed sk) l u (signedHash base sk st)
    UpperSecurity.salt h sk m=row.1.extractLsb' 0 128 ∧ selected h sk m=rowResult row := by
  intro h
  let r:=signedHash base sk st
  have prf:=signedHash_prf base sk st m row entry
  have domain:=private_tag sk m
  have ordinary:=hybrid_off (Frames.seed sk) l u r (privateSalt sk m) (by omega) (by omega)
  have nonce : UpperSecurity.salt h sk m=UpperSecurity.salt r sk m:=
    congrArg (fun y : BitVec 256=>y.extractLsb' 0 128) ordinary
  refine ⟨nonce.trans (congrArg (fun y : BitVec 256=>y.extractLsb' 0 128) prf),?_⟩
  unfold selected;rw [nonce]
  let q:=fun i=>_root_.Sparse2928.digestQ i (UpperSecurity.salt r sk m) m
  have same (i : Nat) : @Eq (BitVec 256) (h (q i)) (r (q i)) := by
    have dom:_root_.Sparse2928.tag (q i)=3:=_root_.Sparse2928.digest_domain ..
    exact hybrid_off _ _ _ _ _ (by omega) (by omega)
  exact (UpperSecurity.grinding_same h r q SampleTape.decode same _ 0).trans
    (search_row base sk st coh m row entry)

noncomputable def signedBody (h : Hash) (sk : SecretKey) (r : BitVec 128) :
    Option (Nat × SampleTape.Fields) → Option Wire.Signature
  | none=>none
  | some (c,t)=>
    let forest:=run h (forestSign sk t)
    let a:=run h ((List.finRange 4).foldlM (step sk t.1) (some ⟨forest.1,forest.2,fun _=>0⟩))
    a.map (fun acc=>Wire.encodeNodes (decoded r c acc))

theorem sign_from_search (h : Hash) (sk : SecretKey) (m : Message) :
    run h (sign sk m)=signedBody h sk (UpperSecurity.salt h sk m) (selected h sk m) := by
  simp only [run,sign,signDecoded,evalWithAnswerFn_map,evalWithAnswerFn_bind,eval_queryH]
  cases found:selected h sk m with
  | none=>
    unfold selected UpperSecurity.salt run at found
    rw [found];rfl
  | some hit=>
    obtain ⟨c,t⟩:=hit
    unfold selected UpperSecurity.salt run at found
    rw [found]
    simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure,signedBody,Option.map_map];rfl

end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.hybrid_row
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.sign_from_search
