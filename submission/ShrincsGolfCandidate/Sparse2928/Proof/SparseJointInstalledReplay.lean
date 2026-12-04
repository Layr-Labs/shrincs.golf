import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointOrigin
namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.SparseAdvance PublicSign PublicVerify UpperSecurity
open _root_.Sparse2928.Digits
variable {I : Type}
set_option maxHeartbeats 260000
set_option maxRecDepth 8200

/-- A successful verified canonical challenge ensures the signing search for that
layer returns, provided its actual signing prefix has reached the layer. -/
private theorem next_issue (h:Hash) (sk:SecretKey) (t:SampleTape.Fields) (l:Fin 4)
    (a:Acc) (reached:signedPrefix h sk t l.val (by omega)=some a)
    (q:Query) (canonical:signedQuery h sk l (rowTree t.1 l) (rowLeaf t.1 l)=some q):
    ∃ b,run h (upperSign sk t.1 l a)=some b:=by
  let wire:=signQuery t.1 l a
  have eq:wire=canonicalWire h sk l (rowTree t.1 l) (rowLeaf t.1 l):=by
    have root:flatten a.current=signedRoot h sk l (rowTree t.1 l) (rowLeaf t.1 l):=by
      unfold signedRoot;rw [show rowIndex l (rowTree t.1 l) (rowLeaf t.1 l)=_ from actual_index l t.1]
      exact before_root h sk t l a reached
    unfold wire signQuery canonicalWire;rw [root]
  change (V3.Spec.findCtrAux _ _ _).map _=some q at canonical
  rw [←eq] at canonical
  have choice:=search_ctr h wire (readDigits l) (_root_.Sparse2928.trialCount (some l)) 0
  cases f:run h (search wire (readDigits l) (_root_.Sparse2928.trialCount (some l)) 0) with
  | none=>
    rw [f] at choice
    rw [←choice] at canonical;cases canonical
  | some pair=>
    obtain ⟨c,d⟩:=pair
    refine ⟨assembled h sk t.1 l a c d,?_⟩
    simp only [run,upperSign,evalWithAnswerFn_bind]
    change evalWithAnswerFn h (search (fun c=>_root_.Sparse2928.wordQ l
      (t.1.val/2^(_root_.Sparse2928.layerShift l)%2^htH l) c
      (BitVec.ofNat 64 (t.1.val/2^(_root_.Sparse2928.layerShift l)/2^htH l)) (flatten a.current))
      (readDigits l) (_root_.Sparse2928.trialCount (some l)) 0)=_ at f
    rw [f];simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure];rfl

theorem rows_return (h:Hash) (sk:SecretKey) (t:SampleTape.Fields) (p:Wire.Decoded)
    (rows:ActualRows h sk t p) : ∃a,signedPrefix h sk t 4 (by decide)=some a:=by
  have loop (n:Nat) (hn:n≤4):∃a,signedPrefix h sk t n hn=some a:=by
    induction n with
    | zero=>exact ⟨_,rfl⟩
    | succ n ih=>
      let l:Fin 4:=⟨n,hn⟩
      obtain ⟨a,earlier⟩:=ih (by omega)
      obtain ⟨prev,_,issued,_⟩:=rows l (by omega)
      obtain ⟨next,ok⟩:=next_issue h sk t l a earlier _ issued
      refine ⟨next,?_⟩
      simp only [signedPrefix,visited_succ,List.foldlM_append,run,evalWithAnswerFn_bind,
        List.foldlM_cons,List.foldlM_nil,evalWithAnswerFn_pure]
      change run h (step sk t.1 (signedPrefix h sk t n _) l)=some next
      rw [earlier];exact ok
  exact loop 4 (by decide)

private theorem first_active (row:Row) (i:Counter) (t:SampleTape.Fields) (during:Active row i)
    (yes:SampleTape.decode (row.2 i)=some t):rowResult row=some (i.val,t):=by
  let test:=fun n=>(SampleTape.decode (row.2 (Fin.ofNat _ n))).isSome
  have idx:Fin.ofNat (2^25) i.val=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have ok:test i.val=true:=by simp only [test,idx,yes,Option.isSome_some]
  cases halt:stop row with
  | none=>
    have failed:=V3.Extraction.findCtrAux_none test (2^25) 0 halt i.val (Nat.zero_le _) i.isLt
    rw [ok] at failed;cases failed
  | some j=>
    have within:=during j halt
    have equal:i.val=j:=by
      by_contra ne
      have early:=(V3.Extraction.findCtrAux_some test (2^25) 0 j halt).2.2.2 i.val (Nat.zero_le _) (by omega)
      rw [ok] at early;contradiction
    rw [←equal] at halt
    simp only [rowResult,halt,Option.bind_some,idx,yes,Option.map_some]

/-- Conditional log completeness suffices even if some installed signing requests
really fail. A previously installed active prefix matched by an accepting verifier
has a successful forest search and all four real upper searches return. -/
theorem prior_or_fresh_logged (l:LowerWords) (u:UpperWords) (base:Hash) (sk:SecretKey)
    (st:V3.SparseAdvance.State) (coh:V3.SparseAdvance.Coherent st)
    (h:Hash) (hh:h=hybrid (Frames.seed sk) l u (V3.SparseSignedCache.signedHash base sk st))
    (log:List (Message × Wire.Signature)) (hist:List SampleTape.Fields)
    (issued:∀ m row,st.signed m=some row→∀ s,run h (sign sk m)=some s→(m,s)∈log)
    (m:Message) (s:Wire.Signature) (p:Wire.Decoded) (parsed:Wire.decodeNodes s=some p)
    (facts:∃t,SampleTape.decode (h (msgQuery m p))=some t ∧
      ActualRows h sk t p ∧ ActualLower h sk t p ∧ SampleTape.registeredRoute (asPast hist) t):
    (m,s)∈log ∨ (¬InstalledPrefix st (msgQuery m p) ∧ SampleTape.listed hist (h (msgQuery m p))):=by
  classical
  by_cases prior:InstalledPrefix st (msgQuery m p)
  · left
    obtain ⟨old,r,entry,i,inside,addr⟩:=prior
    obtain ⟨t,actual,rows,lower,registered⟩:=facts
    have recorded:h (digestQuery old r i)=r.2 i:=by
      rw [hh]
      have domain:_root_.Sparse2928.tag (digestQuery old r i)=3:=_root_.Sparse2928.digest_domain ..
      exact (hybrid_off _ _ _ _ _ (by omega) (by omega)).trans
        (V3.SparseSignedCache.signedHash_row base sk st coh old r entry i inside)
    have ft:=first_active r i t inside (by rw [←recorded,addr];exact actual)
    obtain ⟨sal,choice⟩:=hybrid_row l u base sk st coh old r entry
    rw [←hh] at sal choice
    obtain ⟨a,done⟩:=rows_return h sk t p rows
    let sig:=Wire.encodeNodes (decoded (salt h sk old) i.val a)
    have signed:run h (sign sk old)=some sig:=by
      rw [sign_from_search,choice,ft]
      simp only [signedBody]
      unfold signedPrefix at done
      rw [visited_four] at done
      rw [done];rfl
    obtain ⟨p',t',dp,nonce,hit,_⟩:=returned_signature h sk old sig signed
    have oldSelect:selected h sk old=some (p'.forest.toNat,t'):=by unfold selected;rw [←nonce];exact hit
    have ctr:i.val=p'.forest.toNat:=congrArg Prod.fst (Option.some.inj ((choice.trans ft).symm.trans oldSelect))
    have digest:msgQuery m p=_root_.Sparse2928.digestQ i.val p'.nonce old:=by
      rw [←addr,nonce,sal];unfold digestQuery wireDigest;rw [pack_loNode]
    obtain ⟨rfl,rfl⟩:=replay_from_facts h sk m old s sig p p' parsed dp t i.val ctr.le digest signed actual rows lower
    exact issued _ r entry _ signed
  · right
    obtain ⟨t,seen,_,_,registered⟩:=facts
    exact ⟨prior,charged_where hist t _ seen registered⟩

theorem terminal_logged_conditional (l : LowerWords) (u : UpperWords) (base : Hash) (sk : SecretKey)
    (st : V3.SparseAdvance.State) (coh : V3.SparseAdvance.Coherent st)
    (h : Hash) (hh : h=hybrid (Frames.seed sk) l u (V3.SparseSignedCache.signedHash base sk st))
    (log : List (Message × Wire.Signature)) (hist : List SampleTape.Fields) (tape : List Row)
    (old : hist⊆SampleTape.signingHistory tape)
    (issued : ∀ m row,st.signed m=some row→∀ s,run h (PublicSign.sign sk m)=some s→(m,s)∈log)
    (m : Message) (s : Wire.Signature) (p : Wire.Decoded) (parsed : Wire.decodeNodes s=some p)
    (facts : ∃t,SampleTape.decode (h (UpperSecurity.msgQuery m p))=some t ∧
      ActualRows h sk t p ∧ ActualLower h sk t p ∧ SampleTape.registeredRoute (asPast hist) t)
    (tag : _root_.Sparse2928.tag (UpperSecurity.msgQuery m p)=3)
    (cache : st.cache (UpperSecurity.msgQuery m p)=some (h (UpperSecurity.msgQuery m p)))
    (cert : CertifiedDigestCache (SampleTape.signingHistory tape) st) : (m,s)∈log := by
  rcases prior_or_fresh_logged l u base sk st coh h hh log hist issued m s p parsed facts with logged|⟨fresh,listed⟩
  · exact logged
  · exact (fresh_impossible _ st cert _ _ tag cache fresh (SampleTape.list_mono old _ listed)).elim

end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.rows_return
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.prior_or_fresh_logged

#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.terminal_logged_conditional
