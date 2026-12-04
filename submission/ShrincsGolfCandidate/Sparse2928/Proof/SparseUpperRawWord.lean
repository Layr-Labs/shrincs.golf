import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperAccepted

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3.Requests V3.SparseBlindGame V3.SecCodec PublicVerify PublicSign
open _root_.Sparse2928.Digits
open scoped ENNReal
set_option maxHeartbeats 850000
set_option maxRecDepth 8300

theorem word_address (l l' : Fin 4) (t t' : Word) (i i' c c' : Nat) (x x' : BitVec 129)
    (si : i<4096) (si' : i'<4096)
    (eq : _root_.Sparse2928.wordQ l i c t x=_root_.Sparse2928.wordQ l' i' c' t' x') :
    l=l' ∧ t=t' ∧ i=i' := by
  have words:=V3.SecCodec.qBlock1_words (by simpa only [_root_.Sparse2928.wordQ] using eq)
  have hdr:=congrArg (fun q=>(word0Of q).toNat) eq
  have sl:=l.isLt;have sl':=l'.isLt
  simp only [_root_.Sparse2928.wordQ,word0Of_qBlock1,_root_.Sparse2928.wHeader_toNat,
    Nat.mod_eq_of_lt si,Nat.mod_eq_of_lt si',Nat.mod_eq_of_lt (by omega : l.val<16),
    Nat.mod_eq_of_lt (by omega : l'.val<16)] at hdr
  exact ⟨Fin.ext (by omega),words.2.1,by omega⟩

theorem word_threat_price (h : Hash) (sk : SecretKey) (q : Query) :
    Pr[fun y : BitVec 256=>WordThreat (Function.update h q y) sk q | ($ᵗ BitVec 256)] ≤
      if _root_.Sparse2928.tag q=4 then V3.BlindCore.risk else 0 := by
  classical
  by_cases shaped : ∃ (l : Fin 4) (t : Word) (i c : Nat) (x : BitVec 129),i<4096 ∧
      c<2^24 ∧ _root_.Sparse2928.wordQ l i c t x=q
  · obtain ⟨l,t,i,c,x,small,bc,rfl⟩:=shaped
    let q:=_root_.Sparse2928.wordQ l i c t x
    have domain:=_root_.Sparse2928.word_domain l i c t x
    rw [if_pos domain.1]
    apply (probEvent_mono (fun y _ threat=>?_)).trans (signed_word_price h sk l t i q domain)
    obtain ⟨l',t',i',c',x',small',_,shape,real,first,other,collision⟩:=threat
    obtain ⟨rfl,rfl,rfl⟩:=word_address l' l t' t i' i c' c x' x small' small shape
    refine ⟨real,first,other,?_⟩
    simpa only [Function.update_self] using collision
  · refine (le_of_eq (probEvent_eq_zero_iff.mpr (fun y _ threat=>?_))).trans zero_le
    obtain ⟨l,t,i,c,x,small,bc,shape,_⟩:=threat
    exact shaped ⟨l,t,i,c,x,small,bc,shape⟩

theorem tag_fields (q : Query) : _root_.Sparse2928.tag q=(extractHeader q).tag := by
  simp only [_root_.Sparse2928.tag,extractHeader,parseHeader,BitVec.extractLsb'_toNat,Nat.shiftRight_zero]
  omega

theorem Gate.actual_zero_tag (a : Gate) : _root_.Sparse2928.tag a.query=0 := by
  rw [tag_fields]
  cases a with
  | step l t i j k x=>exact congrArg Fields.tag (fields_step 0 l i j k t x (by decide) (by omega) i.isLt j.isLt k.isLt)
  | leaf l t i x=>exact congrArg Fields.tag (fields_leaf l i t x (by omega) i.isLt)
  | branch l t p h _ a b=>exact congrArg Fields.tag (fields_pair 2 l p h t (Frames.asWide a) (Frames.asWide b)
      (by decide) (by omega) (by omega) h.isLt)

theorem physical_request_risk (g : V3.BlindCore.Table Site) (hi : HighTable Site)
    (q : Query) (s : State Site) (hist : List Issued) (sync : Synchronized s.seen hist)
    (out : (BitVec 256×State Site)×Nat)
    (run : out∈support (V3.BlindCore.billed g (request registered hi q s))) :
    V3.BlindCore.invoice out ≤ if _root_.Sparse2928.tag q=0 then V3.BlindCore.risk+V3.BlindCore.unitRisk else 0 := by
  by_cases active:_root_.Sparse2928.tag q=0
  · rw [if_pos active]
    have h:=public_request_risk g hi q s hist sync out run
    rw [legacy_tag,←tag_fields,active] at h
    exact h
  · rw [if_neg active]
    have no : registered q=none := by
      apply Option.eq_none_iff_forall_not_mem.mpr
      intro f hf
      obtain ⟨gate,rfl,_,_⟩:=registered_spec q f hf
      exact active gate.actual_zero_tag
    have bill:=request_bill registered g hi q s out (fun f hf=>False.elim (by rw [no] at hf;cases hf)) run
    simp only [no,Option.isSome_none,Bool.false_eq_true,if_false,Nat.le_zero] at bill
    rw [V3.BlindCore.invoice,bill,Nat.cast_zero,zero_mul]

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.word_threat_price
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.physical_request_risk
