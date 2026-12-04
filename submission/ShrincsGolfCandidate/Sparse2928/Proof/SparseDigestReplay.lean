import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperHonestWire

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SecCodec PublicVerify PublicSign
set_option maxHeartbeats 300000
set_option maxRecDepth 6000

theorem digest_frame_inj {c c' : Nat} {r r' : BitVec 128} {m m' : Message}
    (bc : c<2^25) (bc' : c'<2^25)
    (eq : _root_.Sparse2928.digestQ c r m=_root_.Sparse2928.digestQ c' r' m') :
    c=c' ∧ r=r' ∧ m=m' := by
  have head:=congrArg (fun q=>(word0Of q).toNat) eq
  simp only [_root_.Sparse2928.digest_hdr,Nat.mod_eq_of_lt bc,Nat.mod_eq_of_lt bc'] at head
  have nonce:=congrArg (fun q=>payloadPair q 1) eq
  simp only [digest_payload] at nonce
  have words:=qBlock1_words (by simpa only [_root_.Sparse2928.digestQ] using eq)
  exact ⟨by omega,nonce,message_eq_of_words words.2.2.2.1 words.2.2.2.2.1
    words.2.2.2.2.2.1 words.2.2.2.2.2.2.1⟩

/-- For any successful search, no earlier counter can admit an opening. -/
theorem earlier_search {α : Type} (h : Hash) (q : Nat→Query) (read : BitVec 256→Option α)
    (fuel c j : Nat) (v : α) (endAt : run h (search q read fuel 0)=some (c,v))
    (early : j<c) : read (h (q j))=none := by
  have first:=search_ctr h q read fuel 0
  rw [endAt] at first
  have miss:=(V3.Extraction.findCtrAux_some _ fuel 0 c first.symm).2.2.2 j (Nat.zero_le j) early
  cases result:read (h (q j)) with
  | none=>rfl
  | some w=>simp only [result,Option.isSome_some] at miss;contradiction

/-- An accepting MDIG frame from a signer's search prefix is exactly its
    successful frame, with the same message, nonce, route and counter. -/
theorem prior_prefix_copy (h : Hash) (m m' : Message) (p p' : Wire.Decoded)
    (t t' : SampleTape.Fields) (i : Nat) (within : i≤p'.forest.toNat)
    (searchHit : run h (search (fun k=>_root_.Sparse2928.digestQ k p'.nonce m')
      SampleTape.decode (_root_.Sparse2928.trialCount none) 0)=some (p'.forest.toNat,t'))
    (seen : msgQuery m p=_root_.Sparse2928.digestQ i p'.nonce m')
    (ok : SampleTape.decode (h (msgQuery m p))=some t) :
    m=m' ∧ p.nonce=p'.nonce ∧ p.forest=p'.forest ∧ t=t' := by
  have bounds : i<2^25:=lt_of_le_of_lt within p'.forest.isLt
  obtain ⟨count,nonce,message⟩:=digest_frame_inj p.forest.isLt bounds seen
  let q:=fun k=>_root_.Sparse2928.digestQ k p'.nonce m'
  have at_i : SampleTape.decode (h (q i))=some t:=by dsimp only [q];rw [←seen];exact ok
  have last : i=p'.forest.toNat:=by
    by_contra dif
    have miss:=earlier_search h q SampleTape.decode _ _ i t' searchHit (by omega)
    rw [at_i] at miss;contradiction
  have actual:= (found h q SampleTape.decode _ 0 _ t' searchHit).2.2
  rw [last] at at_i
  exact ⟨message,nonce,BitVec.eq_of_toNat_eq (count.trans last),Option.some.inj (at_i.symm.trans actual)⟩

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.prior_prefix_copy
