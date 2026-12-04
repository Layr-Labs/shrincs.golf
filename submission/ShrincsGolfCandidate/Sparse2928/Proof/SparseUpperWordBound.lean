import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperWordRisk

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SecCodec V3.SparseBlindGame PublicSign PublicVerify
open V3.SecFinish (queryTrace)
open _root_.Sparse2928.Digits
set_option maxHeartbeats 800000
set_option maxRecDepth 8500

theorem node_word_ext (a b : BitVec 129)
    (lo : a.extractLsb' 0 64=b.extractLsb' 0 64) (hi : a.extractLsb' 64 64=b.extractLsb' 64 64)
    (top : a.extractLsb' 128 1=b.extractLsb' 128 1) : a=b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  by_cases lower:i<64
  · simpa only [BitVec.getLsbD_extractLsb',lower,decide_true,Bool.true_and,Nat.zero_add] using
      congrArg (fun x : Word=>x.getLsbD i) lo
  · by_cases upper:i<128
    · have lt:i-64<64:=by omega
      have add:64+(i-64)=i:=by omega
      simpa only [BitVec.getLsbD_extractLsb',lt,decide_true,Bool.true_and,add] using
        congrArg (fun x : Word=>x.getLsbD (i-64)) hi
    · have last:i=128:=by omega
      subst i
      simpa only [BitVec.getLsbD_extractLsb',Nat.add_zero,show (0:Nat)<1 by decide,decide_true,Bool.true_and] using
        congrArg (fun x : BitVec 1=>x.getLsbD 0) top

theorem ctr_root_injective (l : Fin 4) (t : Word) (i c k : Nat) (x y : BitVec 129)
    (bc : c<2^24) (bk : k<2^24) (eq : _root_.Sparse2928.wordQ l i c t x=_root_.Sparse2928.wordQ l i k t y) :
    c=k ∧ x=y := by
  have est:=congrArg (fun q=>(word0Of q).toNat) eq
  simp only [_root_.Sparse2928.wordQ,word0Of_qBlock1,_root_.Sparse2928.wHeader_toNat,Nat.mod_eq_of_lt bc,Nat.mod_eq_of_lt bk] at est
  have chr:c=k:=by omega
  have words:=V3.SecCodec.qBlock1_words (by simpa only [_root_.Sparse2928.wordQ] using eq)
  refine ⟨chr,node_word_ext x y words.2.2.1 words.2.2.2.1 ?_⟩
  apply BitVec.eq_of_toNat_eq;omega

theorem counter_small (p : Wire.Decoded) (l : Fin 4) : counter p l<2^24 := by
  have h : counter p l < _root_.Sparse2928.trialCount (some l) := by
    fin_cases l
    · exact p.ht0.isLt
    · exact p.ht1.isLt
    · exact p.ht2.isLt
    · exact p.ht3.isLt
  exact lt_of_lt_of_le h ((show ∀ l : Fin 4,_root_.Sparse2928.trialCount (some l)≤2^24 by decide) l)

noncomputable def activeWord (p : Wire.Decoded) (l : Fin 4) (ix : Nat) (cur : Node129) : Query :=
  _root_.Sparse2928.wordQ l (ix%2^htH l) (counter p l) (BitVec.ofNat 64 (ix/2^htH l)) (flatten cur)

def DigestCollision (h : Hash) (sk : SecretKey) (l : Fin 4) (t : Word) (i : Nat) (q : Query) : Prop :=
  ∃ real,signedQuery h sk l t i=some real ∧ real≠q ∧ loNode (h q)=loNode (h real)

theorem signed_query_same (h : Hash) (sk : SecretKey) (l : Fin 4) (t : Word) (i c : Nat) (root : BitVec 129)
    (bound : c<2^24) (same : signedQuery h sk l t i=some (_root_.Sparse2928.wordQ l i c t root)) :
    root=signedRoot h sk l t i ∧
    V3.Spec.findCtrAux (fun j=>(readDigits l (h (canonicalWire h sk l t i j))).isSome)
      (_root_.Sparse2928.trialCount (some l)) 0=some c := by
  obtain ⟨k,found,frame⟩:=Option.map_eq_some_iff.mp same
  have right: k<_root_.Sparse2928.trialCount (some l):=by simpa only [Nat.zero_add] using (V3.Extraction.findCtrAux_some _ _ _ _ found).2.1
  obtain ⟨kEq,rootEq⟩:=ctr_root_injective l t i k c _ root
    (right.trans_le ((show ∀ l : Fin 4,_root_.Sparse2928.trialCount (some l)≤2^24 by decide) l)) bound frame
  exact ⟨rootEq.symm,kEq ▸ found⟩

/-- At an authenticated layer output, the actual verifier used the canonical
    child root and its first honest counter, or its ODIG query hit the registered
    digest at a different input. 'signed_word_price' prices the latter event. -/
theorem row_reconstruct (h : Hash) (g : V3.BlindCore.Table Site) (hist : List Issued) (calls : List Query)
    (guarded : Guarded h g hist calls) (sk : SecretKey) (recorded : Recorded (signedTable h sk) hist)
    (p : Wire.Decoded) (l : Fin 4) (ix : Nat) (cur result : Node129)
    (reaches : run h (upper p l ix cur)=some result)
    (every : ∀ q∈queryTrace h (upper p l ix cur),q∈calls)
    (root : MatchesLow g (nodePos l (BitVec.ofNat 64 (ix/2^htH l)) 0 (htH l)) result) :
    let t:=BitVec.ofNat 64 (ix/2^htH l)
    let i:=ix%2^htH l
    (flatten cur=signedRoot h sk l t i ∧ signedQuery h sk l t i=some (activeWord p l ix cur)) ∨
      DigestCollision h sk l t i (activeWord p l ix cur) := by
  let t:=BitVec.ofNat 64 (ix/2^htH l)
  let i:=ix%2^htH l
  let q:=activeWord p l ix cur
  obtain ⟨raw,issued,lo,hi⟩:=actual_covered_word h g hist calls guarded _ recorded p l ix cur result reaches every root
  rw [signedTable_eq] at issued
  obtain ⟨real,first,out⟩:=Option.map_eq_some_iff.mp issued
  by_cases same:real=q
  · subst real;exact Or.inl ⟨(signed_query_same h sk l t i (counter p l) (flatten cur) (counter_small p l) first).1,first⟩
  · right
    refine ⟨real,first,same,?_⟩
    subst raw
    exact Prod.ext lo hi

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.row_reconstruct
