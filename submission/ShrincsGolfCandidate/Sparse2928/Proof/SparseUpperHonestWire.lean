import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperSignedRows
import ShrincsGolfCandidate.Sparse2928.Proof.SparsePrivateRisk

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.SecCodec PublicVerify PublicSign
open _root_.Sparse2928.Digits
set_option maxHeartbeats 800000
set_option maxRecDepth 8500

noncomputable def salt (h : Hash) (sk : SecretKey) (m : Message) :=
  _root_.Sparse2928.nonceOf (h (_root_.Sparse2928.saltQ (sk.extractLsb' 0 128) m))

theorem authentic_sign_data (h : Hash) (sk : SecretKey) (m : Message) (p : Wire.Decoded)
    (out : run h (signDecoded sk m)=some p) :
    ∃ (c : Nat) (t : SampleTape.Fields) (a : Acc),
      run h (search (fun i=>_root_.Sparse2928.digestQ i (salt h sk m) m) SampleTape.decode (_root_.Sparse2928.trialCount none) 0)=some (c,t) ∧
      signedPrefix h sk t 4 (by decide)=some a ∧ p=decoded (salt h sk m) c a := by
  let r:=salt h sk m
  let q:=fun i=>_root_.Sparse2928.digestQ i r m
  let trial:=run h (search q SampleTape.decode (_root_.Sparse2928.trialCount none) 0)
  simp only [run,signDecoded,evalWithAnswerFn_bind,eval_queryH] at out
  cases ft:trial with
  | none=>
    dsimp only [trial,run,q,r,salt] at ft
    rw [ft] at out;contradiction
  | some pair=>
    obtain ⟨c,t⟩:=pair
    have saved:=ft
    dsimp only [trial,run,q,r,salt] at ft
    rw [ft] at out
    simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure] at out
    let first:=run h (forestSign sk t)
    change (run h ((List.finRange 4).foldlM (step sk t.1) (some ⟨first.1,first.2,fun _=>0⟩))).map (decoded r c)=some p at out
    obtain ⟨a,done,eq⟩:=Option.map_eq_some_iff.mp out
    exact ⟨c,t,a,saved,by unfold signedPrefix;rw [visited_four];exact done,eq.symm⟩

theorem decoded_carries (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) (a : Acc)
    (ok : signedPrefix h sk t 4 (by decide)=some a) (r : BitVec 128) (c : Nat) : Carries (decoded r c a) a 4 := by
  have live:=folded_sign h sk t 4 (by decide) a ok
  constructor
  · intro j hj
    change outputNode a.nodes j=_
    unfold outputNode
    cases e:Wire.lane j with
    | none=>exact narrow_reset _ (live.narrow j hj e)
    | some=>rfl
  · intro l hl
    have bound:=live.bounded l hl
    fin_cases l <;> exact natOf bound

theorem signed_lower_values (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) (p : Wire.Decoded)
    (n : Nat) (hn : n≤4) (a : Acc) (ok : signedPrefix h sk t n hn=some a) (carry : Carries p a n)
    (j : Fin 180) (small : j.val<60) : p.nodes j=(run h (forestSign sk t)).2.getD j.val zero := by
  induction n generalizing a with
  | zero=>
    change some _=some a at ok
    obtain rfl:=Option.some.inj ok
    have len: (run h (forestSign sk t)).2.length=60:=(initial_prefix h sk t).size
    exact carry.1 j (by simpa only [len] using small)
  | succ n ih=>
    let l : Fin 4:=⟨n,hn⟩
    obtain ⟨old,prior,step⟩:=sign_last h sk t n hn a ok
    obtain ⟨c,d,_,e⟩:=sign_parts h sk t.1 l old a step
    subst a
    exact ih (by omega) old prior (carries_old h sk t.1 p l old c d carry)

theorem returned_signature (h : Hash) (sk : SecretKey) (m : Message) (s : Wire.Signature)
    (out : run h (sign sk m)=some s) :
    ∃ (p : Wire.Decoded) (t : SampleTape.Fields),
      Wire.decodeNodes s=some p ∧ p.nonce=salt h sk m ∧
      run h (search (fun i=>_root_.Sparse2928.digestQ i p.nonce m) SampleTape.decode (_root_.Sparse2928.trialCount none) 0)=some (p.forest.toNat,t) ∧
      CanonicalRows h sk p t (run h (forest t p)) 4 ∧
      ∀ j : Fin 180,j.val<60→p.nodes j=(run h (forestSign sk t)).2.getD j.val zero := by
  simp only [run,sign,evalWithAnswerFn_map] at out
  obtain ⟨p,sp,eq⟩:=Option.map_eq_some_iff.mp out
  subst s
  obtain ⟨c,t,a,ft,done,pe⟩:=authentic_sign_data h sk m p sp
  have enough : c<2^25 := (found h _ _ _ 0 c t ft).2.1
  have carry:=decoded_carries h sk t a done (salt h sk m) c
  subst p
  let z:=decoded (salt h sk m) c a
  have stored:z.forest.toNat=c:=natOf enough
  refine ⟨z,t,Wire.decode_encode_nodes _,rfl,?_,honest_canonical h sk t 4 (by decide) a done z carry,?_⟩
  · rw [stored];exact ft
  · exact signed_lower_values h sk t z 4 (by decide) a done carry

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.returned_signature
