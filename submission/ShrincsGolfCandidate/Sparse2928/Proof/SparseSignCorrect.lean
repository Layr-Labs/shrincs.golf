import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignPrefix
namespace ShrincsGolfCandidate.Sparse2928.PublicSign
open ShrincsGolf OracleComp V3.Requests PublicVerify
open _root_.Sparse2928.Digits
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

attribute [local irreducible] PublicKeygen.keygen PublicVerify.forest forestSign htTree V3.Spec.packNode16

theorem natOf {w x : Nat} (lim : x<2^w) : (BitVec.ofNat w x).toNat=x := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lim]

theorem folded_sign (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) (n : Nat) (hn : n≤4) (b : Acc)
    (ok : run h ((visited n hn).foldlM (step sk t.1) (some
      ⟨(run h (forestSign sk t)).1,(run h (forestSign sk t)).2,fun _=>0⟩))=some b) :
    Prefix h sk t n hn b := by
  induction n generalizing b with
  | zero =>
    change some _=some b at ok
    injection ok with e;subst b
    exact initial_prefix h sk t
  | succ n ih =>
    rw [visited_succ,List.foldlM_append] at ok
    simp only [run,evalWithAnswerFn_bind,List.foldlM_cons,List.foldlM_nil,evalWithAnswerFn_pure] at ok
    unfold step at ok
    split at ok <;> rename_i v
    · contradiction
    · exact upper_step h sk t ⟨n,by omega⟩ _ b (ih (by omega) _ v) ok

theorem signed_witness (h : Hash) (sk : SecretKey) (m : Message) (p : Wire.Decoded)
    (out : run h (signDecoded sk m)=some p) :
    ∃ (r : BitVec 128) (c : Nat) (t : SampleTape.Fields) (a : Acc), p=decoded r c a ∧
      c<2^25 ∧ SampleTape.decode (h (_root_.Sparse2928.digestQ c r m))=some t ∧ Prefix h sk t 4 (by decide) a := by
  let r:=_root_.Sparse2928.nonceOf (h (_root_.Sparse2928.saltQ (sk.extractLsb' 0 128) m))
  let q:=fun c=>_root_.Sparse2928.digestQ c r m
  let trial:=run h (search q SampleTape.decode (_root_.Sparse2928.trialCount none) 0)
  simp only [run,signDecoded,evalWithAnswerFn_bind,eval_queryH] at out
  cases ft : trial with
  | none => dsimp only [trial,run,q,r] at ft;rw [ft] at out;contradiction
  | some pair =>
    obtain ⟨c,t⟩:=pair
    have hit:=found h q SampleTape.decode _ 0 c t ft
    dsimp only [trial,run,q,r] at ft; rw [ft] at out
    simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure] at out
    let start:=run h (forestSign sk t)
    let layers:=run h ((List.finRange 4).foldlM (step sk t.1) (some ⟨start.1,start.2,fun _=>0⟩))
    change layers.map (decoded r c)=some p at out
    obtain ⟨a,executed,eq⟩:=Option.map_eq_some_iff.mp out
    subst p
    have live := folded_sign h sk t 4 (by decide) a (by rw [visited_four];exact executed)
    exact ⟨r,c,t,a,rfl,hit.2.1,hit.2.2,live⟩

theorem decoded_verified (h : Hash) (m : Message) (pk : PublicKey) (p : Wire.Decoded) (t : SampleTape.Fields)
    (root : Label) (raw : SampleTape.decode (h (_root_.Sparse2928.digestQ p.forest.toNat p.nonce m))=some t)
    (path : run h ((List.finRange 4).foldlM (vstep p t) (some (run h (forest t p))))=some root)
    (publicRoot : V3.Spec.packNode16 (node129To128 root)=pk) : run h (verifyDecoded m pk p)=some () := by
  simp only [run,verifyDecoded,evalWithAnswerFn_bind,eval_queryH,raw,evalWithAnswerFn_pure]
  change (run h ((List.finRange 4).foldlM (vstep p t) (some (run h (forest t p))))).bind _=some ()
  rw [path]
  exact if_pos publicRoot

theorem verify_certificate (h : Hash) (sk : SecretKey) (m : Message) (t : SampleTape.Fields) (r : BitVec 128)
    (c : Nat) (a : Acc) (lim : c<2^25) (digest_ok : SampleTape.decode (h (_root_.Sparse2928.digestQ c r m))=some t)
    (live : Prefix h sk t 4 (by decide) a) : run h (verifyDecoded m (run h (PublicKeygen.keygen sk)) (decoded r c a))=some () := by
  have stored (j : Fin 180) (hj:j.val<a.nodes.length) : (decoded r c a).nodes j=a.nodes.getD j.val zero := by
    change outputNode a.nodes j=_
    unfold outputNode
    cases el : Wire.lane j with
    | some => rfl
    | none => exact narrow_reset _ (live.narrow j hj el)
  have ctr (l : Fin 4) (hl:l.val<4) : counter (decoded r c a) l=a.counters l := by
    have lim:=live.bounded l hl
    fin_cases l <;> exact natOf lim
  have replay:=live.replay (decoded r c a) stored ctr
  rw [visited_four] at replay
  have fc : (decoded r c a).forest.toNat=c := natOf lim
  apply decoded_verified h m _ (decoded r c a) t a.current
  · rw [fc];exact digest_ok
  · exact replay
  · exact live.publicRoot rfl

theorem signed_parts (h : Hash) (sk : SecretKey) (m : Message) (p : Wire.Decoded)
    (sg : run h (signDecoded sk m)=some p) :
    run h (verifyDecoded m (run h (PublicKeygen.keygen sk)) p)=some () := by
  obtain ⟨r,c,t,a,eq,lim,digest,live⟩:=signed_witness h sk m p sg
  rw [eq]
  exact verify_certificate h sk m t r c a lim digest live

theorem sign_verified (h : Hash) (sk : SecretKey) (m : Message) (w : Wire.Signature)
    (signed : run h (sign sk m)=some w) :
    run h (verify m (run h (PublicKeygen.keygen sk)) w)=some () := by
  simp only [run,sign,evalWithAnswerFn_map] at signed
  obtain ⟨p,e,eq⟩:=Option.map_eq_some_iff.mp signed
  subst w
  rw [verify,Wire.decode_encode_nodes]
  exact signed_parts h sk m p e

end ShrincsGolfCandidate.Sparse2928.PublicSign
#print axioms ShrincsGolfCandidate.Sparse2928.PublicSign.sign_verified
