import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperFourRows

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.SecCodec PublicVerify PublicSign
open V3.SecFinish (queryTrace queryTrace_bind_final)
open _root_.Sparse2928.Digits
set_option maxHeartbeats 900000
set_option maxRecDepth 8400

def msgQuery (m : Message) (p : Wire.Decoded) : Query := _root_.Sparse2928.digestQ p.forest.toNat p.nonce m

def postRoot (pk : PublicKey) (v : Option Node129) := v.bind fun x=>
  if V3.Spec.packNode16 (node129To128 x)=pk then some () else none

def layerCheck (p : Wire.Decoded) (t : SampleTape.Fields) (pk : PublicKey) (x : Node129) : M (Option Unit) := do
  let y←verifyPrefix p t x 4 (by decide)
  return postRoot pk y

def forestCheck (p : Wire.Decoded) (pk : PublicKey) (t : Option SampleTape.Fields) : M (Option Unit) :=
  match t with
  | none=>pure none
  | some r=>forest r p >>= layerCheck p r pk

theorem verify_program (m : Message) (pk : PublicKey) (p : Wire.Decoded) :
    verifyDecoded m pk p=V3.Spec.queryH (msgQuery m p) >>= fun ans=>forestCheck p pk (SampleTape.decode ans) := by
  unfold verifyDecoded
  apply congrArg (fun f=>V3.Spec.queryH (msgQuery m p) >>= f)
  funext raw
  cases eq:SampleTape.decode raw with
  | none=>rfl
  | some t=>
    dsimp only [forestCheck]
    apply congrArg (fun f=>forest t p >>= f)
    funext x
    unfold layerCheck verifyPrefix
    rw [visited_four]
    rfl

theorem accepted_trace (h : Hash) (m : Message) (pk : PublicKey) (p : Wire.Decoded)
    (yes : run h (verifyDecoded m pk p)=some ()) :
    ∃ (t : SampleTape.Fields) (out : Node129),
      SampleTape.decode (h (msgQuery m p))=some t ∧
      run h (verifyPrefix p t (run h (forest t p)) 4 (by decide))=some out ∧
      V3.Spec.packNode16 (node129To128 out)=pk ∧
      queryTrace h (verifyDecoded m pk p)=msgQuery m p :: (queryTrace h (forest t p) ++
        queryTrace h (verifyPrefix p t (run h (forest t p)) 4 (by decide))) := by
  rw [verify_program] at yes ⊢
  simp only [run,evalWithAnswerFn_bind,eval_queryH] at yes
  cases route:SampleTape.decode (h (msgQuery m p)) with
  | none=>rw [route] at yes;cases yes
  | some t=>
    rw [route] at yes
    simp only [forestCheck,layerCheck,evalWithAnswerFn_bind,evalWithAnswerFn_pure] at yes
    let x:=run h (forest t p)
    cases ran:run h (verifyPrefix p t x 4 (by decide)) with
    | none=>change postRoot pk (run h (verifyPrefix p t x 4 (by decide)))=some () at yes;rw [ran] at yes;cases yes
    | some y=>
      change postRoot pk (run h (verifyPrefix p t x 4 (by decide)))=some () at yes
      rw [ran] at yes
      have valid : V3.Spec.packNode16 (node129To128 y)=pk := by
        change (if _ then some () else none)=some () at yes
        split at yes
        next e=>exact e
        next e=>cases yes
      refine ⟨t,y,rfl,ran,valid,?_⟩
      simp only [queryTrace_bind_final,eval_queryH,trace_query,route,forestCheck,layerCheck,List.singleton_append]
      change _ :: (_ ++ (_ ++ []))=_
      rw [List.append_nil]

/-- Starting at the literal 16-byte public key, every accepted decoded wire
    reaches the honest forest commitment and uses each registered upper
    certificate when all its public hash calls are clear. -/
theorem accepted_forest (w : V3.SecPlanting.Words Site) (base : Hash) (sk : SecretKey)
    (hist : List Issued) (m : Message) (p : Wire.Decoded)
    (h : Hash) (hh : h=plantRef (Frames.seed sk) w base)
    (guarded : Guarded h (lowTable w) hist (queryTrace h (verifyDecoded m (run h (PublicKeygen.keygen sk)) p)))
    (recorded : Recorded (signedTable h sk) hist)
    (clean : ∀ q∈queryTrace h (verifyDecoded m (run h (PublicKeygen.keygen sk)) p),¬WordThreat h sk q)
    (yes : run h (verifyDecoded m (run h (PublicKeygen.keygen sk)) p)=some ()) :
    ∃ t,SampleTape.decode (h (msgQuery m p))=some t ∧
      run h (forest t p)=(run h (forestSign sk t)).1 ∧
      CanonicalRows h sk p t (run h (forest t p)) 4 ∧
      ∀ q∈queryTrace h (forest t p),q∈queryTrace h (verifyDecoded m (run h (PublicKeygen.keygen sk)) p) := by
  obtain ⟨t,y,route,ran,pk,trace⟩:=accepted_trace h m _ p yes
  let x:=run h (forest t p)
  have root:=root_match_pk w base sk y (hh ▸ pk)
  rw [←row_top t.1] at root
  have includes (q) (mq:q∈queryTrace h (verifyPrefix p t x 4 (by decide))) :
      q∈queryTrace h (verifyDecoded m (run h (PublicKeygen.keygen sk)) p) := by
    rw [trace];exact List.mem_cons_of_mem _ (List.mem_append_right _ mq)
  subst h
  have rows:=authentic_layers w base sk hist _ p t x 3 (by decide) y guarded recorded clean ran includes root
  refine ⟨t,route,rows.1,rows.2,fun q m=>?_⟩
  rw [trace];exact List.mem_cons_of_mem _ (List.mem_append_left _ m)

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.accepted_forest
