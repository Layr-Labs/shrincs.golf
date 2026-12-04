import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointSignCreditLayers
namespace ShrincsGolfCandidate.Sparse2928.SignCredit
open ShrincsGolf OracleComp OracleSpec V3 V3.Requests V3.SparseBlindGame V3.BlindCore JointSecurity PublicSign PublicVerify
open _root_.Sparse2928.Digits
set_option maxHeartbeats 720000
set_option maxRecDepth 13000

noncomputable def charged (h:Hash)(sk:SecretKey):Option (Nat×SampleTape.Fields)→List Query
  | none=>[]
  | some (_,t)=>layerCalls h sk t.1 (List.finRange 4) (UpperSecurity.startBook h sk t []).1

private theorem forest_path (g:Table Site)(res:Hash)(old:Histories)(t:SampleTape.Fields)(seen:Record Site):
    ∃v,Reads g res (openForest (asPast old.1) (asPast (t::old.1)) t seen) v []:=by
  unfold openForest
  refine ⟨?_,?result⟩
  case result=>
    apply (reveals g res _ seen).bind (b:=[])
    exact .done _

theorem signed_path (lw:LowerWords)(uw:UpperWords)(base res:Hash)
    (eq4:∀q,_root_.Sparse2928.tag q=4→ @Eq (BitVec 256) (base q) (res q))(sk:SecretKey)
    (old:Histories)(seen:Record Site)(sound:Sound (jointLow lw uw) seen)(sync:Synchronized (asPast old.1) old.2 seen)
    (r:BitVec 128)(choice:Option (Nat×SampleTape.Fields)):
    let h:=hybrid (Frames.seed sk) lw uw base
    ∃ y,Reads (jointLow lw uw) res (openSigned old seen r choice) y (charged h sk choice):=by
  intro h
  cases choice with
  | none=>exact ⟨_,.done _⟩
  | some z=>
    obtain ⟨n,t⟩:=z
    let g:=jointLow lw uw
    let right:=UpperSecurity.lowTable uw
    let lower:=LowerSecurity.plantRef (Frames.seed sk) lw base
    let next:=t::old.1
    let newRec:=stored g (asPast next) old.2
    let init:=UpperSecurity.startBook h sk t old.2
    have lowerEq(q:Query)(tag:_root_.Sparse2928.tag q=4):@Eq (BitVec 256) (lower q) (res q):=
      (lower_off (Frames.seed sk) lw base q (by omega) (by omega)).trans (eq4 q tag)
    obtain ⟨v,log⟩:=forest_path g res old t seen
    have fp:=openForest_fixed lw uw base res sk (asPast old.1) (asPast next) (includes_cons old.1 t)
      old.2 t (current_cons old.1 t) seen sound sync false
    have value:v=(run h (forestSign sk t),newRec):=fixed_value log fp
    rw [value] at log
    have rightRec:(fun d=>newRec (.inr d))=UpperSecurity.snapshot right old.2:=by
      unfold newRec;rw [stored_sum];rfl
    have upper:Reads g res (openLayers t.1 (UpperSecurity.withSnapshot right init))
        (UpperSecurity.withSnapshot right ((List.finRange 4).foldl (UpperSecurity.historyStep h sk t.1) init))
        (charged h sk (some (n,t))):=
      (layers uw lower res lowerEq sk t.1 (List.finRange 4) init).right (LowerSecurity.low lw) right res
    unfold openSigned
    refine ⟨?_,?ans⟩
    case ans=>
      apply log.bind (b:=charged h sk (some (n,t)))
      dsimp only
      rw [rightRec]
      rw [←List.append_nil (charged h sk (some (n,t)))]
      apply upper.bind
      exact .done _

theorem fee (h:Hash)(sk:SecretKey)(m:Message):
    (charged h sk (selected h sk m)).length≤SecTransfer.calls h (sign sk m):=by
  change _≤Spec.hashCalls h (sign sk m)
  rw [sign,RvCommon.hashCalls_map]
  unfold signDecoded;rw [Spec.hashCalls_bind,Spec.hashCalls_queryH]
  rw [Spec.hashCalls_bind]
  have chosen:evalWithAnswerFn h (search
    (fun i=>_root_.Sparse2928.digestQ i (_root_.Sparse2928.nonceOf (evalWithAnswerFn h (Spec.queryH (_root_.Sparse2928.saltQ (sk.extractLsb' 0 128) m)))) m)
    SampleTape.decode (_root_.Sparse2928.trialCount none) 0)=selected h sk m:=rfl
  rw [chosen]
  cases e:selected h sk m with
  | none=>exact Nat.zero_le _
  | some pair=>
    rcases pair with ⟨n,t⟩
    rw [Spec.hashCalls_bind]
    rcases fs:evalWithAnswerFn h (forestSign sk t) with ⟨root,nodes⟩
    dsimp only
    rw [Spec.hashCalls_bind]
    have bound:=layer_size h sk t.1 (List.finRange 4) (some ⟨root,nodes,fun _=>0⟩)
    change (layerCalls h sk t.1 _ (some ⟨(evalWithAnswerFn h (forestSign sk t)).1,(evalWithAnswerFn h (forestSign sk t)).2,fun _=>0⟩)).length≤_
    rw [fs];exact bound.trans (by omega)

end ShrincsGolfCandidate.Sparse2928.SignCredit
#print axioms ShrincsGolfCandidate.Sparse2928.SignCredit.signed_path
#print axioms ShrincsGolfCandidate.Sparse2928.SignCredit.fee
