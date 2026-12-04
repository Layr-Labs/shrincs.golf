import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointStart
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointLayers
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointDigest
namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.BlindCore PublicSign PublicVerify
set_option maxHeartbeats 380000
set_option maxRecDepth 7000

abbrev Histories := List SampleTape.Fields × List UpperSecurity.Issued
abbrev Signed := Option Wire.Signature × Histories × Record Site

def signedOutput (r : BitVec 128) (c : Nat) (a : Option Acc) := a.map (fun x=>Wire.encodeNodes (decoded r c x))

noncomputable def openSigned (old : Histories) (seen : Record Site) (r : BitVec 128) :
    Option (Nat × SampleTape.Fields) → OracleComp (Blind Site) Signed
  | none=>pure (none,old,seen)
  | some (c,t)=> do
    let next:=t::old.1
    let (forest,newRec)←openForest (asPast old.1) (asPast next) t seen
    let start : Acc:=⟨forest.1,forest.2,fun _=>0⟩
    let res←openLayers t.1 (some start,old.2,fun d=>newRec (.inr d))
    return (signedOutput r c res.1,(next,res.2.1),Sum.elim (fun d=>newRec (.inl d)) res.2.2)

noncomputable def newHistories (h : Hash) (sk : SecretKey) (old : Histories) :
    Option (Nat × SampleTape.Fields)→Histories
  | none=>old
  | some (_,t)=>(t::old.1,(UpperSecurity.historyPrefix h sk t old.2 4 (by decide)).2)

theorem openSigned_fixed (lw : LowerWords) (uw : UpperWords) (base : Hash) (sk : SecretKey)
    (old : Histories) (seen : Record Site) (sound : Sound (jointLow lw uw) seen)
    (sync : Synchronized (asPast old.1) old.2 seen) (r : BitVec 128)
    (choice : Option (Nat × SampleTape.Fields)) (bad : Bool) :
    let k:=Frames.seed sk
    let h:=hybrid k lw uw base
    let g:=jointLow lw uw
    let res:=seedResidual k lw uw base
    let hs:=newHistories h sk old choice
    let out:=stored g (asPast hs.1) hs.2
    (simulateQ (fixedMonitor g res) (openSigned old seen r choice)).run (seen,bad)=
      pure ((signedBody h sk r choice,hs,out),out,bad) := by
  intro k h g res hs out
  cases choice with
  | none=>
    have eq:=sound_snapshot g (asPast old.1) old.2 seen sound sync
    rw [eq];rfl
  | some pair=>
    obtain ⟨c,t⟩:=pair
    let next:=t::old.1
    let rec1:=stored g (asPast next) old.2
    let init:=UpperSecurity.startBook h sk t old.2
    let final:=(List.finRange 4).foldl (UpperSecurity.historyStep h sk t.1) init
    let left:=exposedValues (LowerSecurity.low lw) (LowerSecurity.Visible (asPast next))
    let right:=UpperSecurity.snapshot (UpperSecurity.lowTable uw)
    have forest:=openForest_fixed lw uw base res sk (asPast old.1) (asPast next) (includes_cons old.1 t)
      old.2 t (current_cons old.1 t) seen sound sync bad
    have first : rec1=Sum.elim left (right old.2):=stored_sum g (asPast next) old.2
    have L : (fun d=>rec1 (.inl d))=left:=by rw [first];rfl
    have R : (fun d=>rec1 (.inr d))=right old.2:=by rw [first];rfl
    have layer:=openLayers_fixed lw uw base sk t.1 left init bad
    change (simulateQ (fixedMonitor g res) (openLayers t.1 (UpperSecurity.withSnapshot (UpperSecurity.lowTable uw) init))).run
      (Sum.elim left (right old.2),bad)=pure ((final.1,final.2,right final.2),Sum.elim left (right final.2),bad) at layer
    have yh : hs=(next,final.2):=by
      change (next,((visited 4 _).foldl _ init).2)=(next,final.2)
      rw [visited_four]
    have finish : out=Sum.elim left (right final.2):=by
      change stored g (asPast hs.1) hs.2=_
      rw [yh];exact stored_sum g (asPast next) final.2
    have acc:=UpperSecurity.history_acc h sk t.1 (List.finRange 4) init
    have signature : signedOutput r c final.1=signedBody h sk r (some (c,t)):=congrArg (signedOutput r c) acc
    change (simulateQ (fixedMonitor g res) (openForest (asPast old.1) (asPast next) t seen >>= _)).run (seen,bad)=_
    rw [simulateQ_bind,StateT.run_bind,forest,pure_bind]
    change _=pure ((signedBody h sk r (some (c,t)),hs,out),out,bad)
    change (simulateQ (fixedMonitor g res) (openLayers t.1 (init.1,old.2,fun d=>rec1 (.inr d)) >>= _)).run
      (rec1,bad)=pure ((signedBody h sk r (some (c,t)),hs,out),out,bad)
    rw [R]
    change (simulateQ (fixedMonitor g res) (openLayers t.1 (UpperSecurity.withSnapshot (UpperSecurity.lowTable uw) init) >>= _)).run
      (rec1,bad)=_
    simp only [simulateQ_bind,StateT.run_bind]
    rw [first,layer,pure_bind]
    simp only [simulateQ_pure,StateT.run_pure]
    rw [yh,finish,signature]
    rfl

theorem next_recorded (h : Hash) (sk : SecretKey) (old : Histories)
    (ok : UpperSecurity.Recorded (UpperSecurity.signedTable h sk) old.2) (choice : Option (Nat×SampleTape.Fields)) :
    UpperSecurity.Recorded (UpperSecurity.signedTable h sk) (newHistories h sk old choice).2 := by
  cases choice with
  | none=>exact ok
  | some hit=>exact UpperSecurity.history_recorded h sk hit.2 old.2 ok 4 (by decide)

end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.openSigned_fixed
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.next_recorded
