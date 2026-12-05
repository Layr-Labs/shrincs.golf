import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointOpening
namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf OracleComp OracleSpec V3 V3.Requests V3.SparseBlindGame V3.BlindCore V3.SparseSignedCache PublicSign PublicVerify
open _root_.Sparse2928.Digits
open V3.SecTransfer (extend)
open V3.SecPlanting (Words)
set_option maxHeartbeats 350000
set_option maxRecDepth 7300
set_option exponentiation.threshold 530
theorem layers_at (l : LowerWords) (u : UpperWords) (base residual : Hash) (eq4 : ∀ q,_root_.Sparse2928.tag q=4 → @Eq (BitVec 256) (base q) (residual q)) (sk : SecretKey)
    (pos : Position) (left : V3.BlindCore.Record LowerSecurity.Site)
    (b : Option Acc × List UpperSecurity.Issued) (bad : Bool) :
    let k:=Frames.seed sk
    let g:=UpperSecurity.lowTable u
    let h:=hybrid k l u base
    let final:=(List.finRange 4).foldl (UpperSecurity.historyStep h sk pos) b
    let newRecord:=UpperSecurity.snapshot g final.2
    (simulateQ (V3.BlindCore.fixedMonitor (jointLow l u) residual)
      (openLayers pos (UpperSecurity.withSnapshot g b))).run (Sum.elim left (UpperSecurity.snapshot g b.2),bad)=
      pure (UpperSecurity.withSnapshot g final,Sum.elim left newRecord,bad) := by
  intro k g h final newRecord
  let lower:=LowerSecurity.plantRef k l base
  have agree4 (q : Query) (tag : _root_.Sparse2928.tag q=4) :
      @Eq (BitVec 256) (lower q) (residual q) :=
    (lower_off k l base q (by omega) (by omega)).trans (eq4 q tag)
  have fixed:=UpperSecurity.layers_residual u lower residual agree4 sk pos (List.finRange 4) b bad
  have retract:=right_fixed (LowerSecurity.low l) g residual left (UpperSecurity.snapshot g b.2) bad
    ((List.finRange 4).foldlM (UpperSecurity.openNext pos) (UpperSecurity.withSnapshot g b))
  change _=pure (UpperSecurity.withSnapshot g final,newRecord,bad) at fixed
  rw [fixed,map_pure] at retract
  exact retract

theorem signed_at (lw : LowerWords) (uw : UpperWords) (base res : Hash) (eq4 : ∀ q,_root_.Sparse2928.tag q=4 → @Eq (BitVec 256) (base q) (res q)) (sk : SecretKey)
    (old : Histories) (seen : Record Site) (sound : Sound (jointLow lw uw) seen)
    (sync : Synchronized (asPast old.1) old.2 seen) (r : BitVec 128)
    (choice : Option (Nat × SampleTape.Fields)) (bad : Bool) :
    let k:=Frames.seed sk
    let h:=hybrid k lw uw base
    let g:=jointLow lw uw
    let hs:=newHistories h sk old choice
    let out:=stored g (asPast hs.1) hs.2
    (simulateQ (fixedMonitor g res) (openSigned old seen r choice)).run (seen,bad)=
      pure ((signedBody h sk r choice,hs,out),out,bad) := by
  intro k h g hs out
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
    have layer:=layers_at lw uw base res eq4 sk t.1 left init bad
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


theorem hybrid_installed (sk : SecretKey) (l : LowerWords) (u : UpperWords) (normal digest : Hash)
    (st : SparseAdvance.State) :
    hybrid (Frames.seed sk) l u (signedHash (splitHash sk normal digest) sk st)=
      signedHash (splitHash sk (hybrid (Frames.seed sk) l u normal) digest) sk st := by
  classical
  funext q
  by_cases region:DigestRegion sk q
  · obtain ⟨off0,off1⟩:=region_ordinary sk q region
    rw [hybrid_off _ _ _ _ _ off0 off1]
    simp only [signedHash,splitHash,if_pos region]
  · rw [signedHash_outside _ _ _ _ region,←hybrid_split]
    apply hybrid_local
    exact signedHash_outside _ _ _ _ region

theorem completed_hash (sk : SecretKey) (l : LowerWords) (u : UpperWords) (normal : Hash)
    (E : Finset Query) (memo : QueryCache HashSpec) (w : Words E) (st : SparseAdvance.State)
    (inv : JointOpening.DigestMemo sk memo st) :
    let dig:=extend E ∅ w
    hybrid (Frames.seed sk) l u (signedHash (splitHash sk normal dig) sk st)=
      splitHash sk (hybrid (Frames.seed sk) l u normal) (extend E memo w) :=
  (hybrid_installed sk l u normal _ st).trans (inv.signedHash _ E w).symm

theorem eager_reply (sk : SecretKey) (l : LowerWords) (u : UpperWords) (normal : Hash)
    (E : Finset Query) (memo : QueryCache HashSpec) (w : Words E) (st : SparseAdvance.State)
    (coh : SparseAdvance.Coherent st) (inv : JointOpening.DigestMemo sk memo st)
    (m : Message) (row : SparseAdvance.Row) (entry : st.signed m=some row)
    (old : Histories) (seen : Record Site) (valid : Sound (jointLow l u) seen)
    (sync : Synchronized (asPast old.1) old.2 seen) (bad : Bool) :
    let h:=splitHash sk (hybrid (Frames.seed sk) l u normal) (extend E memo w)
    let g:=jointLow l u
    let hs:=newHistories h sk old (rowResult row)
    let out:=stored g (asPast hs.1) hs.2
    (simulateQ (fixedMonitor g normal) (reply old seen row)).run (seen,bad)=
      pure ((run h (sign sk m),hs,out),out,bad) := by
  intro h g hs out
  let dh:=splitHash sk normal (extend E ∅ w)
  let raw:=signedHash dh sk st
  let p:=hybrid (Frames.seed sk) l u raw
  have same : p=h:=completed_hash sk l u normal E memo w st inv
  have comp:=sign_from_search p sk m
  obtain ⟨salt,choice⟩:=hybrid_row l u dh sk st coh m row entry
  change UpperSecurity.salt p sk m=_ at salt
  change selected p sk m=_ at choice
  rw [salt,choice] at comp
  have agree (q : Query) (tag : _root_.Sparse2928.tag q=4) : @Eq (BitVec 256) (raw q) (normal q) := by
    have un : ¬DigestRegion sk q := by
      rintro (d|⟨m,rfl⟩)
      · omega
      · have :=private_tag sk m;omega
    exact (signedHash_outside dh sk st q un).trans (if_neg un)
  have one:=signed_at l u raw normal agree sk old seen valid sync (_root_.Sparse2928.nonceOf row.1) (rowResult row) bad
  let history:=newHistories p sk old (rowResult row)
  let snapshot:=stored g (asPast history.1) history.2
  change (simulateQ (fixedMonitor g normal) (reply old seen row)).run (seen,bad)=
    pure ((signedBody p sk (_root_.Sparse2928.nonceOf row.1) (rowResult row),history,snapshot),snapshot,bad) at one
  rw [←comp] at one
  dsimp only [hs,out]
  rw [←same]
  exact one

end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.eager_reply
