import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointInstalledReplay
namespace ShrincsGolfCandidate.Sparse2928.JointVerify
open ShrincsGolf OracleComp OracleSpec V3.Requests PublicSign PublicVerify
open _root_.Sparse2928.Digits
set_option maxHeartbeats 450000
set_option maxRecDepth 8000

def Domain (q:Query):Prop:=_root_.Sparse2928.tag q=0 ∨ _root_.Sparse2928.tag q=4

def Only {α:Type} (p:M α):Prop:=OracleComp.construct (fun _=>True) (fun q _ next=>Domain q ∧ ∀y,next y) p
set_option exponentiation.threshold 540

theorem pure_only {α:Type} (x:α):Only (pure x):=by unfold Only;trivial
theorem bind_only {α β:Type} {p:M α} {f:α→M β} (a:Only p) (b:∀x,Only (f x)):Only (p >>= f):=by
  induction p using OracleComp.inductionOn with
  | pure x=>rw [pure_bind];exact b _
  | query_bind q k ih=>
    rw [bind_assoc]
    unfold Only at a ⊢
    exact ⟨a.1,fun y=>ih y (a.2 y)⟩

private theorem ask (q:Query) (dom:Domain q):Only (V3.Spec.queryH q):=by unfold Only;exact ⟨dom,fun _=>True.intro⟩
private theorem steps (k l i j n:Nat) (a:Word) (x:Node129):Domain (Frames.stepRequest k l i j n a x):=by
  left;simp only [_root_.Sparse2928.tag,Frames.stepRequest,word0Of_qBlock1,header_tag]
private theorem pairs (k l i j:Nat) (a:Word) (x y:Node129):Domain (Frames.pairRequest k l i j a x y):=by
  left;simp only [_root_.Sparse2928.tag,Frames.pairRequest,word0Of_qBlock1,header_tag]
private theorem leaf {n:Nat} (l i:Nat) (a:Word) (ends:Fin n→Node129):Domain (Frames.leafRequest l i a ends):=by
  left
  unfold _root_.Sparse2928.tag
  rw [show word0Of (Frames.leafRequest l i a ends)=Frames.leafWords l i a ends 0 from unpackWord_packWords _ 0]
  change (Frames.header (Frames.base 0 1 l i 0 0) _).toNat%256=0
  rw [header_tag]

private theorem walk_safe (k l i j:Nat) (a:Word) (start:Nat) (x:Node129) (len:Nat):Only (walk k l i j a start x len):=by
  induction len generalizing start x with
  | zero=>exact pure_only _
  | succ n ih=>rw [walk];exact bind_only (ask _ (steps ..)) fun _=>ih _ _
private theorem pair_safe (k l i n:Nat) (a:Word) (x y:Node129):Only (parent k l i n a x y):=by
  unfold parent;apply bind_only (ask _ (pairs ..));intro;exact pure_only _
private theorem fold_safe {α β:Type} (f:α→β→M α) (yes:∀x y,Only (f x y)) (xs:List β) (a:α):
    Only (xs.foldlM f a):=by
  induction xs generalizing a with
  | nil=>exact pure_only _
  | cons y ys ih=>rw [List.foldlM_cons];exact bind_only (yes _ _) ih
private theorem gather_safe {α:Type} (n:Nat) (f:Fin n→M α) (yes:∀i,Only (f i)):Only (gather n f):=by
  induction n with
  | zero=>exact pure_only _
  | succ n ih=>rw [gather];exact bind_only (yes 0) fun _=>bind_only (ih _ fun i=>yes i.succ) fun _=>pure_only _
private theorem row_safe {shape:GuardShape} (s:Fin 11) (r:OpenRow shape) (given:Fin (shape.depth+1)→Node129)
    (child:Option Node129):Only (row s r given child):=by
  unfold row;dsimp only
  apply bind_only (walk_safe ..);intro tip
  apply bind_only (ask _ ?_)
  · intro;apply fold_safe;intro cur j
    exact bind_only (walk_safe ..) fun _=>bind_only (walk_safe ..) fun _=>pair_safe ..
  · cases child with
    | none=>exact steps ..
    | some c=>exact pairs ..
private theorem forest_safe (t:SampleTape.Fields) (p:Wire.Decoded):Only (forest t p):=by
  unfold forest
  exact bind_only (row_safe ..) fun _=>bind_only (fold_safe _ (fun _ _=>row_safe ..) _ _) fun _=>fold_safe _ (fun _ _=>pair_safe ..) _ _
private theorem upper_safe (p:Wire.Decoded) (l:Fin 4) (ix:Nat) (x:Node129):Only (upper p l ix x):=by
  unfold upper;dsimp only
  apply bind_only (ask _ (.inr (_root_.Sparse2928.word_domain ..).1))
  intro y;split
  · exact pure_only _
  · exact bind_only (gather_safe _ _ fun _=>walk_safe ..) fun _=>
      bind_only (ask _ (leaf ..)) fun _=>bind_only (fold_safe _ (fun _ _=>pair_safe ..) _ _) fun _=>pure_only _

noncomputable def afterDigest (pk:PublicKey) (p:Wire.Decoded) (y:BitVec 256):M (Option Unit):=do
  let some t := SampleTape.decode y | return none
  let r ← forest t p
  let result ← (List.finRange 4).foldlM (fun state l =>
    match state with
    | none => pure none
    | some root => upper p l (t.1.val/2^(_root_.Sparse2928.layerShift l)) root) (some r)
  return result.bind fun root => if V3.Spec.packNode16 (node129To128 root)=pk then some () else none

theorem split_verifier (m:Message) (pk:PublicKey) (p:Wire.Decoded):
    verifyDecoded m pk p = V3.Spec.queryH (UpperSecurity.msgQuery m p) >>= afterDigest pk p:=rfl

theorem tail_only (pk:PublicKey) (p:Wire.Decoded) (y:BitVec 256):Only (afterDigest pk p y):=by
  unfold afterDigest
  cases eq:SampleTape.decode y with
  | none=>exact pure_only _
  | some t=>
    apply bind_only (forest_safe t p);intro r
    apply bind_only (fold_safe _ ?_ _ _)
    · intro;exact pure_only _
    · intro s l
      cases s with
      | none=>exact pure_only _
      | some root=>exact upper_safe ..
end ShrincsGolfCandidate.Sparse2928.JointVerify
#print axioms ShrincsGolfCandidate.Sparse2928.JointVerify.tail_only
