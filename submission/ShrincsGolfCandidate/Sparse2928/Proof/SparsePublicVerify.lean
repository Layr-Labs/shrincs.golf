import ShrincsGolfCandidate.Sparse2928.Proof.SparseFrames
import ShrincsGolfCandidate.Sparse2928.Proof.SparseWireNodes
import ShrincsGolfCandidate.Sparse2928.Proof.SparseTranscript
import ShrincsGolfCandidate.Sparse2928.Proof.SparseModel

open Sparse2928.Digits

namespace ShrincsGolfCandidate.Sparse2928.PublicVerify
open ShrincsGolf OracleComp V3.Requests
set_option maxHeartbeats 500000
set_option maxRecDepth 10000

abbrev M (α : Type) := OracleComp HashSpec α

def gather {α : Type} : (n : Nat) → (Fin n → M α) → M (Fin n → α)
  | 0,_ => pure Fin.elim0
  | n+1,f => do
    let x ← f 0
    let xs ← gather n (fun j => f j.succ)
    pure (Fin.cases x xs)

def walk (kind layer index digit : Nat) (addr : BitVec 64) (start : Nat) (x : Node129) : Nat → M Node129
  | 0 => pure x
  | n+1 => do
    let a ← V3.Spec.queryH (Frames.stepRequest kind layer index digit start addr x)
    walk kind layer index digit addr (start+1) (loNode129 a) n

theorem eval_walk (h : Hash) (kind layer index digit : Nat) (addr : BitVec 64)
    (start : Nat) (x : Node129) (n : Nat) :
    evalWithAnswerFn h (walk kind layer index digit addr start x n) = Frames.walk h kind layer index digit addr start x n := by
  induction n generalizing start x with
  | zero => rfl
  | succ n ih => simp only [walk,Frames.walk,evalWithAnswerFn_bind,ih];rfl

def ordered (ix : Nat) (own sibling : Node129) : Node129 × Node129 :=
  if ix%2=0 then (own,sibling) else (sibling,own)

def parent (kind layer ix level : Nat) (addr : BitVec 64) (own sibling : Node129) : M Node129 := do
  let (a,b) := ordered ix own sibling
  let r ← V3.Spec.queryH (Frames.pairRequest kind layer (ix/2) level addr a b)
  pure (if kind=2 ∨ kind=6 ∨ (kind=5 ∧ layer=0 ∧ level=0) then Frames.asWide (loNode r) else loNode129 r)

def row {shape : GuardShape} (s : Fin 11) (r : OpenRow shape) (given : Fin (shape.depth+1) → Node129)
    (child : Option Node129) : M Node129 := do
  let ix := r.edge.val
  let a := BitVec.ofNat 64 (r.pos.val + 2^48*r.owner.addr)
  let d := Fin.last shape.depth
  let e := r.word.val d
  let tip ← walk 3 s.val ix d.val a (shape.caps d-e) (given d) e
  let q := match child with
    | none => Frames.stepRequest 4 s.val ix 0 0 a tip
    | some next => Frames.pairRequest 4 s.val ix 0 a tip next
  let y ← V3.Spec.queryH q
  let climb := fun (cur : Node129) (j : Fin shape.depth) => do
    let k := j.castSucc
    let index := ix/2^(shape.depth-1-j.val)
    let c := shape.caps k
    let v := r.word.val k
    let left ← walk 3 s.val index j.val a 0 cur c
    let sibling ← walk 3 s.val (index^^^1) j.val a (c-v) (given k) v
    parent 5 s.val index j.val a left sibling
  (List.finRange shape.depth).reverse.foldlM climb (loNode129 y)

def forest (t : SampleTape.Fields) (p : Wire.Decoded) : M Node129 := do
  let root ← row (Fin.last 10) (SampleTape.terminalRow t)
    (fun j => p.nodes ⟨j.val,by have := j.isLt;change j.val<4 at this;omega⟩) none
  let middle := fun (cur : Node129) (s : Fin 10) =>
    row s.castSucc (SampleTape.middleRow t s)
      (fun j => p.nodes ⟨4+5*(9-s.val)+j.val,by have := j.isLt;change j.val<5 at this;omega⟩) (some cur)
  let r ← (List.finRange 10).reverse.foldlM middle root
  let initial := (Owner.initial t.2.1.1 t.2.1.2).addr
  (List.finRange 6).foldlM (fun cur j => parent 6 0 (initial/2^j.val) j.val (BitVec.ofNat 64 t.1.val)
    cur (p.nodes ⟨54+j.val,by omega⟩)) r

def htStart : Fin 4 → Nat := ![60,90,120,152]

theorem htEnd (l : Fin 4) : htStart l+htL l+htH l ≤ 180 := by revert l;decide

def counter (p : Wire.Decoded) : Fin 4 → Nat := ![p.ht0.toNat,p.ht1.toNat,p.ht2.toNat,p.ht3.toNat]

def flatten (x : Node129) : BitVec 129 := x.2.2 ++ x.2.1 ++ x.1

def upper (p : Wire.Decoded) (l : Fin 4) (treeIndex : Nat) (cur : Node129) : M (Option Node129) := do
  let leaf := treeIndex%2^(htH l)
  let tree := BitVec.ofNat 64 (treeIndex/2^(htH l))
  let a ← V3.Spec.queryH (_root_.Sparse2928.wordQ l leaf (counter p l) tree (flatten cur))
  let lo := a.extractLsb' 0 64
  let hi := a.extractLsb' 64 64
  if !wotsAccept l lo hi then return none
  let ends ← gather (htL l) fun j =>
    let e := extractDigit l lo hi j
    let input := p.nodes ⟨htStart l+j.val,by have := htEnd l; omega⟩
    walk 0 l.val leaf j.val tree (htW l-1-e) input e
  let tip ← V3.Spec.queryH (Frames.leafRequest l.val leaf tree ends)
  let root ← (List.finRange (htH l)).foldlM (fun x j => parent 2 l.val (leaf/2^j.val) j.val tree x
    (p.nodes ⟨htStart l+htL l+j.val,by have := htEnd l;omega⟩)) (Frames.asWide (loNode tip))
  return some root

noncomputable def verifyDecoded (msg : Message) (pk : PublicKey) (p : Wire.Decoded) : M (Option Unit) := do
  let a ← V3.Spec.queryH (_root_.Sparse2928.digestQ p.forest.toNat p.nonce msg)
  let some t := SampleTape.decode a | return none
  let r ← forest t p
  let result ← (List.finRange 4).foldlM (fun state l =>
    match state with
    | none => pure none
    | some root => upper p l (t.1.val/2^(_root_.Sparse2928.layerShift l)) root) (some r)
  return result.bind fun root => if V3.Spec.packNode16 (node129To128 root)=pk then some () else none

noncomputable def verify (m : Message) (pk : PublicKey) (w : Wire.Signature) : M (Option Unit) :=
  match Wire.decodeNodes w with
  | none => pure none
  | some p => verifyDecoded m pk p

theorem verify_invalid (m : Message) (pk : PublicKey) (w : Wire.Signature) (bad : Wire.decode w=none) :
    verify m pk w=pure none := by simp [verify,Wire.decodeNodes,bad]

end ShrincsGolfCandidate.Sparse2928.PublicVerify
#print axioms ShrincsGolfCandidate.Sparse2928.PublicVerify.verify
