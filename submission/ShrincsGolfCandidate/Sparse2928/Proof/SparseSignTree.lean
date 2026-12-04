import ShrincsGolfCandidate.Sparse2928.Proof.SparsePublicKeygen

namespace ShrincsGolfCandidate.Sparse2928.PublicSign
open ShrincsGolf OracleComp V3.Requests PublicVerify
set_option maxHeartbeats 600000

abbrev Label := Node129
abbrev Table := Nat → Label
def zero : Label := (0,0,0)
def extend {α : Type} (d : α) {n : Nat} (xs : Fin n → α) (i : Nat) :=
  if h : i<n then xs ⟨i,h⟩ else d

theorem extend_at {α : Type} (d : α) {n : Nat} (xs : Fin n → α) (i : Fin n) :
    extend d xs i.val = xs i := dif_pos i.isLt

/-- Keep an intermediate label without introducing a second traversal or hash query. -/
def expose (kind layer index digit : Nat) (address : BitVec 64) (input : Label)
    (length remainder : Nat) : M (Label × Label) := do
  let start := length-remainder
  let opening ← walk kind layer index digit address 0 input start
  let tip ← walk kind layer index digit address start opening (length-start)
  return (tip,opening)

theorem eval_expose (h : Hash) (kind layer index digit : Nat) (address : BitVec 64)
    (input : Label) (length remainder : Nat) :
    evalWithAnswerFn h (expose kind layer index digit address input length remainder) =
    (Frames.walk h kind layer index digit address 0 input length,
     Frames.walk h kind layer index digit address 0 input (length-remainder)) := by
  simp only [expose,evalWithAnswerFn_bind,evalWithAnswerFn_pure,eval_walk]
  apply congrArg (fun x => (x, Frames.walk h kind layer index digit address 0 input (length-remainder)))
  have eq := Frames.walk_add h kind layer index digit address input 0 (length-remainder) (length-(length-remainder))
  simpa only [Nat.zero_add,Nat.add_sub_of_le (Nat.sub_le _ _)] using eq

theorem replay_expose (h : Hash) (kind layer index digit : Nat) (address : BitVec 64)
    (input : Label) (length remainder : Nat) (ok : remainder≤length) :
    let p := evalWithAnswerFn h (expose kind layer index digit address input length remainder)
    evalWithAnswerFn h (walk kind layer index digit address (length-remainder) p.2 remainder)=p.1 := by
  simp only [eval_expose,eval_walk]
  have eq := Frames.walk_add h kind layer index digit address input 0 (length-remainder) remainder
  simpa only [Nat.zero_add,Nat.sub_add_cancel ok] using eq

/-- A binary level produces all its vertices in native ascending-index order. The signer
retains the one sibling at this level and passes the full level to the next iteration. -/
def merkle (kind layer : Nat) (address : BitVec 64) (level : Nat) :
    (height : Nat) → Nat → Table → M (Label × List Label)
  | 0,_,xs => pure (xs 0,[])
  | n+1,index,xs => do
    let ys ← gather (2^n) fun j => parent kind layer (2*j.val) level address (xs (2*j.val)) (xs (2*j.val+1))
    let (root,tail) ← merkle kind layer address (level+1) n (index/2) (extend zero ys)
    return (root,xs (index^^^1)::tail)

open _root_.Sparse2928.Digits

def htLeaf (sk : SecretKey) (l : Fin 4) (address : BitVec 64) (index : Nat)
    (digits : Fin (htL l) → Nat) : M (Label × (Fin (htL l) → Label)) := do
  let xs ← gather (htL l) fun j => do
    let a ← V3.Spec.queryH (Frames.seedRequest (Frames.seed sk) 0 l.val index j.val address)
    expose 0 l.val index j.val address (loNode129 a) (htW l-1) (digits j)
  let v ← V3.Spec.queryH (Frames.leafRequest l.val index address (fun j=>(xs j).1))
  return (Frames.asWide (loNode v),fun j=>(xs j).2)

def htTree (sk : SecretKey) (l : Fin 4) (index : Nat) (address : BitVec 64)
    (digits : Fin (htL l) → Nat) : M (Label × List Label) := do
  let leaves ← gather (2^htH l) fun j=>htLeaf sk l address j.val digits
  let (root,path) ← merkle 2 l.val address 0 (htH l) index (extend zero (fun j=>(leaves j).1))
  let openings := (extend (fun _=>zero) (fun j=>(leaves j).2) index)
  return (root,List.ofFn openings ++ path)

end ShrincsGolfCandidate.Sparse2928.PublicSign
