import ShrincsGolfCandidate.Sparse2928.Proof.SparsePublicVerify

namespace ShrincsGolfCandidate.Sparse2928.PublicKeygen
open ShrincsGolf OracleComp V3.Requests PublicVerify
set_option maxHeartbeats 500000

def tip (sk : SecretKey) (i : Nat) (j : Fin 20) : M Node129 := do
  let root ← V3.Spec.queryH (Frames.seedRequest (Frames.seed sk) 0 3 i j.val 0)
  walk 0 3 i j.val 0 0 (loNode129 root) 70

def leaf (sk : SecretKey) (i : Nat) : M Node := do
  let ends ← gather 20 (tip sk i)
  let y ← V3.Spec.queryH (Frames.leafRequest 3 i 0 ends)
  return loNode y

/-- Consume a full level before constructing the next, in ascending native array order. -/
def reduce (level : Nat) : (n : Nat) → (Fin (2^n) → Node) → M Node
  | 0, row => pure (row 0)
  | n+1, row => do
    let next ← gather (2^n) fun j => do
      let b : Fin (2^(n+1)) := ⟨2*j.val,by rw [pow_succ];omega⟩
      let c : Fin (2^(n+1)) := ⟨2*j.val+1,by rw [pow_succ];omega⟩
      let y ← V3.Spec.queryH (Frames.pairRequest 2 3 j.val level 0 (Frames.asWide (row b)) (Frames.asWide (row c)))
      return loNode y
    reduce (level+1) n next

def keygen (sk : SecretKey) : M PublicKey := do
  let row ← gather 256 (fun j => leaf sk j.val)
  let root ← reduce 0 8 row
  return V3.Spec.packNode16 root

theorem eval_gather {α : Type} (h : Hash) (n : Nat) (f : Fin n → M α) :
    evalWithAnswerFn h (gather n f)=fun j => evalWithAnswerFn h (f j) := by
  induction n with
  | zero => funext j;exact j.elim0
  | succ n ih =>
    simp only [gather,evalWithAnswerFn_bind,evalWithAnswerFn_pure,ih]
    funext j;cases j using Fin.cases <;> rfl

theorem eval_tip (h : Hash) (sk : SecretKey) (i : Nat) (j : Fin 20) :
    evalWithAnswerFn h (tip sk i j)=Frames.topEnds h sk i j := by
  simp only [tip,evalWithAnswerFn_bind,eval_walk];rfl

theorem eval_leaf (h : Hash) (sk : SecretKey) (i : Nat) :
    evalWithAnswerFn h (leaf sk i)=Frames.topLeaf h sk i := by
  simp only [leaf,evalWithAnswerFn_bind,evalWithAnswerFn_pure,eval_gather,eval_tip];rfl

theorem eval_reduce (h : Hash) (sk : SecretKey) (n level : Nat) :
    evalWithAnswerFn h (reduce level n (fun j => Frames.topNode h sk level j.val))=
      Frames.topNode h sk (level+n) 0 := by
  induction n generalizing level with
  | zero => rfl
  | succ n ih =>
    simp only [reduce,evalWithAnswerFn_bind,eval_gather,evalWithAnswerFn_pure]
    rw [show level+(n+1)=level+1+n by omega]
    exact ih (level+1)

theorem eval_keygen (h : Hash) (sk : SecretKey) : evalWithAnswerFn h (keygen sk)=Frames.keygenF h sk := by
  simp only [keygen,evalWithAnswerFn_bind,evalWithAnswerFn_pure,eval_gather,eval_leaf]
  exact congrArg V3.Spec.packNode16 (eval_reduce h sk 8 0)

end ShrincsGolfCandidate.Sparse2928.PublicKeygen
#print axioms ShrincsGolfCandidate.Sparse2928.PublicKeygen.eval_keygen
