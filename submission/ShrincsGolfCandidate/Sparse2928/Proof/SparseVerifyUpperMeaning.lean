import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperBody
import ShrincsGolfCandidate.Sparse2928.Proof.SparsePublicKeygen
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperBody
open ShrincsGolf OracleComp V3 Rv Requests
open _root_.Sparse2928.Digits VerifyUpperGather VerifyUpperClimb
set_option maxRecDepth 16000
set_option maxHeartbeats 950000

private theorem one (h:Hash) (n l i j:Nat) (a:Word) (k:Nat) (x:Node129) (d:Nat):
    evalWithAnswerFn h (PublicVerify.walk 0 l i j a k x d)=VerifyUpperChain.chainOn (fun _=>h) n l i j a k x d := by
  induction d generalizing n k x with
  | zero=>rfl
  | succ d ih=>
    rw [PublicVerify.walk,evalWithAnswerFn_bind,VerifyUpperChain.chainOn]
    exact ih (n+1) (k+1) _

def chain (p:Wire.Decoded) (l:Fin 4) (leaf:Nat) (tree lo hi:Word) (j:Fin (htL l)):PublicVerify.M Node129:=
  let e:=extractDigit l lo hi j
  PublicVerify.walk 0 l.val leaf j.val tree (htW l-1-e) (p.nodes (VerifyUpperRound.nix j)) e

theorem eval_ends (h:Hash) (n:Nat) (p:Wire.Decoded) (l:Fin 4) (leaf:Nat) (tree lo hi:Word):
    evalWithAnswerFn h (PublicVerify.gather (htL l) (chain p l leaf tree lo hi))=
    ends (fun _=>h) n p l leaf tree lo hi := by
  rw [PublicKeygen.eval_gather];funext j;apply one

def accepted (p:Wire.Decoded) (l:Fin 4) (leaf:Nat) (tree lo hi:Word):PublicVerify.M (Option Node129):=do
  let e ← PublicVerify.gather (htL l) (chain p l leaf tree lo hi)
  let y ← Spec.queryH (Frames.leafRequest l.val leaf tree e)
  let r ← (List.finRange (htH l)).foldlM (branch p l leaf tree) (Frames.asWide (loNode y))
  pure (some r)

theorem eval_accepted (h:Hash) (n:Nat) (p:Wire.Decoded) (l:Fin 4) (leaf:Nat) (tree lo hi:Word):
    evalWithAnswerFn h (accepted p l leaf tree lo hi)=some (output (fun _=>h) n p l leaf tree lo hi) := by
  unfold accepted
  rw [evalWithAnswerFn_bind,eval_ends h n,evalWithAnswerFn_bind,evalWithAnswerFn_bind,
      eval_root h (n+calls l lo hi (htL l)+1),evalWithAnswerFn_pure]
  rfl

theorem upper (h:Hash) (n:Nat) (p:Wire.Decoded) (l:Fin 4) (treeIndex:Nat) (cur:Node129):
    let leaf:=treeIndex%2^(htH l)
    let tree:=BitVec.ofNat 64 (treeIndex/2^(htH l))
    let a:=h (_root_.Sparse2928.wordQ l leaf (PublicVerify.counter p l) tree (PublicVerify.flatten cur))
    let lo:=a.extractLsb' 0 64
    let hi:=a.extractLsb' 64 64
    evalWithAnswerFn h (PublicVerify.upper p l treeIndex cur)=
      if wotsAccept l lo hi then some (output (fun _=>h) n p l leaf tree lo hi) else none := by
  intro leaf tree a lo hi
  unfold PublicVerify.upper
  rw [evalWithAnswerFn_bind]
  change evalWithAnswerFn h (if !wotsAccept l lo hi then pure none else accepted p l leaf tree lo hi)=_
  cases ok:wotsAccept l lo hi
  · rfl
  · exact eval_accepted h n p l leaf tree lo hi

end ShrincsGolfCandidate.Sparse2928.VerifyUpperBody
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperBody.upper
