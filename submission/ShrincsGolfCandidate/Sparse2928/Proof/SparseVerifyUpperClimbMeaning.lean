import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperClimb
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperClimb
open ShrincsGolf V3 Rv Requests OracleComp
open _root_.Sparse2928.Digits VerifyUpperParent
set_option maxRecDepth 12000
set_option maxHeartbeats 700000

def branch (p:Wire.Decoded) (l:Fin 4) (leaf:Nat) (tree:Word) (acc:Node129) (j:Fin (htH l)) :
    PublicVerify.M Node129 := PublicVerify.parent 2 l.val (ix leaf j.val) j.val tree acc (p.nodes (sibling l j))

private theorem eval_branch (h:Hash) (p:Wire.Decoded) (l:Fin 4) (leaf:Nat) (tree:Word)
    (acc:Node129) (j:Fin (htH l)):
    evalWithAnswerFn h (branch p l leaf tree acc j) =
      let i:=ix leaf j.val
      let sib:=p.nodes (sibling l j)
      Frames.asWide (loNode (h (Frames.pairRequest 2 l.val (i/2) j.val tree
        (kid (test i) acc sib) (kid2 (test i) acc sib)))) := by
  have ordered (i:Nat) (x y:Node129):
      PublicVerify.ordered i x y=(kid (test i) x y,kid2 (test i) x y):=by
    by_cases even:i%2=0 <;> simp [PublicVerify.ordered,test,kid,kid2,even]
  unfold branch PublicVerify.parent
  rw [ordered,evalWithAnswerFn_bind]
  rfl

private def levels (l:Fin 4) (n:Nat) (hn:n≤htH l):List (Fin (htH l)) :=
  (List.finRange n).map (Fin.castLE hn)

private theorem levels_next (l:Fin 4) (n:Nat) (h:n+1≤htH l):
    levels l (n+1) h=levels l n (by omega)++[⟨n,h⟩] := by
  unfold levels
  rw [List.finRange_succ_last,List.map_append,List.map_map]
  rfl

private theorem eval_levels (h:Hash) (index:Nat) (p:Wire.Decoded) (l:Fin 4) (leaf:Nat) (tree:Word)
    (initial:Node129) (n:Nat) (bound:n≤htH l):
    evalWithAnswerFn h ((levels l n bound).foldlM (branch p l leaf tree) initial)=
      root (fun _=>h) index p l leaf tree initial n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [levels_next,List.foldlM_append,evalWithAnswerFn_bind,ih, List.foldlM_cons,
      evalWithAnswerFn_bind,List.foldlM_nil,evalWithAnswerFn_pure,eval_branch]
    simp only [root,show n<htH l by omega,dif_pos]

theorem eval_root (h:Hash) (index:Nat) (p:Wire.Decoded) (l:Fin 4) (leaf:Nat) (tree:Word) (initial:Node129):
    evalWithAnswerFn h ((List.finRange (htH l)).foldlM (branch p l leaf tree) initial)=
      root (fun _=>h) index p l leaf tree initial (htH l) := by
  have all:levels l (htH l) le_rfl=List.finRange (htH l):=by simp [levels]
  simpa only [all] using eval_levels h index p l leaf tree initial (htH l) le_rfl

end ShrincsGolfCandidate.Sparse2928.VerifyUpperClimb
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperClimb.eval_root
