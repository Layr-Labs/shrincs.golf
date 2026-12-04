import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtLeaves
import ShrincsGolfCandidate.Sparse2928.Proof.SparseHtReplay
namespace ShrincsGolfCandidate.Sparse2928.SignHtMeaning
open ShrincsGolf RiscvZkvm.Rv64 V3 Requests PublicSign PublicVerify
open _root_.Sparse2928.Digits
set_option maxRecDepth 9000
set_option maxHeartbeats 600000

theorem tip (h:Hash) (n:Nat) (sk:SecretKey) (l:Fin 4) (i:Nat) (ds:Fin (htL l)→Fin 71) (pick:Bool) (tree:Word) (j:Fin (htL l)):
    (SignHtEnds.arms (fun _=>h) n sk l i ds pick tree j).1=chainRoot h sk l tree i j:=by
  unfold SignHtEnds.arms SignHtTip.words
  rw [SignHtWalk.iterate_value];rfl

theorem opening (h:Hash) (n:Nat) (sk:SecretKey) (l:Fin 4) (tg:Fin 1024) (ds:Fin (htL l)→Fin 71) (tree:Word) (j:Fin (htL l)):
    SignHtLeaves.openedAt (fun _=>h) n sk l tg tree ds j=some (chainOpen h sk l tree tg.val (fun k=>(ds k).val) j):=by
  unfold SignHtLeaves.openedAt SignHtEnds.arms SignHtTip.words
  rw [SignHtWalk.iterate_value]
  simp only [if_true,Nat.zero_add,show 0<((SignHtEnds.length l).val-(ds j).val)+1 by omega,
    show (SignHtEnds.length l).val-(ds j).val+1≤(SignHtEnds.length l).val+1 by omega,and_self,Nat.add_sub_cancel]
  rfl

theorem leaf (h:Hash) (n:Nat) (sk:SecretKey) (l:Fin 4) (tg i:Fin 1024) (tree:Word) (ds:Fin (htL l)→Fin 71):
    Frames.asWide (SignHtLeaves.leafAt (fun _=>h) n sk l tg tree ds i)=leafLabel h sk l tree i.val:=by
  unfold SignHtLeaves.leafAt SignHtLeafRound.leafOn leafLabel
  apply congrArg (fun f : Fin (htL l)→Node129=>Frames.asWide (loNode (h (Frames.leafRequest l.val i.val tree f))))
  funext j;exact tip h _ sk l i.val ds _ tree j
end ShrincsGolfCandidate.Sparse2928.SignHtMeaning
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtMeaning.opening
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtMeaning.leaf
