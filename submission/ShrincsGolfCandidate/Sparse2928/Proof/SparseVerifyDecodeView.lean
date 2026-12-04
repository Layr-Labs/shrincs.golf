import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeComplete
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeReadback
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodeView
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon VerifyDecodeReadback VerifyDecodeGather VerifyDecodePut
open VerifyDecodeDivWord (W)
set_option maxRecDepth 9000
set_option maxHeartbeats 750000

structure Reader (s : MachineState) (c : DigestGate.Coordinates) : Prop extends Route s c where
  middle : ∀ (j : Fin 10) (k : Fin 5), (s.getWord32 (slot j.val k.val)).toNat=(RankedWords.middle (c.2.2.2.2.1 j)).val k
  terminal : ∀ k : Fin 4, (s.getWord32 (slot 10 k.val)).toNat=(RankedWords.terminal c.2.2.2.2.2).val k

private theorem ofFnGet (n : Nat) (f : Fin n→Nat) (k : Fin n) : (List.ofFn f).getD k.val 0=f k := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp)]
  simp
private theorem small (a : Nat) (bound:a<2^32) : ((W a).truncate 32).toNat=a := by
  simp [BitVec.truncate,BitVec.toNat_ofNat];exact bound

theorem view (d : BitVec 256) (c : DigestGate.Coordinates) (t : MachineState)
    (hd:DigestGate.read d=some c) (h:VerifyDecodeComplete.Materialized d c t) : Reader t c := by
  obtain ⟨u,route,mem⟩:=h
  have old (i : Fin 25) : t.getWord32 (lane i)=u.getWord32 (lane i) :=
    (congrArg (fun m=>read32 m (lane i)) mem).trans (header_word u.mem _ i)
  have pos : t.getMem 0xffeb08=u.getMem 0xffeb08 :=
    (congrFun mem _).trans (VerifyDecodeMatrixFrame.matrix _ _ 0 11 (by decide) _ (Or.inl (by decide)))
  have ownerA : ∀ j : Fin 11,lane (⟨3+j.val,by omega⟩ : Fin 25)=BitVec.ofNat 64 (0xffeb08+12+4*j.val) :=by decide +kernel
  have edgeA : ∀ j : Fin 11,lane (⟨14+j.val,by omega⟩ : Fin 25)=BitVec.ofNat 64 (0xffeb08+56+4*j.val) :=by decide +kernel
  have words (j : Fin 11) (k : Fin 5) (hk:k.val<count j.val) :
      t.getWord32 (slot j k)=(W ((Expected.row d j.val).getD k.val 0)).truncate 32 :=
    (congrArg (fun m=>read32 m (slot j k)) mem).trans (raw _ d j k hk)
  refine ⟨⟨pos.trans route.pos,(congrArg BitVec.toNat (old 2)).trans route.initial,?_,?_⟩,?_,?_⟩
  · intro j;rw [←ownerA j]
    exact (congrArg BitVec.toNat (old _)).trans (by rw [ownerA];exact route.owners j)
  · intro j;rw [←edgeA j]
    exact (congrArg BitVec.toNat (old _)).trans (by rw [edgeA];exact route.edges j)
  · intro j k
    have h := words j.castSucc k (by change k.val < (if j.val=10 then 4 else 5);rw [if_neg (Nat.ne_of_lt j.isLt)];exact k.isLt)
    change t.getWord32 (slot j.val k.val)=(W ((Expected.row d j.val).getD k.val 0)).truncate 32 at h
    rw [h,Expected.middle hd j]
    have bound := (RankedWords.middle (c.2.2.2.2.1 j)).property.1 k
    rw [ofFnGet];apply small
    change _≤6 at bound;omega
  · intro k
    have h:=words 10 k.castSucc k.isLt
    change t.getWord32 (slot 10 k.val)=(W ((Expected.row d 10).getD k.val 0)).truncate 32 at h
    rw [h,Expected.terminal hd]
    have bound := (RankedWords.terminal c.2.2.2.2.2).property.1 k
    rw [ofFnGet];apply small
    unfold RankedWords.terminalCaps at bound;split at bound <;> omega
end ShrincsGolfCandidate.Sparse2928.VerifyDecodeView
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyDecodeView.view
