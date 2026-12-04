import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignControllerFrame
namespace ShrincsGolfCandidate.Sparse2928.SignController
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicSign
open _root_.Sparse2928.Digits
set_option maxHeartbeats 750000
set_option maxRecDepth 14500
def joined (acc:Acc)(l:Fin 4)(n:Nat)(out:Node129×List Node129):Acc:=⟨out.1,acc.nodes++out.2,Function.update acc.counters l n⟩
theorem previous (acc:Acc)(l:Fin 4)(n:Nat)(out:Node129×List Node129)(i:Fin 180)(h:i.val<acc.nodes.length):
    outputNode (joined acc l n out).nodes i=outputNode acc.nodes i:=by
  unfold outputNode joined;dsimp only;rw [List.getD_append _ _ _ _ h]
theorem openingLane (l:Fin 4)(j:Fin (htL l)): (Wire.lane (SignHtEnds.resultSlot j)).isSome=true:=by revert l j;decide +kernel

theorem placed (h:Hash)(sk:SecretKey)(l:Fin 4)(pos:Position)(ds:Fin (htL l)→Nat)
    (acc:Acc)(cnt:Nat)(i:Fin 180)(size:acc.nodes.length=SignTreeEntry.cursor l)
    (ix:SignTreeEntry.cursor l ≤ i.val)(bye:i.val<SignTreeEntry.cursor l+htL l+htH l):
    let y:=run h (htTree sk l (inner pos l) (address pos l) ds)
    outputNode (joined acc l cnt y).nodes i = y.2.getD (i.val-SignTreeEntry.cursor l) zero:=by
  intro y
  let a:=i.val-SignTreeEntry.cursor l
  let tg:Fin 1024:=⟨inner pos l,lt_of_lt_of_le (coord_small pos l) (SignHtResult.physical l).2.1⟩
  unfold outputNode joined;dsimp only
  rw [List.getD_append_right _ _ _ _ (by omega),size]
  by_cases cut:a<htL l
  · let d:Fin (htL l):=⟨a,cut⟩
    have idx:i=SignHtEnds.resultSlot d:=by apply Fin.ext;change i.val=SignTreeEntry.cursor l+a;dsimp [a];omega
    have some':(Wire.lane i).isNone=false:=by rw [idx,←Option.not_isSome,openingLane];rfl
    rw [some'];rfl
  · let j:=a-htL l
    have depth:j<htH l:=by dsimp [j,a] at *;omega
    have range:tg.val<2^(htH l):=(SignHtResult.physical l).2.2.2.1▸coord_small pos l
    have e:=SignHtMeaning.result h sk l (address pos l) (inner pos l) ds range
    have val:y.2.getD a zero=Frames.asWide (SignHtMeaning.row h sk l (address pos l) j (inner pos l/2^j^^^1)):=by
      change (run h (htTree ..)).2.getD a _=_
      rw [e,List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt cut),List.length_ofFn]
      simpa only [Nat.zero_add] using SignHtMeaning.auth_at h sk l (address pos l) (inner pos l) 0 (htH l) j depth
    change (if (Wire.lane i).isNone then Frames.asWide (node129To128 (y.2.getD a zero)) else y.2.getD a zero)=y.2.getD a zero
    rw [val];split <;> rfl

theorem store (h:Hash)(sk:SecretKey)(l:Fin 4)(p:Position)(ds:Fin (htL l)→Nat)(acc:Acc)(cnt:Nat)
    (s t:MachineState) (out:SignHtNative.Output s t l (run h (htTree sk l (inner p l) (address p l) ds)))
    (size:acc.nodes.length=SignTreeEntry.cursor l) (prev:∀ i:Fin 180,i.val<SignTreeEntry.cursor l→SignHtWalk.Stored s i (outputNode acc.nodes i))
    (i:Fin 180)(below:i.val<SignTreeEntry.cursor l+htL l+htH l):
    SignHtWalk.Stored t i (outputNode (joined acc l cnt (run h (htTree sk l (inner p l) (address p l) ds))).nodes i):=by
  let y:=run h (htTree sk l (inner p l) (address p l) ds)
  by_cases was:i.val<SignTreeEntry.cursor l
  · rw [previous _ _ _ _ _ (by omega)]
    intro k;exact (out.frame _ (SignHtResult.nodeOutside l i k (Or.inl was))).trans (prev i was k)
  · have le:=Nat.le_of_not_gt was
    rw [placed h sk l p ds acc cnt i size le below]
    have index:SignHtNative.startSlot l (i.val-SignTreeEntry.cursor l)=i:=by
      apply Fin.ext;change (SignTreeEntry.cursor l+(i.val-SignTreeEntry.cursor l))%180=i.val
      rw [Nat.add_sub_of_le le,Nat.mod_eq_of_lt i.isLt]
    have below':i.val-SignTreeEntry.cursor l<y.2.length:=by rw [out.length];omega
    have z:=out.field _ below';rw [index] at z;exact z
end ShrincsGolfCandidate.Sparse2928.SignController
#print axioms ShrincsGolfCandidate.Sparse2928.SignController.store
