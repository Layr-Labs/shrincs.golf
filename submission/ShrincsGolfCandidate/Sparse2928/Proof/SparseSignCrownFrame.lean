import ShrincsGolfCandidate.Sparse2928.Proof.SparseTopRoot
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignCrownMeaning
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignForestController
namespace ShrincsGolfCandidate.Sparse2928.SignCrownFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicSign SignCrownReduce
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
def outside (a:Word):=SignCrownParents.protectedMem a ∧ ∀ l:Fin 6,disj a l
local instance (a:Word):Decidable (outside a):=by
  unfold outside SignCrownParents.protectedMem SignCrownPair.area disj SignHtWalk.nonlane;infer_instance
theorem notsig (a:Word) (hi:0xfffdf0≤a.toNat):outside a:=by
  refine ⟨⟨⟨Or.inr (by change 0xffdcf8≤a.toNat;omega),Or.inr (by change 0xffab38≤a.toNat;omega)⟩,Or.inr (by omega)⟩,?_⟩
  intro l k ne
  have lim:∀(l:Fin 6)(k:Fin 3),(SignHtWalk.lane (SignCrownAuth.field l) k).toNat<0xfffdf0:=by decide +kernel
  have:=lim l k;rw [←ne] at this;omega
theorem unchanged {s t sk r f} (mem:∀a:Word,outside a→t.getMem a=s.getMem a)
    (h:SignController.Static s sk r f): SignController.Static t sk r f:=by
  refine ⟨(mem _ (by decide +kernel)).trans h.keyPtr,(mem _ (by decide +kernel)).trans h.ctrPtr,
    (mem _ (by decide +kernel)).trans h.nodePtr,(mem _ (by decide +kernel)).trans h.secretLo,
    (mem _ (by decide +kernel)).trans h.secretHi,?_,?_,(mem _ (by decide +kernel)).trans h.ra,
    (mem _ (by decide +kernel)).trans h.out,(mem _ (by decide +kernel)).trans h.finalRa,fun a ha=>(mem a (notsig a ha)).trans (h.data a ha)⟩
  · intro i;apply Eq.trans _ (h.nonce i);apply mem;revert i;decide +kernel
  · apply Eq.trans _ h.digest;unfold MachineState.getWord32;rw [mem _ (by decide +kernel)]
theorem counters {s t:MachineState} (mem:∀a:Word,outside a→t.getMem a=s.getMem a)
    (h:∀ j:Fin 4,s.getWord32 (SignWotsCall.addr j)=0):∀ j:Fin 4,t.getWord32 (SignWotsCall.addr j)=0:=by
  intro j;apply Eq.trans _ (h j);unfold MachineState.getWord32;rw [mem _ ?_];revert j;decide +kernel
theorem prior (i:Fin 180) (hi:i.val<54) (k:Fin 3):outside (SignHtWalk.lane i k):=by revert i k;decide +kernel
theorem positions:outside 0xffa9d0 ∧ outside 0xffded8 ∧ outside 0xffdf98:=by decide +kernel
def model (h:Hash) (tree:Word) (old:Table) (i:Fin 64):=PublicSign.run h (merkle 6 0 tree 0 6 i.val old)

theorem fields (h:Hash) (off:Nat) (i:Fin 64) (tree:Word) (old:Table) (narrow:∀ j,Narrow (old j))
    (prefixNodes:List Node129) (size:prefixNodes.length=54) (s t:MachineState)
    (priorNodes:∀ j:Fin 180,j.val<54→SignHtWalk.Stored s j (outputNode prefixNodes j))
    (mem:∀a:Word,outside a→t.getMem a=s.getMem a)
    (newNodes:∀l:Fin 6,SignHtWalk.Stored t (SignCrownAuth.field l) (row (fun _=>h) off tree old l.val (SignCrownAuth.sibling i l)))
    (j:Fin 180) (small:j.val<60):
    SignHtWalk.Stored t j (outputNode (prefixNodes++(model h tree old i).2) j):=by
  let y:=model h tree old i
  by_cases was:j.val<54
  · unfold outputNode;rw [List.getD_append _ _ _ _ (by omega)]
    intro k;exact (mem _ (prior j was k)).trans (priorNodes j was k)
  · let l:Fin 6:=⟨j.val-54,by omega⟩
    have same:SignCrownAuth.field l=j:=by apply Fin.ext;change 54+(j.val-54)=j.val;omega
    have all:=merkle_narrow h 6 0 tree 0 6 i.val old (Or.inr rfl) narrow
    have typed:y=(row (fun _=>h) off tree old 6 0,SignCrownMeaning.auth h off tree old i.val 0 6):=SignCrownMeaning.result h off tree old i
    have sz:y.2.length=6:=by rw [typed];exact SignCrownMeaning.size ..
    have at':y.2.getD l.val zero=row (fun _=>h) off tree old l.val (SignCrownAuth.sibling i l):=by rw [typed];exact SignCrownMeaning.value ..
    have nar:Narrow (y.2.getD l.val zero):=by
      have limit:l.val<y.2.length:=sz.symm▸l.isLt
      rw [List.getD_eq_getElem _ _ limit];exact all.2 _ (List.getElem_mem limit)
    have hnode:outputNode (prefixNodes++y.2) j=y.2.getD l.val zero:=by
      unfold outputNode;rw [List.getD_append_right _ _ _ _ (by omega),size]
      change (if (Wire.lane j).isNone then Frames.asWide (node129To128 (y.2.getD l.val zero)) else y.2.getD l.val zero)=_
      split
      · exact narrow_reset _ nar
      · rfl
    change SignHtWalk.Stored t j (outputNode (prefixNodes++y.2) j)
    rw [hnode,at',←same];exact newNodes l
end ShrincsGolfCandidate.Sparse2928.SignCrownFrame
#print axioms ShrincsGolfCandidate.Sparse2928.SignCrownFrame.fields
