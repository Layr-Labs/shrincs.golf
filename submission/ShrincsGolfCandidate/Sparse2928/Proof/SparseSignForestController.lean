import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignForestReturn
namespace ShrincsGolfCandidate.Sparse2928.SignForestReturn
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicSign

local instance (a:Word):Decidable (SignHtReturn.outside a):=by unfold SignHtReturn.outside;infer_instance

private theorem static_frame {s t:MachineState} {sk:SecretKey} {r:BitVec 128} {f:Nat}
    (frame:∀a:Word,SignHtReturn.outside a→t.getMem a=s.getMem a)
    (v:SignController.Static s sk r f):SignController.Static t sk r f:=by
  refine ⟨(frame _ (by decide)).trans v.keyPtr,(frame _ (by decide)).trans v.ctrPtr,(frame _ (by decide)).trans v.nodePtr,
    (frame _ (by decide)).trans v.secretLo,(frame _ (by decide)).trans v.secretHi,?_,?_,(frame _ (by decide)).trans v.ra,
    (frame _ (by decide)).trans v.out,(frame _ (by decide)).trans v.finalRa,?_⟩
  · intro i;apply Eq.trans _ (v.nonce i);apply frame;revert i;decide +kernel
  · apply Eq.trans _ v.digest;unfold MachineState.getWord32;rw [frame _ (by decide)]
  · intro a ha;exact (frame a (Or.inr (by omega))).trans (v.data a ha)

theorem controller (s:MachineState) (pos:Position) (root:Node) (sk:SecretKey) (r:BitVec 128) (f:Nat) (nodes:List Node129)
    (h:Input s pos root) (stat:SignController.Static s sk r f) (size:nodes.length=60)
    (values:∀ i:Fin 180,i.val<60→SignHtWalk.Stored s i (outputNode nodes i))
    (zero:∀j:Fin 4,s.getWord32 (SignWotsCall.addr j)=0):
    ∃ t,Steps Images.signImage s 36 36 t ∧ SignController.Header t pos 0 ∧
      SignController.Partial t sk r f ⟨Frames.asWide root,nodes,fun _=>0⟩ 60:=by
  obtain ⟨t,path,out⟩:=run s pos root h
  refine ⟨t,path,out.header,static_frame out.frame stat,⟨out.lo,out.hi,out.top⟩,size,?_,?_⟩
  · intro i hi k;apply Eq.trans _ (values i hi k);apply out.frame
    have safe:∀(i:Fin 180)(k:Fin 3),0xffe0f0≤(SignHtWalk.lane i k).toNat:=by decide +kernel
    exact Or.inr (safe i k)
  · intro j;apply Eq.trans _ (zero j);unfold MachineState.getWord32;rw [out.frame _ ?_]
    revert j;decide +kernel
end ShrincsGolfCandidate.Sparse2928.SignForestReturn
#print axioms ShrincsGolfCandidate.Sparse2928.SignForestReturn.controller
