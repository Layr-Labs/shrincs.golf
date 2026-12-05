import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignRowAdvance
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignCrownComplete
namespace ShrincsGolfCandidate.Sparse2928.SignRowTransitions
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicSign
set_option maxHeartbeats 700000
set_option maxRecDepth 14500
abbrev W:=BitVec.ofNat 64
def openWord(s:MachineState)(i:Fin 256)(node:Node129):Prop:=∀k:Fin 3,s.getMem (SignForestCopyTable.word i.val k)=SignCrownPair.which node k
def important(a:Word):=SignForestCopyTable.outside a ∧ SignRowConfig.outside a
structure Next(s t v:MachineState)(r:Fin 11):Prop where
  config:SignRowConfig.Output v t (SignRowAdvance.pred r)
  fixed:SignRowStart.Fixed t
  roots(j:Fin 256)(k:Fin 3):t.getMem (SignCrownPair.lane j.val k.val)=s.getMem (SignForestCopyTable.word j.val k)
  mem(a:Word):important a→t.getMem a=s.getMem a

theorem descend (s:MachineState) (r:Fin 11) (positive:r.val≠0) (ins:SignRowAdvance.Input s r):
    ∃ k c t v,Steps Images.signImage s k c t ∧ k≤36959 ∧ c≤36975 ∧ Next s t v r:=by
  obtain ⟨v,begin,vv⟩:=SignRowAdvance.run s r ins
  obtain ⟨k,c,t,path,kb,cb,cfg⟩:=SignRowConfig.run v (SignRowAdvance.pred r) (vv.next positive)
  refine ⟨_,_,t,v,begin.trans path,by omega,by omega,⟨cfg,SignRowStart.fixed_after cfg vv.fixed,?_,?_⟩⟩
  · intro j w
    have safe:∀(j:Fin 256)(k:Fin 3),0xffaae8<(SignCrownPair.lane j.val k.val).toNat:=by decide +kernel
    exact (cfg.stable _ (Or.inr (safe j w))).trans (vv.table j w)
  · intro a h;exact (cfg.stable a h.2).trans (vv.mem _ h.1)

private theorem immutable {s t:MachineState} {sk r f}
    (mem:∀a:Word,SignForestCopyTable.outside a→t.getMem a=s.getMem a) (v:SignController.Static s sk r f):
    SignController.Static t sk r f:=by
  have high(a:Word)(ha:0xffdc98≤a.toNat):SignForestCopyTable.outside a:=Or.inr ha
  refine ⟨(mem _ (high _ (by decide))).trans v.keyPtr,(mem _ (high _ (by decide))).trans v.ctrPtr,(mem _ (high _ (by decide))).trans v.nodePtr,
    (mem _ (Or.inl (by decide))).trans v.secretLo,(mem _ (Or.inl (by decide))).trans v.secretHi,?_,?_,(mem _ (high _ (by decide))).trans v.ra,
    (mem _ (high _ (by decide))).trans v.out,(mem _ (high _ (by decide))).trans v.finalRa,fun a ha=>(mem a (high a (by omega))).trans (v.data a ha)⟩
  · intro i;apply Eq.trans _ (v.nonce i);apply mem;apply high;revert i;decide +kernel
  · apply Eq.trans _ v.digest;unfold MachineState.getWord32;rw [mem _ (high _ (by decide))]

theorem finish (s:MachineState)(h:Hash)(off:Nat)(sk:SecretKey)(r:BitVec 128)(f:Nat)(pos:Position)(i:Fin 64)
    (roots:Table)(old:List Node129)(ins:SignRowAdvance.Input s 0)(who:s.getWord32 0xffdfa0=BitVec.ofNat 32 i.val)
    (position:s.getMem 0xffdf98=W pos.val)(nodes:∀j:Fin 64,openWord s ⟨j.val,by have:=j.isLt;omega⟩ (roots j.val))
    (narrow:∀j,Narrow (roots j))(size:old.length=54)
    (opening:∀j:Fin 180,j.val<54→SignHtWalk.Stored s j (outputNode old j))
    (static:SignController.Static s sk r f)(zero:∀j:Fin 4,s.getWord32 (SignWotsCall.addr j)=0):
    let y:=SignCrownFrame.model h (W pos.val) roots i
    ∃t,Trace Images.signImage (fun _=>h) off s 39395 47522 63 63 t ∧ SignController.Header t pos 0 ∧
      SignController.Partial t sk r f ⟨y.1,old++y.2,fun _=>0⟩ 60:=by
  intro y
  obtain ⟨v,path,d⟩:=SignRowAdvance.run s 0 ins
  have after(a:Word)(a0:0xffdc98≤a.toNat):v.getMem a=s.getMem a:=d.mem a (Or.inr a0)
  have who':v.getWord32 0xffdfa0=BitVec.ofNat 32 i.val:=by
    apply Eq.trans _ who;unfold MachineState.getWord32;rw [after _ (by decide)]
  have c:SignCrownComplete.Input v sk r f pos i roots old:=by
    refine ⟨d.pc,d.stack,d.fixed.hash,d.fixed.reader,d.nodePtr,(after _ (by decide)).trans position,who',d.fixed.rootDst,
      d.fixed.returnPc,?_,immutable d.mem static,size,?_,?_⟩
    · intro j hj k;let w:Fin 64:=⟨j,hj⟩
      exact (d.table ⟨j,by change j<64 at hj;omega⟩ k).trans (nodes w k)
    · intro j hj k;apply Eq.trans _ (opening j hj k);apply after;revert j k;decide +kernel
    · intro j;apply Eq.trans _ (zero j);unfold MachineState.getWord32;rw [after _ ?_];revert j;decide +kernel
  obtain ⟨t,real,head,out⟩:=SignCrownComplete.run h off v sk r f pos i roots old narrow c
  exact ⟨t,Trace.ordinary path real,head,out⟩
end ShrincsGolfCandidate.Sparse2928.SignRowTransitions
#print axioms ShrincsGolfCandidate.Sparse2928.SignRowTransitions.descend
#print axioms ShrincsGolfCandidate.Sparse2928.SignRowTransitions.finish
