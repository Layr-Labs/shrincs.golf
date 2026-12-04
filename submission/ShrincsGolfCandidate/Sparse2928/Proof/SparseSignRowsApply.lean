import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignRowsMeaning
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignRowsFrame
namespace ShrincsGolfCandidate.Sparse2928.SignRowsApply
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicSign PublicVerify VerifyForestRows
set_option maxRecDepth 15000
set_option maxHeartbeats 900000

def Prefix(s:MachineState)(xs:List Label):Prop:=∀j:Fin 180,j.val<xs.length→SignHtWalk.Stored s j (outputNode xs j)
structure Start(s:MachineState)(sk:SecretKey)(salt:BitVec 128)(f:Nat)(co:DigestGate.Coordinates)(r:Fin 11)(src:Table)(previous:List Label):Prop where
  base:SignOwnerConfig.Base s sk co r src
  common:SignRowsFrame.Common s sk salt f co
  saved:SignRowsFrame.Saved s
  size:previous.length=baseSlot r.val
  prefixNodes:Prefix s previous

theorem append {s t:MachineState}{r:Fin 11}{before add:List Label}
    (prefixNodes:Prefix s before)(size0:before.length=baseSlot r.val)(size1:add.length=depth r.val+1)
    (ss:SignGuardReduce.Slots s t (SignGuardIdeal.slice r True add)):Prefix t (before++add):=by
  intro j hj k
  have lim:(before++add).length≤54:=by rw [List.length_append,size0,size1];have:=SignRowsMeaning.sizes r;omega
  have fixedLane:(Wire.lane j).isNone=false:=by unfold Wire.lane;rw [dif_pos (lt_of_lt_of_le hj lim)];rfl
  have eq:=ss j k
  by_cases lt:j.val<before.length
  · have none:SignGuardIdeal.slice r True add j=none:=by unfold SignGuardIdeal.slice;rw [if_neg (by omega)]
    rw [none] at eq
    unfold outputNode;rw [List.getD_append _ _ _ _ lt]
    exact eq.trans (prefixNodes j lt k)
  · have la:baseSlot r.val≤j.val:=by omega
    have hget:j.val-baseSlot r.val<add.length:=by rw [List.length_append] at hj;omega
    have some':SignGuardIdeal.slice r True add j=some (add.getD (j.val-baseSlot r.val) zero):=by
      unfold SignGuardIdeal.slice;rw [if_pos ⟨trivial,la⟩,List.getElem?_eq_getElem hget,List.getD_eq_getElem _ _ hget]
    rw [some'] at eq
    unfold outputNode;rw [fixedLane,List.getD_append_right _ _ _ _ (by omega),size0];exact eq

structure End(s:MachineState)(sk:SecretKey)(salt:BitVec 128)(f:Nat)(co:DigestGate.Coordinates)(r:Fin 11)(v:Table×List Label):Prop where
  args:SignRowAdvance.Input s r
  roots(j:Fin 256):j.val<(SignOwnerConfig.count r).val→SignRowTransitions.openWord s j (v.1 j.val)
  common:SignRowsFrame.Common s sk salt f co
  prefixNodes:Prefix s v.2
  size:v.2.length=baseSlot r.val+depth r.val+1

theorem doRow (cert:SignOwnersRow.Contract)(h:Hash)(off:Nat)(s:MachineState)(sk:SecretKey)(salt:BitVec 128)
    (f:Nat)(co:DigestGate.Coordinates)(r:Fin 11)(src:Table)(previous:List Label)(st:Start s sk salt f co r src previous):
    let y:=SignOwnersRow.value h sk co r src
    ∃ t k c,Trace Images.signImage (fun _=>h) off s k c (SignOwnersRow.cost r) (SignOwnersRow.cost r) t ∧ k≤40960000 ∧ c≤40960000 ∧
      End t sk salt f co r (y.1,previous++y.2):=by
  intro y
  obtain ⟨t,k,c,path,ks,cs,inp,roots,sz,slots,mem⟩:=cert h off s sk co r src st.base st.saved.digit st.saved.edge st.saved.owner
  have cnt:(SignOwnerConfig.count r).val≤256:=by clear * - r;revert r;decide +kernel
  have outside:SignRowsFrame.preserve s t:=by
    intro a hr;apply mem;unfold SignRowsFrame.keep SignOwnerConfig.lasting SignOwnerConfig.safe at *;repeat' constructor <;> omega
  have measured:y.2.length=depth r.val+1:=sz
  exact ⟨t,k,c,path,by omega,by omega,⟨inp,roots,SignRowsFrame.moved outside st.common,
    append st.prefixNodes st.size sz slots,by simp only [List.length_append,st.size,measured];omega⟩⟩

theorem next (s:MachineState)(sk:SecretKey)(salt:BitVec 128)(f:Nat)(co:DigestGate.Coordinates)(r:Fin 11)(v:Table×List Label)
    (hi:r.val≠0)(out:End s sk salt f co r v):
    ∃t k c,Steps Images.signImage s k c t ∧ k≤36959 ∧ c≤36975 ∧ Start t sk salt f co (SignRowAdvance.pred r) v.1 v.2:=by
  obtain ⟨u,copy,m⟩:=SignRowAdvance.run s r out.args
  have seed:=m.next hi
  obtain ⟨k,c,t,path,ks,cs,cfg⟩:=SignRowConfig.run u _ seed
  have mem(a:Word)(good:SignRowTransitions.important a):t.getMem a=s.getMem a:=(cfg.stable _ good.2).trans (m.mem _ good.1)
  have common:=SignRowsFrame.moved (SignRowsFrame.continued mem) out.common
  have small:(SignOwnerConfig.count r).val=256:=by simp only [SignOwnerConfig.count,if_neg hi]
  refine ⟨t,_,_,copy.trans path,by omega,by omega,⟨⟨(cfg.fixed _ rfl).trans seed.stack,SignRowStart.fixed_after cfg m.fixed,
    common.fields,common.fixed.secretLo,common.fixed.secretHi,?_,⟨u,cfg⟩⟩,common,SignRowsFrame.saved cfg seed,
    out.size.trans (SignRowsMeaning.nextSize r hi),?_⟩⟩
  · intro i k
    have good:∀(i:Fin 256)(k:Fin 3),0xffaae8<(SignCrownPair.lane i.val k.val).toNat:=by decide +kernel
    exact (cfg.stable _ (Or.inr (good i k))).trans ((m.table i k).trans (out.roots i (small.symm▸i.isLt) k))
  · intro i hei k
    have safe:∀(i:Fin 180)(k:Fin 3),SignRowTransitions.important (SignHtWalk.lane i k):=by unfold SignRowTransitions.important SignForestCopyTable.outside SignRowConfig.outside;decide +kernel
    exact (mem _ (safe i k)).trans (out.prefixNodes i hei k)
end ShrincsGolfCandidate.Sparse2928.SignRowsApply
#print axioms ShrincsGolfCandidate.Sparse2928.SignRowsApply.doRow
#print axioms ShrincsGolfCandidate.Sparse2928.SignRowsApply.next
