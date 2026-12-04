import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignControllerCost
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignControllerTransport
namespace ShrincsGolfCandidate.Sparse2928.SignController
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicSign
open _root_.Sparse2928.Digits
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
def Failed (s:MachineState):Prop:=fetch Images.signImage s=some (.base .ECALL) ∧ s.getReg .x5=1 ∧ s.getReg .x10=1
def Post (s:MachineState)(sk:SecretKey)(r:BitVec 128)(f:Nat)(p:Position)(l:Fin 4):Option Acc→Prop
  | none=>Failed s
  | some acc=>after s p l ∧ Partial s sk r f acc (SignTreeEntry.cursor l+htL l+htH l) ∧
    (∀ j:Fin 4,l.val<j.val→acc.counters j=0) ∧ (∀ j:Fin 4,acc.counters j<SignWotsCall.cap j)
theorem stepRun (h:Hash)(base:Nat)(s:MachineState)(sk:SecretKey)(r:BitVec 128)(f:Nat)(p:Position)(acc:Acc)(l:Fin 4)
    (header:Header s p l)(pa:Partial s sk r f acc (SignTreeEntry.cursor l))
    (empty:∀ j:Fin 4,l.val≤j.val→acc.counters j=0)(limits:∀ j:Fin 4,acc.counters j<SignWotsCall.cap j):
    let step:=upperSign sk p l acc
    ∃ t k c,Trace Images.signImage (fun _=>h) base s k c (cost true h step) (cost false h step) t ∧
      k≤blockPrice l ∧ c≤blockPrice l ∧ Post t sk r f p l (run h step):=by
  intro step
  have ctr0:SignWotsCall.ctr s l 0:=by change s.getWord32 _=_;rw [pa.ctrs,empty l (by omega)]
  obtain ⟨u,kh,enter,khl,hs⟩:=head s p l header ctr0 pa.fixed.data pa.fixed.ctrPtr
  have pu:=partial_mem hs.mem pa
  have initCtr:SignWotsCall.ctr u l 0:=(get_ctr_mem hs.mem _).trans ctr0
  obtain ⟨k,c,v,retry,kb,cb,limit,reg,fr,done⟩:=SignWotsSearch.physical h base u l (coord p l) (address p l) acc.current hs.pc hs.reg pu.root pu.fixed.data hs.ctr initCtr
  change SignWotsSearch.Post v l (run h (search l p acc)) at done
  let trials:=Spec.hashCalls h (search l p acc)
  have rt:=Trace.ordinary enter retry
  cases hit:run h (search l p acc) with
  | none=>
    rw [hit] at done
    have found:=declined h sk l p acc hit
    have d:Post v sk r f p l (run h step):=by
      rw [found.1];exact ⟨(by unfold fetch;rw [done.1];rfl),done.2.1,done.2.2⟩
    refine ⟨v,_,_,rt.costs rfl rfl (found.2 true).symm (found.2 false).symm,?_,?_,d⟩ <;> unfold blockPrice <;> omega
  | some val=>
    obtain ⟨n,ds⟩:=val;rw [hit] at done
    have found:=accepted h sk l p acc n ds hit
    let y:=run h (htTree sk l (inner p l) (address p l) ds)
    obtain ⟨vpc,atN,vCtr,word⟩:=done
    have vb:=body_regs fr.regs hs.same
    have vf:=fixed_search l fr pu.fixed
    obtain ⟨w,marshal,args,save,mem⟩:=SignTreeEntry.enter v l (coord p l) (address p l) ds vpc reg word vb.cursor vf.keyPtr vf.nodePtr
    have wf:=fixed_mem mem vf
    obtain ⟨x,kt,ct,tree,tkb,tcb,wo⟩:=SignHtNative.invoke h (base+trials) w sk l (coord p l) (address p l) ds
      (by rw [coord_val];exact coord_small p l) found.2.2.2 args wf.data wf.secretLo wf.secretHi
    rw [coord_val] at wo
    have outgoing:=completed pu fr vCtr mem wo
    have xb:=treeBody wo (body_regs save vb)
    have regTree:x.getReg .x9=address p l:=(wo.held 2).trans ((save _ (by decide)).trans reg.treeReg)
    have one:x.getReg .x25=1:=(wo.held 10).trans ((save _ (by decide)).trans reg.one)
    obtain ⟨t,endPath,exitState,frame⟩:=up x p l wo.pc wo.stack regTree xb one
    have tr:=rt.trans ((Trace.ordinary marshal tree).trans (Trace.ofSteps endPath))
    have co(b:Bool):cost b h step=trials+treeWeight b l:=found.2.1 b
    refine ⟨t,_,_,tr.costs rfl rfl (by rw [co];rfl) (by rw [co];rfl),?_,?_,?_⟩
    · unfold blockPrice;omega
    · unfold blockPrice;omega
    · rw [show run h step=some (joined acc l n y) from found.1]
      refine ⟨exitState,partial_mem frame outgoing,?_,?_⟩
      · intro j hj;change Function.update acc.counters l n j=0
        rw [Function.update_of_ne (by intro e;subst j;omega)];exact empty j (by omega)
      · intro j;by_cases eq:j=l
        · subst j;change Function.update acc.counters l n l < _;rw [Function.update_self];exact found.2.2.1
        · change Function.update acc.counters l n j<_ ;rw [Function.update_of_ne eq];exact limits j
end ShrincsGolfCandidate.Sparse2928.SignController
#print axioms ShrincsGolfCandidate.Sparse2928.SignController.stepRun
