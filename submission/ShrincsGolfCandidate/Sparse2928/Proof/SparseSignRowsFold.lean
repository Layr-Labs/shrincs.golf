import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignRowsApply
namespace ShrincsGolfCandidate.Sparse2928.SignRowsFold
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicSign PublicVerify SignRowsMeaning SignRowsApply
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

private theorem endZero (h:Hash)(off:Nat)(s:MachineState)(sk:SecretKey)(salt:BitVec 128)(f:Nat)
  (co:DigestGate.Coordinates)(src:Table)(before:List Label)
  (o:End s sk salt f co 0 ((SignOwnersRow.value h sk co 0 src).1,before++(SignOwnersRow.value h sk co 0 src).2)):
    ∃t,Trace Images.signImage (fun _=>h) off s 39395 47522 63 63 t ∧ SignController.Header t co.1 0 ∧
      SignController.Partial t sk salt f (SignRowsMeaning.finish h sk co 0 src before) 60:=by
  let v:=SignOwnersRow.value h sk co 0 src
  have size:(before++v.2).length=54:=o.size
  have selected:s.getWord32 0xffdfa0=BitVec.ofNat 32 (who co).val:=by
    have a:=o.common.fields.initial
    change (s.getWord32 0xffdfa0).toNat=(who co).val at a
    rw [←a];simp
  obtain ⟨t,step,head,post⟩:=SignRowTransitions.finish s h off sk salt f co.1 (who co) v.1 (before++v.2) o.args selected o.common.fields.pos
    (fun j=>o.roots _ j.isLt) (bottomNarrow h sk co src) size
    (fun i hi=>o.prefixNodes i (lt_of_lt_of_eq hi size.symm)) o.common.fixed o.common.counters
  rw [zeroCase];exact ⟨t,step,head,post⟩

theorem allRows (cert:SignOwnersRow.Contract)(h:Hash)(sk:SecretKey)(salt:BitVec 128)(f:Nat)(co:DigestGate.Coordinates)
    (n:Nat)(bound:n≤10)(s:MachineState)(off:Nat)(src:Table)(before:List Label)
    (beginning:Start s sk salt f co ⟨n,by omega⟩ src before):
    ∃t k c,Trace Images.signImage (fun _=>h) off s k c (calls n) (calls n) t ∧
      k≤42000000*(n+1) ∧ c≤42000000*(n+1) ∧ SignController.Header t co.1 0 ∧
      SignController.Partial t sk salt f (SignRowsMeaning.finish h sk co ⟨n,by omega⟩ src before) 60:=by
  induction n generalizing s off src before with
  | zero=>
    obtain ⟨v,a,b,doit,al,bl,ending⟩:=doRow cert h off s sk salt f co 0 src before beginning
    obtain ⟨t,last,head,post⟩:=endZero h (off+SignOwnersRow.cost 0) v sk salt f co src before ending
    exact ⟨t,_,_,doit.trans last,by omega,by omega,head,post⟩
  | succ n ih=>
    let r:Fin 11:=⟨n+1,by omega⟩
    let pr:Fin 11:=⟨n,by omega⟩
    have hi:r.val≠0:=by change n+1≠0;omega
    have pe:SignRowAdvance.pred r=pr:=Fin.ext (Nat.add_sub_cancel n 1)
    let out:=SignOwnersRow.value h sk co r src
    obtain ⟨v,j,b,ran,js,bs,ending⟩:=doRow cert h off s sk salt f co r src before beginning
    obtain ⟨w,ik,ic,advance,ak,ac,ready⟩:=next v sk salt f co r (out.1,before++out.2) hi ending
    rw [pe] at ready
    obtain ⟨t,nk,nc,more,ns,ncs,head,post⟩:=ih (by omega) w (off+SignOwnersRow.cost r) out.1 (before++out.2) ready
    have mode:atRow (n+1)=r:=Fin.ext (Nat.min_eq_left bound)
    have costs:calls (n+1)=SignOwnersRow.cost r+calls n:=by rw [calls,mode]
    have run:=ran.trans (Trace.ordinary advance more)
    have eq:=succCase h sk co r hi src before
    rw [pe] at eq
    exact ⟨t,_,_,costs.symm▸run,by omega,by omega,head,eq.symm▸post⟩

theorem master (cert:SignOwnersRow.Contract):SignMaster.Bottom:=by
  intro h off s sk salt f co entry stat zeroCtr forest
  obtain ⟨k,c,u,setup,kb,cb,base,common,save⟩:=SignRowsFrame.first s sk salt f co entry stat zeroCtr
  have st:Start u sk salt f co (10:Fin 11) (fun _=>zero) []:=⟨base,common,save,rfl,fun _ empty=>False.elim (by simpa using empty)⟩
  obtain ⟨t,j,b,run,jb,bb,head,acc⟩:=allRows cert h sk salt f co 10 (by decide) u off _ [] st
  have goal:=Trace.ordinary setup run
  have a:SignController.cost true h forest=calls 10:=(SignMaster.forest_cost h sk (SampleTape.expand co) true).trans total.symm
  have z:SignController.cost false h forest=calls 10:=(SignMaster.forest_cost h sk (SampleTape.expand co) false).trans total.symm
  exact ⟨t,_,_,goal.costs rfl rfl a.symm z.symm,by omega,by omega,head,(initial h sk co)▸acc⟩
end ShrincsGolfCandidate.Sparse2928.SignRowsFold
#print axioms ShrincsGolfCandidate.Sparse2928.SignRowsFold.master
