import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestItinerary
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestPhysical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestPairs VerifyForestRows VerifyForestClose VerifyForestItinerary
open VerifyForestBoundary (Record callerSP savedOffset)
open VerifyForestEdge (wn)
set_option maxRecDepth 18000
set_option maxHeartbeats 800000

def initial (co:DigestGate.Coordinates) : Fin 64 := ⟨co.2.1.1.val*16+co.2.1.2.val,by have:=co.2.1.1.isLt;have:=co.2.1.2.isLt;omega⟩
def siblings (p:Wire.Decoded) (j:Fin 6) :=p.nodes ⟨54+j.val,by omega⟩
noncomputable def nativeRoot (ans:Tape) (n:Nat) (co:DigestGate.Coordinates) (p:Wire.Decoded) :=
  VerifyForestOuter.onTape ans (initial co) (wn co.1.val) (siblings p) 6 0 (n+451) (rowsOn ans co p 10 (by decide) n none)

theorem recorded {s t u} (r:Record s t) (f:∀a:Word,external a→u.getMem a=t.getMem a) : Record s u := by
  constructor
  intro k n sv
  have ok:external (sp+wn n) := by cases k <;> simp [savedOffset] at sv <;> subst n <;> unfold external <;> decide
  exact (f _ ok).trans (r.saved k n sv)

theorem narrow (ans:Tape) (n:Nat) (co:DigestGate.Coordinates) (p:Wire.Decoded) : (nativeRoot ans n co p).2.2=0 := by
  rfl

structure Return (s t:MachineState) (v:Node129) : Prop where
  pc : t.pc=0x2128
  stack : t.getReg .x2=callerSP
  root : Stored t v
  regs : ∀ k n,savedOffset k=some n → t.getReg k=s.getReg k
  mem : ∀a:Word,publicSafe a→t.getMem a=s.getMem a

theorem run (ans:Tape) (n:Nat) (s:MachineState) (co:DigestGate.Coordinates) (p:Wire.Decoded) (pk:PublicKey)
    (entry:VerifyCaller.Forest s co) (frame:VerifyLaunch.Frame s p pk) :
    ∃ t k c,Trace Images.verifyImage ans n s k c 457 457 t ∧ k≤13312 ∧ c≤77974 ∧ Return s t (nativeRoot ans n co p) := by
  obtain ⟨pre,rec,first,aux,d⟩:=started s co p pk entry frame
  obtain ⟨u,ku,cu,A,kub,cub,pc,st,out,readerReg,sg,root,rowsFrame⟩:=
    VerifyForestItinerary.run ans co p 10 (by decide) n _ none first d aux
  let x:=rowsOn ans co p 10 (by decide) n none
  have recU:=recorded rec rowsFrame
  have dU:Source u co p :=SourceMove d (fun a ge=>rowsFrame a (by
    change 0xffeb08≤a.toNat at ge;change a.toNat<0xffe7a0 ∨ 0xffe888≤a.toNat ∧ (a.toNat<0xffeae8 ∨ 0xffeb00≤a.toNat);omega))
  obtain ⟨p0,start,noWrite⟩:=VerifyForestOuter.beginRun u x pc st out readerReg sg root.1 root.2.1 root.2.2
  have dK:=dU.crown.preserve (fun a _=>noWrite a)
  obtain ⟨w,kw,cw,B,kwb,cwb,endState,outerFrame⟩:=
    VerifyForestOuter.run ans (initial co) (wn co.1.val) (siblings p) 6 0 (n+451) _ x (by decide) start dK
  have outerKeep:∀a,VerifyForestOuter.keepMem a→w.getMem a=u.getMem a :=fun a ok=>(outerFrame a ok).trans (noWrite a)
  have recW:=VerifyForestOuter.preservesRecord recU outerKeep
  obtain ⟨endTr,rpc,sp',lo,hi,zero,rg,finalFrame⟩:=
    VerifyForestBoundary.exit_steps s w endState.pc endState.stack endState.output recW entry.ra
  have path:=((Trace.ordinary pre A).trans (Trace.ordinary p0 B)).trans (Trace.ofSteps endTr)
  have kU:ku≤12980:=kub
  have cU:cu≤76868:=cub
  have kW:kw≤264:=kwb
  have cW:cw≤1038:=cwb
  refine ⟨_,_,_,path,by omega,by omega,⟨rpc,sp',⟨lo.trans endState.low,hi.trans endState.high,?_⟩,rg,?_⟩⟩
  · rw [narrow];exact zero
  · intro a safe
    have outside:=safe
    change (a.toNat<0xffe7a0 ∨ 0xffea70≤a.toNat) ∧ (a.toNat<0xffeae8 ∨ 0xffeb00≤a.toNat) at safe
    apply (finalFrame a safe.2).trans
    apply (outerKeep a (by change 0xffe888≤a.toNat ∨ a.toNat<0xffe7e0;omega)).trans
    apply (rowsFrame a (by change a.toNat<0xffe7a0 ∨ 0xffe888≤a.toNat ∧ (a.toNat<0xffeae8 ∨ 0xffeb00≤a.toNat);omega)).trans
    exact enter_frame s a outside

end ShrincsGolfCandidate.Sparse2928.VerifyForestPhysical
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyForestPhysical.run
