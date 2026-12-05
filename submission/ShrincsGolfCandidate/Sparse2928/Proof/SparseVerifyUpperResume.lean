import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperOne
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits VerifyWotsDigitStep
set_option maxRecDepth 15000
set_option maxHeartbeats 900000

theorem resume (s:MachineState) (p:Wire.Decoded) (pk:PublicKey) (pos:Fin (2^36)) (l:Fin 4) (x:Node129)
    (h:Returned s p pk pos l x):
    let t:=again.res.toState s
    Steps Images.verifyImage s 7 7 t ∧
    if le:l.val+1<4 then State t p pk pos ⟨l.val+1,le⟩ x
    else t.pc=0x21c8 ∧ Public t p pk ∧ t.getMem 0xffeae8=x.1 ∧ t.getMem 0xffeaf0=x.2.1:=by
  intro t
  obtain ⟨steps,pc,ly,idx,co,tab,no,re,off,on,mem,stk,pkR⟩:=advance s pos l h.pc h.regs
  have same (a:Word):t.getMem a=s.getMem a:=congrFun mem a
  have f:=h.history.move (stk.trans h.history.returnState.sp) (pkR.trans h.history.pkReg) (fun a _=>same a)
  refine ⟨steps,?_⟩
  split
  · rename_i le
    let i:Fin 3:=⟨l.val,by omega⟩
    have v:i.castSucc=l:=Fin.ext rfl
    have n:i.succ=(⟨l.val+1,le⟩:Fin 4):=Fin.ext rfl
    have next:tree pos l=W (index pos ⟨l.val+1,le⟩):=by simpa only [v,n] using nextIndex pos i
    have off':nextOffset l=PublicVerify.htStart ⟨l.val+1,le⟩:=by fin_cases l <;> first | rfl | exfalso;exact absurd le (by decide)
    have sub:l.val+1≠4:=by omega
    refine ⟨f,pc.trans (if_neg sub),ly,idx.trans next,co,tab,no,re,?_,on,?_,?_,?_⟩
    · simpa only [off'] using off
    · exact (same _).trans h.value.1
    · exact (same _).trans h.value.2.1
    · exact (same _).trans h.value.2.2
  · rename_i noNext
    have fin:l.val+1=4:=by omega
    exact ⟨pc.trans (if_pos fin),f,(same _).trans h.value.1,(same _).trans h.value.2.1⟩
end ShrincsGolfCandidate.Sparse2928.VerifyUpperLoop
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperLoop.resume
