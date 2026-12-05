import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeBegin
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeReturn
import ShrincsGolfCandidate.Sparse2928.Proof.SparseExpected
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodeComplete
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon VerifyDecodeGather VerifyDecodeReturn VerifyDecodeRows
set_option maxRecDepth 14000
set_option maxHeartbeats 900000

/-- The 25 initial route fields and the 54 codeword digits stored in the native reader,
given as an exact memory transformation on the route-producing state. -/
def Materialized (d : BitVec 256) (coord : DigestGate.Coordinates) (t : MachineState) : Prop :=
  ∃ u : MachineState, Route u coord ∧ t.mem=writeRows (Expected.work d) u.mem 0 11

theorem accept (s : MachineState) (d : BitVec 256) (coord : DigestGate.Coordinates) (ok:DigestGate.read d=some coord)
    (pc:s.pc=0x101c) (sp:s.getReg .x2=0xffea70) (ret:s.getReg .x1=0x20f4)
    (buf:s.getReg .x10=0xffeae8) (dest:s.getReg .x11=0xffeb08) (mem:VerifyDecodeGate.words s d) (table:VerifyDecodeData.Present s) :
    ∃ k c t, Steps Images.verifyImage s k c t ∧ k≤8095 ∧ c≤8095 ∧
      ABI s t ∧ t.getReg .x10=1 ∧ Materialized d coord t := by
  obtain ⟨kb,cb,a,front,b1,b2,pc1,xj,coords,num,fr,fix⟩:=VerifyDecodeBegin.start s d coord ok pc sp buf dest mem (VerifyDecodeData.constants s table)
  have tabA:=VerifyDecodeFrame.tables fr table
  have numA : VerifyDecodeDivide.num (VerifyDecodeDivide.input a)=Expected.work d 0 := by
    simpa [Expected.work] using num
  obtain ⟨kr,cr,t,rows,r1,r2,pc2,matrix,vars⟩:=loop (Expected.work d) (fun j _ => (Expected.work_succ d j).symm) 11 0 a pc1 xj fix tabA numA rfl (by decide)
  have fr2:=VerifyDecodeMatrixFrame.finish fr (Expected.work d) matrix vars
  let y:=success.res.toState t
  have f3:=accept_frame s t fr2
  have ra : y.getReg .x1=0x20f4 := (f3.regs .x1 (by decide)).trans ret
  have path:=(((front.trans rows).trans (yes t pc2)).trans (ready_return y rfl f3.sp ra))
  exact ⟨_,_,_,path,by omega,by omega,output s y f3 sp ret,rfl,a,coords,matrix⟩

theorem decode (s : MachineState) (d : BitVec 256) (pc:s.pc=0x101c) (sp:s.getReg .x2=0xffea70)
    (ret:s.getReg .x1=0x20f4) (buf:s.getReg .x10=0xffeae8) (dest:s.getReg .x11=0xffeb08)
    (mem:VerifyDecodeGate.words s d) (table:VerifyDecodeData.Present s) :
    ∃ k c t, Steps Images.verifyImage s k c t ∧ k≤8095 ∧ c≤8095 ∧ ABI s t ∧
      (match DigestGate.read d with
      | none => t.getReg .x10=0
      | some coord => t.getReg .x10=1 ∧ Materialized d coord t) := by
  cases hd : DigestGate.read d with
  | none =>
    obtain ⟨k,c,t,path,bk,bc,abi,x⟩:=reject s d hd pc sp ret buf mem (VerifyDecodeData.constants s table)
    exact ⟨k,c,t,path,by omega,by omega,abi,x⟩
  | some coord => exact accept s d coord hd pc sp ret buf dest mem table
end ShrincsGolfCandidate.Sparse2928.VerifyDecodeComplete
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyDecodeComplete.decode
