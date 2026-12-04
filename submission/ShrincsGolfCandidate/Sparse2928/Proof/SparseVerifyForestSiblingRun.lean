import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestSiblingTrail
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestSibling
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestRows
open VerifyForestEdge (wn)
set_option maxRecDepth 18000
set_option maxHeartbeats 650000

theorem reach (ans:Tape) (n:Nat) (s:MachineState) (l:Fin 11) (j:Fin 4) (i:Fin 16) (cap d:Fin 12)
    (a:Word) (sib:Node129) (h:Need s l j i cap d a sib) (lim:d.val≤cap.val) :
    let y:=VerifyForestChain.chainOn ans n l.val (i.val^^^1) j.val a (cap.val-d.val) sib d.val
    ∃ t k c,Trace Images.verifyImage ans n s k c d.val d.val t ∧ k≤26+17*d.val ∧ c≤26+146*d.val ∧
      t.pc=0x1b5c ∧ t.getReg .x11=y.1 ∧ t.getReg .x10=y.2.1 ∧ t.getReg .x12=topBit64 y.2.2 ∧ Frame s t := by
  intro y
  let mid:=cleared j s
  obtain ⟨pre,pc,dig,lo,hi,bit,capReg,raddr,z4,z5,z6,z7⟩:=source s l j i cap d a sib h
  have f:=clear_frame s l j h.toPointers
  have ready : Args mid l j i cap d a sib := ⟨(f.regs _ (by decide)).trans h.stack,
    (f.regs _ (by decide)).trans h.index,(f.regs _ (by decide)).trans h.tag,(f.regs _ (by decide)).trans h.coord,
    (f.regs _ (by decide)).trans h.stride,dig,capReg,lo,hi,bit,raddr,z4,z5,z6,z7⟩
  obtain ⟨t,k,c,tr,kb,cb,done,vlo,vhi,vbit,fr⟩:=trail ans n mid l j i cap d a sib ready lim pc
  exact ⟨_,_,_,Trace.ordinary pre tr,by omega,by omega,done,vlo,vhi,vbit,⟨fun r ok=>(fr.regs r ok).trans (f.regs r ok),
      fun a ok=>(fr.mem a ok).trans (f.mem a ok)⟩⟩

end ShrincsGolfCandidate.Sparse2928.VerifyForestSibling
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyForestSibling.reach
