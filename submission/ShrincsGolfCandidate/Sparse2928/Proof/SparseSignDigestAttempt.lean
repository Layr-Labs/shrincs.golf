import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDigestSetup
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDigestTail
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDecodeView
namespace ShrincsGolfCandidate.Sparse2928.SignDigestAttempt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon Requests SignHmsg SignDigestCommon
set_option maxRecDepth 9500
set_option maxHeartbeats 700000

def outside (a : Word) := SignDecodeFrame.outside a ∧ (a.toNat<0xffdf18 ∨ 0xffdf58≤a.toNat) ∧
  (a.toNat<0xffe0d8 ∨ 0xffe0f8≤a.toNat) ∧ (a.toNat<0xffdf78 ∨ 0xffdf98≤a.toNat)

structure Frame (s t : MachineState) : Prop where
  regs : ∀ r,keep r → t.getReg r=s.getReg r
  mem : ∀ a,outside a → t.getMem a=s.getMem a

def called (s : MachineState) (a : BitVec 256) := copyReply.res.toState (writeHash (call.res.toState s) a)

theorem hash_frame (s : MachineState) (a : BitVec 256) (stack:s.getReg .x2=sp) : Frame s (called s a) := by
  constructor
  · intro r hr;cases r <;> first | exact stack.symm | rfl | exact False.elim (absurd hr (by decide))
  · intro addr ha
    let c:=call.res.toState s
    let wr:=writeHash c a
    have copy := result_frame_outside_constants copyReply.res wr 0xffdf78 0xffdf98 addr ha.2.2.2 (by decide +kernel)
    have hash := writeHash_frame_outside c a addr (BitVec.ofNat 64 dst) rfl (by decide) (by
      rcases ha.2.2.1 with l|h;exact Or.inl l;exact Or.inr (by change 0xffe0f0<addr.toNat;omega))
    exact copy.trans hash

theorem attempt (answer : Tape) (i : Nat) (s : MachineState) (m : Message) (salt : BitVec 128) (n : Nat)
    (pc:s.pc=0x28d0) (fix:Registers s) (sources:Sources s m salt) (ctr:s.getReg .x11=BitVec.ofNat 64 n)
    (cap:n<2^25) (table:SignDecodeData.Present s) :
    let d:=answer i (_root_.Sparse2928.digestQ n salt m)
    ∃ k c t, Trace Images.signImage answer i s k c 1 1 t ∧ k≤8500 ∧ c≤8640 ∧
      t.pc=0x2978 ∧ Frame s t ∧
      (match DigestGate.read d with | none => t.getReg .x10=0 | some coords => t.getReg .x10=1 ∧ SignDecodeView.Reader t coords) := by
  intro d
  obtain ⟨k,c,v,setup,ks,cs,atHash,packet,pf⟩:=SignDigestSetup.run s m salt n pc fix sources ctr cap
  have spv := (pf.regs .x2 (by decide)).trans fix.stack
  obtain ⟨q,e,hash,kq,ce,enter,spu,buf,words,mem⟩:=SignHmsg.start answer i v m salt n atHash spv packet
  let u:=called v d
  have pres:SignDecodeData.Present u:=fun adr ad=>(mem adr ad).trans ((pf.mem adr (Or.inr (by omega))).trans (table adr ad))
  obtain ⟨j,b,t,dec,jk,bc,abi,sel⟩:=SignDecodeComplete.decode u d enter spu rfl buf rfl words pres
  have ph:=hash_frame v d spv
  have joined:Frame s t := by
    refine ⟨?_,?_⟩
    · intro reg h
      exact (abi.regs reg (by cases reg <;> first | decide | exact False.elim (absurd h (by decide)))).trans ((ph.regs reg h).trans (pf.regs reg h))
    · intro addr ha;exact (abi.mem addr ha.1).trans ((ph.mem addr ha).trans (pf.mem addr ha.2.1))
  have path:=(Trace.ordinary setup hash).trans (Trace.ofSteps dec)
  refine ⟨_,_,t,path,by omega,by omega,abi.pc,joined,?_⟩
  cases hd:DigestGate.read d with
  | none => rw [hd] at sel;exact sel
  | some coords =>
    rw [hd] at sel
    exact ⟨sel.1,SignDecodeView.view d coords t hd sel.2⟩
end ShrincsGolfCandidate.Sparse2928.SignDigestAttempt
#print axioms ShrincsGolfCandidate.Sparse2928.SignDigestAttempt.attempt
