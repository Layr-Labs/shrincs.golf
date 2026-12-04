import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyHmsgSetup
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDispatch
namespace ShrincsGolfCandidate.Sparse2928.VerifyCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open VerifyHmsgSetup
set_option maxHeartbeats 500000
set_option maxRecDepth 12000

structure Caller (s t : MachineState) : Prop where
  stack : t.getReg .x2=VerifyHmsg.sp
  pk : t.getReg .x8=s.getReg .x11
  sig : t.getReg .x9=0xffecb8
  ctr : t.getReg .x20=0xfffda8
  outer (a : Word) (outside : a.toNat<0xffea08 ∨ 0xffecb0≤a.toNat) : t.getMem a=s.getMem a
  saves (j : Fin 13) : t.getMem (savedAt j)=s.getReg (savedReg j)

structure Forest (t : MachineState) (c : DigestGate.Coordinates) : Prop where
  pc : t.pc=0x16b4
  ra : t.getReg .x1=0x2110
  dest : t.getReg .x10=0xffeae8
  table : t.getReg .x12=0xffeb08
  signature : t.getReg .x13=0xffecb8
  fields : VerifyDecodeView.Reader t c

theorem run (answer : Tape) (i : Nat) (s : MachineState) (m : Message) (p : Wire.Decoded)
    (hin : Init s m p) (data : VerifyDecodeData.Present s) :
    let a:=answer i (_root_.Sparse2928.digestQ p.forest.toNat p.nonce m)
    ∃ k c t,Trace Images.verifyImage answer i s k c 1 1 t ∧ k≤8500 ∧ c≤8630 ∧ Caller s t ∧
      (match DigestGate.read a with | none => t.pc=0x22c8 ∧ t.getReg .x10=0 | some d => Forest t d) := by
  intro a
  obtain ⟨k,c,u,path,hk,hc,ready,frame⟩:=run_framed s m p hin
  have du : VerifyDecodeData.Present u:=fun addr ge=>(frame.outer addr (by omega)).trans (data addr ge)
  obtain ⟨k',c',t,tr,hk',hc',common,out⟩:=VerifyDispatch.run answer i u m p ready.pc ready.sp ready.packet du
  refine ⟨_,_,t,Trace.ordinary path tr,by omega,by omega,?_,?_⟩
  · refine ⟨(common.regs .x2 (by decide)).trans ready.sp,(common.regs .x8 (by decide)).trans frame.pk,
      (common.regs .x9 (by decide)).trans frame.sig,(common.regs .x20 (by decide)).trans frame.ctr,?_,?_⟩
    · intro addr h
      apply Eq.trans _ (frame.outer addr (by omega))
      apply common.mem;unfold VerifyDispatch.outside VerifyDecodeFrame.outside;omega
    · intro j
      apply Eq.trans _ (frame.saves j)
      apply common.mem
      clear out common tr path ready frame du hin data
      unfold VerifyDispatch.outside VerifyDecodeFrame.outside;revert j;decide +kernel
  · change (match DigestGate.read a with | none => _ | some _ => _) at out
    cases hd : DigestGate.read a with
    | none => rw [hd] at out;exact out
    | some d =>
      rw [hd] at out
      exact ⟨out.pc,out.ret,out.room,out.reader,out.sig.trans frame.sig,out.fields⟩

end ShrincsGolfCandidate.Sparse2928.VerifyCaller
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyCaller.run
