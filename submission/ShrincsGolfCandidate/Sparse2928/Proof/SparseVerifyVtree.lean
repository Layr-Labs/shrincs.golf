import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperStart
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperMeaning
namespace ShrincsGolfCandidate.Sparse2928.VerifyVtree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits VerifyWotsDigitStep VerifyUpperBlocks VerifyUpperClimb VerifyUpperPrologue
set_option maxRecDepth 18000
set_option maxHeartbeats 1100000

structure Input (s:MachineState) (p:Wire.Decoded) (l:Fin 4) (leaf:Fin 1024) (tree lo hi:Word):Prop where
  pc:s.pc=0x1cb0
  sp:s.getReg .x2=0xffea70
  ret:s.getReg .x1=0x21cc
  out:s.getReg .x10=0xffeae8
  layer:s.getReg .x12=W l.val
  tree:s.getReg .x13=tree
  leaf:s.getReg .x14=W leaf.val
  digit:s.getReg .x15=0xffea88
  base:s.getReg .x16=nodeBase l
  data:VerifyDecodeData.Present s
  nodes:∀ i,VerifyWireStep.At s p i
  digits:∀ i:Fin (htL l),VerifyDecodeReadback.read32 s.mem (VerifyWotsBodies.slot i.val)=(W (extractDigit l lo hi i)).truncate 32

structure Result (s t:MachineState) (root:Node129):Prop where
  pc:t.pc=0x21cc
  stack:t.getReg .x2=0xffea70
  lo:t.getMem 0xffeae8=root.1
  hi:t.getMem 0xffeaf0=root.2.1
  top:t.getMem 0xffeaf8=0
  regs:∀ r n,saved r=some n→t.getReg r=s.getReg r
  mem:∀ a:Word,(a.toNat<0xffe5f0 ∨ 0xffea70≤a.toNat)→(a.toNat<0xffeae8 ∨ 0xffeb00≤a.toNat)→t.getMem a=s.getMem a

  passthrough:∀ r:Reg,r=.x26 ∨ r=.x27→t.getReg r=s.getReg r

theorem run (ans:Tape) (index:Nat) (s:MachineState) (p:Wire.Decoded) (l:Fin 4) (leaf:Fin 1024)
    (tree lo hi:Word) (h:Input s p l leaf tree lo hi):
    let nq:=VerifyUpperGather.calls l lo hi (htL l)
    ∃ k c t,Trace Images.verifyImage ans index s k c (nq+(6+htH l)) (nq+(1+htH l)) t ∧
      k≤2692+28*htL l+17*nq+40*htH l ∧ c≤3472+28*htL l+146*nq+169*htH l ∧
      Result s t (VerifyUpperBody.output ans index p l leaf.val tree lo hi) := by
  intro nq
  let u:=saveRegs.res.toState s
  obtain ⟨ps,pcS,spS,rS,svS,mS⟩:=save s h.pc h.sp
  let v:=(configure l).toState u
  have dataU:VerifyDecodeData.Present u:=fun a ge=>(mS a (.inr (by omega))).trans (h.data a ge)
  have tab:=VerifyWotsStart.table u l dataU
  obtain ⟨pv,pcV,raV,bufV,lenV,cfg,mV⟩:=config u l leaf.val tree pcS spS
    ((rS _ (by decide)).trans h.layer) tab.1 tab.2 ((rS _ (by decide)).trans h.out)
    ((rS _ (by decide)).trans h.tree) ((rS _ (by decide)).trans h.leaf)
    ((rS _ (by decide)).trans h.digit) ((rS _ (by decide)).trans h.base)
  obtain ⟨z,pz,pcZ,frZ⟩:=VerifyUpperClear.scratch v pcV bufV lenV raV
  have infoZ:Info z l leaf.val tree := by
    cases cfg;constructor <;> apply (frZ.regs _ (by decide)).trans <;> assumption
  let b:=initLoop.res.toState (head.res.toState z)
  obtain ⟨pb,pcB,zero,ctrl,out,ix,hdr,ly,height,mB⟩:=after_clear z l leaf tree pcZ infoZ
  have atU (a:Word) (ex:a.toNat<0xffe5f8 ∨ 0xffe838≤a.toNat): b.getMem a=u.getMem a:=
    (mB a).trans ((frZ.mem a ex).trans (mV a))
  have outside (a:Word) (ex:a.toNat<0xffe5f0 ∨ 0xffea70≤a.toNat): b.getMem a=s.getMem a:=
    (atU a (by omega)).trans (mS a (by omega))
  have atB (i:Fin 180):VerifyWireStep.At b p i:=by
    have region (i:Fin 180):0xffea70≤(VerifyWirePayload.slot i).toNat ∧ 0xffea70≤(VerifyWirePayload.slot i+8).toNat ∧
      0xffea70≤(VerifyWirePayload.slot i+16).toNat:=by revert i;decide +kernel
    obtain ⟨a0,a1,a2⟩:=h.nodes i
    exact ⟨(outside _ (.inr (region i).1)).trans a0,(outside _ (.inr (region i).2.1)).trans a1,
      (outside _ (.inr (region i).2.2)).trans a2⟩
  have dig (i:Fin (htL l)):VerifyDecodeReadback.read32 b.mem (VerifyWotsBodies.slot i.val)=(W (extractDigit l lo hi i)).truncate 32:=by
    change extractWord32 (b.getMem (alignToDword (VerifyWotsBodies.slot i.val))) _=_
    have region:∀ l:Fin 4,∀ i:Fin (htL l),0xffea70≤(alignToDword (VerifyWotsBodies.slot i.val)).toNat:=by decide +kernel
    rw [outside _ (.inr (region l i))];exact h.digits i
  have regs (r:Reg) (n:Nat) (eq:saved r=some n):b.getMem (sp+W n)=s.getReg r:=by
    have region:∀ r n,saved r=some n→0xffe838≤(sp+W n).toNat:=by
      intro r n k;cases r <;> simp [saved] at k <;> subst n <;> decide +kernel
    exact (atU _ (.inr (region r n eq))).trans (svS r n eq)
  have native (i:Fin 180) : b.getMem (VerifyWirePayload.slot i)=(p.nodes i).1 ∧
      b.getMem (VerifyWirePayload.slot i+8)=(p.nodes i).2.1 ∧ b.getMem (VerifyWirePayload.slot i+16)=topBit64 (p.nodes i).2.2 :=
    ⟨(atB i).1,(atB i).2.1,(atB i).2.2.trans ((by decide +kernel :∀ v:BitVec 1,v.setWidth 64=topBit64 v) _)⟩
  have sib:Siblings b p l:=fun j=>native (sibling l j)
  obtain ⟨k,c,t,path,kb,cb,res⟩:=VerifyUpperBody.run ans index b p l leaf.val tree lo hi leaf.isLt
    ⟨ctrl,dig,fun j=>native (VerifyUpperRound.nix j)⟩ pcB zero out ix hdr ly height ((regs .x1 1144 rfl).trans h.ret) sib
  have prep:=((ps.trans pv).trans pz).trans pb
  have tr:=Trace.ordinary prep path
  refine ⟨_,_,_,tr,by change k+2350≤_;omega,by change 2350+c≤_;omega,⟨res.pc,res.stack,res.lo,res.hi,res.top,
    fun r n eq=>(res.regs r n eq).trans (regs r n eq),?_,?_⟩⟩
  case refine_2 =>
    intro r hr;apply (res.passthrough r hr).trans
    have vp (r:Reg) (ok:r=.x26 ∨ r=.x27):v.getReg r=u.getReg r:= by
      rcases ok with rfl|rfl <;> fin_cases l <;> rfl
    rcases hr with rfl|rfl
    · exact (frZ.regs .x26 (by decide)).trans ((vp .x26 (.inl rfl)).trans (rS _ (by decide)))
    · exact (frZ.regs .x27 (by decide)).trans ((vp .x27 (.inr rfl)).trans (rS _ (by decide)))
  intro a ext outputRegion
  apply Eq.trans (res.mem a ?_ ?_) (outside a ext)
  · unfold VerifyUpperRound.Outside dst;omega
  · exact ⟨by omega,outputRegion⟩
end ShrincsGolfCandidate.Sparse2928.VerifyVtree
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyVtree.run
