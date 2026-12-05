import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperSuffix
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperBody
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits VerifyWotsDigitStep VerifyUpperBlocks
open VerifyUpperClimb VerifyUpperGather
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

def output (ans:Tape) (index:Nat) (p:Wire.Decoded) (l:Fin 4) (leaf:Nat) (tree lo hi:Word):Node129:=
  let count:=calls l lo hi (htL l)
  let initial:=VerifyUpperSuffix.narrow ans (index+count) l leaf tree (ends ans index p l leaf tree lo hi)
  root ans (index+count+1) p l leaf tree initial (htH l)

structure Done (s t:MachineState) (x:Node129):Prop where
  pc:t.pc=0x21ac
  stack:t.getReg .x2=0xffea70
  lo:t.getMem 0xffeae8=x.1
  hi:t.getMem 0xffeaf0=x.2.1
  top:t.getMem 0xffeaf8=0
  regs:∀ r n,saved r=some n→t.getReg r=s.getMem (sp+W n)
  mem:∀ a,VerifyUpperRound.Outside a→VerifyUpperSuffix.Outside a→t.getMem a=s.getMem a

  passthrough:∀ r:Reg,r=.x26 ∨ r=.x27→t.getReg r=s.getReg r

theorem run (ans:Tape) (index:Nat) (s:MachineState) (p:Wire.Decoded) (l:Fin 4) (leaf:Nat) (tree lo hi:Word)
    (small:leaf<1024) (inputs:VerifyUpperRound.Inputs s p l leaf tree lo hi)
    (pc:s.pc=0x1d68) (jr:s.getReg .x14=0)
    (out:s.getReg .x8=0xffeae8) (leafR:s.getReg .x18=W leaf) (hdr:s.getReg .x13=W (65536*leaf))
    (layer:s.getReg .x21=W (4096*l.val)) (height:s.getReg .x22=W (htH l))
    (ret:s.getMem (sp+1144)=0x21ac) (reads:Siblings s p l):
    let nq:=calls l lo hi (htL l)
    ∃ k c t,Trace Images.verifyImage ans index s k c (nq+(6+htH l)) (nq+(1+htH l)) t ∧
      k≤28*htL l+17*nq+342+40*htH l ∧ c≤28*htL l+146*nq+1122+169*htH l ∧
      Done s t (output ans index p l leaf tree lo hi) := by
  intro nq
  obtain ⟨k0,c0,u,pre,ik0,ic0,g⟩:=chains_run ans index s p l leaf tree lo hi small inputs pc jr (htL l) (by omega)
  let f:=ends ans index p l leaf tree lo hi
  have ready:VerifyUpperLeafQuery.Ready u l.val leaf (htL l) tree f :=
    ⟨by simpa using g.pc,g.inputs.regs.stack,g.inputs.regs.len,g.inputs.regs.address,
     (g.regs _ (by decide)).trans layer,(g.regs _ (by decide)).trans hdr,fun j=>g.values j j.isLt⟩
  have su:Siblings u p l := by
    intro j
    let pos:=sibling l j
    have all (i:Fin 180): VerifyUpperRound.Outside (VerifyWirePayload.slot i) ∧
        VerifyUpperRound.Outside (VerifyWirePayload.slot i+8) ∧ VerifyUpperRound.Outside (VerifyWirePayload.slot i+16) := by
      revert i;decide +kernel
    have rd:=reads j
    exact ⟨(g.mem _ (all pos).1).trans rd.1,(g.mem _ (all pos).2.1).trans rd.2.1,
      (g.mem _ (all pos).2.2).trans rd.2.2⟩
  obtain ⟨k1,c1,t,post,ik1,ic1,w⟩:=VerifyUpperSuffix.run ans (index+nq) u p l leaf tree f small ready
    ((g.regs _ (by decide)).trans out) ((g.regs _ (by decide)).trans leafR) g.inputs.regs.nodePtr
    ((g.regs _ (by decide)).trans height) ((g.mem _ (by decide)).trans ret) su
  have savedRange:∀ r n,saved r=some n→VerifyUpperRound.Outside (sp+W n):=by
    intro r n eq;cases r <;> simp [saved] at eq <;> subst n <;> decide +kernel
  refine ⟨_,_,_,pre.trans post,by dsimp [nq] at *;omega,by dsimp [nq] at *;omega,
    ⟨w.pc,w.stack,w.lo,w.hi,w.top,fun r n k=>(w.regs r n k).trans (g.mem _ (savedRange r n k)),
     fun a h1 h2=>(w.mem a h2).trans (g.mem a h1),?_⟩⟩
  intro r hr;apply (w.passthrough r hr).trans
  rcases hr with rfl|rfl <;> exact g.regs _ (by decide)

end ShrincsGolfCandidate.Sparse2928.VerifyUpperBody
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperBody.run
