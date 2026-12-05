import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperClimbEnds
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperSuffix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits VerifyWotsDigitStep VerifyUpperBlocks
open VerifyUpperClimb
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

abbrev Outside (a:Word):Prop:=(a.toNat<0xffe838 ∨ 0xffe9d8≤a.toNat) ∧
  (a.toNat<0xffeae8 ∨ 0xffeb00≤a.toNat)

def narrow (ans:Tape) (index:Nat) (l:Fin 4) (leaf:Nat) (tree:Word) (ends:Fin (htL l)→Node129):Node129 :=
  Frames.asWide (loNode (ans index (Frames.leafRequest l.val leaf tree ends)))

structure Done (s t:MachineState) (x:Node129):Prop where
  pc:t.pc=0x21ac
  stack:t.getReg .x2=0xffea70
  lo:t.getMem 0xffeae8=x.1
  hi:t.getMem 0xffeaf0=x.2.1
  top:t.getMem 0xffeaf8=0
  regs:∀ r n,saved r=some n→t.getReg r=s.getMem (sp+W n)
  mem:∀ a,Outside a→ t.getMem a=s.getMem a

  passthrough:∀ r:Reg,r=.x26 ∨ r=.x27→t.getReg r=s.getReg r

theorem run (ans:Tape) (index:Nat) (s:MachineState) (p:Wire.Decoded) (l:Fin 4) (leaf:Nat) (tree:Word)
    (ends:Fin (htL l)→Node129) (small:leaf<1024) (h:VerifyUpperLeafQuery.Ready s l.val leaf (htL l) tree ends)
    (out:s.getReg .x8=0xffeae8) (ix:s.getReg .x18=W leaf) (base:s.getReg .x19=nodeBase l)
    (height:s.getReg .x22=W (htH l)) (ret:s.getMem (sp+1144)=0x21ac) (reads:Siblings s p l):
    ∃ k c t,Trace Images.verifyImage ans index s k c (6+htH l) (1+htH l) t ∧
      k≤342+40*htH l ∧ c≤1122+169*htH l ∧
      Done s t (root ans (index+1) p l leaf tree (narrow ans index l leaf tree ends) (htH l)) := by
  let a:=ans index (Frames.leafRequest l.val leaf tree ends)
  let x:=narrow ans index l leaf tree ends
  obtain ⟨n0,c0,u,q0,n0le,c0le,done⟩:=VerifyUpperLeaf.run ans index s l leaf tree ends small h
  let v:=VerifyUpperLeaf.save.res.toState u
  obtain ⟨q1,pc1,lo1,hi1,top1,regs1,mem1⟩:=VerifyUpperLeaf.save_result u l a done.pc
    ((done.regs _ (by decide)).trans h.stack) ((done.regs _ (by decide)).trans out)
    ((done.regs _ (by decide)).trans height) done.lo done.hi
  have reg1 (r:Reg) (k:VerifyUpperLeafQuery.keep r=true) (n:r∉[Reg.x10,.x11]):
      v.getReg r=s.getReg r:=(regs1 r n).trans (done.regs r k)
  have memv (ad:Word) (had:Outside ad):v.getMem ad=s.getMem ad:=(mem1 ad had.2).trans (done.frame ad had.1)
  let z:=launch.res.toState v
  obtain ⟨q2,pc2,val2,ptr2,hdr2,last2,inc2,regs2,mem2⟩:=begin_climb v l x pc1
    ((reg1 _ (by decide) (by decide)).trans out) ((reg1 _ (by decide) (by decide)).trans h.len)
    ((reg1 _ (by decide) (by decide)).trans base) ((reg1 _ (by decide) (by decide)).trans h.layer)
    ((reg1 _ (by decide) (by decide)).trans height) lo1 hi1 top1
  have mz (ad:Word) (ha:Outside ad): z.getMem ad=s.getMem ad := (mem2 ad).trans (memv ad ha)
  have sz (r:Reg) (k:VerifyUpperLeafQuery.keep r=true)
      (n:r∉[Reg.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x22,.x23]) :z.getReg r=s.getReg r :=
    (regs2 r n).trans (reg1 r k (by intro w;exact n (by simp only [List.mem_cons,List.not_mem_nil,or_false] at w ⊢;tauto)))
  have readZ:Siblings z p l := by
    intro j
    let pos:=sibling l j
    have high (i:Fin 180): Outside (VerifyWirePayload.slot i) ∧ Outside (VerifyWirePayload.slot i+8) ∧
        Outside (VerifyWirePayload.slot i+16) := by revert i;decide +kernel
    have rd:=reads j
    exact ⟨(mz _ (high pos).1).trans rd.1,(mz _ (high pos).2.1).trans rd.2.1,
      (mz _ (high pos).2.2).trans rd.2.2⟩
  have stackZ:z.getReg .x2=sp := (sz _ (by decide) (by decide)).trans h.stack
  obtain ⟨n3,c3,b,q3,n3le,c3le,post⟩:=VerifyUpperClimb.run ans (index+1) p l leaf tree x z pc2 stackZ
    ((sz _ (by decide) (by decide)).trans h.tree) ptr2 hdr2 last2 inc2 ((sz _ (by decide) (by decide)).trans ix)
    small readZ val2 (htH l) (by omega)
  have mB (ad:Word) (ha:Outside ad):b.getMem ad=s.getMem ad:=(post.memory ad (by
    rcases ha.1 with h|h;exact .inl h;exact .inr (by omega))).trans (mz ad ha)
  have oB:b.getReg .x8=0xffeae8:=(post.regs _ (by decide)).trans ((sz _ (by decide) (by decide)).trans out)
  obtain ⟨q4,pc4,stk4,lo4,hi4,top4,regs4,mem4⟩:=leave_climb b _ (by simpa using post.pc) oB
    ((post.regs _ (by decide)).trans stackZ) post.value ((mB _ (by decide)).trans ret)
  have savedRange:∀ r n,saved r=some n→Outside (sp+W n):=by
    intro r n eq;cases r <;> simp [saved] at eq <;> subst n <;> decide +kernel
  let pre:Trace Images.verifyImage ans index s (21+n0) (c0+21) 6 1 z:=by
    have tr:=q0.trans (Trace.ofSteps (q1.trans q2))
    simpa only [Nat.add_zero] using tr
  have tr:=(pre.trans q3).trans (Trace.ofSteps q4)
  refine ⟨_,_,_,by simpa only [Nat.add_zero] using tr,by omega,by omega,
    ⟨pc4,stk4,lo4,hi4,top4,fun r n k=>(regs4 r n k).trans (mB _ (savedRange r n k)),
     fun ad ha=>(mem4 ad ha.2).trans (mB ad ha),?_⟩⟩
  intro r hr;rcases hr with rfl|rfl
  · exact (post.regs .x26 (by decide)).trans (sz .x26 (by decide) (by decide))
  · exact (post.regs .x27 (by decide)).trans (sz .x27 (by decide) (by decide))
end ShrincsGolfCandidate.Sparse2928.VerifyUpperSuffix
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperSuffix.run
