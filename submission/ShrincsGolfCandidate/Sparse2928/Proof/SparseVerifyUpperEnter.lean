import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperOpen
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperEnter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open VerifyWotsDigitStep VerifyUpperBlocks VerifyUpperOpen
set_option maxHeartbeats 900000
set_option maxRecDepth 14000

theorem steps (s : MachineState) (pc:s.pc=0x1da8) : Steps Images.verifyImage s 5 5 (setHead.res.toState s) :=
  block_steps setHead (codeAt_drop Images.verifyImage 0x1da8 874 rfl (by decide)) trivial (init_entry s pc)

private theorem sub (w d : Fin 71) (h:d.val≤w.val) :
    ((W w.val).truncate 32-(W d.val).truncate 32).signExtend 64=W (w.val-d.val) := by
  exact (by decide +kernel : ∀ w d : Fin 71, d.val≤w.val →
    ((W w.val).truncate 32-(W d.val).truncate 32).signExtend 64=W (w.val-d.val)) w d h

private theorem sh28 (j : Nat) : W j<<<(28:Nat)=W (j*2^28) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow];exact BitVec.ofNat_mul_ofNat _ _
private theorem sh33 (j : Nat) : W j<<<(33:Nat)=W (j*2^33) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow];exact BitVec.ofNat_mul_ofNat _ _

theorem head (s : MachineState) (l i j : Nat) (w d : Fin 71) (le:d.val≤w.val)
    (ly:s.getReg .x17=VerifyUpperChain.base l i 0 0) (dig:s.getReg .x14=W j)
    (cap:s.getReg .x15=W w.val) (count:s.getReg .x28=W d.val) :
    (setHead.res.toState s).getReg .x29=VerifyUpperChain.base l i j (w.val-d.val) := by
  change s.getReg .x17+(s.getReg .x14<<<(28:Nat))+
    ((((s.getReg .x15).truncate 32-(s.getReg .x28).truncate 32).signExtend 64)<<<(33:Nat))=_
  rw [ly,dig,cap,count,sub w d le,sh28,sh33]
  unfold VerifyUpperChain.base W
  rw [BitVec.ofNat_add_ofNat,BitVec.ofNat_add_ofNat]
  congr 1
  ring

theorem nodeFrame (s : MachineState) (a : Word)
    (outside : a.toNat<0xffe860 ∨ 0xffe898≤a.toNat) : (node.res.toState s).getMem a=s.getMem a :=
  result_frame_outside_constants node.res s 0xffe860 0xffe898 a outside (by decide +kernel)

theorem chain (s : MachineState) (l i : Nat) (j : Fin 22) (w : Fin 71) (n : Nat) (lt:n+1≤w.val)
    (nodeIx baseIx : Fin 180) (ta : Word) (x : Node129)
    (pc:s.pc=0x1d74) (stack:s.getReg .x2=sp) (buf:s.getReg .x16=0xffe878)
    (ly:s.getReg .x17=VerifyUpperChain.base l i 0 0) (jr:s.getReg .x14=W j.val)
    (cap:s.getReg .x15=W w.val) (count:s.getReg .x28=W (n+1))
    (baseR:s.getReg .x19=VerifyWirePayload.slot baseIx)
    (ptr:s.getReg .x19+nodeOffset j.val=VerifyWirePayload.slot nodeIx)
    (nodeData:s.getMem (VerifyWirePayload.slot nodeIx)=x.1 ∧ s.getMem (VerifyWirePayload.slot nodeIx+8)=x.2.1 ∧
      s.getMem (VerifyWirePayload.slot nodeIx+16)=topBit64 x.2.2)
    (tree:s.getReg .x9=ta) (stride:s.getReg .x6=0x200000000) :
    let a:=node.res.toState s
    let t:=setHead.res.toState a
    Steps Images.verifyImage s 18 18 t ∧ t.pc=0x1dbc ∧
    VerifyUpperChain.State t l i j.val (w.val-(n+1)) (n+1) ta x := by
  intro a t
  have nz:s.getReg .x28≠0 := by
    rw [count];intro h;have e:=congrArg BitVec.toNat h
    change (n+1)%2^64=0 at e
    rw [Nat.mod_eq_of_lt (by omega)] at e;omega
  have ap:a.pc=0x1da8 := (afterNode_pc s).trans (if_neg nz)
  have openPath:=node_steps s j baseIx baseR jr stack buf pc
  have xyz:=source s nodeIx j jr ptr x nodeData
  have hdr:=head a l i j.val w ⟨n+1,by omega⟩ lt ly jr cap count
  obtain ⟨ad,z4,z5,z6,z7⟩:=node_zeros s
  exact ⟨openPath.trans (steps a ap),rfl,⟨rfl,stride,hdr,count,xyz.1,xyz.2.1,xyz.2.2,ad.trans tree,z4,z5,z6,z7⟩⟩

end ShrincsGolfCandidate.Sparse2928.VerifyUpperEnter
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperEnter.chain
