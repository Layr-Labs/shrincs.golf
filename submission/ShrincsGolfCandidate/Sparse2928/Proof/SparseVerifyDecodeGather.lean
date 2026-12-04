import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeGate
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeIndex
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeRouteLow
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeData
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodeGather
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon DigestGate VerifyDecodeBlocks VerifyDecodeRouteBlocks VerifyDecodeDivide
open VerifyDecodeRouteLow (getU32 edge owner)
set_option maxRecDepth 14000
set_option maxHeartbeats 700000

structure Route (s : MachineState) (c : Coordinates) : Prop where
  pos : s.getMem 0xffeb08=BitVec.ofNat 64 c.1.val
  initial : getU32 s 0xffeb10=c.2.1.1.val*16+c.2.1.2.val
  owners : ∀ j : Fin 11, getU32 s (BitVec.ofNat 64 (0xffeb08+12+4*j.val))=owner c j
  edges : ∀ j : Fin 11, getU32 s (BitVec.ofNat 64 (0xffeb08+56+4*j.val))=edge c j

theorem gather (s : MachineState) (d : BitVec 256) (c : Coordinates) (readable : read d=some c)
    (pc : s.pc=0x1020) (sp : s.getReg .x2=0xffea70) (buf : s.getReg .x10=0xffeae8)
    (dest : s.getReg .x11=0xffeb08) (mem : VerifyDecodeGate.words s d)
    (tables : VerifyDecodeGate.Constants s) :
    ∃ k cost t, Steps Images.verifyImage s k cost t ∧ k≤350 ∧ cost≤350 ∧ t.pc=0x12c4 ∧
      t.getReg .x10=0 ∧ Route t c ∧ num (input t)=d.toNat/2^85 := by
  let a:=loadDigest.res.toState s
  let r:=VerifyDecodeRead.read s
  obtain ⟨k,cost,v,head,hk,hc,f,sel⟩:=VerifyDecodeGate.run s d pc sp buf mem tables
  have live : (DigestGate.decode d).isSome := by
    unfold DigestGate.read at readable
    cases e : DigestGate.decode d with
    | none => simp [e] at readable
    | some val => rfl
  rw [if_pos live] at sel
  have x2 : v.getReg .x2=0xffea00 := (f.1 .x2 (by decide)).trans r.stack
  have x11 : v.getReg .x11=0xffeb08 := (f.1 .x11 (by decide)).trans dest
  have path:=route_steps v sel x2 x11
  have init:=init_steps (route.res.toState v) rfl
  have w0 : v.getMem 0xffea08=d.extractLsb' 0 64 :=
    (congrFun f.2 _).trans (r.d0.trans (mem 0))
  have w1 : v.getReg .x12=d.extractLsb' 64 64 :=
    (f.1 .x12 (by decide)).trans (r.d1.trans (mem 1))
  obtain ⟨p,ini,ow,en⟩:=VerifyDecodeRouteLow.low v d c readable w0 w1
  have u0:=VerifyDecodeUpper.raw s
  change VerifyDecodeUpper.Upper a _ _ _ at u0
  have wc := mem 3
  have wb := mem 2
  have wa := mem 1
  change s.getMem 0xffeaf0=d.extractLsb' 64 64 at wa
  change s.getMem 0xffeaf8=d.extractLsb' 128 64 at wb
  change s.getMem 0xffeb00=d.extractLsb' 192 64 at wc
  rw [wa,wb,wc] at u0
  have uv:=VerifyDecodeUpper.relocate u0 f.1
  refine ⟨_,_,_,(head.trans path).trans init,?_,?_,rfl,rfl,⟨p,ini,ow,en⟩,VerifyDecodeIndex.value v d uv⟩
  · change k+167+20≤350;omega
  · change cost+167+20≤350;omega
end ShrincsGolfCandidate.Sparse2928.VerifyDecodeGather
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyDecodeGather.gather
