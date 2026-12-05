import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeFrame
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodeBegin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon DigestGate VerifyDecodeBlocks VerifyDecodeRouteBlocks VerifyDecodeDivide VerifyDecodeGather
set_option maxRecDepth 14000
set_option maxHeartbeats 850000
theorem start (s : MachineState) (d : BitVec 256) (c : Coordinates) (readable : read d=some c)
    (pc : s.pc=0x101c) (sp : s.getReg .x2=0xffea70) (buf : s.getReg .x10=0xffeae8)
    (dest : s.getReg .x11=0xffeb08) (mem : VerifyDecodeGate.words s d)
    (tables : VerifyDecodeGate.Constants s) :
    ∃ k cost t, Steps Images.verifyImage s k cost t ∧ k≤350 ∧ cost≤350 ∧ t.pc=0x12c0 ∧
      t.getReg .x10=0 ∧ Route t c ∧ num (input t)=d.toNat/2^85 ∧ VerifyDecodeFrame.Frame s t ∧ VerifyDecodeRowHead.Fixed t := by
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
  refine ⟨_,_,_,(head.trans path).trans init,?_,?_,rfl,rfl,⟨p,ini,ow,en⟩,VerifyDecodeIndex.value v d uv,
    VerifyDecodeFrame.route_frame (VerifyDecodeFrame.guard (VerifyDecodeFrame.load s) f),VerifyDecodeFrame.fixed v⟩
  · change k+167+20≤350;omega
  · change cost+167+20≤350;omega
end ShrincsGolfCandidate.Sparse2928.VerifyDecodeBegin
