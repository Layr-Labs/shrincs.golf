import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDecodeGate
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDecodeIndex
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDecodeRouteLow
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDecodeData
namespace ShrincsGolfCandidate.Sparse2928.SignDecodeGather
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon DigestGate SignDecodeBlocks SignDecodeRouteBlocks SignDecodeDivide
open SignDecodeRouteLow (getU32 edge owner)
set_option maxRecDepth 14000
set_option maxHeartbeats 700000

structure Route (s : MachineState) (c : Coordinates) : Prop where
  pos : s.getMem 0xffdf98=BitVec.ofNat 64 c.1.val
  initial : getU32 s 0xffdfa0=c.2.1.1.val*16+c.2.1.2.val
  owners : ∀ j : Fin 11, getU32 s (BitVec.ofNat 64 (0xffdf98+12+4*j.val))=owner c j
  edges : ∀ j : Fin 11, getU32 s (BitVec.ofNat 64 (0xffdf98+56+4*j.val))=edge c j

theorem gather (s : MachineState) (d : BitVec 256) (c : Coordinates) (readable : read d=some c)
    (pc : s.pc=0x1020) (sp : s.getReg .x2=0xffdee0) (buf : s.getReg .x10=0xffdf78)
    (dest : s.getReg .x11=0xffdf98) (mem : SignDecodeGate.words s d)
    (tables : SignDecodeGate.Constants s) :
    ∃ k cost t, Steps Images.signImage s k cost t ∧ k≤350 ∧ cost≤350 ∧ t.pc=0x12c4 ∧
      t.getReg .x10=0 ∧ Route t c ∧ num (input t)=d.toNat/2^85 := by
  let a:=loadDigest.res.toState s
  let r:=SignDecodeRead.read s
  obtain ⟨k,cost,v,head,hk,hc,f,sel⟩:=SignDecodeGate.run s d pc sp buf mem tables
  have live : (DigestGate.decode d).isSome := by
    unfold DigestGate.read at readable
    cases e : DigestGate.decode d with
    | none => simp [e] at readable
    | some val => rfl
  rw [if_pos live] at sel
  have x2 : v.getReg .x2=0xffde70 := (f.1 .x2 (by decide)).trans r.stack
  have x11 : v.getReg .x11=0xffdf98 := (f.1 .x11 (by decide)).trans dest
  have path:=route_steps v sel x2 x11
  have init:=init_steps (route.res.toState v) rfl
  have w0 : v.getMem 0xffde78=d.extractLsb' 0 64 :=
    (congrFun f.2 _).trans (r.d0.trans (mem 0))
  have w1 : v.getReg .x12=d.extractLsb' 64 64 :=
    (f.1 .x12 (by decide)).trans (r.d1.trans (mem 1))
  obtain ⟨p,ini,ow,en⟩:=SignDecodeRouteLow.low v d c readable w0 w1
  have u0:=SignDecodeUpper.raw s
  change SignDecodeUpper.Upper a _ _ _ at u0
  have wc := mem 3
  have wb := mem 2
  have wa := mem 1
  change s.getMem 0xffdf80=d.extractLsb' 64 64 at wa
  change s.getMem 0xffdf88=d.extractLsb' 128 64 at wb
  change s.getMem 0xffdf90=d.extractLsb' 192 64 at wc
  rw [wa,wb,wc] at u0
  have uv:=SignDecodeUpper.relocate u0 f.1
  refine ⟨_,_,_,(head.trans path).trans init,?_,?_,rfl,rfl,⟨p,ini,ow,en⟩,SignDecodeIndex.value v d uv⟩
  · change k+167+20≤350;omega
  · change cost+167+20≤350;omega
end ShrincsGolfCandidate.Sparse2928.SignDecodeGather
#print axioms ShrincsGolfCandidate.Sparse2928.SignDecodeGather.gather
