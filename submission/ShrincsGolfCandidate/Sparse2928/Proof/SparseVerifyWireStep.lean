import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWireFields
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWireAdvance
namespace ShrincsGolfCandidate.Sparse2928.VerifyWireStep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open VerifyWireFields VerifyWirePayload VerifyWireAdvance
set_option maxHeartbeats 700000
set_option maxRecDepth 13000

structure Loop (s : MachineState) (n : Nat) : Prop where
  pc : s.pc=which n
  ix : Indices s n
  cursor : s.getReg .x10=VerifyWireHigh.cursor n
  sig : s.getReg .x9=80
  k54 : s.getReg .x5=54
  k59 : s.getReg .x17=59
  k90 : s.getReg .x7=90
  k120 : s.getReg .x28=120
  k152 : s.getReg .x29=152
  sp : s.getReg .x2=0xffecb0
  msg : s.getReg .x8=48
  pk : s.getReg .x11=32
  outCtr : s.getReg .x18=0xfffda8

def At (s : MachineState) (p : Wire.Decoded) (i : Fin 180) : Prop :=
  s.getMem (slot i)=(p.nodes i).1 ∧ s.getMem (slot i+8)=(p.nodes i).2.1 ∧
    s.getMem (slot i+16)=((p.nodes i).2.2).setWidth 64

def startAt (n : Nat) := 0xffecc8+24*n
def Outside (a : Word) (n m : Nat) := a.toNat<startAt n ∨ startAt m≤a.toNat

theorem addresses : ∀ i : Fin 180,writePtr i.val=slot i+16 ∧ readPtr i.val=addr i+15 ∧
    (slot i).toNat=startAt i.val ∧ (slot i+8).toNat=startAt i.val+8 ∧ (slot i+16).toNat=startAt i.val+16 := by
  decide +kernel

theorem input {s : MachineState} {i : Fin 180} (h : Loop s i.val) : VerifyWireHigh.Input s i := by
  refine ⟨h.pc.trans (if_neg (Nat.ne_of_lt i.isLt)),?_⟩
  intro r
  cases r
  case x5 => exact h.k54.symm
  case x7 => exact h.k90.symm
  case x9 => exact h.sig.symm
  case x10 => exact h.cursor.symm
  case x12 => exact h.ix.i0.symm
  case x13 => exact h.ix.i1.symm
  case x16 => exact h.ix.shifted.symm
  case x17 => exact h.k59.symm
  case x28 => exact h.k120.symm
  case x29 => exact h.k152.symm
  all_goals rfl

theorem run (s : MachineState) (w : Wire.Signature) (i : Fin 180) (h : Loop s i.val)
    (pub : PublicWords s w) :
    ∃ k c t,Steps Images.verifyImage s k c t ∧ k≤77 ∧ c≤77 ∧ Loop t (i.val+1) ∧
      At t (Wire.rawView w) i ∧ (∀ a,Outside a i.val (i.val+1)→t.getMem a=s.getMem a) := by
  obtain ⟨kh,ch,u,hi,khu,chu,hout⟩:=VerifyWireHigh.run s i (input h)
  have para:=addresses i
  have orig (r : Reg) (p : r∈VerifyWireHigh.stable) := hout.regs r p
  have src := ((orig .x15 (by decide)).trans h.ix.src).trans para.2.1
  have dst := ((orig .x14 (by decide)).trans h.ix.dst).trans para.1
  obtain ⟨pay,payload⟩:=VerifyWirePayload.run u i hout.pc src dst
  let v:=VerifyWirePayload.payload.res.toState u
  have both (r : Reg) (keep : VerifyWirePayload.keep r) (p : r∈VerifyWireHigh.stable) :
      v.getReg r=s.getReg r := (payload.regs r keep).trans (orig r p)
  have indices : Indices v i.val :=
    ⟨(both .x12 (by decide) (by decide)).trans h.ix.i0,(both .x13 (by decide) (by decide)).trans h.ix.i1,
     (both .x16 (by decide) (by decide)).trans h.ix.shifted,(both .x15 (by decide) (by decide)).trans h.ix.src,
     (both .x14 (by decide) (by decide)).trans h.ix.dst,(both .x6 (by decide) (by decide)).trans h.ix.limit⟩
  obtain ⟨adv,after⟩:=VerifyWireAdvance.run v i indices payload.pc
  let t:=VerifyWireAdvance.adv.res.toState v
  have all (r : Reg) (ka : VerifyWireAdvance.keep r) (kp : VerifyWirePayload.keep r) (p : r∈VerifyWireHigh.stable) :
      t.getReg r=s.getReg r := (after.regs r ka).trans (both r kp p)
  refine ⟨_,_,t,(hi.trans pay).trans adv,?_,?_,?_,?_,?_⟩
  · change kh+47+6≤77;omega
  · change ch+47+6≤77;omega
  · refine ⟨after.pc,after.indices,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact (after.regs .x10 (by decide)).trans ((payload.regs .x10 (by decide)).trans hout.cursor)
    · exact (all .x9 (by decide) (by decide) (by decide)).trans h.sig
    · exact (all .x5 (by decide) (by decide) (by decide)).trans h.k54
    · exact (all .x17 (by decide) (by decide) (by decide)).trans h.k59
    · exact (all .x7 (by decide) (by decide) (by decide)).trans h.k90
    · exact (all .x28 (by decide) (by decide) (by decide)).trans h.k120
    · exact (all .x29 (by decide) (by decide) (by decide)).trans h.k152
    · exact (all .x2 (by decide) (by decide) (by decide)).trans h.sp
    · exact (all .x8 (by decide) (by decide) (by decide)).trans h.msg
    · exact (all .x11 (by decide) (by decide) (by decide)).trans h.pk
    · exact (all .x18 (by decide) (by decide) (by decide)).trans h.outCtr
  · refine ⟨(after.mem _).trans (payload.low.trans ((hout.mem _).trans (low_source s w pub i))),
      (after.mem _).trans (payload.high.trans ((hout.mem _).trans (high_source s w pub i))),
      (after.mem _).trans (payload.top.trans (hout.top.trans (top_source s w pub i)))⟩
  · intro a outside
    apply (after.mem a).trans
    apply Eq.trans _ (hout.mem a)
    apply payload.other
    all_goals intro eq;have bits:=congrArg BitVec.toNat eq;unfold Outside startAt at outside
    all_goals rcases para with ⟨_,_,p0,p1,p2⟩;unfold startAt at p0 p1 p2;omega

end ShrincsGolfCandidate.Sparse2928.VerifyWireStep
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyWireStep.run
