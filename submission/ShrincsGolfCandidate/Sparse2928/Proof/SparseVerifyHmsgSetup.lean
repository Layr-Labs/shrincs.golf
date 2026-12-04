import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyMemcpy
namespace ShrincsGolfCandidate.Sparse2928.VerifyHmsgSetup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon Requests VerifyMemcpy
set_option maxHeartbeats 600000
set_option maxRecDepth 12000

def enter := pin (pin (pin SymState.init .x2 0xffecb0) .x12 48) .x13 0xffecb8
def between := pin (pin (pin SymState.init .x1 0x20b0) .x2 VerifyHmsg.sp) .x18 48
shrincs_block setup := pathRun {} Images.verifyImage 0x26e4 56 0x2008 enter
shrincs_block moveToMessage := pathRun {} Images.verifyImage 0x26e4 12 0x26fc between
shrincs_block finish := pathRun {} Images.verifyImage 0x20c4 2 0x26fc (pin SymState.init .x1 0x20c4)

theorem changed {s t : MachineState} {src dst stop next : Nat} (c : Chunk s t src dst stop next) (a : Word) :
    t.getMem a=if a=BitVec.ofNat 64 dst then s.getMem (BitVec.ofNat 64 src) else s.getMem a := by
  split
  next eq => subst a;exact c.copied
  next ne => exact c.frame a ne

theorem header (s : MachineState) (f : BitVec 25) (h : (s.getMem 0xfffda8).extractLsb' 0 32=f.setWidth 32) :
    (setup.res.toState s).getMem 0xffeb08=BitVec.ofNat 64 (3+2^32*(f.toNat%2^25)) := by
  change CopyWord.ctrPacket (s.getMem 0xffeb08) (s.getMem 0xfffda8)=_
  rw [CopyWord.ctr_correct,h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt (show (3#32).toNat<2^32 by decide)]
  simp only [Nat.shiftLeft_eq,BitVec.toNat_setWidth_of_le (show 25≤32 by decide),BitVec.toNat_ofNat]
  have := f.isLt
  omega

structure Init (s : MachineState) (m : Message) (p : Wire.Decoded) : Prop where
  pc : s.pc=0x2008
  sp : s.getReg .x2=0xffecb0
  msg : s.getReg .x12=48
  sig : s.getReg .x13=0xffecb8
  ctr : (s.getMem 0xfffda8).extractLsb' 0 32=p.forest.setWidth 32
  nonce0 : s.getMem 0xffecb8=p.nonce.extractLsb' 0 64
  nonce1 : s.getMem 0xffecc0=p.nonce.extractLsb' 64 64
  message : ∀ i : Fin 4,s.getMem (BitVec.ofNat 64 (48+8*i.val))=_root_.Sparse2928.mword m i.val
  constants : VerifyDecodeGate.Constants s

structure Ready (s : MachineState) (m : Message) (p : Wire.Decoded) : Prop where
  pc : s.pc=0x20c4
  sp : s.getReg .x2=VerifyHmsg.sp
  packet : ∀ j : Fin 8,s.getMem (BitVec.ofNat 64 (VerifyHmsg.src+8*j.val))=VerifyHmsg.inputWords m p j
  constants : VerifyDecodeGate.Constants s

private theorem hide {s t : MachineState} {k c source dest stop next : Nat}
    (r : Steps Images.verifyImage s k c t ∧ Chunk s t source dest stop next) :
    ∃ v,Steps Images.verifyImage s k c v ∧ Chunk s v source dest stop next := ⟨t,r⟩

def savedReg : Fin 13→Reg := ![.x1,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]
def savedAt (i : Fin 13) : Word := BitVec.ofNat 64 (0xffeca8-8*i.val)

structure CallFrame (before after : MachineState) : Prop where
  pk : after.getReg .x8=before.getReg .x11
  sig : after.getReg .x9=0xffecb8
  ctr : after.getReg .x20=0xfffda8
  outer (a : Word) (outside : a.toNat<0xffea70 ∨ 0xffecb0≤a.toNat) : after.getMem a=before.getMem a
  saves (j : Fin 13) : after.getMem (savedAt j)=before.getReg (savedReg j)

structure First (before s : MachineState) (m : Message) (p : Wire.Decoded) : Prop where
  pc : s.pc=0x26e4
  sp : s.getReg .x2=VerifyHmsg.sp
  ra : s.getReg .x1=0x20b0
  msg : s.getReg .x18=48
  src : s.getReg .x11=0xffecb8
  dst : s.getReg .x13=0xffeb10
  endPtr : s.getReg .x12=0xffeb20
  header : s.getMem 0xffeb08=VerifyHmsg.inputWords m p 0
  nonce0 : s.getMem 0xffecb8=VerifyHmsg.inputWords m p 1
  nonce1 : s.getMem 0xffecc0=VerifyHmsg.inputWords m p 2
  m0 : s.getMem 48=VerifyHmsg.inputWords m p 3
  m1 : s.getMem 56=VerifyHmsg.inputWords m p 4
  m2 : s.getMem 64=VerifyHmsg.inputWords m p 5
  m3 : s.getMem 72=VerifyHmsg.inputWords m p 6
  zero : s.getMem 0xffeb40=0
  constants : VerifyDecodeGate.Constants s

  callFrame : CallFrame before s

theorem first (s : MachineState) (m : Message) (p : Wire.Decoded) (h : Init s m p) :
    ∃ t,Steps Images.verifyImage s setup.res.steps setup.res.cycles t ∧ First s t m p := by
  refine ⟨_,path_steps setup (s:=s) trivial (pin_entry (pin_entry (pin_entry (init_entry s h.pc) h.sp) h.msg) h.sig),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,header s p.forest h.ctr,h.nonce0,h.nonce1,h.message 0,h.message 1,h.message 2,h.message 3,rfl,?_,?_⟩
  · have frame (a : Word) (ge : 0xfffe00≤a.toNat) := result_frame_const_above setup.res s 0xfffe00 a ge (by decide +kernel)
    exact ⟨(frame _ (by decide)).trans h.constants.top,(frame _ (by decide)).trans h.constants.low,
        (frame _ (by decide)).trans h.constants.mid,(frame _ (by decide)).trans h.constants.upper⟩
  · refine ⟨rfl,rfl,rfl,?_ ,?_⟩
    · intro a outside
      exact result_frame_outside_constants setup.res s 0xffea70 0xffecb0 a outside (by decide +kernel)
    · intro j;fin_cases j <;> rfl


structure Mid (s t : MachineState) : Prop where
  pc : t.pc=0x26e4
  src : t.getReg .x11=48
  dst : t.getReg .x13=0xffeb20
  endPtr : t.getReg .x12=0xffeb40
  sp : t.getReg .x2=VerifyHmsg.sp
  ra : t.getReg .x1=0x20c4
  mem (a : Word) : t.getMem a=s.getMem a
  pk : t.getReg .x8=s.getReg .x8
  sig : t.getReg .x9=s.getReg .x9
  ctr : t.getReg .x20=s.getReg .x20

theorem moveMsg (s : MachineState) (pc : s.pc=0x26fc) (ra : s.getReg .x1=0x20b0)
    (stk : s.getReg .x2=VerifyHmsg.sp) (msg : s.getReg .x18=48) :
    ∃ t,Steps Images.verifyImage s moveToMessage.res.steps moveToMessage.res.cycles t ∧ Mid s t :=
  ⟨_,path_steps moveToMessage trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) ra) stk) msg),
    rfl,rfl,rfl,rfl,rfl,rfl,(fun _=>rfl),rfl,rfl,rfl⟩

theorem run_framed (s : MachineState) (m : Message) (p : Wire.Decoded) (h : Init s m p) :
    ∃ k c t,Steps Images.verifyImage s k c t ∧ k≤370 ∧ c≤370 ∧ Ready t m p ∧ CallFrame s t := by
  obtain ⟨s0,rStart,f⟩:=first s m p h
  obtain ⟨s1,r0,f0⟩:=hide (run0 s0 f.pc f.src f.dst f.endPtr)
  obtain ⟨s2,r1,f1⟩:=hide (run1 s1 f0.pc f0.src f0.dst f0.endPtr)
  obtain ⟨t0,rmid,mv⟩:=moveMsg s2 f1.pc (f1.ra.trans (f0.ra.trans f.ra)) (f1.sp.trans (f0.sp.trans f.sp))
    (f1.msg.trans (f0.msg.trans f.msg))
  obtain ⟨t1,r2,f2⟩:=hide (run2 t0 mv.pc mv.src mv.dst mv.endPtr)
  obtain ⟨t2,r3,f3⟩:=hide (run3 t1 f2.pc f2.src f2.dst f2.endPtr)
  obtain ⟨t3,r4,f4⟩:=hide (run4 t2 f3.pc f3.src f3.dst f3.endPtr)
  obtain ⟨t4,r5,f5⟩:=hide (run5 t3 f4.pc f4.src f4.dst f4.endPtr)
  have ret : t4.getReg .x1=0x20c4 := f5.ra.trans (f4.ra.trans (f3.ra.trans (f2.ra.trans mv.ra)))
  let t:=finish.res.toState t4
  have last:=path_steps finish (s:=t4) trivial (pin_entry (init_entry t4 f5.pc) ret)
  have path:=((((((((rStart.trans r0).trans r1).trans rmid).trans r2).trans r3).trans r4).trans r5).trans last)
  refine ⟨_,_,t,path,by decide +kernel,by decide +kernel,⟨rfl,?_,?_,?_⟩,?_⟩
  · exact f5.sp.trans (f4.sp.trans (f3.sp.trans (f2.sp.trans mv.sp)))
  · intro j
    fin_cases j
    · change t4.getMem 0xffeb08=VerifyHmsg.inputWords m p 0
      simp (disch:=decide +kernel) only [changed f5,changed f4,changed f3,changed f2,mv.mem,
        changed f1,changed f0,if_pos,if_neg]
      exact f.header
    · change t4.getMem 0xffeb10=VerifyHmsg.inputWords m p 1
      simp (disch:=decide +kernel) only [changed f5,changed f4,changed f3,changed f2,mv.mem,
        changed f1,changed f0,if_pos,if_neg]
      exact f.nonce0
    · change t4.getMem 0xffeb18=VerifyHmsg.inputWords m p 2
      simp (disch:=decide +kernel) only [changed f5,changed f4,changed f3,changed f2,mv.mem,
        changed f1,changed f0,if_pos,if_neg]
      exact f.nonce1
    · change t4.getMem 0xffeb20=VerifyHmsg.inputWords m p 3
      simp (disch:=decide +kernel) only [changed f5,changed f4,changed f3,changed f2,mv.mem,
        changed f1,changed f0,if_pos,if_neg]
      exact f.m0
    · change t4.getMem 0xffeb28=VerifyHmsg.inputWords m p 4
      simp (disch:=decide +kernel) only [changed f5,changed f4,changed f3,changed f2,mv.mem,
        changed f1,changed f0,if_pos,if_neg]
      exact f.m1
    · change t4.getMem 0xffeb30=VerifyHmsg.inputWords m p 5
      simp (disch:=decide +kernel) only [changed f5,changed f4,changed f3,changed f2,mv.mem,
        changed f1,changed f0,if_pos,if_neg]
      exact f.m2
    · change t4.getMem 0xffeb38=VerifyHmsg.inputWords m p 6
      simp (disch:=decide +kernel) only [changed f5,changed f4,changed f3,changed f2,mv.mem,
        changed f1,changed f0,if_pos,if_neg]
      exact f.m3
    · change t4.getMem 0xffeb40=VerifyHmsg.inputWords m p 7
      simp (disch:=decide +kernel) only [changed f5,changed f4,changed f3,changed f2,mv.mem,
        changed f1,changed f0,if_pos,if_neg]
      exact f.zero
  · have frame (a : Word) (ge : 0xfffe00≤a.toNat) : t.getMem a=s0.getMem a := by
      have ne (n : Nat) (lt : n<0xfffe00) : a≠BitVec.ofNat 64 n := by
        intro e;have eq:=congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at eq;omega
      exact (f5.frame a (ne _ (by decide))).trans <| (f4.frame a (ne _ (by decide))).trans <|
        (f3.frame a (ne _ (by decide))).trans <| (f2.frame a (ne _ (by decide))).trans <|
        (mv.mem a).trans <| (f1.frame a (ne _ (by decide))).trans <| f0.frame a (ne _ (by decide))
    exact ⟨(frame _ (by decide)).trans f.constants.top,(frame _ (by decide)).trans f.constants.low,
      (frame _ (by decide)).trans f.constants.mid,(frame _ (by decide)).trans f.constants.upper⟩

  · have copied (a : Word) (outside : a.toNat<0xffeb10 ∨ 0xffeb40≤a.toNat) : t.getMem a=s0.getMem a := by
      have ne (n : Nat) (bound : 0xffeb10≤n ∧ n<0xffeb40) : a≠BitVec.ofNat 64 n := by
        intro e;have eq:=congrArg BitVec.toNat e;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at eq;omega
      exact (f5.frame a (ne _ (by decide))).trans <| (f4.frame a (ne _ (by decide))).trans <|
        (f3.frame a (ne _ (by decide))).trans <| (f2.frame a (ne _ (by decide))).trans <|
        (mv.mem a).trans <| (f1.frame a (ne _ (by decide))).trans <| f0.frame a (ne _ (by decide))
    refine ⟨?_,?_,?_,fun a h=> (copied a (by omega)).trans (f.callFrame.outer a h),?_⟩
    · exact f5.pk.trans <| f4.pk.trans <| f3.pk.trans <| f2.pk.trans <| mv.pk.trans <| f1.pk.trans <| f0.pk.trans <| f.callFrame.pk
    · exact f5.sig.trans <| f4.sig.trans <| f3.sig.trans <| f2.sig.trans <| mv.sig.trans <| f1.sig.trans <| f0.sig.trans <| f.callFrame.sig
    · exact f5.ctr.trans <| f4.ctr.trans <| f3.ctr.trans <| f2.ctr.trans <| mv.ctr.trans <| f1.ctr.trans <| f0.ctr.trans <| f.callFrame.ctr
    · intro j
      have far : ∀ i : Fin 13,0xffeb40≤(savedAt i).toNat := by decide
      exact (copied _ (Or.inr (far j))).trans (f.callFrame.saves j)

theorem run (s : MachineState) (m : Message) (p : Wire.Decoded) (h : Init s m p) :
    ∃ k c t,Steps Images.verifyImage s k c t ∧ k≤370 ∧ c≤370 ∧ Ready t m p := by
  obtain ⟨k,c,t,r,hk,hc,ready,_⟩:=run_framed s m p h
  exact ⟨k,c,t,r,hk,hc,ready⟩

theorem full_gate (answer : Tape) (i : Nat) (s : MachineState) (m : Message) (p : Wire.Decoded)
    (init : Init s m p) :
    let a:=answer i (_root_.Sparse2928.digestQ p.forest.toNat p.nonce m)
    ∃ k c t,Trace Images.verifyImage answer i s k c 1 1 t ∧ k≤535 ∧ c≤665 ∧
      (if (DigestGate.decode a).isSome then t.pc=0x11fc else t.pc=0x1420 ∧ t.getReg .x10=0) := by
  intro a
  obtain ⟨k,c,t,path,hk,hc,ready⟩ := run s m p init
  obtain ⟨k',c',u,tr,hk',hc',out⟩ := VerifyHmsg.gate answer i t m p ready.pc ready.sp ready.packet ready.constants
  exact ⟨_,_,u,Trace.ordinary path tr,by omega,by omega,out⟩

end ShrincsGolfCandidate.Sparse2928.VerifyHmsgSetup
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyHmsgSetup.run
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyHmsgSetup.full_gate
