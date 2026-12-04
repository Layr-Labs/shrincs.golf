import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWireClear
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyMemcpy
namespace ShrincsGolfCandidate.Sparse2928.VerifyWirePrep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open VerifyWireStep VerifyWireClear
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

def pre0 := pin (pin (pin (pin SymState.init .x2 0xffecb0) .x9 80) .x10 48) .x11 32
shrincs_block toByte := pathRun {} Images.verifyImage 0x270c 20 0x2364 pre0

def pre1 := pin (pin (pin SymState.init .x1 0x2390) .x2 0xffecb0) .x20 0xffecb8
shrincs_block toRow := pathRun {} Images.verifyImage 0x23a0 8 0x271c pre1

def pre2 := pin (pin (pin SymState.init .x18 0xfffda8) .x2 0xffecb0) .x9 80
shrincs_block toCopy := pathRun {} Images.verifyImage 0x26e4 17 0x23b4 pre2
shrincs_block nonce0 := pathRun {} Images.verifyImage 0 48 0x26e4 (VerifyMemcpy.init 80 0xffecb8 0xffecc8)
shrincs_block nonce1 := pathRun {} Images.verifyImage 0 48 0x26e4 (VerifyMemcpy.init 88 0xffecc0 0xffecc8)
def pre3 := pin (pin (pin (pin SymState.init .x1 0x23d8) .x2 0xffecb0) .x9 80) .x19 32
shrincs_block toNodes := pathRun {} Images.verifyImage 0x2504 18 0x26fc pre3

def keep (a : Word) := a.toNat<0xffecb0 ∨ 0xfffdc0≤a.toNat

structure Held (s : MachineState) : Prop where
  sp : s.getReg .x2=0xffecb0
  msg : s.getReg .x8=48
  sig : s.getReg .x9=80
  ctr : s.getReg .x18=0xfffda8
  pk : s.getReg .x19=32
  base : s.getReg .x20=0xffecb8

theorem Held.transfer {s t : MachineState} (h : Held s) (f : VerifyWireClear.Frame s t) : Held t :=
  ⟨(f.regs .x2 (by decide)).trans h.sp,(f.regs .x8 (by decide)).trans h.msg,
    (f.regs .x9 (by decide)).trans h.sig,(f.regs .x18 (by decide)).trans h.ctr,
    (f.regs .x19 (by decide)).trans h.pk,(f.regs .x20 (by decide)).trans h.base⟩

structure Input (s : MachineState) : Prop where
  entry : s.pc=0x2364
  sp : s.getReg .x2=0xffecb0
  sig : s.getReg .x9=80
  msg : s.getReg .x10=48
  pk : s.getReg .x11=32

theorem start (s : MachineState) (h : Input s) :
    ∃ t,Steps Images.verifyImage s toByte.res.steps toByte.res.cycles t ∧ Held t ∧ Byte t 0 ∧
      t.getReg .x1=0x2390 ∧ t.mem=s.mem :=
  ⟨_,path_steps toByte (s:=s) trivial (pin_entry (pin_entry (pin_entry (pin_entry (init_entry s h.entry) h.sp) h.sig) h.msg) h.pk),
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,rfl,rfl⟩

theorem mid (s : MachineState) (h : Held s) (ra : s.getReg .x1=0x2390) (pc : s.pc=0x271c) :
    ∃ t,Steps Images.verifyImage s toRow.res.steps toRow.res.cycles t ∧ Held t ∧ Row t 0 ∧ t.mem=s.mem :=
  ⟨_,path_steps toRow (s:=s) trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) ra) h.sp) h.base),
    ⟨rfl,h.msg,h.sig,h.ctr,h.pk,rfl⟩,⟨rfl,rfl,rfl⟩,rfl⟩

theorem cleared (s : MachineState) (h : Input s) :
    ∃ k c t,Steps Images.verifyImage s k c t ∧ k≤18220 ∧ c≤18220 ∧ Held t ∧ t.pc=0x23b4 ∧
      (∀ a : Word,keep a → t.getMem a=s.getMem a) := by
  obtain ⟨s0,p0,h0,bit,ret,mem0⟩:=start s h
  obtain ⟨s1,p1,fr1,b⟩:=allBytes s0 bit
  obtain ⟨s2,p2,h2,row,mem2⟩:=mid s1 (h0.transfer fr1) ((fr1.regs .x1 (by decide)).trans ret) b.pc
  obtain ⟨s3,p3,fr3,z⟩:=allRows s2 row
  refine ⟨_,_,s3,((p0.trans p1).trans p2).trans p3,by decide +kernel,by decide +kernel,h2.transfer fr3,z.pc,?_⟩
  intro a ha;have out : outside a:=by unfold keep at ha;unfold outside;omega
  exact (fr3.mem a out).trans ((congrFun mem2 a).trans ((fr1.mem a out).trans (congrFun mem0 a)))

theorem prepare (s : MachineState) (h : Held s) (pc : s.pc=0x23b4) :
    ∃ t, Steps Images.verifyImage s toCopy.res.steps toCopy.res.cycles t ∧ Held t ∧ t.pc=0x26e4 ∧ t.getReg .x1=0x23d8 ∧
      t.getReg .x11=80 ∧ t.getReg .x13=0xffecb8 ∧ t.getReg .x12=0xffecc8 ∧
      (∀ a : Word,keep a→t.getMem a=s.getMem a) := by
  refine ⟨_,path_steps toCopy (s:=s) trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) h.ctr) h.sp) h.sig),
    ⟨rfl,h.msg,rfl,rfl,h.pk,h.base⟩,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro a ha
  exact result_frame_outside_constants toCopy.res s 0xffecb0 0xfffdc0 a ha (by decide +kernel)

structure Copied (s t : MachineState) (src dst : Nat) (next : Word) : Prop where
  pc : t.pc=next
  held : Held t
  ra : t.getReg .x1=s.getReg .x1
  source : t.getReg .x11=BitVec.ofNat 64 (src+8)
  dest : t.getReg .x13=BitVec.ofNat 64 (dst+8)
  stop : t.getReg .x12=0xffecc8
  word : t.getMem (BitVec.ofNat 64 dst)=s.getMem (BitVec.ofNat 64 src)
  other (a : Word) (ne : a≠BitVec.ofNat 64 dst) : t.getMem a=s.getMem a

theorem copy_nonce0 (s : MachineState) (h : Held s) (pc : s.pc=0x26e4)
    (src : s.getReg .x11=80) (dst : s.getReg .x13=0xffecb8) (stop : s.getReg .x12=0xffecc8) :
    ∃ t, Steps Images.verifyImage s nonce0.res.steps nonce0.res.cycles t ∧ Copied s t 80 0xffecb8 0x26e4 := by
  refine ⟨_,path_steps nonce0 (s:=s) trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) src) dst) stop),
    rfl,⟨h.sp,h.msg,h.sig,h.ctr,h.pk,h.base⟩,rfl,rfl,rfl,rfl,CopyWord.put_all _ _,?_⟩
  intro a ne
  apply result_frame_outside_constants nonce0.res s 0xffecb8 0xffecb9
  · have neq : a.toNat≠0xffecb8 := fun eq => ne (BitVec.eq_of_toNat_eq eq)
    omega
  · decide +kernel

theorem copy_nonce1 (s : MachineState) (h : Held s) (pc : s.pc=0x26e4)
    (src : s.getReg .x11=88) (dst : s.getReg .x13=0xffecc0) (stop : s.getReg .x12=0xffecc8) :
    ∃ t, Steps Images.verifyImage s nonce1.res.steps nonce1.res.cycles t ∧ Copied s t 88 0xffecc0 0x26fc := by
  refine ⟨_,path_steps nonce1 (s:=s) trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) src) dst) stop),
    rfl,⟨h.sp,h.msg,h.sig,h.ctr,h.pk,h.base⟩,rfl,rfl,rfl,rfl,CopyWord.put_all _ _,?_⟩
  intro a ne
  apply result_frame_outside_constants nonce1.res s 0xffecc0 0xffecc1
  · have neq : a.toNat≠0xffecc0 := fun eq => ne (BitVec.eq_of_toNat_eq eq)
    omega
  · decide +kernel

theorem enter (s : MachineState) (h : Held s) (pc : s.pc=0x26fc) (ra : s.getReg .x1=0x23d8) :
    ∃ t,Steps Images.verifyImage s toNodes.res.steps toNodes.res.cycles t ∧ Loop t 0 ∧ t.mem=s.mem := by
  refine ⟨_,path_steps toNodes (s:=s) trivial (pin_entry (pin_entry (pin_entry (pin_entry (init_entry s pc) ra) h.sp) h.sig) h.pk),
    ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,h.msg,rfl,h.ctr⟩,rfl⟩

theorem run (s : MachineState) (h : Input s) :
    ∃ k c t,Steps Images.verifyImage s k c t ∧ k≤18360 ∧ c≤18360 ∧ Loop t 0 ∧
      t.getMem 0xffecb8=s.getMem 80 ∧ t.getMem 0xffecc0=s.getMem 88 ∧
      (∀ a : Word,keep a→t.getMem a=s.getMem a) := by
  obtain ⟨k,c,s1,p1,hk,hc,hold,pc,fr1⟩:=cleared s h
  obtain ⟨s2,p2,h2,pc2,ra,src,dst,stop,fr2⟩:=prepare s1 hold pc
  obtain ⟨s3,p3,low⟩:=copy_nonce0 s2 h2 pc2 src dst stop
  obtain ⟨s4,p4,hi⟩:=copy_nonce1 s3 low.held low.pc low.source low.dest low.stop
  obtain ⟨t,p5,lp,mem⟩:=enter s4 hi.held hi.pc (hi.ra.trans (low.ra.trans ra))
  have fixed (a : Word) (ha : keep a) : s2.getMem a=s.getMem a := (fr2 a ha).trans (fr1 a ha)
  have lo := (congrFun mem 0xffecb8).trans <| (hi.other _ (by decide)).trans <| low.word.trans (fixed 80 (Or.inl (by decide)))
  have up := (congrFun mem 0xffecc0).trans <| hi.word.trans <| (low.other _ (by decide)).trans (fixed 88 (Or.inl (by decide)))
  refine ⟨_,_,t,((((p1.trans p2).trans p3).trans p4).trans p5),?_,?_,lp,lo,up,?_⟩
  · change k+_+48+48+_≤18360
    have price : toCopy.res.steps+toNodes.res.steps≤44 := by decide +kernel
    omega
  · change c+_+48+48+_≤18360
    have price : toCopy.res.cycles+toNodes.res.cycles≤44 := by decide +kernel
    omega
  · intro a ha
    have ne (n : Nat) (b : 0xffecb0≤n ∧ n<0xfffdc0) : a≠BitVec.ofNat 64 n := by
      intro e;have eq:=congrArg BitVec.toNat e;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at eq
      unfold keep at ha;omega
    exact (congrFun mem a).trans ((hi.other _ (ne _ (by decide))).trans ((low.other _ (ne _ (by decide))).trans (fixed a ha)))

end ShrincsGolfCandidate.Sparse2928.VerifyWirePrep
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyWirePrep.run
