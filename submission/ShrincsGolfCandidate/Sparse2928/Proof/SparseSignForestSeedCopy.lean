import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignForestSeedWord
import ShrincsGolfCandidate.Sparse2928.Proof.SparseCopyWord
namespace ShrincsGolfCandidate.Sparse2928.SignForestSeedCopy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open SignForestSeedWord
set_option maxHeartbeats 750000
set_option maxRecDepth 16000

def pre := pin (pin (pin SymState.init .x10 0xffdcc8) .x11 16) .x12 16
shrincs_block beginCopy := pathRun {} Images.signImage 0x2e4c 3 0x2e40 pre
def inside (src dst : Word) := pin (pin (pin SymState.init .x11 src) .x13 dst) .x12 0xffdcd8
shrincs_block low := pathRun {} Images.signImage 0 48 0x2e4c (inside 16 0xffdcc8)
shrincs_block high := pathRun {} Images.signImage 0 48 0x2e4c (inside 24 0xffdcd0)
def endState := pin (pin SymState.init .x1 0x1ac0) .x2 sp
shrincs_block finish := pathRun {} Images.signImage 0x1ad8 12 0x2e64 endState

def held (r : Reg) := r∈[Reg.x1,.x2,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]

structure Base (s t : MachineState) : Prop where
  regs (r : Reg) (h : held r) : t.getReg r=s.getReg r
  mem (a : Word) (h : a≠0xffdcc8 ∧ a≠0xffdcd0) : t.getMem a=s.getMem a

structure Half (s t : MachineState) (source target : Nat) (next : Word) : Prop where
  pc : t.pc=next
  src : t.getReg .x11=BitVec.ofNat 64 (source+8)
  dst : t.getReg .x13=BitVec.ofNat 64 (target+8)
  len : t.getReg .x12=0xffdcd8
  copied : t.getMem (BitVec.ofNat 64 target)=s.getMem (BitVec.ofNat 64 source)
  regs (r : Reg) (h : held r) : t.getReg r=s.getReg r
  frame (a : Word) (ne : a≠BitVec.ofNat 64 target) : t.getMem a=s.getMem a

theorem low_copy (s : MachineState) (pc : s.pc=0x2e4c) (src : s.getReg .x11=16)
    (dst : s.getReg .x13=0xffdcc8) (len : s.getReg .x12=0xffdcd8) :
    ∃ t,Steps Images.signImage s low.res.steps low.res.cycles t ∧ Half s t 16 0xffdcc8 0x2e4c := by
  refine ⟨_,path_steps low (s:=s) trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) src) dst) len),
    rfl,rfl,rfl,rfl,CopyWord.put_all _ _,?_,?_⟩
  · intro r h;cases r <;> first | rfl | exact False.elim (absurd h (by unfold held;decide))
  · intro a ne;apply result_frame_outside_constants low.res s 0xffdcc8 0xffdcc9
    · have neq : a.toNat≠0xffdcc8 := fun eq=>ne (BitVec.eq_of_toNat_eq eq)
      omega
    · decide +kernel

theorem high_copy (s : MachineState) (pc : s.pc=0x2e4c) (src : s.getReg .x11=24)
    (dst : s.getReg .x13=0xffdcd0) (len : s.getReg .x12=0xffdcd8) :
    ∃ t,Steps Images.signImage s high.res.steps high.res.cycles t ∧ Half s t 24 0xffdcd0 0x2e64 := by
  refine ⟨_,path_steps high (s:=s) trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) src) dst) len),
    rfl,rfl,rfl,rfl,CopyWord.put_all _ _,?_,?_⟩
  · intro r h;cases r <;> first | rfl | exact False.elim (absurd h (by unfold held;decide))
  · intro a ne;apply result_frame_outside_constants high.res s 0xffdcd0 0xffdcd1
    · have neq : a.toNat≠0xffdcd0 := fun eq=>ne (BitVec.eq_of_toNat_eq eq)
      omega
    · decide +kernel

structure Packet (s t : MachineState) : Prop where
  pc : t.pc=0x1ad8
  src : t.getReg .x10=BitVec.ofNat 64 SignForestSeedWord.src
  size : t.getReg .x11=64
  dst : t.getReg .x12=BitVec.ofNat 64 SignForestSeedWord.dst
  svc : t.getReg .x5=0
  low : t.getMem 0xffdcc8=s.getMem 16
  high : t.getMem 0xffdcd0=s.getMem 24
  frame : Base s t

theorem run (s : MachineState) (pc : s.pc=0x2e40) (ra : s.getReg .x1=0x1ac0) (stack : s.getReg .x2=sp)
    (dst : s.getReg .x10=0xffdcc8) (src : s.getReg .x11=16) (sz : s.getReg .x12=16) :
    ∃ k c t,Steps Images.signImage s k c t ∧ k≤115 ∧ c≤115 ∧ Packet s t := by
  let u:=beginCopy.res.toState s
  have start:=path_steps beginCopy (s:=s) trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) dst) src) sz)
  obtain ⟨v,lv,lc⟩:=low_copy u rfl rfl rfl rfl
  obtain ⟨z,hz,hc⟩:=high_copy v lc.pc lc.src lc.dst lc.len
  have stk : z.getReg .x2=sp := (hc.regs .x2 (by unfold held;decide)).trans ((lc.regs .x2 (by unfold held;decide)).trans stack)
  have ret : z.getReg .x1=0x1ac0 := (hc.regs .x1 (by unfold held;decide)).trans ((lc.regs .x1 (by unfold held;decide)).trans ra)
  let t:=finish.res.toState z
  have last:=path_steps finish (s:=z) trivial (pin_entry (pin_entry (init_entry z hc.pc) ret) stk)
  refine ⟨_,_,t,((start.trans lv).trans hz).trans last,by decide +kernel,by decide +kernel,
    rfl,rfl,rfl,rfl,rfl,(hc.frame _ (by decide)).trans lc.copied,
    hc.copied.trans (lc.frame _ (by decide)),⟨?_,?_⟩⟩
  · intro r h
    apply Eq.trans _ ((hc.regs r h).trans (lc.regs r h) |>.trans ?_)
    · cases r <;> first | exact stk.symm | exact ret.symm | rfl | exact False.elim (absurd h (by unfold held;decide))
    · cases r <;> first | rfl | exact False.elim (absurd h (by unfold held;decide))
  · intro addr ne
    exact (hc.frame _ ne.2).trans (lc.frame _ ne.1)

end ShrincsGolfCandidate.Sparse2928.SignForestSeedCopy
#print axioms ShrincsGolfCandidate.Sparse2928.SignForestSeedCopy.run
