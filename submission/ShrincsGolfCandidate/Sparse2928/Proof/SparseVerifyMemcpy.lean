import ShrincsGolfCandidate.Sparse2928.Proof.SparseCopyWord
namespace ShrincsGolfCandidate.Sparse2928.VerifyMemcpy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon
set_option maxHeartbeats 550000
set_option maxRecDepth 12000

def init (src dst stop : Word) := pin (pin (pin SymState.init .x11 src) .x13 dst) .x12 stop

structure Chunk (s t : MachineState) (source dest stop next : Nat) : Prop where
  pc : t.pc=BitVec.ofNat 64 next
  src : t.getReg .x11=BitVec.ofNat 64 (source+8)
  dst : t.getReg .x13=BitVec.ofNat 64 (dest+8)
  endPtr : t.getReg .x12=BitVec.ofNat 64 stop
  copied : t.getMem (BitVec.ofNat 64 dest)=s.getMem (BitVec.ofNat 64 source)
  frame : ∀ a : Word,a≠BitVec.ofNat 64 dest→t.getMem a=s.getMem a
  ra : t.getReg .x1=s.getReg .x1
  sp : t.getReg .x2=s.getReg .x2
  msg : t.getReg .x18=s.getReg .x18
  pk : t.getReg .x8=s.getReg .x8
  sig : t.getReg .x9=s.getReg .x9
  ctr : t.getReg .x20=s.getReg .x20

shrincs_block b0 := pathRun {} Images.verifyImage 0 48 0x26e4 (init 0xffecb8 0xffeb10 0xffeb20)
theorem run0 (s : MachineState) (pc : s.pc=0x26e4) (src : s.getReg .x11=0xffecb8)
    (dst : s.getReg .x13=0xffeb10) (stop : s.getReg .x12=0xffeb20) :
    let t:=b0.res.toState s
    Steps Images.verifyImage s b0.res.steps b0.res.cycles t ∧ Chunk s t 0xffecb8 0xffeb10 0xffeb20 0x26e4 := by
  intro t
  have run:=path_steps b0 (s:=s) trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) src) dst) stop)
  refine ⟨run,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact CopyWord.put_all (s.getMem 0xffecb8) (s.getMem 0xffeb10)
  · intro a ne
    apply result_frame_outside_constants b0.res s 0xffeb10 0xffeb11
    · have hx:a.toNat≠0xffeb10 := fun h => ne (BitVec.eq_of_toNat_eq h)
      omega
    · decide +kernel

shrincs_block b1 := pathRun {} Images.verifyImage 0 48 0x26e4 (init 0xffecc0 0xffeb18 0xffeb20)
theorem run1 (s : MachineState) (pc : s.pc=0x26e4) (src : s.getReg .x11=0xffecc0)
    (dst : s.getReg .x13=0xffeb18) (stop : s.getReg .x12=0xffeb20) :
    let t:=b1.res.toState s
    Steps Images.verifyImage s b1.res.steps b1.res.cycles t ∧ Chunk s t 0xffecc0 0xffeb18 0xffeb20 0x26fc := by
  intro t
  have run:=path_steps b1 (s:=s) trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) src) dst) stop)
  refine ⟨run,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact CopyWord.put_all (s.getMem 0xffecc0) (s.getMem 0xffeb18)
  · intro a ne
    apply result_frame_outside_constants b1.res s 0xffeb18 0xffeb19
    · have hx:a.toNat≠0xffeb18 := fun h => ne (BitVec.eq_of_toNat_eq h)
      omega
    · decide +kernel

shrincs_block b2 := pathRun {} Images.verifyImage 0 48 0x26e4 (init 0x30 0xffeb20 0xffeb40)
theorem run2 (s : MachineState) (pc : s.pc=0x26e4) (src : s.getReg .x11=0x30)
    (dst : s.getReg .x13=0xffeb20) (stop : s.getReg .x12=0xffeb40) :
    let t:=b2.res.toState s
    Steps Images.verifyImage s b2.res.steps b2.res.cycles t ∧ Chunk s t 0x30 0xffeb20 0xffeb40 0x26e4 := by
  intro t
  have run:=path_steps b2 (s:=s) trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) src) dst) stop)
  refine ⟨run,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact CopyWord.put_all (s.getMem 0x30) (s.getMem 0xffeb20)
  · intro a ne
    apply result_frame_outside_constants b2.res s 0xffeb20 0xffeb21
    · have hx:a.toNat≠0xffeb20 := fun h => ne (BitVec.eq_of_toNat_eq h)
      omega
    · decide +kernel

shrincs_block b3 := pathRun {} Images.verifyImage 0 48 0x26e4 (init 0x38 0xffeb28 0xffeb40)
theorem run3 (s : MachineState) (pc : s.pc=0x26e4) (src : s.getReg .x11=0x38)
    (dst : s.getReg .x13=0xffeb28) (stop : s.getReg .x12=0xffeb40) :
    let t:=b3.res.toState s
    Steps Images.verifyImage s b3.res.steps b3.res.cycles t ∧ Chunk s t 0x38 0xffeb28 0xffeb40 0x26e4 := by
  intro t
  have run:=path_steps b3 (s:=s) trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) src) dst) stop)
  refine ⟨run,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact CopyWord.put_all (s.getMem 0x38) (s.getMem 0xffeb28)
  · intro a ne
    apply result_frame_outside_constants b3.res s 0xffeb28 0xffeb29
    · have hx:a.toNat≠0xffeb28 := fun h => ne (BitVec.eq_of_toNat_eq h)
      omega
    · decide +kernel

shrincs_block b4 := pathRun {} Images.verifyImage 0 48 0x26e4 (init 0x40 0xffeb30 0xffeb40)
theorem run4 (s : MachineState) (pc : s.pc=0x26e4) (src : s.getReg .x11=0x40)
    (dst : s.getReg .x13=0xffeb30) (stop : s.getReg .x12=0xffeb40) :
    let t:=b4.res.toState s
    Steps Images.verifyImage s b4.res.steps b4.res.cycles t ∧ Chunk s t 0x40 0xffeb30 0xffeb40 0x26e4 := by
  intro t
  have run:=path_steps b4 (s:=s) trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) src) dst) stop)
  refine ⟨run,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact CopyWord.put_all (s.getMem 0x40) (s.getMem 0xffeb30)
  · intro a ne
    apply result_frame_outside_constants b4.res s 0xffeb30 0xffeb31
    · have hx:a.toNat≠0xffeb30 := fun h => ne (BitVec.eq_of_toNat_eq h)
      omega
    · decide +kernel

shrincs_block b5 := pathRun {} Images.verifyImage 0 48 0x26e4 (init 0x48 0xffeb38 0xffeb40)
theorem run5 (s : MachineState) (pc : s.pc=0x26e4) (src : s.getReg .x11=0x48)
    (dst : s.getReg .x13=0xffeb38) (stop : s.getReg .x12=0xffeb40) :
    let t:=b5.res.toState s
    Steps Images.verifyImage s b5.res.steps b5.res.cycles t ∧ Chunk s t 0x48 0xffeb38 0xffeb40 0x26fc := by
  intro t
  have run:=path_steps b5 (s:=s) trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) src) dst) stop)
  refine ⟨run,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact CopyWord.put_all (s.getMem 0x48) (s.getMem 0xffeb38)
  · intro a ne
    apply result_frame_outside_constants b5.res s 0xffeb38 0xffeb39
    · have hx:a.toNat≠0xffeb38 := fun h => ne (BitVec.eq_of_toNat_eq h)
      omega
    · decide +kernel
end ShrincsGolfCandidate.Sparse2928.VerifyMemcpy
