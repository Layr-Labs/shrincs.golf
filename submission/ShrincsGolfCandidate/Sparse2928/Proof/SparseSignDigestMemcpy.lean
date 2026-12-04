import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDigestCommon
namespace ShrincsGolfCandidate.Sparse2928.SignDigestMemcpy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon SignDigestCommon
set_option maxHeartbeats 600000
set_option maxRecDepth 18000
def init (src dst stop : Word) := pin (pin (pin SymState.init .x11 src) .x13 dst) .x12 stop
structure Chunk (s t : MachineState) (source dest stop next : Nat) : Prop where
  pc : t.pc=BitVec.ofNat 64 next
  src : t.getReg .x11=BitVec.ofNat 64 (source+8)
  dst : t.getReg .x13=BitVec.ofNat 64 (dest+8)
  endPtr : t.getReg .x12=BitVec.ofNat 64 stop
  copied : t.getMem (BitVec.ofNat 64 dest)=s.getMem (BitVec.ofNat 64 source)
  frame : ∀ a : Word,a≠BitVec.ofNat 64 dest→t.getMem a=s.getMem a
  ra : t.getReg .x1=s.getReg .x1
  regs : ∀ r, keep r → t.getReg r=s.getReg r

shrincs_block block0 := pathRun {} Images.signImage 0 48 0x2ee4 (init 0xffe168 0xffdf20 0xffdf30)
theorem copy0 (s : MachineState) (pc:s.pc=0x2ee4) (src:s.getReg .x11=0xffe168)
    (dest:s.getReg .x13=0xffdf20) (endPtr:s.getReg .x12=0xffdf30) :
    ∃ t,Steps Images.signImage s block0.res.steps block0.res.cycles t ∧ Chunk s t 0xffe168 0xffdf20 0xffdf30 0x2ee4 := by
  have path:=path_steps (s:=s) block0 trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) src) dest) endPtr)
  refine ⟨_,path,rfl,rfl,rfl,rfl,?_,?_,rfl,?_⟩
  · exact CopyWord.put_all (s.getMem 0xffe168) (s.getMem 0xffdf20)
  · intro a ne
    apply result_frame_outside_constants block0.res s 0xffdf20 0xffdf21
    · have diff:a.toNat≠0xffdf20 := fun h => ne (BitVec.eq_of_toNat_eq h);omega
    · decide +kernel
  · intro r h;cases r <;> first | rfl | exact False.elim (absurd h (by decide))

shrincs_block block1 := pathRun {} Images.signImage 0 48 0x2ee4 (init 0xffe170 0xffdf28 0xffdf30)
theorem copy1 (s : MachineState) (pc:s.pc=0x2ee4) (src:s.getReg .x11=0xffe170)
    (dest:s.getReg .x13=0xffdf28) (endPtr:s.getReg .x12=0xffdf30) :
    ∃ t,Steps Images.signImage s block1.res.steps block1.res.cycles t ∧ Chunk s t 0xffe170 0xffdf28 0xffdf30 0x2efc := by
  have path:=path_steps (s:=s) block1 trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) src) dest) endPtr)
  refine ⟨_,path,rfl,rfl,rfl,rfl,?_,?_,rfl,?_⟩
  · exact CopyWord.put_all (s.getMem 0xffe170) (s.getMem 0xffdf28)
  · intro a ne
    apply result_frame_outside_constants block1.res s 0xffdf28 0xffdf29
    · have diff:a.toNat≠0xffdf28 := fun h => ne (BitVec.eq_of_toNat_eq h);omega
    · decide +kernel
  · intro r h;cases r <;> first | rfl | exact False.elim (absurd h (by decide))

shrincs_block block2 := pathRun {} Images.signImage 0 48 0x2ee4 (init 0x30 0xffdf30 0xffdf50)
theorem copy2 (s : MachineState) (pc:s.pc=0x2ee4) (src:s.getReg .x11=0x30)
    (dest:s.getReg .x13=0xffdf30) (endPtr:s.getReg .x12=0xffdf50) :
    ∃ t,Steps Images.signImage s block2.res.steps block2.res.cycles t ∧ Chunk s t 0x30 0xffdf30 0xffdf50 0x2ee4 := by
  have path:=path_steps (s:=s) block2 trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) src) dest) endPtr)
  refine ⟨_,path,rfl,rfl,rfl,rfl,?_,?_,rfl,?_⟩
  · exact CopyWord.put_all (s.getMem 0x30) (s.getMem 0xffdf30)
  · intro a ne
    apply result_frame_outside_constants block2.res s 0xffdf30 0xffdf31
    · have diff:a.toNat≠0xffdf30 := fun h => ne (BitVec.eq_of_toNat_eq h);omega
    · decide +kernel
  · intro r h;cases r <;> first | rfl | exact False.elim (absurd h (by decide))

shrincs_block block3 := pathRun {} Images.signImage 0 48 0x2ee4 (init 0x38 0xffdf38 0xffdf50)
theorem copy3 (s : MachineState) (pc:s.pc=0x2ee4) (src:s.getReg .x11=0x38)
    (dest:s.getReg .x13=0xffdf38) (endPtr:s.getReg .x12=0xffdf50) :
    ∃ t,Steps Images.signImage s block3.res.steps block3.res.cycles t ∧ Chunk s t 0x38 0xffdf38 0xffdf50 0x2ee4 := by
  have path:=path_steps (s:=s) block3 trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) src) dest) endPtr)
  refine ⟨_,path,rfl,rfl,rfl,rfl,?_,?_,rfl,?_⟩
  · exact CopyWord.put_all (s.getMem 0x38) (s.getMem 0xffdf38)
  · intro a ne
    apply result_frame_outside_constants block3.res s 0xffdf38 0xffdf39
    · have diff:a.toNat≠0xffdf38 := fun h => ne (BitVec.eq_of_toNat_eq h);omega
    · decide +kernel
  · intro r h;cases r <;> first | rfl | exact False.elim (absurd h (by decide))

shrincs_block block4 := pathRun {} Images.signImage 0 48 0x2ee4 (init 0x40 0xffdf40 0xffdf50)
theorem copy4 (s : MachineState) (pc:s.pc=0x2ee4) (src:s.getReg .x11=0x40)
    (dest:s.getReg .x13=0xffdf40) (endPtr:s.getReg .x12=0xffdf50) :
    ∃ t,Steps Images.signImage s block4.res.steps block4.res.cycles t ∧ Chunk s t 0x40 0xffdf40 0xffdf50 0x2ee4 := by
  have path:=path_steps (s:=s) block4 trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) src) dest) endPtr)
  refine ⟨_,path,rfl,rfl,rfl,rfl,?_,?_,rfl,?_⟩
  · exact CopyWord.put_all (s.getMem 0x40) (s.getMem 0xffdf40)
  · intro a ne
    apply result_frame_outside_constants block4.res s 0xffdf40 0xffdf41
    · have diff:a.toNat≠0xffdf40 := fun h => ne (BitVec.eq_of_toNat_eq h);omega
    · decide +kernel
  · intro r h;cases r <;> first | rfl | exact False.elim (absurd h (by decide))

shrincs_block block5 := pathRun {} Images.signImage 0 48 0x2ee4 (init 0x48 0xffdf48 0xffdf50)
theorem copy5 (s : MachineState) (pc:s.pc=0x2ee4) (src:s.getReg .x11=0x48)
    (dest:s.getReg .x13=0xffdf48) (endPtr:s.getReg .x12=0xffdf50) :
    ∃ t,Steps Images.signImage s block5.res.steps block5.res.cycles t ∧ Chunk s t 0x48 0xffdf48 0xffdf50 0x2efc := by
  have path:=path_steps (s:=s) block5 trivial (pin_entry (pin_entry (pin_entry (init_entry s pc) src) dest) endPtr)
  refine ⟨_,path,rfl,rfl,rfl,rfl,?_,?_,rfl,?_⟩
  · exact CopyWord.put_all (s.getMem 0x48) (s.getMem 0xffdf48)
  · intro a ne
    apply result_frame_outside_constants block5.res s 0xffdf48 0xffdf49
    · have diff:a.toNat≠0xffdf48 := fun h => ne (BitVec.eq_of_toNat_eq h);omega
    · decide +kernel
  · intro r h;cases r <;> first | rfl | exact False.elim (absurd h (by decide))
end ShrincsGolfCandidate.Sparse2928.SignDigestMemcpy
