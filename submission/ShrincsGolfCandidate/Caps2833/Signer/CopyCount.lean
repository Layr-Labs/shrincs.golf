import ShrincsGolfCandidate.Caps2833.Signer.CopyStart

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.CopyDigit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical Parameters
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open private index_spans addZero from ShrincsGolfCandidate.Caps2833.Signer.CopyStart
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem len_branch (s:MachineState) (pc:s.pc=0x1d18#64) (n:Word) (sz:s.getReg .x12=n) (live:n≠0#64) :
    Steps signImage s 2 2 (b1d18 s) ∧ (b1d18 s).pc=0x1d20#64 ∧ (b1d18 s).getReg .x12=n :=by
  refine ⟨b1d18_steps s pc (by trivial),?_,sz⟩
  change (if s.getReg .x12==0#64 then _ else _)=_;rw [sz,beq_eq_false_iff_ne.mpr live];rfl

theorem length_load (s:MachineState) (pc:s.pc=0x1d14#64) (r:Bool) (k:Fin 4) (rom:rodata s) (a:s.getReg .x10=lengthIndex r k) :
    Steps signImage s 1 1 (b1d14 s) ∧ (b1d14 s).pc=0x1d18#64 ∧
    (b1d14 s).getReg .x12=BitVec.ofNat 64 (params r k.val).len :=by
  refine ⟨b1d14_steps s pc (by rw [a,addZero];exact (index_spans r k).1),?_,?_⟩
  · change s.pc+4=_;rw [pc];rfl
  · change LoadKind.read s (s.getReg .x10+signExtend12 0#12) .wu=_
    rw [a,addZero];exact len_word s r k rom

theorem length_read (s:MachineState) (pc:s.pc=0x1d00#64) (r:Bool) (k:Fin 4) (a:Setup s r k) (rom:rodata s) :
    Steps signImage s 8 8 (afterLength s) ∧ (afterLength s).pc=0x1d20#64 ∧
    (afterLength s).getReg .x12=BitVec.ofNat 64 (params r k.val).len :=by
  obtain ⟨front,addr⟩:=len_prefix s pc r k a
  have same:rodata (b1d00 s):=rom
  obtain ⟨read,pc2,size⟩:=length_load (b1d00 s) rfl r k same addr
  have nonzero (r:Bool) (k:Fin 4) : BitVec.ofNat 64 (params r k.val).len≠0#64 :=by cases r <;>fin_cases k <;>decide +kernel
  obtain ⟨branch,pc3,sz⟩:=len_branch _ pc2 _ size (nonzero r k)
  exact ⟨(front.trans read).trans branch,pc3,sz⟩

#check length_read
end ShrincsGolfCandidate.Caps2833.Signer.CopyDigit
