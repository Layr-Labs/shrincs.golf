import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtLeaf21Pack
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtLeaf
namespace ShrincsGolfCandidate.Sparse2928.SignHtLeaf21Control
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open SignHtWalk
set_option maxHeartbeats 750000
set_option maxRecDepth 14000

def stack := pin SymState.init .x2 sp
shrincs_block readCount := pathRun {} Images.signImage 0x2544 1 0x2540 stack
shrincs_block initPack := pathRun {} Images.signImage 0x2568 9 0x2544 (pin stack .x9 21)
shrincs_block packDone := pathRun {} Images.signImage 0x25c0 6 0x2594 stack
def padInput := pin (pin (pin (pin SymState.init .x12 44) .x13 48) .x11 0xffddf8) .x20 0xffde18
shrincs_block tail := pathRun {} Images.signImage 0x22c8 15 0x25c0 padInput

def keep (r : Reg) := r∈[Reg.x2,.x8,.x19,.x22,.x23,.x24,.x25,.x27]
structure Init (s t : MachineState) : Prop where
  pc : t.pc=0x2568
  zero : t.getReg .x10=0
  ix : t.getReg .x11=0
  src : t.getReg .x12=0xff7a60
  dst : t.getReg .x13=0xffdcb0
  reg9 : t.getReg .x9= 21
  leaf : t.getReg .x18=s.getMem 0xff79f0
  stop : t.getReg .x20=s.getMem 0xff7998
  regs (r) : keep r→t.getReg r=s.getReg r
  mem (a) : t.getMem a=s.getMem a

theorem begin_pack (s : MachineState) (pc : s.pc=0x2540) (stk : s.getReg .x2=sp) (l : s.getMem 0xff79a8= 21) :
    ∃ u,Steps Images.signImage s 10 10 u ∧ Init s u := by
  let t:=readCount.res.toState s
  have a:=path_steps readCount (s:=s) trivial (pin_entry (init_entry s pc) stk)
  have b:=path_steps initPack (s:=t) trivial (pin_entry (pin_entry (init_entry t (by rfl)) (show t.getReg .x2=sp from rfl)) (show t.getReg .x9= 21 from l))
  refine ⟨_,a.trans b,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,fun _=>rfl⟩
  intro r h;cases r <;> first | exact False.elim (absurd h (by unfold keep;decide)) | exact stk.symm | rfl

def kept (r : Reg) := r∈[Reg.x2,.x8,.x9,.x18,.x19,.x22,.x23,.x24,.x25,.x27]
structure Padded (s t : MachineState) : Prop where
  pc : t.pc=0x22c8
  mask : t.getReg .x10=s.getReg .x10 <<< 40
  index : t.getReg .x14=s.getMem 0xff79e8
  zero (k : Fin 4) : t.getMem (BitVec.ofNat 64 (0xffddf8+8*k.val))=0
  regs (r) : kept r→t.getReg r=s.getReg r
  mem (a : Word) : a.toNat<0xffddf8 ∨ 0xffde18≤a.toNat → t.getMem a=s.getMem a

theorem pad (s : MachineState) (pc : s.pc=0x2594) (stk : s.getReg .x2=sp) (out : s.getReg .x20=0xffde18)
    (dst : s.getMem 0xff79b8=0xffddf8) (n : s.getMem 0xff79e0=44) (cap : s.getMem 0xff79d8=48) :
    ∃ u,Steps Images.signImage s 20 20 u ∧ Padded s u := by
  let t:=packDone.res.toState s
  have a:=path_steps packDone (s:=s) trivial (pin_entry (init_entry s pc) stk)
  have b:=path_steps tail (s:=t) trivial
    (pin_entry (pin_entry (pin_entry (pin_entry (init_entry t (by rfl)) (show t.getReg .x12=44 from n))
      (show t.getReg .x13=48 from cap)) (show t.getReg .x11=0xffddf8 from dst)) (show t.getReg .x20=0xffde18 from out))
  refine ⟨_,a.trans b,rfl,rfl,rfl,?_,?_,?_⟩
  · intro k;fin_cases k <;> rfl
  · intro r h;cases r <;> first | exact False.elim (absurd h (by unfold kept;decide)) | exact stk.symm | rfl
  · intro addr ho;exact result_frame_outside_constants tail.res t 0xffddf8 0xffde18 addr ho (by decide +kernel)

end ShrincsGolfCandidate.Sparse2928.SignHtLeaf21Control
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtLeaf21Control.begin_pack
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtLeaf21Control.pad

