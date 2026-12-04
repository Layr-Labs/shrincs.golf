import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenLeafPack
import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenLeaf
namespace ShrincsGolfCandidate.Sparse2928.KeygenLeafControl
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open KeygenChain
set_option maxHeartbeats 750000
set_option maxRecDepth 14000

def stack := pin SymState.init .x2 sp
shrincs_block readCount := pathRun {} Images.keygenImage 0x1480 1 0x147c stack
shrincs_block initPack := pathRun {} Images.keygenImage 0x14a4 9 0x1480 (pin stack .x9 20)
shrincs_block packDone := pathRun {} Images.keygenImage 0x14fc 6 0x14d0 stack
def padInput := pin (pin (pin (pin SymState.init .x12 42) .x13 48) .x11 0xfffe38) .x20 0xfffe68
shrincs_block tail := pathRun {} Images.keygenImage 0x1204 21 0x14fc padInput

def keep (r : Reg) := r∈[Reg.x2,.x8,.x19,.x22,.x23,.x24,.x25,.x27]
structure Init (s t : MachineState) : Prop where
  pc : t.pc=0x14a4
  zero : t.getReg .x10=0
  ix : t.getReg .x11=0
  src : t.getReg .x12=0xff9ab0
  dst : t.getReg .x13=0xfffd00
  reg9 : t.getReg .x9=20
  leaf : t.getReg .x18=s.getMem 0xff9a40
  stop : t.getReg .x20=s.getMem 0xff99e8
  regs (r) : keep r→t.getReg r=s.getReg r
  mem (a) : t.getMem a=s.getMem a

theorem begin_pack (s : MachineState) (pc : s.pc=0x147c) (stk : s.getReg .x2=sp) (l : s.getMem 0xff99f8=20) :
    ∃ u,Steps Images.keygenImage s 10 10 u ∧ Init s u := by
  let t:=readCount.res.toState s
  have a:=path_steps readCount (s:=s) trivial (pin_entry (init_entry s pc) stk)
  have b:=path_steps initPack (s:=t) trivial (pin_entry (pin_entry (init_entry t (by rfl)) (show t.getReg .x2=sp from rfl)) (show t.getReg .x9=20 from l))
  refine ⟨_,a.trans b,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,fun _=>rfl⟩
  intro r h;cases r <;> first | exact False.elim (absurd h (by unfold keep;decide)) | exact stk.symm | rfl

def kept (r : Reg) := r∈[Reg.x2,.x8,.x9,.x18,.x19,.x22,.x23,.x24,.x25,.x27]
structure Padded (s t : MachineState) : Prop where
  pc : t.pc=0x1204
  mask : t.getReg .x10=s.getReg .x10 <<< 40
  index : t.getReg .x14=s.getMem 0xff9a38
  zero (k : Fin 6) : t.getMem (BitVec.ofNat 64 (0xfffe38+8*k.val))=0
  regs (r) : kept r→t.getReg r=s.getReg r
  mem (a : Word) : a.toNat<0xfffe38 ∨ 0xfffe68≤a.toNat → t.getMem a=s.getMem a

theorem pad (s : MachineState) (pc : s.pc=0x14d0) (stk : s.getReg .x2=sp) (out : s.getReg .x20=0xfffe68)
    (dst : s.getMem 0xff9a08=0xfffe38) (n : s.getMem 0xff9a30=42) (cap : s.getMem 0xff9a28=48) :
    ∃ u,Steps Images.keygenImage s 26 26 u ∧ Padded s u := by
  let t:=packDone.res.toState s
  have a:=path_steps packDone (s:=s) trivial (pin_entry (init_entry s pc) stk)
  have b:=path_steps tail (s:=t) trivial
    (pin_entry (pin_entry (pin_entry (pin_entry (init_entry t (by rfl)) (show t.getReg .x12=42 from n))
      (show t.getReg .x13=48 from cap)) (show t.getReg .x11=0xfffe38 from dst)) (show t.getReg .x20=0xfffe68 from out))
  refine ⟨_,a.trans b,rfl,rfl,rfl,?_,?_,?_⟩
  · intro k;fin_cases k <;> rfl
  · intro r h;cases r <;> first | exact False.elim (absurd h (by unfold kept;decide)) | exact stk.symm | rfl
  · intro addr ho;exact result_frame_outside_constants tail.res t 0xfffe38 0xfffe68 addr ho (by decide +kernel)

theorem header (l : Nat) (hl : l<256) (m : Word) :
    ((12544 : Word)+BitVec.ofNat 64 (65536*l))+(m <<< 40)=Frames.header (Frames.base 0 1 3 l 0 0) m := by
  apply BitVec.eq_of_toNat_eq
  rw [Frames.header,BitVec.toNat_append,←Nat.shiftLeft_add_eq_or_of_lt (Frames.base 0 1 3 l 0 0).isLt]
  simp only [Frames.base,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,
    BitVec.extractLsb'_toNat,Nat.shiftRight_zero,Nat.shiftLeft_eq]
  change ((12544+65536*l%2^64)%2^64+m.toNat*2^40%2^64)%2^64 =
    (m.toNat%2^24)*2^40+(12544+65536*l)%2^40
  omega
end ShrincsGolfCandidate.Sparse2928.KeygenLeafControl
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenLeafControl.begin_pack
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenLeafControl.pad
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenLeafControl.header
