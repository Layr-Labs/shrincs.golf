import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtReturn
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtArrayClear
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDecodeData
namespace ShrincsGolfCandidate.Sparse2928.SignHtActivate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignHtWalk
open _root_.Sparse2928.Digits
set_option maxHeartbeats 950000
set_option maxRecDepth 18000
def table (l:Fin 4):Word:=W (0xfffe18+16*l.val)
def geom (l:Fin 4):Word:=W (htH l+2^32*htL l)
def mode (l:Fin 4):Word:=W (htW l+2^32*htTargetSum l)
def frame(a:Word):=a.toNat<0xff7960 ∨ 0xffdee0≤a.toNat
shrincs_block header:=pathRun {} Images.signImage 0x2138 22 0x20e0 (pin SymState.init .x2 0xffdee0)
private theorem lookup (l:Fin 4):0xfffe18+((((BitVec.ofNat 4 l.val).setWidth 64) <<< (32:Nat)) >>> (28:Nat))=table l:=by revert l;decide +kernel
theorem g (s:MachineState) (p:SignDecodeData.Present s) (l:Fin 4):s.getMem (table l)=geom l:=by
  apply (p _ ?_).trans ?_
  · clear * - l;revert l;decide +kernel
  · clear * - l;revert l;decide +kernel
theorem m (s:MachineState) (p:SignDecodeData.Present s) (l:Fin 4):s.getMem (table l+8)=mode l:=by
  apply (p _ ?_).trans ?_
  · clear * - l;revert l;decide +kernel
  · clear * - l;revert l;decide +kernel
structure Hdr (s t:MachineState) (l:Fin 4):Prop where
  pc:t.pc=0x2138
  stack:t.getReg .x2=sp
  data:t.getReg .x11=table l
  saved:SignHtReturn.Saved t s
  regs(r:Reg):r∉[Reg.x2,.x5,.x11]→t.getReg r=s.getReg r
  mem(a:Word):(a.toNat<0xffde78 ∨ 0xffdee0≤a.toNat)→t.getMem a=s.getMem a

theorem head (s:MachineState) (l:Fin 4) (pc:s.pc=0x20e0) (stk:s.getReg .x2=0xffdee0)
    (layer:s.getReg .x13=(BitVec.ofNat 4 l.val).setWidth 64):
    ∃ t,Steps Images.signImage s 22 22 t ∧ Hdr s t l:=by
  let t:=header.res.toState s
  have p:=path_steps header (s:=s) trivial (pin_entry (init_entry s pc) stk)
  refine ⟨_,p,rfl,rfl,?_,?_,?_,fun a ha=>result_frame_outside_constants header.res s 0xffde78 0xffdee0 a ha (by decide +kernel)⟩
  · change (((s.getReg .x13 <<< (32:Nat)) >>> (28:Nat)))+0xfffe18=_
    rw [layer,BitVec.add_comm];exact lookup l
  · intro i;fin_cases i <;> rfl
  · intro r hr;cases r <;> first | exact False.elim (absurd hr (by decide)) | rfl
end ShrincsGolfCandidate.Sparse2928.SignHtActivate
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtActivate.head
