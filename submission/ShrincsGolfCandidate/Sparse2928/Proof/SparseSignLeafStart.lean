import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignLeafState
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardStart
namespace ShrincsGolfCandidate.Sparse2928.SignLeafStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignLeafClimb
set_option maxRecDepth 18000
set_option maxHeartbeats 800000

def layout := pin (pin (pin SymState.init .x2 sp) .x21 0xffdcd8) .x22 0xffdc98
shrincs_block prep := symRunAux {} (Images.signCode.drop 707) 0x1b0c 10 layout
def held (r:Reg) := !([Reg.x12,.x14,.x15].contains r)
def stored (a:Word) := a.toNat<src ∨ src+64≤a.toNat
structure Input (s:MachineState) (slot:Fin 180) (row i depth cap mark:Nat) (addr:Word) (tip:Node129):Prop where
  pc:s.pc=0x1b0c
  sp_:s.getReg .x2=sp
  pad:s.getReg .x21=0xffdcd8
  buf:s.getReg .x22=0xffdc98
  step:s.getReg .x24=0x200000000
  index:s.getReg .x26=W i <<< (16:Nat)
  tag:s.getMem 0xffaa68=VerifyForestChain.base row 0 depth 0
  owner:s.getReg .x9=addr
  slotReg:s.getReg .x20=lane slot 0
  size:s.getMem 0xffaad0=W cap
  low:s.getReg .x10=tip.1
  high:s.getReg .x11=tip.2.1
  top:s.getReg .x12 &&& 1=topBit64 tip.2.2
  watch:s.getReg .x13=clock mark 0
structure Output (s t:MachineState) (slot:Fin 180) (row i depth cap mark:Nat) (addr:Word) (tip:Node129):Prop where
  pc:t.pc=0x1b34
  state:State t slot row i depth 0 cap mark addr tip
  regs (r):held r=true → t.getReg r=s.getReg r
  mem (a):stored a → t.getMem a=s.getMem a
theorem run (s:MachineState) (slot:Fin 180) (row:Fin 11) (i:Fin 16) (depth cap mark:Nat) (addr:Word) (tip:Node129)
    (h:Input s slot row.val i.val depth cap mark addr tip) :
    ∃ t,Steps Images.signImage s 10 10 t ∧ Output s t slot row.val i.val depth cap mark addr tip:=by
  let t:=prep.res.toState s
  have path:=block_steps prep (codeAt_drop Images.signImage 0x1b0c 707 rfl (by decide)) (s:=s) trivial
    (pin_entry (pin_entry (pin_entry (init_entry s h.pc) h.sp_) h.pad) h.buf)
  have pc:t.pc=0x1b34:=by
    change (if s.getReg .x20==0 then (0x1b44:Word) else 0x1b34)=_
    rw [h.slotReg,beq_eq_false_iff_ne.mpr (lane_nonzero slot)];rfl
  have head:t.getReg .x14=VerifyForestChain.base row.val i.val depth 0:=by
    change s.getMem 0xffaa68+s.getReg .x26=_
    rw [h.tag,h.index,SignGuardStart.head]
  refine ⟨t,path,pc,⟨⟨rfl,rfl,h.step,head,h.low,h.high,h.top,h.owner,rfl,rfl,rfl,rfl⟩,h.slotReg,h.size,h.watch⟩,?_,?_⟩
  · intro r hr;cases r <;> first | cases (show false=true from hr) | exact h.sp_.symm | exact h.pad.symm | exact h.buf.symm | rfl
  · intro a ha;exact result_frame_outside_constants prep.res s src (src+64) a ha (by decide +kernel)
end ShrincsGolfCandidate.Sparse2928.SignLeafStart
#print axioms ShrincsGolfCandidate.Sparse2928.SignLeafStart.run
