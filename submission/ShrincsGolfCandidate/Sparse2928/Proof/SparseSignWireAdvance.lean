import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWirePayload
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWireHigh
namespace ShrincsGolfCandidate.Sparse2928.SignWireAdvance
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
set_option maxHeartbeats 600000
set_option maxRecDepth 16000
abbrev W (n : Nat):Word:=BitVec.ofNat 64 n
def shifted (n : Nat) := (BitVec.ofNat 32 (n+2^32-90)).signExtend 64
def pcAt (n : Nat):Word:= if n=180 then 0x2c24 else 0x2b5c
structure Row (s : MachineState) (n : Nat) : Prop where
  a : s.getReg .x11=W n
  b : s.getReg .x12=W n
  src : s.getReg .x13=W (0xffe188+24*n)
  dst : s.getReg .x14=W (0xfff28f+16*n)
  rel : s.getReg .x15=shifted n
  limit : s.getReg .x5=180
def held (r : Reg):Bool := match r with | .x11 | .x12 | .x13 | .x14 | .x15 => false | _=>true
shrincs_block advance := symRunAux {} (Images.signCode.drop 1745) 0x2b44 6 SymState.init
structure Next (s t : MachineState) (i : Fin 180) : Prop where
  pc : t.pc=pcAt (i.val+1)
  row : Row t (i.val+1)
  regs (r : Reg) (hr:held r) : t.getReg r=s.getReg r
  mem : t.mem=s.mem
theorem run (s : MachineState) (i : Fin 180) (pc:s.pc=0x2b44) (h:Row s i.val) :
    ∃ t,Steps Images.signImage s 6 6 t ∧ Next s t i := by
  have p:=block_steps advance (codeAt_drop Images.signImage 0x2b44 1745 rfl (by decide)) trivial (init_entry s pc)
  refine ⟨_,p,?_,⟨?_,?_,?_,?_,?_,h.limit⟩,?_,rfl⟩
  · change (if s.getReg .x11+1==s.getReg .x5 then (0x2c24 : Word) else 0x2b5c)=_
    rw [h.a,h.limit];clear p h pc s;revert i;decide +kernel
  · change s.getReg .x11+1=_;rw [h.a];clear p h pc s;revert i;decide +kernel
  · change s.getReg .x12+1=_;rw [h.b];clear p h pc s;revert i;decide +kernel
  · change s.getReg .x13+24=_;rw [h.src];clear p h pc s;revert i;decide +kernel
  · change s.getReg .x14+16=_;rw [h.dst];clear p h pc s;revert i;decide +kernel
  · change BinOp.eval (.w .add) (s.getReg .x15) 1=_
    rw [h.rel];clear p h pc s;revert i;decide +kernel
  · intro r hr;cases r <;> first | rfl | cases (show false=true from hr)
end ShrincsGolfCandidate.Sparse2928.SignWireAdvance
#print axioms ShrincsGolfCandidate.Sparse2928.SignWireAdvance.run
