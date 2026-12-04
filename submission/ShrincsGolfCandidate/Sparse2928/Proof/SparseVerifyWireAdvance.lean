import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWireLane
namespace ShrincsGolfCandidate.Sparse2928.VerifyWireAdvance
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
set_option maxHeartbeats 600000
set_option maxRecDepth 14000

shrincs_block adv := symRunAux {} (Images.verifyCode.drop 1339) 0x24ec 6 SymState.init

def which (n : Nat) : Word := if n=180 then 0x2558 else 0x2504
def negIndex (n : Nat) : Word := (BitVec.ofNat 32 (n+2^32-90)).signExtend 64
def readPtr (n : Nat) : Word := BitVec.ofNat 64 (111+16*n)
def writePtr (n : Nat) : Word := BitVec.ofNat 64 (0xffecd8+24*n)

structure Indices (s : MachineState) (i : Nat) : Prop where
  i0 : s.getReg .x12=BitVec.ofNat 64 i
  i1 : s.getReg .x13=BitVec.ofNat 64 i
  shifted : s.getReg .x16=negIndex i
  src : s.getReg .x15=readPtr i
  dst : s.getReg .x14=writePtr i
  limit : s.getReg .x6=180

def keep (r : Reg) : Bool :=
  match r with | .x12 | .x13 | .x14 | .x15 | .x16 => false | _ => true

structure Next (s t : MachineState) (i : Fin 180) : Prop where
  pc : t.pc=which (i.val+1)
  indices : Indices t (i.val+1)
  regs (r : Reg) (k : keep r) : t.getReg r=s.getReg r
  mem (a : Word) : t.getMem a=s.getMem a

theorem run (s : MachineState) (i : Fin 180) (h : Indices s i.val) (pc : s.pc=0x24ec) :
    Steps Images.verifyImage s adv.res.steps adv.res.cycles (adv.res.toState s) ∧ Next s (adv.res.toState s) i := by
  have access := codeAt_drop Images.verifyImage 0x24ec 1339 rfl (by decide)
  have path := (symRunAux_sound {} Images.verifyImage s _ _ _ _ _ adv access (by simp [adv.res])).1
  rw [init_entry s pc] at path
  refine ⟨path,?_,⟨?_,?_,?_,?_,?_,h.limit⟩,?_,fun _=>rfl⟩
  · change (if (s.getReg .x12+1 == s.getReg .x6) then (0x2558 : Word) else 0x2504)=_
    rw [h.i0,h.limit];clear path h pc s;revert i;decide +kernel
  · change s.getReg .x12+1=_;rw [h.i0];clear path h pc s;revert i;decide +kernel
  · change s.getReg .x13+1=_;rw [h.i1];clear path h pc s;revert i;decide +kernel
  · change BinOp.eval (.w .add) (s.getReg .x16) 1=_;rw [h.shifted];clear path h pc s;revert i;decide +kernel
  · change s.getReg .x15+16=_;rw [h.src];clear path h pc s;revert i;decide +kernel
  · change s.getReg .x14+24=_;rw [h.dst];clear path h pc s;revert i;decide +kernel
  · intro r hk;cases r <;> first | rfl | cases (show false=true from hk)

end ShrincsGolfCandidate.Sparse2928.VerifyWireAdvance
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyWireAdvance.run
