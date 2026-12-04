import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestPairs

namespace ShrincsGolfCandidate.Sparse2928.VerifyForestOuter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestPairs
set_option maxRecDepth 18000
set_option maxHeartbeats 500000

abbrev signature : Word := 0xffecb8
def ptr (j : Nat) := BitVec.ofNat 64 (0xffecb8+1328+24*j)
def roPins (j : Nat) := pin (pin (pin (pin SymState.init .x2 sp) .x18 reader) .x14 (ptr j)) .x13 (BitVec.ofNat 64 j)
def hd (j : Nat) : Word := BitVec.ofNat 64 (1536+2^28*j)
shrincs_block select0 := symRunAux {} (Images.verifyCode.drop 780) 0x1c30 7 (roPins 0)
shrincs_block select1 := symRunAux {} (Images.verifyCode.drop 780) 0x1c30 7 (roPins 1)
shrincs_block select2 := symRunAux {} (Images.verifyCode.drop 780) 0x1c30 7 (roPins 2)
shrincs_block select3 := symRunAux {} (Images.verifyCode.drop 780) 0x1c30 7 (roPins 3)
shrincs_block select4 := symRunAux {} (Images.verifyCode.drop 780) 0x1c30 7 (roPins 4)
shrincs_block select5 := symRunAux {} (Images.verifyCode.drop 780) 0x1c30 7 (roPins 5)

def sel (j : Fin 6) : Result := ![select0.res,select1.res,select2.res,select3.res,select4.res,select5.res] j
shrincs_block oddOrder := pathRun {} Images.verifyImage 0x1bb8 3 0x1bac SymState.init
shrincs_block evenOrder := pathRun {} Images.verifyImage 0x1bb8 7 0x1c4c SymState.init
def order (odd : Bool) : Result := if odd then oddOrder.res else evenOrder.res
def orderPc (odd : Bool) : Word := if odd then 0x1bac else 0x1c4c
def orderSteps (odd : Bool) : Nat := if odd then 3 else 7

theorem order_steps (odd : Bool) (s : MachineState) (pc : s.pc=orderPc odd) :
    Steps Images.verifyImage s (orderSteps odd) (orderSteps odd) ((order odd).toState s) := by
  cases odd with
  | false => exact path_steps evenOrder trivial (init_entry s pc)
  | true => exact path_steps oddOrder trivial (init_entry s pc)

structure Head (j : Fin 6) (s : MachineState) : Prop where
  pc : s.pc=0x1c30
  stack : s.getReg .x2=sp
  readerReg : s.getReg .x18=reader
  pointer : s.getReg .x14=ptr j.val
  level : s.getReg .x13=BitVec.ofNat 64 j.val

theorem select_steps (j : Fin 6) (s : MachineState) (h : Head j s) :
    Steps Images.verifyImage s 7 7 ((sel j).toState s) := by
  have pins : (roPins j.val).toState s 0x1c30=s :=
    pin_entry (pin_entry (pin_entry (pin_entry (init_entry s h.pc) h.stack) h.readerReg) h.pointer) h.level
  have code := codeAt_drop Images.verifyImage 0x1c30 780 rfl (by decide)
  fin_cases j
  · exact block_steps select0 code trivial pins
  · exact block_steps select1 code trivial pins
  · exact block_steps select2 code trivial pins
  · exact block_steps select3 code trivial pins
  · exact block_steps select4 code trivial pins
  · exact block_steps select5 code trivial pins

def exponent (j : Fin 6) (w : BitVec 32) : Word :=
  BinOp.eval (.w .sra) (w.signExtend 64) (BitVec.ofNat 64 j.val)
def oddTest (j : Fin 6) (w : BitVec 32) : Bool := CmpOp.ne.eval (exponent j w &&& 1) 0

theorem selected (j : Fin 6) (s : MachineState) :
    let t:=(sel j).toState s
    let w:=s.getWord32 0xffeb10
    t.pc=orderPc (oddTest j w) ∧ t.getReg .x5=exponent j w ∧ t.getReg .x15=w.signExtend 64 ∧
    t.getReg .x8=s.getMem (ptr j.val-16) ∧ t.getReg .x31=s.getMem (ptr j.val-8) ∧ t.getReg .x30=s.getMem (ptr j.val) := by
  intro t w
  fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
end ShrincsGolfCandidate.Sparse2928.VerifyForestOuter
