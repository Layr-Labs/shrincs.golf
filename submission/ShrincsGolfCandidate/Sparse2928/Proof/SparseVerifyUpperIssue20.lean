import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperLeaf20
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperIssue20
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open VerifyUpperBlocks
set_option maxHeartbeats 1100000
set_option maxRecDepth 26000

def pinLen:=pin (pin SymState.init .x2 sp) .x23 20
shrincs_block initBlock := pathRun {} Images.verifyImage 0x1e18 6 0x1e04 pinLen
shrincs_block issue := pathRun {} Images.verifyImage 0 90 0x1e44 pinLen

structure Saved (s t:MachineState) : Prop where
  regs : ∀ r:Reg,r∉[Reg.x5,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17] → t.getReg r=s.getReg r

theorem start (s:MachineState) (pc:s.pc=0x1e04) (stack:s.getReg .x2=sp) (len:s.getReg .x23=20) :
    let t:=initBlock.res.toState s
    Steps Images.verifyImage s 5 5 t ∧ t.pc=0x1e18 ∧ t.getReg .x10=0 ∧ t.getReg .x11=0 ∧
    t.getReg .x14=0xffe600 ∧ t.getReg .x12=0xffe870 ∧ Saved s t ∧ t.mem=s.mem := by
  intro t
  refine ⟨path_steps initBlock trivial (pin_entry (pin_entry (init_entry s pc) stack) len),rfl,rfl,rfl,rfl,rfl,⟨?_⟩,rfl⟩
  intro r hr
  cases r <;> first | exact False.elim (hr (by decide)) | exact stack.symm | exact len.symm | rfl

def blockBase : Nat := 0xffe858
def addr (i:Nat) : Word := BitVec.ofNat 64 (blockBase+8*i)

theorem headWord (s:MachineState) : (issue.res.toState s).getMem (addr 0)=
    ((s.getReg .x10 <<< (40:Nat))+(s.getReg .x13+s.getReg .x21))+256 := by rfl

theorem words (s:MachineState) (i:Fin 48) :
    (issue.res.toState s).getMem (addr i.val) =
      if i.val=0 then ((s.getReg .x10 <<< (40:Nat))+(s.getReg .x13+s.getReg .x21))+256
      else if i.val=1 then s.getReg .x9
      else if i.val<2+2*20 then s.getMem (addr i.val)
      else 0 := by
  fin_cases i <;> rfl

theorem request (s:MachineState) (pc:s.pc=0x1e44) (stack:s.getReg .x2=sp) (len:s.getReg .x23=20) :
    let t:=issue.res.toState s
    ∃ k,Steps Images.verifyImage s k k t ∧ k≤55 ∧ fetch Images.verifyImage t=some (.base .ECALL) ∧
       t.getReg .x5=0 ∧ t.getReg .x10=0xffe858 ∧ t.getReg .x11=384 ∧ t.getReg .x12=0xffe838 ∧ Saved s t ∧
       ∀ a:Word,(a.toNat<blockBase ∨ blockBase+384≤a.toNat) → t.getMem a=s.getMem a := by
  intro t
  refine ⟨_,path_steps issue trivial (pin_entry (pin_entry (init_entry s pc) stack) len),
    by decide +kernel,path_ecall issue trivial rfl,rfl,rfl,rfl,rfl,⟨?_⟩,?_⟩
  · intro r hr;cases r <;> first | exact False.elim (hr (by decide)) | exact stack.symm | exact len.symm | rfl
  · intro a ha;exact result_frame_outside_constants issue.res s blockBase (blockBase+384) a ha (by decide +kernel)

end ShrincsGolfCandidate.Sparse2928.VerifyUpperIssue20
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperIssue20.request
