import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyHmsg
namespace ShrincsGolfCandidate.Sparse2928.VerifyWotsBlocks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
set_option maxHeartbeats 500000
set_option maxRecDepth 18000

abbrev caller : Word := 0xffea70
abbrev sp : Word := 0xffea10
abbrev src : Nat := 0xffea10
abbrev dst : Nat := 0xffea50
abbrev digits : Word := 0xffea88

def entry := pin (pin (pin SymState.init .x2 caller) .x15 caller) .x16 digits
shrincs_block request := pathRun {} Images.verifyImage 0 55 0x144c entry

theorem dispatch (s : MachineState) (pc : s.pc=0x144c) (stack : s.getReg .x2=caller)
    (ptr : s.getReg .x15=caller) (digitsPtr : s.getReg .x16=digits) :
    let t := request.res.toState s
    Steps Images.verifyImage s 54 54 t ∧ fetch Images.verifyImage t=some (.base .ECALL) ∧
    t.getReg .x5=0 ∧ t.getReg .x10=sp ∧ t.getReg .x11=64 ∧ t.getReg .x12=BitVec.ofNat 64 dst ∧
    t.getReg .x2=sp ∧ t.getReg .x17=s.getReg .x11 ∧ t.getReg .x16=digits ∧
    (∀ a : Word, caller.toNat ≤ a.toNat → t.getMem a=s.getMem a) := by
  intro t
  refine ⟨?_,path_ecall request trivial rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  · exact path_steps request (s:=s) trivial
      (pin_entry (pin_entry (pin_entry (init_entry s pc) stack) ptr) digitsPtr)
  · intro a ha
    exact result_frame_const_above request.res s caller.toNat a ha (by decide +kernel)

theorem valid (s : MachineState) : hashArgumentsValid (request.res.toState s) = true := by
  unfold hashArgumentsValid
  change hashArgumentsValid (((initialMachine.setReg .x10 sp).setReg .x11 64).setReg .x12 (BitVec.ofNat 64 dst))=true
  decide
end ShrincsGolfCandidate.Sparse2928.VerifyWotsBlocks
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyWotsBlocks.dispatch
