import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWotsWord
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperBlocks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
set_option maxHeartbeats 650000
set_option maxRecDepth 14000
abbrev sp : Word := 0xffe5f0
abbrev src : Nat := 0xffe858
abbrev dst : Nat := 0xffe838
def pinned := pin SymState.init .x2 sp
shrincs_block prepare := pathRun {} Images.verifyImage 0 10 0x1dbc pinned
shrincs_block resume := symRunAux {} (Images.verifyCode.drop 889) 0x1de4 7 pinned
theorem issued (s : MachineState) (pc : s.pc=0x1dbc) (stack:s.getReg .x2=sp) :
    let t:=prepare.res.toState s
    Steps Images.verifyImage s 9 9 t ∧ fetch Images.verifyImage t=some (.base .ECALL) ∧ t.getReg .x5=0 ∧
    t.getReg .x10=BitVec.ofNat 64 src ∧ t.getReg .x11=64 ∧ t.getReg .x12=BitVec.ofNat 64 dst :=
  ⟨path_steps prepare trivial (pin_entry (init_entry s pc) stack),path_ecall prepare trivial rfl,rfl,rfl,rfl,rfl⟩
theorem after (s : MachineState) (pc:s.pc=0x1de4) (stack:s.getReg .x2=sp) :
    Steps Images.verifyImage s 7 7 (resume.res.toState s) :=
  block_steps resume (codeAt_drop Images.verifyImage 0x1de4 889 rfl (by decide)) trivial (pin_entry (init_entry s pc) stack)
def stateAfter (s : MachineState) (a : BitVec 256) := resume.res.toState (writeHash (prepare.res.toState s) a)
theorem frame_prepare (s : MachineState) (a : Word) (outside : a.toNat<src ∨ src+32≤a.toNat) :
    (prepare.res.toState s).getMem a=s.getMem a :=
  result_frame_outside_constants prepare.res s src (src+32) a outside (by decide +kernel)
end ShrincsGolfCandidate.Sparse2928.VerifyUpperBlocks
