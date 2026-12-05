import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWotsRequest
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestBlocks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
set_option maxHeartbeats 650000
set_option maxRecDepth 14000
abbrev sp : Word := 0xffe7a0
abbrev src : Nat := 0xffe848
abbrev dst : Nat := 0xffe828
def pinned := pin SymState.init .x2 sp
inductive Bank | edge | own | sibling deriving DecidableEq
shrincs_block edgeCall := pathRun {} Images.verifyImage 0 10 0x1880 pinned
shrincs_block edgeLoad := symRunAux {} (Images.verifyCode.drop 554) 0x18a8 7 pinned
shrincs_block ownCall := pathRun {} Images.verifyImage 0 10 0x1a6c pinned
shrincs_block ownLoad := symRunAux {} (Images.verifyCode.drop 677) 0x1a94 7 pinned
shrincs_block siblingCall := pathRun {} Images.verifyImage 0 10 0x1b18 pinned
shrincs_block siblingLoad := symRunAux {} (Images.verifyCode.drop 720) 0x1b40 7 pinned
def start : Bank → Word
  | .edge => 0x1880
  | .own => 0x1a6c
  | .sibling => 0x1b18
def loaded : Bank → Word
  | .edge => 0x18a8
  | .own => 0x1a94
  | .sibling => 0x1b40
def finish : Bank → Word
  | .edge => 0x18c4
  | .own => 0x1ab0
  | .sibling => 0x1b5c
def prepare : Bank → Result
  | .edge => edgeCall.res
  | .own => ownCall.res
  | .sibling => siblingCall.res
def resume : Bank → Result
  | .edge => edgeLoad.res
  | .own => ownLoad.res
  | .sibling => siblingLoad.res
def lower : Bank → Reg
  | .edge => .x10
  | .own => .x30
  | .sibling => .x11
def upper : Bank → Reg
  | .edge => .x11
  | .own => .x29
  | .sibling => .x10
def top : Bank → Reg
  | .edge => .x12
  | .own => .x31
  | .sibling => .x12
def header : Bank → Reg
  | .edge => .x6
  | .own => .x6
  | .sibling => .x14
def counter : Bank → Reg
  | .edge => .x14
  | .own => .x14
  | .sibling => .x6
theorem issued (b : Bank) (s : MachineState) (pc : s.pc=start b) (stack : s.getReg .x2=sp) :
    let t:=(prepare b).toState s
    Steps Images.verifyImage s 9 9 t ∧ fetch Images.verifyImage t=some (.base .ECALL) ∧ t.getReg .x5=0 ∧
    t.getReg .x10=BitVec.ofNat 64 src ∧ t.getReg .x11=64 ∧ t.getReg .x12=BitVec.ofNat 64 dst := by
  cases b
  case edge => exact ⟨path_steps edgeCall trivial (pin_entry (init_entry s pc) stack),path_ecall edgeCall trivial rfl,rfl,rfl,rfl,rfl⟩
  case own => exact ⟨path_steps ownCall trivial (pin_entry (init_entry s pc) stack),path_ecall ownCall trivial rfl,rfl,rfl,rfl,rfl⟩
  case sibling => exact ⟨path_steps siblingCall trivial (pin_entry (init_entry s pc) stack),path_ecall siblingCall trivial rfl,rfl,rfl,rfl,rfl⟩
theorem after (b : Bank) (s : MachineState) (pc : s.pc=loaded b) (stack : s.getReg .x2=sp) :
    Steps Images.verifyImage s 7 7 ((resume b).toState s) := by
  cases b
  case edge => exact block_steps edgeLoad (codeAt_drop Images.verifyImage 0x18a8 554 rfl (by decide)) trivial (pin_entry (init_entry s pc) stack)
  case own => exact block_steps ownLoad (codeAt_drop Images.verifyImage 0x1a94 677 rfl (by decide)) trivial (pin_entry (init_entry s pc) stack)
  case sibling => exact block_steps siblingLoad (codeAt_drop Images.verifyImage 0x1b40 720 rfl (by decide)) trivial (pin_entry (init_entry s pc) stack)
def stateAfter (b : Bank) (s : MachineState) (a : BitVec 256) :=
  (resume b).toState (writeHash ((prepare b).toState s) a)

theorem frame_prepare (b : Bank) (s : MachineState) (a : Word) (outside : a.toNat<src ∨ src+32≤a.toNat) :
    ((prepare b).toState s).getMem a = s.getMem a := by
  cases b
  case edge => exact result_frame_outside_constants edgeCall.res s src (src+32) a outside (by decide +kernel)
  case own => exact result_frame_outside_constants ownCall.res s src (src+32) a outside (by decide +kernel)
  case sibling => exact result_frame_outside_constants siblingCall.res s src (src+32) a outside (by decide +kernel)
end ShrincsGolfCandidate.Sparse2928.VerifyForestBlocks
