import ShrincsGolfCandidate.Sparse2928.Proof.Sparse2928Images
import ShrincsGolfCandidate.V3.RvCommon
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodeDivBlocks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

shrincs_block choice := symRunAux {} (Images.verifyCode.drop 176) 0x12c0 2 SymState.init
theorem choice_steps (s : MachineState) (pc:s.pc=0x12c0) :
    Steps Images.verifyImage s choice.res.steps choice.res.cycles (choice.res.toState s) :=
  block_steps choice (codeAt_drop Images.verifyImage 0x12c0 176 rfl (by decide)) trivial (init_entry s pc)

shrincs_block ordinary := symRunAux {} (Images.verifyCode.drop 178) 0x12c8 1 SymState.init
theorem ordinary_steps (s : MachineState) (pc:s.pc=0x12c8) :
    Steps Images.verifyImage s ordinary.res.steps ordinary.res.cycles (ordinary.res.toState s) :=
  block_steps ordinary (codeAt_drop Images.verifyImage 0x12c8 178 rfl (by decide)) trivial (init_entry s pc)

shrincs_block pickSum := symRunAux {} (Images.verifyCode.drop 179) 0x12cc 2 SymState.init
theorem pickSum_steps (s : MachineState) (pc:s.pc=0x12cc) :
    Steps Images.verifyImage s pickSum.res.steps pickSum.res.cycles (pickSum.res.toState s) :=
  block_steps pickSum (codeAt_drop Images.verifyImage 0x12cc 179 rfl (by decide)) trivial (init_entry s pc)

shrincs_block middleSum := symRunAux {} (Images.verifyCode.drop 181) 0x12d4 1 SymState.init
theorem middleSum_steps (s : MachineState) (pc:s.pc=0x12d4) :
    Steps Images.verifyImage s middleSum.res.steps middleSum.res.cycles (middleSum.res.toState s) :=
  block_steps middleSum (codeAt_drop Images.verifyImage 0x12d4 181 rfl (by decide)) trivial (init_entry s pc)

shrincs_block divide := symRunAux {} (Images.verifyCode.drop 182) 0x12d8 35 SymState.init
theorem divide_steps (s : MachineState) (pc:s.pc=0x12d8) :
    Steps Images.verifyImage s divide.res.steps divide.res.cycles (divide.res.toState s) :=
  block_steps divide (codeAt_drop Images.verifyImage 0x12d8 182 rfl (by decide)) trivial (init_entry s pc)

shrincs_block layout := symRunAux {} (Images.verifyCode.drop 217) 0x1364 9 SymState.init
theorem layout_steps (s : MachineState) (pc:s.pc=0x1364) :
    Steps Images.verifyImage s layout.res.steps layout.res.cycles (layout.res.toState s) :=
  block_steps layout (codeAt_drop Images.verifyImage 0x1364 217 rfl (by decide)) trivial (init_entry s pc)

end ShrincsGolfCandidate.Sparse2928.VerifyDecodeDivBlocks
