import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeDivBlocks
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodePickBlocks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon
set_option maxRecDepth 10000
set_option maxHeartbeats 400000
shrincs_block cmp := symRunAux {} (Images.verifyCode.drop 248) 0x13e0 1 SymState.init
shrincs_block retry := symRunAux {} (Images.verifyCode.drop 249) 0x13e4 5 SymState.init
shrincs_block done := symRunAux {} (Images.verifyCode.drop 254) 0x13f8 1 SymState.init
theorem cmp_steps (s : MachineState) (pc:s.pc=0x13e0) :
    Steps Images.verifyImage s 1 1 (cmp.res.toState s) :=
  block_steps cmp (codeAt_drop Images.verifyImage 0x13e0 248 rfl (by decide)) trivial (init_entry s pc)
theorem retry_steps (s : MachineState) (pc:s.pc=0x13e4) :
    Steps Images.verifyImage s 5 5 (retry.res.toState s) :=
  block_steps retry (codeAt_drop Images.verifyImage 0x13e4 249 rfl (by decide)) trivial (init_entry s pc)
theorem done_steps (s : MachineState) (pc:s.pc=0x13f8) :
    Steps Images.verifyImage s 1 1 (done.res.toState s) :=
  block_steps done (codeAt_drop Images.verifyImage 0x13f8 254 rfl (by decide)) trivial (init_entry s pc)

def loadState (s : MachineState) := (s.setReg .x24 ((s.getHalfword (s.getReg .x23)).setWidth 64)).setPC (s.pc+4)

theorem load_steps (s : MachineState) (pc:s.pc=0x13dc) (valid:accessValid (s.getReg .x23) 2=true) :
    Steps Images.verifyImage s 1 1 (loadState s) := by
  have get : fetch Images.verifyImage s=some (.base (.LHU .x24 .x23 0)) := by
    unfold fetch;rw [pc];rfl
  apply Steps.step get _ (Steps.refl _)
  change (if memoryArgumentsValid s (.LHU .x24 .x23 0) then _ else _) = _
  have ok : memoryArgumentsValid s (.LHU .x24 .x23 0)=true := by
    change accessValid (s.getReg .x23+0) 2=true
    simpa using valid
  rw [ok]
  change some ((s.setReg .x24 _).setPC _) = some ((s.setReg .x24 _).setPC _)
  change some ((s.setReg .x24 ((s.getHalfword (s.getReg .x23+0)).setWidth 64)).setPC (s.pc+4)) = _
  exact congrArg (fun a : Word => some ((s.setReg .x24 ((s.getHalfword a).setWidth 64)).setPC (s.pc+4))) (BitVec.add_zero _)

end ShrincsGolfCandidate.Sparse2928.VerifyDecodePickBlocks
