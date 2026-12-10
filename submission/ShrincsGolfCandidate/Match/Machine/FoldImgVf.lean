import ShrincsGolfCandidate.Match.Machine.FoldRun

/-! # Verify-image instances of `FoldSpec.lean` -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Img hiding CODE_run_chain
open ShrincsGolfCandidate.S2795.Machine.Base

theorem foldAt_VF : FoldAt verifyImage VF_PC_run_fold VF_PC_run_chain := ⟨codeAt_VF_run_fold, ⟨_, _, codeAt_VF_fold_go, rfl, by decide⟩, codeAt_VF_run_chain⟩
theorem foldGo_VF : FoldGo verifyImage VF_PC_run_fold VF_PC_run_chain := foldGo_of foldAt_VF
theorem runFoldLow_VF : RunFoldLow verifyImage VF_PC_run_fold := runFoldLow_of foldAt_VF
theorem runFoldHigh_VF : RunFoldHigh verifyImage VF_PC_run_fold := runFoldHigh_of codeAt_VF_run_fold
theorem foldBuf_VF : FoldBuf verifyImage VF_PC_fold_buf := foldBuf_of codeAt_VF_fold_buf
theorem foldOk_VF : FoldOk verifyImage VF_PC_fold_ok := foldOk_of codeAt_VF_fold_ok

end ShrincsGolfCandidate.S2769.Machine
