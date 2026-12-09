import ShrincsGolfCandidate.Match.Machine.FoldRun
import ShrincsGolfCandidate.Match.Machine.ImgKeygen
import ShrincsGolfCandidate.Match.Machine.ImgSign

/-! # The statements of `FoldSpec.lean` for the three images. Keygen has no `fold_ok`. `foldAt_KG` and `foldAt_SG` are public in `TreeAllAt.lean` -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Machine.Base

/-! ### keygen -/

private theorem foldAt_KG : FoldAt keygenImage KG_PC_run_fold KG_PC_run_chain := ⟨codeAt_KG_run_fold, ⟨_, _, codeAt_KG_fold_go, rfl, by decide⟩, codeAt_KG_run_chain⟩
theorem foldGo_KG : FoldGo keygenImage KG_PC_run_fold KG_PC_run_chain := foldGo_of foldAt_KG
theorem runFoldLow_KG : RunFoldLow keygenImage KG_PC_run_fold := runFoldLow_of foldAt_KG
theorem runFoldHigh_KG : RunFoldHigh keygenImage KG_PC_run_fold := runFoldHigh_of codeAt_KG_run_fold
theorem foldBuf_KG : FoldBuf keygenImage KG_PC_fold_buf := foldBuf_of codeAt_KG_fold_buf

/-! ### sign (direct `CODE_run_fold` and `CODE_fold_ok`, zero trampoline) -/

private theorem foldAt_SG : FoldAt signImage SG_PC_run_fold SG_PC_run_chain := ⟨codeAt_SG_run_fold, ⟨_, _, codeAt_SG_fold_go, rfl, by decide⟩, codeAt_SG_run_chain⟩
theorem foldGo_SG : FoldGo signImage SG_PC_run_fold SG_PC_run_chain := foldGo_of foldAt_SG
theorem runFoldLow_SG : RunFoldLow signImage SG_PC_run_fold := runFoldLow_of foldAt_SG
theorem runFoldHigh_SG : RunFoldHigh signImage SG_PC_run_fold := runFoldHigh_of codeAt_SG_run_fold
theorem foldBuf_SG : FoldBuf signImage SG_PC_fold_buf := foldBuf_of codeAt_SG_fold_buf
theorem foldOk_SG : FoldOk signImage SG_PC_fold_ok := foldOk_of codeAt_SG_fold_ok

/-! ### verify -/

theorem foldAt_VF : FoldAt verifyImage VF_PC_run_fold VF_PC_run_chain := ⟨codeAt_VF_run_fold, ⟨_, _, codeAt_VF_fold_go, rfl, by decide⟩, codeAt_VF_run_chain⟩
theorem foldGo_VF : FoldGo verifyImage VF_PC_run_fold VF_PC_run_chain := foldGo_of foldAt_VF
theorem runFoldLow_VF : RunFoldLow verifyImage VF_PC_run_fold := runFoldLow_of foldAt_VF
theorem runFoldHigh_VF : RunFoldHigh verifyImage VF_PC_run_fold := runFoldHigh_of codeAt_VF_run_fold
theorem foldBuf_VF : FoldBuf verifyImage VF_PC_fold_buf := foldBuf_of codeAt_VF_fold_buf
theorem foldOk_VF : FoldOk verifyImage VF_PC_fold_ok := foldOk_of codeAt_VF_fold_ok

end ShrincsGolfCandidate.S2769.Machine
