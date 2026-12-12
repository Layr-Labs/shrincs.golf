import ShrincsGolfCandidate.Match.Machine.FoldRun
import ShrincsGolfCandidate.Match.Machine.FoldShared
import ShrincsGolfCandidate.Match.Machine.ImgKeygen
import ShrincsGolfCandidate.Match.Machine.ImgSign

/-! # The statements of `FoldSpec.lean` for the three images. Keygen has no `fold_ok`. `foldAt_KG` and `foldAt_SG` are public in `TreeAllAt.lean` -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Machine.Base

/-! ### keygen -/

theorem foldAt_KG : FoldAt keygenImage KG_PC_run_fold KG_PC_run_chain := ⟨codeAt_KG_run_fold, by decide, codeAt_KG_run_chain⟩
theorem foldBuf_KG : FoldBuf keygenImage KG_PC_fold_buf := foldBuf_of codeAt_KG_fold_buf
theorem runFoldLow_KG_safe : RunFoldLowSafe keygenImage KG_PC_run_fold := SharedFold.runFoldLow_of_safe foldAt_KG
theorem runFoldHigh_KG_safe : RunFoldHighSafeF keygenImage KG_PC_run_fold := SharedFold.runFoldHigh_of_safe foldAt_KG
theorem foldBuf_KG_safe : FoldBufSafe keygenImage KG_PC_fold_buf := foldBuf_of_safe codeAt_KG_fold_buf

/-! ### sign -/

theorem foldAt_SG : FoldAt signImage SG_PC_run_fold SG_PC_run_chain := ⟨codeAt_SG_run_fold, by decide, codeAt_SG_run_chain⟩
theorem runFoldLow_SG : RunFoldLow signImage SG_PC_run_fold := SharedFold.runFoldLow_of foldAt_SG
theorem runFoldHigh_SG : RunFoldHigh signImage SG_PC_run_fold := SharedFold.runFoldHigh_of foldAt_SG
theorem foldBuf_SG : FoldBuf signImage SG_PC_fold_buf := foldBuf_of codeAt_SG_fold_buf
/-- `fold_ok` inside `u_word`, words 7..27 (`SG_PC_fold_ok` = `SG_PC_u_word` + 28). -/
theorem codeAt_SG_fold_ok : CodeAt signImage SG_PC_fold_ok CODE_fold_ok := by
  have h := CodeAt.sub codeAt_SG_u_word 7 21 (by decide)
  rw [show (CODE_u_word.drop 7).take 21 = CODE_fold_ok by decide] at h
  exact h
theorem foldOk_SG : FoldOk signImage SG_PC_fold_ok := foldOk_of codeAt_SG_fold_ok

/-! ### verify -/

theorem foldAt_VF : FoldAt verifyImage VF_PC_run_fold VF_PC_run_chain := ⟨codeAt_VF_run_fold, by decide, codeAt_VF_run_chain⟩
theorem runFoldLow_VF : RunFoldLow verifyImage VF_PC_run_fold := SharedFold.runFoldLow_of foldAt_VF
theorem runFoldHigh_VF : RunFoldHigh verifyImage VF_PC_run_fold := SharedFold.runFoldHigh_of foldAt_VF
set_option maxRecDepth 20000 in
theorem codeAt_VF_fold_buf : CodeAt verifyImage VF_PC_fold_buf (CODE_fold_buf.take 5) := by
  have h := CodeAt.sub codeAt_VF_ht_verify 114 5 (by decide)
  rw [show (CODE_ht_verify.drop 114).take 5 = CODE_fold_buf.take 5 by decide +kernel] at h
  exact h
theorem foldBuf_VF : FoldBufI verifyImage VF_PC_fold_buf := foldBufI_of codeAt_VF_fold_buf
theorem foldOk_VF : FoldOkV verifyImage VF_PC_fold_ok := foldOkV_of codeAt_VF_fold_ok

end ShrincsGolfCandidate.S2769.Machine
