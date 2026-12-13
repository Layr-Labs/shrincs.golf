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
theorem foldGo_KG_safe : FoldGoSafe keygenImage KG_PC_run_fold KG_PC_run_chain := foldGo_of_safe foldAt_KG
theorem runFoldLow_KG_safe : RunFoldLowSafe keygenImage KG_PC_run_fold := runFoldLow_of_safe foldAt_KG
theorem runFoldHigh_KG_safe : RunFoldHighSafe keygenImage KG_PC_run_fold := runFoldHigh_of_safe codeAt_KG_run_fold
theorem foldBuf_KG_safe : FoldBufSafe keygenImage KG_PC_fold_buf := foldBuf_of_safe codeAt_KG_fold_buf

/-! ### sign -/

private theorem foldAt_SG : FoldAt signImage SG_PC_run_fold SG_PC_run_chain := ⟨codeAt_SG_run_fold, ⟨_, _, codeAt_SG_fold_go, rfl, by decide⟩, codeAt_SG_run_chain⟩
theorem foldGo_SG : FoldGo signImage SG_PC_run_fold SG_PC_run_chain := foldGo_of foldAt_SG
theorem runFoldLow_SG : RunFoldLow signImage SG_PC_run_fold := runFoldLow_of foldAt_SG
theorem runFoldHigh_SG : RunFoldHigh signImage SG_PC_run_fold := runFoldHigh_of codeAt_SG_run_fold
theorem foldBuf_SG : FoldBuf signImage SG_PC_fold_buf := foldBuf_of codeAt_SG_fold_buf
theorem foldOk_SG : FoldOk signImage SG_PC_fold_ok := foldOk_of codeAt_SG_fold_ok

/-! ### verify -/

theorem foldAt_VF : FoldAtV verifyImage VF_PC_run_fold VF_PC_run_chain := ⟨codeAt_VF_run_fold, by decide, codeAt_VF_run_chain⟩
theorem runFoldLow_VF : RunFoldLowV verifyImage VF_PC_run_fold := runFoldLowV_of foldAt_VF
theorem runFoldHigh_VF : RunFoldHighV verifyImage VF_PC_run_fold := runFoldHighV_of foldAt_VF
set_option maxRecDepth 20000 in
theorem codeAt_VF_fold_buf : CodeAt verifyImage VF_PC_fold_buf CODE_fold_bufV := by
  have h := CodeAt.sub codeAt_VF_ht_verify 128 5 (by decide)
  rw [show VF_PC_ht_verify + BitVec.ofNat 64 (4 * 128) = VF_PC_fold_buf by decide,
    show (CODE_ht_verify.drop 128).take 5 = CODE_fold_bufV by decide +kernel] at h
  exact h
theorem foldBuf_VF : FoldBufI verifyImage VF_PC_fold_buf := foldBufI_of codeAt_VF_fold_buf
set_option maxRecDepth 20000 in
theorem codeAt_VF_fold_ok : CodeAt verifyImage VF_PC_fold_ok CODE_fold_okVI := by
  have h := CodeAt.sub codeAt_VF_ht_verify 77 18 (by decide)
  rw [show VF_PC_ht_verify + BitVec.ofNat 64 (4 * 77) = VF_PC_fold_ok by decide,
    show (CODE_ht_verify.drop 77).take 18 = CODE_fold_okVI by decide +kernel] at h
  exact h
theorem foldOk_VF : FoldOkV verifyImage VF_PC_fold_ok := foldOkV_of codeAt_VF_fold_ok

end ShrincsGolfCandidate.S2769.Machine
