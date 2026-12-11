import ShrincsGolfCandidate.Match.Machine.FoldRun
import ShrincsGolfCandidate.Match.Machine.ImgKeygen
import ShrincsGolfCandidate.Match.Machine.ImgSign

/-! # The statements of `FoldSpec.lean` for the three images. Keygen has no `fold_ok`. `foldAt_KG` and `foldAt_SG` are public in `TreeAllAt.lean` -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Machine.Base

/-! ### keygen -/

theorem foldAt_KG : FoldAt keygenImage KG_PC_run_fold KG_PC_run_chain := ⟨codeAt_KG_run_fold, by decide, codeAt_KG_run_chain⟩
theorem runFoldLow_KG : RunFoldLow keygenImage KG_PC_run_fold := runFoldLow_of foldAt_KG
theorem runFoldHigh_KG : RunFoldHigh keygenImage KG_PC_run_fold := runFoldHigh_of foldAt_KG
theorem foldBuf_KG : FoldBuf keygenImage KG_PC_fold_buf := foldBuf_of codeAt_KG_fold_buf
theorem runFoldLow_KG_safe : RunFoldLowSafe keygenImage KG_PC_run_fold := runFoldLow_of_safe foldAt_KG
theorem runFoldHigh_KG_safe : RunFoldHighSafe keygenImage KG_PC_run_fold := runFoldHigh_of_safe foldAt_KG
theorem foldBuf_KG_safe : FoldBufSafe keygenImage KG_PC_fold_buf := foldBuf_of_safe codeAt_KG_fold_buf

/-! ### sign -/

theorem foldAt_SG : FoldAt signImage SG_PC_run_fold SG_PC_run_chain := ⟨codeAt_SG_run_fold, by decide, codeAt_SG_run_chain⟩
theorem runFoldLow_SG : RunFoldLow signImage SG_PC_run_fold := runFoldLow_of foldAt_SG
theorem runFoldHigh_SG : RunFoldHigh signImage SG_PC_run_fold := runFoldHigh_of foldAt_SG
theorem foldBuf_SG : FoldBuf signImage SG_PC_fold_buf := foldBuf_of codeAt_SG_fold_buf
theorem foldOk_SG : FoldOk signImage SG_PC_fold_ok := foldOk_of codeAt_SG_fold_ok

/-! ### verify -/

theorem foldAt_VF : FoldAt verifyImage VF_PC_run_fold VF_PC_run_chain := ⟨codeAt_VF_run_fold, by decide, codeAt_VF_run_chain⟩
theorem runFoldLow_VF : RunFoldLow verifyImage VF_PC_run_fold := runFoldLow_of foldAt_VF
theorem runFoldHigh_VF : RunFoldHigh verifyImage VF_PC_run_fold := runFoldHigh_of foldAt_VF
theorem foldBuf_VF : FoldBuf verifyImage VF_PC_fold_buf := foldBuf_of codeAt_VF_fold_buf
theorem foldOk_VF : FoldOk verifyImage VF_PC_fold_ok := foldOk_of codeAt_VF_fold_ok

end ShrincsGolfCandidate.S2769.Machine

/-
R50 modification notice (sidhujag): this file was adapted for the compact 914-word guest fold, native fold_ok change, and guest safety proof composition.
Public source credits: GumbiiDigital #809 (54398711633e6cc4ed9c821c6c32f5474100f076)
and abhay #811 (8cfcc364f88f48cf296e447fc328f3b68f4e3e50), as recorded in the source provenance.
Original notices and the repository Apache-2.0 license remain in effect.
-/
