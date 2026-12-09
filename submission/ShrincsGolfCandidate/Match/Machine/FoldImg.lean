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

/-! ### sign (1-word trampolines at `SG_PC_run_fold = 0x3874 -> 0x3cac` and `SG_PC_fold_ok = 0x387c -> 0x3e4c`) -/

private theorem codeAt_SG_run_fold_stub : CodeAt signImage SG_PC_run_fold [0x4380006f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2550).take 1 = [0x4380006f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (signImage.code.drop 2550)

private theorem codeAt_SG_run_fold_body' : CodeAt signImage 0x3c10#64 CODE_run_fold := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2820).take 103 = CODE_run_fold := by decide +kernel
  exact h ▸ List.take_prefix 103 (signImage.code.drop 2820)

private theorem codeAt_SG_fold_go_body : CodeAt signImage (0x3c10#64 + 0x19c#64) [0x85cfe06f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2923).take 1 = [0x85cfe06f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (signImage.code.drop 2923)

private theorem codeAt_SG_fold_ok_stub : CodeAt signImage SG_PC_fold_ok [0x5d00006f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2552).take 1 = [0x5d00006f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (signImage.code.drop 2552)

private theorem codeAt_SG_fold_ok_body' : CodeAt signImage 0x3db0#64 CODE_fold_ok := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2924).take 25 = CODE_fold_ok := by decide +kernel
  exact h ▸ List.take_prefix 25 (signImage.code.drop 2924)

private theorem foldAt_SG_body : FoldAt signImage 0x3c10#64 SG_PC_run_chain :=
  ⟨codeAt_SG_run_fold_body', ⟨_, _, codeAt_SG_fold_go_body, rfl, by decide⟩, codeAt_SG_run_chain⟩
theorem foldGo_SG : FoldGo signImage 0x3c10#64 SG_PC_run_chain := foldGo_of foldAt_SG_body
theorem runFoldLow_SG : RunFoldLow signImage SG_PC_run_fold := runFoldLow_jump codeAt_SG_run_fold_stub rfl (by decide) foldAt_SG_body
theorem runFoldHigh_SG : RunFoldHigh signImage SG_PC_run_fold := runFoldHigh_jump codeAt_SG_run_fold_stub rfl (by decide) codeAt_SG_run_fold_body'
theorem foldBuf_SG : FoldBuf signImage SG_PC_fold_buf := foldBuf_of codeAt_SG_fold_buf
theorem foldOk_SG : FoldOk signImage SG_PC_fold_ok := foldOk_jump codeAt_SG_fold_ok_stub rfl (by decide) codeAt_SG_fold_ok_body'

/-! ### verify -/

theorem foldAt_VF : FoldAt verifyImage VF_PC_run_fold VF_PC_run_chain := ⟨codeAt_VF_run_fold, ⟨_, _, codeAt_VF_fold_go, rfl, by decide⟩, codeAt_VF_run_chain⟩
theorem foldGo_VF : FoldGo verifyImage VF_PC_run_fold VF_PC_run_chain := foldGo_of foldAt_VF
theorem runFoldLow_VF : RunFoldLow verifyImage VF_PC_run_fold := runFoldLow_of foldAt_VF
theorem runFoldHigh_VF : RunFoldHigh verifyImage VF_PC_run_fold := runFoldHigh_of codeAt_VF_run_fold
theorem foldBuf_VF : FoldBuf verifyImage VF_PC_fold_buf := foldBuf_of codeAt_VF_fold_buf
theorem foldOk_VF : FoldOk verifyImage VF_PC_fold_ok := foldOk_of codeAt_VF_fold_ok

end ShrincsGolfCandidate.S2769.Machine
