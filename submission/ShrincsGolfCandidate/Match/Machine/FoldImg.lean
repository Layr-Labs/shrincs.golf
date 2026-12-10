import ShrincsGolfCandidate.Match.Machine.FoldRun
import ShrincsGolfCandidate.Match.Machine.ImgKeygen
import ShrincsGolfCandidate.Match.Machine.ImgSign

/-! # The statements of `FoldSpec.lean` for the three images. Keygen has no `fold_ok`. -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Machine.Base

/-! ### keygen -/

private theorem kg_rf_head : CodeAt keygenImage KG_PC_run_fold [0x01c6d293#32, 0x00c6d313#32, 0x00137313#32, 0x01230393#32, 0xae72e2e3#32] := by
  have h := CodeAt.sub codeAt_KG_run_fold 0 5 (by decide)
  have heq : (CODE_KG_run_fold.drop 0).take 5 = [0x01c6d293#32, 0x00c6d313#32, 0x00137313#32, 0x01230393#32, 0xae72e2e3#32] := by decide +kernel
  rwa [Nat.mul_zero, BitVec.add_zero, heq] at h

private theorem kg_rf_tail_eq : CODE_KG_run_fold.drop 5 = CODE_run_fold.drop 5 := by decide +kernel

private theorem kg_rf_tail : RunFoldTail keygenImage KG_PC_run_fold := by
  intro k len hk hkl
  have hlen : CODE_KG_run_fold.length = 102 := rfl
  have h := CodeAt.sub codeAt_KG_run_fold k len (by omega)
  have hd : CODE_KG_run_fold.drop k = CODE_run_fold.drop k := by
    rw [show k = 5 + (k - 5) by omega, ← List.drop_drop, ← List.drop_drop, kg_rf_tail_eq]
  rwa [hd] at h

theorem runFoldLow_KG : RunFoldLow keygenImage KG_PC_run_fold := runFoldLow_kg_of kg_rf_head (by decide) codeAt_KG_run_chain
theorem runFoldHigh_KG : RunFoldHigh keygenImage KG_PC_run_fold := runFoldHigh_kg_of kg_rf_head kg_rf_tail
theorem foldBuf_KG : FoldBuf keygenImage KG_PC_fold_buf := foldBuf_of codeAt_KG_fold_buf

/-! ### sign -/

private theorem codeAt_SG_fold_go_body : CodeAt signImage (SG_PC_run_fold + 0x198#64) [0x8bcfe06f#32] := by
  have h := CodeAt.sub codeAt_SG_run_fold_body 102 1 (by decide)
  have heq : (CODE_SG_run_fold_body.drop 102).take 1 = [0x8bcfe06f#32] := by decide +kernel
  rwa [heq] at h

private theorem foldAt_SG : FoldAt signImage SG_PC_run_fold SG_PC_run_chain :=
  ⟨codeAt_SG_run_fold, ⟨_, _, codeAt_SG_fold_go_body, rfl, by decide⟩, codeAt_SG_run_chain⟩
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
