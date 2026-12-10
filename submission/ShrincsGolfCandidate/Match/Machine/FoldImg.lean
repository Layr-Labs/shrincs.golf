import ShrincsGolfCandidate.Match.Machine.FoldRun
import ShrincsGolfCandidate.Match.Machine.ImgKeygen
import ShrincsGolfCandidate.Match.Machine.ImgSign

/-! # The statements of `FoldSpec.lean` for the three images. Keygen has no `fold_ok`. `foldAt_KG` and `foldAt_SG` are public in `TreeAllAt.lean` -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Machine.Base

/-! ### keygen -/

private theorem foldAt_KG : FoldAt keygenImage KG_PC_run_fold KG_PC_run_chain :=
  ⟨by have h := CodeAt.sub codeAt_KG_run_fold 0 54 (by decide)
      have e : CODE_KG_run_fold.take 54 = CODE_run_fold_pre := by decide +kernel
      rw [List.drop_zero, e] at h; exact h,
   ⟨_, _, CodeAt.sub codeAt_KG_run_fold 54 1 (by decide), rfl, by decide⟩,
   by have h := CodeAt.sub codeAt_KG_run_fold 55 6 (by decide)
      have e : (CODE_KG_run_fold.drop 55).take 6 = CODE_run_fold_post := by decide +kernel
      rwa [e] at h,
   ⟨_, _, CodeAt.sub codeAt_KG_fold_go 0 1 (by decide), rfl, by decide⟩,
   ⟨_, _, CodeAt.sub codeAt_KG_fold_go 1 1 (by decide), rfl, by decide⟩,
   codeAt_KG_run_chain⟩
theorem foldGo_KG : FoldGo keygenImage KG_PC_run_fold KG_PC_run_chain := foldGo_of foldAt_KG
theorem runFoldLow_KG : RunFoldLow keygenImage KG_PC_run_fold := runFoldLow_of foldAt_KG
theorem runFoldHigh_KG : RunFoldHigh keygenImage KG_PC_run_fold := runFoldHigh_of foldAt_KG
theorem foldBuf_KG : FoldBuf keygenImage KG_PC_fold_buf := foldBuf_of codeAt_KG_fold_buf

/-! ### sign -/

private theorem foldAt_SG : FoldAt signImage SG_PC_run_fold SG_PC_run_chain :=
  ⟨by have h := CodeAt.sub codeAt_SG_run_fold 0 54 (by decide)
      have e : CODE_SG_run_fold.take 54 = CODE_run_fold_pre := by decide +kernel
      rw [List.drop_zero, e] at h; exact h,
   ⟨_, _, CodeAt.sub codeAt_SG_run_fold 54 1 (by decide), rfl, by decide⟩,
   by have h := CodeAt.sub codeAt_SG_run_fold 55 6 (by decide)
      have e : (CODE_SG_run_fold.drop 55).take 6 = CODE_run_fold_post := by decide +kernel
      rwa [e] at h,
   ⟨_, _, CodeAt.sub codeAt_SG_fold_go 0 1 (by decide), rfl, by decide⟩,
   ⟨_, _, CodeAt.sub codeAt_SG_fold_go 1 1 (by decide), rfl, by decide⟩,
   codeAt_SG_run_chain⟩
theorem foldGo_SG : FoldGo signImage SG_PC_run_fold SG_PC_run_chain := foldGo_of foldAt_SG
theorem runFoldLow_SG : RunFoldLow signImage SG_PC_run_fold := runFoldLow_of foldAt_SG
theorem runFoldHigh_SG : RunFoldHigh signImage SG_PC_run_fold := runFoldHigh_of foldAt_SG
theorem foldOk_SG : FoldOk signImage SG_PC_fold_ok := foldOk_of codeAt_SG_fold_ok

/-! ### verify -/

theorem foldAt_VF : FoldAt verifyImage VF_PC_run_fold VF_PC_run_chain :=
  ⟨by have h := CodeAt.sub codeAt_VF_run_fold 0 54 (by decide)
      have e : CODE_run_fold.take 54 = CODE_run_fold_pre := by decide +kernel
      rw [List.drop_zero, e] at h; exact h,
   ⟨_, _, CodeAt.sub codeAt_VF_run_fold 54 1 (by decide), rfl, by decide⟩,
   by have h := CodeAt.sub codeAt_VF_run_fold 55 6 (by decide)
      have e : (CODE_run_fold.drop 55).take 6 = CODE_run_fold_post := by decide +kernel
      rwa [e] at h,
   ⟨_, _, CodeAt.sub codeAt_VF_fold_go 0 1 (by decide), rfl, by decide⟩,
   ⟨_, _, CodeAt.sub codeAt_VF_fold_go 1 1 (by decide), rfl, by decide⟩,
   codeAt_VF_run_chain⟩
theorem foldGo_VF : FoldGo verifyImage VF_PC_run_fold VF_PC_run_chain := foldGo_of foldAt_VF
theorem runFoldLow_VF : RunFoldLow verifyImage VF_PC_run_fold := runFoldLow_of foldAt_VF
theorem runFoldHigh_VF : RunFoldHigh verifyImage VF_PC_run_fold := runFoldHigh_of foldAt_VF
private def foldBufShortBody : List (BitVec 32) := CODE_fold_buf_short.take 4
shrincs_block foldBufShort := symRun {} foldBufShortBody 0x1000#64 5

private theorem foldBufShort_of {image : Image} {b : Word}
    (hc : CodeAt image b CODE_fold_buf_short) : FoldBuf image b := by
  intro s L hpc h7 h22 h10
  have body : CodeAt image b foldBufShortBody := by
    simpa [foldBufShortBody] using CodeAt.sub hc 0 4 (by decide)
  have step := symRun_reloc foldBufShort rfl body s hpc (by simp [Result.obligs, foldBufShort.res, Oblig.all])
  set u := foldBufShort.res.st.toState s (foldBufShort.res.pc.eval s + (b - 0x1000#64)) with hu
  have pc : u.pc = b + BitVec.ofNat 64 (4 * 4) := by
    simp only [hu, SymState.toState_pc, foldBufShort.res, E.eval]
    exact bv_reloc_eq b _ _ rfl
  have regs : RegsPreserved [.x5, .x6, .x10, .x24] s u := SymState.regsPreserved rfl s _
  refine ⟨_, 5, by decide, Steps.of_eq (step.trans (Steps.of_ret hc 4 rfl u pc)) rfl rfl,
    ?_, ?_, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC]
    simp only [hu, SymState.toState_getReg, foldBufShort.res, RegFile.get, E.eval, BinOp.eval, h10]
    interval_cases L <;> decide
  · rw [MachineState.getReg_setPC]
    simp only [hu, SymState.toState_getReg, foldBufShort.res, RegFile.get, E.eval, BinOp.eval, h10]
    interval_cases L <;> rfl
  · change u.getReg .x1 &&& ~~~1#64 = _
    rw [regs .x1 (by decide)]
  · rw [MachineState.getReg_setPC]
    exact regs r hr
  · rw [MachineState.getMem_setPC]
    exact SymState.memEq_of_nil rfl s _ a

theorem foldBuf_VF : FoldBuf verifyImage VF_PC_fold_buf := foldBufShort_of codeAt_VF_fold_buf
theorem foldOk_VF : FoldOk verifyImage VF_PC_fold_ok := foldOk_of codeAt_VF_fold_ok

end ShrincsGolfCandidate.S2769.Machine
