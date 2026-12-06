import ShrincsGolfCandidate.F139_2846.Machine.VerifyStart

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyFinish

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base

set_option maxRecDepth 8000

private def frameStart : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c VerifyStart.stack) }

shrincs_block epilogue := symRunAux {} verify_block_1418 0x1418#64 17 frameStart
shrincs_block afterUnpackBlock := symRun {} verify_block_1050 0x1050#64 3
shrincs_block afterGateBlock := symRun {} verify_block_1088 0x1088#64 2
shrincs_block haltBlock := symRun {} verify_block_1008 0x1008#64 3

private theorem frameStart_eq (s : MachineState) (hpc : s.pc = 0x1418#64)
    (hsp : s.getReg .x2 = VerifyStart.stack) : frameStart.toState s 0x1418#64 = s := by
  refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hsp.symm

/-- Dispatch on the decoder's return code and install the rejection code
    used by both verifier early exits. -/
theorem afterUnpack (s : MachineState) (hpc : s.pc = 0x1050#64) :
    ∃ t, Steps verifyImage s 2 2 t ∧
      t.pc = (if s.getReg .x10 = 0#64 then 0x1418#64 else 0x1058#64) ∧
      t.getReg .x22 = 1#64 ∧ RegsPreserved [.x22] s t ∧ t.mem = s.mem := by
  let t := afterUnpackBlock.res.toState s
  have ho : afterUnpackBlock.res.obligs s := by simp [Result.obligs, afterUnpackBlock.res, Oblig.all]
  refine ⟨t, symRun_sound afterUnpackBlock codeAt_verify_block_1050 s hpc ho,
    ?_, rfl, SymState.regsPreserved (st := afterUnpackBlock.res.st) rfl s _, rfl⟩
  simp [t, afterUnpackBlock.res, E.eval, CmpOp.eval, beq_iff_eq]

theorem afterGate (s : MachineState) (hpc : s.pc = 0x1088#64) :
    ∃ t, Steps verifyImage s 1 1 t ∧
      t.pc = (if s.getReg .x10 = 0#64 then 0x1418#64 else 0x108c#64) ∧
      t.regs = s.regs ∧ t.mem = s.mem := by
  let t := afterGateBlock.res.toState s
  have ho : afterGateBlock.res.obligs s := by simp [Result.obligs, afterGateBlock.res, Oblig.all]
  refine ⟨t, symRun_sound afterGateBlock codeAt_verify_block_1088 s hpc ho, ?_, ?_, rfl⟩
  · simp [t, afterGateBlock.res, E.eval, CmpOp.eval, beq_iff_eq]
  · funext r
    cases r <;> rfl

/-- Restore the verifier's stack frame and enter HALT with the return code
    selected by the verifier. -/
theorem finish (s : MachineState) (hpc : s.pc = 0x1418#64)
    (hsp : s.getReg .x2 = VerifyStart.stack)
    (hret : s.getMem (VerifyStart.stack + 264#64) = 0x1008#64) :
    ∃ t, Steps verifyImage s 17 17 t ∧ fetch verifyImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = s.getReg .x22 := by
  let u := epilogue.res.toState s
  have ho : ∀ o ∈ epilogue.res.st.obl, o.holds s := by simp [epilogue.res]
  have hs := (symRunAux_sound {} verifyImage s verify_block_1418 0x1418#64 17 frameStart epilogue.res
    epilogue codeAt_verify_block_1418 ho).1
  rw [frameStart_eq s hpc hsp] at hs
  have hpc' : u.pc = 0x1008#64 := by
    change s.getMem (VerifyStart.stack + 264#64) &&& ~~~1#64 = _
    rw [hret]
    rfl
  have hHalt : haltBlock.res.obligs u := by simp [Result.obligs, haltBlock.res, Oblig.all]
  have htail := symRun_sound haltBlock codeAt_verify_block_1008 u hpc' hHalt
  exact ⟨haltBlock.res.toState u, hs.trans htail,
    symRun_ecall haltBlock codeAt_verify_block_1008 u hHalt rfl, rfl, rfl⟩

/-- Close the decoder rejection path at HALT. -/
theorem rejectUnpack (s : MachineState) (hpc : s.pc = 0x1050#64)
    (hRejected : s.getReg .x10 = 0#64) (hsp : s.getReg .x2 = VerifyStart.stack)
    (hret : s.getMem (VerifyStart.stack + 264#64) = 0x1008#64) :
    ∃ t, Steps verifyImage s 19 19 t ∧ fetch verifyImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 1#64 := by
  obtain ⟨u, hsteps, huPc, huCode, huRegs, huMem⟩ := afterUnpack s hpc
  rw [hRejected, if_pos rfl] at huPc
  have huRet : u.getMem (VerifyStart.stack + 264#64) = 0x1008#64 := by
    simpa only [MachineState.getMem, huMem] using hret
  obtain ⟨t, hst, htFetch, ht0, htCode⟩ := finish u huPc ((huRegs _ (by decide)).trans hsp) huRet
  exact ⟨t, hsteps.trans hst, htFetch, ht0, htCode.trans huCode⟩

/-- Close the message gate's rejection path at HALT. -/
theorem rejectGate (s : MachineState) (hpc : s.pc = 0x1088#64)
    (hRejected : s.getReg .x10 = 0#64) (hsp : s.getReg .x2 = VerifyStart.stack)
    (hCode : s.getReg .x22 = 1#64) (hret : s.getMem (VerifyStart.stack + 264#64) = 0x1008#64) :
    ∃ t, Steps verifyImage s 18 18 t ∧ fetch verifyImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 1#64 := by
  obtain ⟨u, hsteps, huPc, huRegs, huMem⟩ := afterGate s hpc
  rw [hRejected, if_pos rfl] at huPc
  have huRet : u.getMem (VerifyStart.stack + 264#64) = 0x1008#64 := by
    simpa only [MachineState.getMem, huMem] using hret
  have huSp : u.getReg .x2 = VerifyStart.stack := by
    simpa only [MachineState.getReg, huRegs] using hsp
  have huCode : u.getReg .x22 = 1#64 := by
    simpa only [MachineState.getReg, huRegs] using hCode
  obtain ⟨t, hst, htFetch, ht0, htCode⟩ := finish u huPc huSp huRet
  exact ⟨t, hsteps.trans hst, htFetch, ht0, htCode.trans huCode⟩

end ShrincsGolfCandidate.F139_2846.Machine.VerifyFinish
