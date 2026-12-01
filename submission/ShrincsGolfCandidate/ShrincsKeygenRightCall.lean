import ShrincsGolfCandidate.ShrincsKeygenLeafCaller

/-! Save the left child and call the right child at every internal tree height. -/
namespace ShrincsGolfCandidate.ShrincsKeygenRightCall
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def entry (height : Fin 9) : SymState :=
  let regs := RegFile.init.set .x2 (.c (BitVec.ofNat 64 (16777200-720*(9-height.val))))
  { SymState.init with regs := regs.set .x18 (.c (BitVec.ofNat 64 height.val)) }
shrincs_block firstCall := pathRun {} ShrincsMachine.keygenImage 4272 10 4348 (entry 0)
-- Each case of `result` is executed once; `result` only looks the results up.
shrincs_block result_run_0 :=
  pathRun {} ShrincsMachine.keygenImage 4272 10 4348 (entry ⟨0, by decide⟩)
shrincs_block result_run_1 :=
  pathRun {} ShrincsMachine.keygenImage 4272 10 4348 (entry ⟨1, by decide⟩)
shrincs_block result_run_2 :=
  pathRun {} ShrincsMachine.keygenImage 4272 10 4348 (entry ⟨2, by decide⟩)
shrincs_block result_run_3 :=
  pathRun {} ShrincsMachine.keygenImage 4272 10 4348 (entry ⟨3, by decide⟩)
shrincs_block result_run_4 :=
  pathRun {} ShrincsMachine.keygenImage 4272 10 4348 (entry ⟨4, by decide⟩)
shrincs_block result_run_5 :=
  pathRun {} ShrincsMachine.keygenImage 4272 10 4348 (entry ⟨5, by decide⟩)
shrincs_block result_run_6 :=
  pathRun {} ShrincsMachine.keygenImage 4272 10 4348 (entry ⟨6, by decide⟩)
shrincs_block result_run_7 :=
  pathRun {} ShrincsMachine.keygenImage 4272 10 4348 (entry ⟨7, by decide⟩)
shrincs_block result_run_8 :=
  pathRun {} ShrincsMachine.keygenImage 4272 10 4348 (entry ⟨8, by decide⟩)

def result_results : List Result := [
  result_run_0.res,
  result_run_1.res,
  result_run_2.res,
  result_run_3.res,
  result_run_4.res,
  result_run_5.res,
  result_run_6.res,
  result_run_7.res,
  result_run_8.res]

def result (height : Fin 9) : Result :=
  result_results.getD (height.val) firstCall.res

theorem computed (height : Fin 9) :
    pathRun {} ShrincsMachine.keygenImage 4272 10 4348 (entry height) = some (result height) := by
  fin_cases height
  · exact result_run_0
  · exact result_run_1
  · exact result_run_2
  · exact result_run_3
  · exact result_run_4
  · exact result_run_5
  · exact result_run_6
  · exact result_run_7
  · exact result_run_8

theorem call_steps (s : MachineState) (height : Fin 9) :
    Steps ShrincsMachine.keygenImage ((entry height).toState s 4348) 6 6 ((result height).toState s) := by
  have ho : (result height).obligs s := by fin_cases height <;> exact True.intro
  have h := (pathRun_sound {} ShrincsMachine.keygenImage 4272 s _ _ _ _
    (computed height) ((Oblig.all_iff s _).mp ho)).1
  have hn : (result height).steps = 6 ∧ (result height).cycles = 6 := by
    fin_cases height <;> exact ⟨rfl, rfl⟩
  rw [hn.1, hn.2] at h
  exact h

theorem child_arguments (s : MachineState) (height : Fin 9) :
    ((result height).toState s).getReg .x10 = BitVec.ofNat 64 height.val ∧
    ((result height).toState s).getReg .x11 = s.getReg .x19 + 1 ∧
    ((result height).toState s).getReg .x1 = 4372 ∧
    ((result height).toState s).getReg .x2 = BitVec.ofNat 64 (16777200-720*(9-height.val)) := by
  fin_cases height <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem left_child_saved (s : MachineState) (height : Fin 9) :
    ((result height).toState s).getReg .x20 = s.getReg .x10 ∧
    ((result height).toState s).getReg .x9 = s.getReg .x11 := by
  fin_cases height <;> exact ⟨rfl, rfl⟩

theorem memory_preserved (s : MachineState) (height : Fin 9) (addr : Word) :
    ((result height).toState s).getMem addr = s.getMem addr := by
  fin_cases height <;> rfl

end ShrincsGolfCandidate.ShrincsKeygenRightCall
#print axioms ShrincsGolfCandidate.ShrincsKeygenRightCall.call_steps
#print axioms ShrincsGolfCandidate.ShrincsKeygenRightCall.left_child_saved
