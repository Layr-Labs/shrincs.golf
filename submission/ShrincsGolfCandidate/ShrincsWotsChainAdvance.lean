import ShrincsGolfCandidate.ShrincsWotsChainReturn

/-! Store the returned chain node, increment its digit, and continue or exit. -/
namespace ShrincsGolfCandidate.ShrincsWotsChainAdvance
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def entry (i : Fin 15) : SymState :=
  let regs := (RegFile.init.set .x2 (.c 16776288)).set .x24 (.c 15)
  { SymState.init with regs := regs.set .x20 (.c (BitVec.ofNat 64 i.val)) }
def nextPc (i : Fin 15) : Word := if i.val = 14 then 5456 else 5624
shrincs_block firstAdvance := pathRun {} ShrincsMachine.verifyImage 5624 6 5668 (entry 0)
-- Each case of `result` is executed once; `result` only looks the results up.
shrincs_block result_run_0 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨0, by decide⟩) 6 5668 (entry ⟨0, by decide⟩)
shrincs_block result_run_1 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨1, by decide⟩) 6 5668 (entry ⟨1, by decide⟩)
shrincs_block result_run_2 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨2, by decide⟩) 6 5668 (entry ⟨2, by decide⟩)
shrincs_block result_run_3 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨3, by decide⟩) 6 5668 (entry ⟨3, by decide⟩)
shrincs_block result_run_4 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨4, by decide⟩) 6 5668 (entry ⟨4, by decide⟩)
shrincs_block result_run_5 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨5, by decide⟩) 6 5668 (entry ⟨5, by decide⟩)
shrincs_block result_run_6 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨6, by decide⟩) 6 5668 (entry ⟨6, by decide⟩)
shrincs_block result_run_7 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨7, by decide⟩) 6 5668 (entry ⟨7, by decide⟩)
shrincs_block result_run_8 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨8, by decide⟩) 6 5668 (entry ⟨8, by decide⟩)
shrincs_block result_run_9 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨9, by decide⟩) 6 5668 (entry ⟨9, by decide⟩)
shrincs_block result_run_10 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨10, by decide⟩) 6 5668 (entry ⟨10, by decide⟩)
shrincs_block result_run_11 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨11, by decide⟩) 6 5668 (entry ⟨11, by decide⟩)
shrincs_block result_run_12 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨12, by decide⟩) 6 5668 (entry ⟨12, by decide⟩)
shrincs_block result_run_13 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨13, by decide⟩) 6 5668 (entry ⟨13, by decide⟩)
shrincs_block result_run_14 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨14, by decide⟩) 6 5668 (entry ⟨14, by decide⟩)

def result_results : List Result := [
  result_run_0.res,
  result_run_1.res,
  result_run_2.res,
  result_run_3.res,
  result_run_4.res,
  result_run_5.res,
  result_run_6.res,
  result_run_7.res,
  result_run_8.res,
  result_run_9.res,
  result_run_10.res,
  result_run_11.res,
  result_run_12.res,
  result_run_13.res,
  result_run_14.res]

def result (i : Fin 15) : Result :=
  result_results.getD (i.val) firstAdvance.res

theorem computed (i : Fin 15) :
    pathRun {} ShrincsMachine.verifyImage (nextPc i) 6 5668 (entry i) = some (result i) := by
  fin_cases i
  · exact result_run_0
  · exact result_run_1
  · exact result_run_2
  · exact result_run_3
  · exact result_run_4
  · exact result_run_5
  · exact result_run_6
  · exact result_run_7
  · exact result_run_8
  · exact result_run_9
  · exact result_run_10
  · exact result_run_11
  · exact result_run_12
  · exact result_run_13
  · exact result_run_14

theorem advance_steps (s : MachineState) (i : Fin 15) :
    Steps ShrincsMachine.verifyImage ((entry i).toState s 5668)
      (if i.val = 14 then 5 else 4) (if i.val = 14 then 5 else 4) ((result i).toState s) := by
  have ho : (result i).obligs s := by fin_cases i <;> exact True.intro
  have h := (pathRun_sound {} ShrincsMachine.verifyImage (nextPc i) s _ _ _ _
    (computed i) ((Oblig.all_iff s _).mp ho)).1
  have hn : (result i).steps = (if i.val = 14 then 5 else 4) ∧
      (result i).cycles = (if i.val = 14 then 5 else 4) := by
    fin_cases i <;> exact ⟨rfl, rfl⟩
  rw [hn.1, hn.2] at h
  exact h

theorem next_digit (s : MachineState) (i : Fin 15) :
    ((result i).toState s).getReg .x20 = BitVec.ofNat 64 (i.val+1) := by
  fin_cases i <;> rfl

theorem next_pc (s : MachineState) (i : Fin 15) :
    ((result i).toState s).pc = nextPc i := by
  fin_cases i <;> rfl

theorem stored_node (s : MachineState) (i : Fin 15) :
    ((result i).toState s).getMem 16777096#64 = s.getReg .x10 ∧
    ((result i).toState s).getMem 16777104#64 = s.getReg .x11 := by
  fin_cases i <;> exact ⟨rfl, rfl⟩

end ShrincsGolfCandidate.ShrincsWotsChainAdvance
#print axioms ShrincsGolfCandidate.ShrincsWotsChainAdvance.advance_steps
