import ShrincsGolfCandidate.ShrincsWotsChainLoop

/-! The initial WOTS chain branch, including the no-hash path for digit 15. -/
namespace ShrincsGolfCandidate.ShrincsWotsChainBranch
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

def entry (d : Fin 16) : SymState :=
  { SymState.init with regs := (RegFile.init.set .x23 (.c 14)).set .x20 (.c (BitVec.ofNat 64 d.val)) }
def nextPc (d : Fin 16) : Word := if d.val = 15 then 5456 else 5624
shrincs_block firstBranch := pathRun {} ShrincsMachine.verifyImage 5624 1 5620 (entry 0)
-- Each case of `result` is executed once; `result` only looks the results up.
shrincs_block result_run_0 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨0, by decide⟩) 1 5620 (entry ⟨0, by decide⟩)
shrincs_block result_run_1 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨1, by decide⟩) 1 5620 (entry ⟨1, by decide⟩)
shrincs_block result_run_2 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨2, by decide⟩) 1 5620 (entry ⟨2, by decide⟩)
shrincs_block result_run_3 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨3, by decide⟩) 1 5620 (entry ⟨3, by decide⟩)
shrincs_block result_run_4 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨4, by decide⟩) 1 5620 (entry ⟨4, by decide⟩)
shrincs_block result_run_5 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨5, by decide⟩) 1 5620 (entry ⟨5, by decide⟩)
shrincs_block result_run_6 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨6, by decide⟩) 1 5620 (entry ⟨6, by decide⟩)
shrincs_block result_run_7 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨7, by decide⟩) 1 5620 (entry ⟨7, by decide⟩)
shrincs_block result_run_8 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨8, by decide⟩) 1 5620 (entry ⟨8, by decide⟩)
shrincs_block result_run_9 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨9, by decide⟩) 1 5620 (entry ⟨9, by decide⟩)
shrincs_block result_run_10 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨10, by decide⟩) 1 5620 (entry ⟨10, by decide⟩)
shrincs_block result_run_11 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨11, by decide⟩) 1 5620 (entry ⟨11, by decide⟩)
shrincs_block result_run_12 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨12, by decide⟩) 1 5620 (entry ⟨12, by decide⟩)
shrincs_block result_run_13 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨13, by decide⟩) 1 5620 (entry ⟨13, by decide⟩)
shrincs_block result_run_14 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨14, by decide⟩) 1 5620 (entry ⟨14, by decide⟩)
shrincs_block result_run_15 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨15, by decide⟩) 1 5620 (entry ⟨15, by decide⟩)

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
  result_run_14.res,
  result_run_15.res]

def result (d : Fin 16) : Result :=
  result_results.getD (d.val) firstBranch.res

theorem computed (d : Fin 16) :
    pathRun {} ShrincsMachine.verifyImage (nextPc d) 1 5620 (entry d) = some (result d) := by
  fin_cases d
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
  · exact result_run_15

theorem branch_steps (s : MachineState) (d : Fin 16) :
    Steps ShrincsMachine.verifyImage ((entry d).toState s 5620) 1 1 ((result d).toState s) := by
  have ho : (result d).obligs s := by fin_cases d <;> exact True.intro
  have h := (pathRun_sound {} ShrincsMachine.verifyImage (nextPc d) s _ _ _ _
    (computed d) ((Oblig.all_iff s _).mp ho)).1
  have hn : (result d).steps = 1 ∧ (result d).cycles = 1 := by fin_cases d <;> exact ⟨rfl, rfl⟩
  rw [hn.1, hn.2] at h
  exact h

theorem entry_eq (s : MachineState) (d : Fin 16) (hp : s.pc = 5620)
    (hd : s.getReg .x20 = BitVec.ofNat 64 d.val) (hl : s.getReg .x23 = 14) :
    (entry d).toState s 5620 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | exact hd.symm | exact hl.symm | rfl
  · exact hp.symm

theorem next_pc (s : MachineState) (d : Fin 16) :
    ((result d).toState s).pc = nextPc d := by fin_cases d <;> rfl

theorem next_invariant (s : MachineState) (d : Fin 16)
    (hsp : s.getReg .x2 = 16776288) (hl : s.getReg .x24 = 15) :
    ShrincsWotsChainInvariant.Invariant d.val ((result d).toState s) := by
  constructor
  · fin_cases d <;> exact hsp
  · fin_cases d <;> rfl
  · fin_cases d <;> exact hl

end ShrincsGolfCandidate.ShrincsWotsChainBranch
#print axioms ShrincsGolfCandidate.ShrincsWotsChainBranch.branch_steps
