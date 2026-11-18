import ShrincsGolfCandidate.ShrincsForsRootsReturn

/-! Execution from the FORS loop to its final compressed root. -/
namespace ShrincsGolfCandidate.ShrincsForsExecution
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsLoopExecution ShrincsForsLoopInvariant
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

private theorem helper_entry_eq (s : MachineState) (hp : s.pc = 6908)
    (hsp : s.getReg .x2 = 16776288) (hr : s.getReg .x1 = 5196)
    (ha : s.getReg .x10 = 16777064) (hi : s.getReg .x11 = 16776424)
    (hn : s.getReg .x12 = 160) : ShrincsForsRootsHelper.entry.toState s 6908 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first
      | exact hsp.symm
      | exact hr.symm
      | exact ha.symm
      | exact hi.symm
      | exact hn.symm
      | rfl
  · exact hp.symm

def rootsStart (hash : Hash) (s : MachineState) : MachineState :=
  ShrincsForsRootsCall.callRoots.res.toState (run hash 10 0 s).state

def rootsQuery (hash : Hash) (s : MachineState) : Query :=
  hashInput (ShrincsForsRootsHelper.frame.res.toState (rootsStart hash s))

def result (hash : Hash) (s : MachineState) : MachineState :=
  ShrincsForsRootsReturn.returned (rootsStart hash s)
    (evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec) (rootsQuery hash s)))

theorem helper_entry (hash : Hash) (s : MachineState) (_hs : Invariant 0 s) :
    ShrincsForsRootsHelper.entry.toState (rootsStart hash s) 6908 = rootsStart hash s := by
  apply helper_entry_eq <;> try rfl

theorem execute_fors (hash : Hash) (s : MachineState)
    (hs : Invariant 0 s) (hp : s.pc = 4920) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+154016) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+151390-(run hash 10 0 s).steps) (result hash s))).charge
        ((run hash 10 0 s).cycles+3525) 143 := by
  rw [show fuel+154016 = (fuel+2615)+151401 by omega,
    ShrincsForsRootsCall.execute_to_roots hash s hs hp]
  have hb := (ten_bounds hash s).1
  have he := ShrincsForsRootsReturn.execute_helper (rootsStart hash s)
    (fuel+151390-(run hash 10 0 s).steps)
  rw [helper_entry hash s hs] at he
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
    (fuel+2615+151390-(run hash 10 0 s).steps) (rootsStart hash s))).charge
    ((run hash 10 0 s).cycles+11) 140 = _
  rw [show fuel+2615+151390-(run hash 10 0 s).steps =
    (fuel+151390-(run hash 10 0 s).steps)+2615 by omega, he]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map, charge_charge]
  rw [show (run hash 10 0 s).cycles+11+3514 = (run hash 10 0 s).cycles+3525 by omega]
  rfl

theorem bounds (hash : Hash) (s : MachineState) :
    (run hash 10 0 s).steps+2626 ≤ 154016 ∧
    (run hash 10 0 s).cycles+3525 ≤ 196775 := by
  have h := ten_bounds hash s
  exact ⟨by omega, by omega⟩

end ShrincsGolfCandidate.ShrincsForsExecution
#print axioms ShrincsGolfCandidate.ShrincsForsExecution.execute_fors
