import ShrincsGolfCandidate.ShrincsForsRootsReturn

/-! Execution from the FORS loop to its final compressed root. -/
namespace ShrincsGolfCandidate.ShrincsForsExecution
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsLoopExecution ShrincsForsLoopInvariant
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

private theorem helper_entry_eq (s : MachineState) (hp : s.pc = 5576)
    (hsp : s.getReg .x2 = 16776288) (hr : s.getReg .x1 = 4784)
    (ha : s.getReg .x10 = 16777064) (hi : s.getReg .x11 = 16776424)
    (hn : s.getReg .x12 = 128) : ShrincsForsRootsHelper.entry.toState s 5576 = s := by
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
  ShrincsForsRootsCall.callRoots.res.toState (run hash 8 0 s).state

def rootsQuery (hash : Hash) (s : MachineState) : Query :=
  hashInput (ShrincsForsRootsHelper.frame.res.toState (rootsStart hash s))

def result (hash : Hash) (s : MachineState) : MachineState :=
  ShrincsForsRootsReturn.returned (rootsStart hash s)
    (evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec) (rootsQuery hash s)))

theorem helper_entry (hash : Hash) (s : MachineState) (_hs : Invariant 0 s) :
    ShrincsForsRootsHelper.entry.toState (rootsStart hash s) 5576 = rootsStart hash s := by
  apply helper_entry_eq <;> try rfl

theorem execute_fors (hash : Hash) (s : MachineState)
    (hs : Invariant 0 s) (hp : s.pc = 4620) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+142923) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+142144-(run hash 8 0 s).steps) (result hash s))).charge
        ((run hash 8 0 s).cycles+1678) 139 := by
  rw [show fuel+142923 = (fuel+768)+142155 by omega,
    ShrincsForsRootsCall.execute_to_roots hash s hs hp]
  have hb := (ten_bounds hash s).1
  have he := ShrincsForsRootsReturn.execute_helper (rootsStart hash s)
    (fuel+142144-(run hash 8 0 s).steps)
  rw [helper_entry hash s hs] at he
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
    (fuel+768+142144-(run hash 8 0 s).steps) (rootsStart hash s))).charge
    ((run hash 8 0 s).cycles+11) 136 = _
  rw [show fuel+768+142144-(run hash 8 0 s).steps =
    (fuel+142144-(run hash 8 0 s).steps)+768 by omega, he]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map, charge_charge]
  rw [show (run hash 8 0 s).cycles+11+1667 = (run hash 8 0 s).cycles+1678 by omega]
  rfl

theorem bounds (hash : Hash) (s : MachineState) :
    (run hash 8 0 s).steps+779 ≤ 142923 ∧
    (run hash 8 0 s).cycles+1678 ≤ 184486 := by
  have h := ten_bounds hash s
  exact ⟨by omega, by omega⟩

end ShrincsGolfCandidate.ShrincsForsExecution
#print axioms ShrincsGolfCandidate.ShrincsForsExecution.execute_fors
