import ShrincsGolfCandidate.ShrincsVerifyHashReturn

/-! The call from a computed FORS leaf to its authentication-path verifier. -/
namespace ShrincsGolfCandidate.ShrincsForsAuthEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384

shrincs_block callAuth := pathRun {} ShrincsMachine.verifyImage 6000 10 4976 SymState.init

theorem call_steps (s : MachineState) :
    Steps ShrincsMachine.verifyImage (SymState.init.toState s 4976) 9 9
      (callAuth.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.verifyImage 6000 s _ _ _ _
    callAuth (by simp [callAuth.res, Oblig.holds])).1

theorem call_arguments (s : MachineState) :
    let t := callAuth.res.toState s
    t.pc = 6000 ∧ t.getReg .x1 = 5012 ∧
    t.getReg .x2 = s.getReg .x2 ∧
    t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x11 = s.getReg .x11 ∧
    t.getReg .x12 = s.getReg .x18 + 16 ∧ t.getReg .x13 = 13 ∧
    t.getReg .x14 = s.getReg .x19 ∧ t.getReg .x15 = 0 ∧
    t.getReg .x16 = s.getReg .x8 ∧ t.getReg .x17 = 3 ∧
    t.getReg .x7 = s.getReg .x9 := by
  repeat' constructor

theorem initial_state (s : MachineState) (hp : s.pc = 4976) :
    SymState.init.toState s 4976 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> rfl
  · exact hp.symm

theorem execute_call (s : MachineState) (hp : s.pc = 4976) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel + 9) s =
      (fun r : Execution => r.charge 9 0) <$>
        execute ShrincsMachine.verifyImage fuel (callAuth.res.toState s) := by
  have h := (call_steps s).execute fuel
  rw [initial_state s hp] at h
  exact h

end ShrincsGolfCandidate.ShrincsForsAuthEntry

#print axioms ShrincsGolfCandidate.ShrincsForsAuthEntry.call_arguments
#print axioms ShrincsGolfCandidate.ShrincsForsAuthEntry.execute_call
