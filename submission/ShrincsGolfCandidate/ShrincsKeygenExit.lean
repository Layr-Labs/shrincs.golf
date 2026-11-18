import ShrincsGolfCandidate.ShrincsKeygenTreeExecution

/-! Store the generated public root, restore the outer frame, and halt. -/
namespace ShrincsGolfCandidate.ShrincsKeygenExit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def outputCode : List (BitVec 32) := ShrincsMachine.keygenImage.code.drop 10 |>.take 34
shrincs_block output := symRun { noAlias := true } outputCode 4136 34

private theorem output_code : CodeAt ShrincsMachine.keygenImage 4136 outputCode := by
  unfold CodeAt outputCode
  decide

theorem output_steps (s : MachineState) (hp : s.pc = 4136)
    (hsp : s.getReg .x2 = 16777200) :
    Steps ShrincsMachine.keygenImage s 34 34 (output.res.toState s) := by
  apply symRun_sound output output_code s hp
  simp [Result.obligs, Oblig.all_iff, output.res, Oblig.holds, Addr.eval,
    E.eval, hsp, accessValid, rangeValid, MEMORY_BYTES]

theorem output_result (s : MachineState) (hsp : s.getReg .x2 = 16777200)
    (hret : s.getMem 16777208#64 = 4104) :
    (output.res.toState s).pc = 4104 ∧ (output.res.toState s).getReg .x10 = 0 := by
  constructor
  · simp [Result.toState, SymState.toState, output.res, E.eval, BinOp.eval, memEval, hsp, hret]
  · rfl

shrincs_block haltStub := pathRun {} ShrincsMachine.keygenImage 0 2 4104 SymState.init

theorem halt_steps (s : MachineState) (hp : s.pc = 4104) :
    Steps ShrincsMachine.keygenImage s 1 1 (haltStub.res.toState s) := by
  have h := (pathRun_sound {} ShrincsMachine.keygenImage 0 s _ _ _ _
    haltStub (by simp [haltStub.res, Oblig.holds])).1
  rw [← hp, SymState.init_toState] at h
  exact h

theorem halt_execute (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.keygenImage (fuel+1) (haltStub.res.toState s) =
      pure { exit := if s.getReg .x10 = 0 then .success else .failure
             state := haltStub.res.toState s, cycles := 1, compressions := 0 } := by
  have hf : fetch ShrincsMachine.keygenImage (haltStub.res.toState s) = some (.base .ECALL) :=
    (pathRun_sound {} ShrincsMachine.keygenImage 0 s _ _ _ _
      haltStub (by simp [haltStub.res, Oblig.holds])).2.2 rfl
  have h5 : (haltStub.res.toState s).getReg .x5 = 1 := rfl
  have h10 : (haltStub.res.toState s).getReg .x10 = s.getReg .x10 := rfl
  simp [execute, hf, h5, h10]

def terminalState (s : MachineState) : MachineState := haltStub.res.toState (output.res.toState s)

theorem execute_exit (s : MachineState) (hp : s.pc = 4136)
    (hsp : s.getReg .x2 = 16777200) (hret : s.getMem 16777208#64 = 4104) (fuel : Nat) :
    execute ShrincsMachine.keygenImage (fuel+36) s =
      pure { exit := .success, state := terminalState s, cycles := 36, compressions := 0 } := by
  have hr := output_result s hsp hret
  have hall : Steps ShrincsMachine.keygenImage s 35 35 (terminalState s) :=
    (output_steps s hp hsp).trans (halt_steps (output.res.toState s) hr.1)
  rw [show fuel+36 = (fuel+1)+35 by omega, hall.execute]
  unfold terminalState
  rw [halt_execute, hr.2]
  simp [Execution.charge]

end ShrincsGolfCandidate.ShrincsKeygenExit
#print axioms ShrincsGolfCandidate.ShrincsKeygenExit.execute_exit
