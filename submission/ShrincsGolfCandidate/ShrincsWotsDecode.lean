import ShrincsGolfCandidate.ShrincsForsLoopSetup

/-! Preparation of the first WOTS recovery from the returned FORS root. -/
namespace ShrincsGolfCandidate.ShrincsWotsDecode
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def entry : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c 16776288) }
shrincs_block prepare := pathRun {} ShrincsMachine.verifyImage 4940 1000 4660 entry
theorem prepare_steps (s : MachineState) :
    Steps ShrincsMachine.verifyImage (entry.toState s 4660) 202 202 (prepare.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.verifyImage 4940 s _ _ _ _ prepare
    (by simp [prepare.res, Oblig.holds])).1

theorem entry_eq (s : MachineState) (hp : s.pc = 4660) (hsp : s.getReg .x2 = 16776288) :
    entry.toState s 4660 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

theorem execute_prepare (s : MachineState) (hp : s.pc = 4660)
    (hsp : s.getReg .x2 = 16776288) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel+202) s =
      (fun r : Execution => r.charge 202 0) <$>
        execute ShrincsMachine.verifyImage fuel (prepare.res.toState s) := by
  have he := (prepare_steps s).execute fuel
  rw [entry_eq s hp hsp] at he
  exact he

theorem initial_parameters (s : MachineState) :
    (prepare.res.toState s).pc = 4940 ∧
    (prepare.res.toState s).getReg .x18 = 0 ∧
    (prepare.res.toState s).getReg .x19 = 0 ∧
    (prepare.res.toState s).getReg .x22 = 16776344 ∧
    (prepare.res.toState s).getReg .x25 = 16776424 ∧
    (prepare.res.toState s).getReg .x26 = 35 ∧
    (prepare.res.toState s).getReg .x27 = 2416 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ShrincsGolfCandidate.ShrincsWotsDecode

#print axioms ShrincsGolfCandidate.ShrincsWotsDecode.execute_prepare
