import ShrincsGolfCandidate.ShrincsHypertreeLoop

/-! Initialize layer zero after the FORS root returns. -/
namespace ShrincsGolfCandidate.ShrincsHypertreeEntry
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def entry : SymState := { SymState.init with regs := RegFile.init.set .x2 (.c 16776288) }
shrincs_block setup := pathRun {} ShrincsMachine.verifyImage 4792 20 4648 entry

theorem initialize_steps (s : MachineState) :
    Steps ShrincsMachine.verifyImage (entry.toState s 4648) 10 10 (setup.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.verifyImage 4792 s _ _ _ _ setup
    (by simp [setup.res, Oblig.holds])).1

theorem initialized (s : MachineState) : ShrincsLayerInvariant.Invariant 0 (setup.res.toState s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem entry_eq (s : MachineState) (hp : s.pc = 4648) (hsp : s.getReg .x2 = 16776288) :
    entry.toState s 4648 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

def trace (hash : Hash) (s : MachineState) : ShrincsWotsOuterLoop.Trace :=
  ShrincsHypertreeLoop.run hash 5 0 (setup.res.toState s)

theorem execute_hypertree (hash : Hash) (s : MachineState) (hp : s.pc = 4648)
    (hsp : s.getReg .x2 = 16776288) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+2211260) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+2211250-(trace hash s).steps) (trace hash s).state)).charge
        (10+(trace hash s).cycles) (trace hash s).blocks := by
  have he := (initialize_steps s).execute (fuel+2211250)
  rw [entry_eq s hp hsp] at he
  rw [show fuel+2211260 = (fuel+2211250)+10 by omega, he, evalWithAnswerFn_map,
    ShrincsHypertreeLoop.execute_all hash _ (initialized s) (by rfl) fuel, charge_charge, Nat.zero_add]
  rfl

theorem exit_pc (hash : Hash) (s : MachineState) : (trace hash s).state.pc = 5016 :=
  ShrincsHypertreeLoop.loop_exit hash 5 0 _ (by decide) (by decide)

theorem bounds (hash : Hash) (s : MachineState) :
    (trace hash s).steps+10 ≤ 2211260 ∧ (trace hash s).cycles+10 ≤ 3029485 ∧
    (trace hash s).blocks ≤ 2720 := by
  have h := ShrincsHypertreeLoop.full_bounds hash (setup.res.toState s)
  change (trace hash s).steps ≤ 2211250 ∧ (trace hash s).cycles ≤ 3029475 ∧ (trace hash s).blocks ≤ 2720 at h
  exact ⟨by omega, by omega, h.2.2⟩

end ShrincsGolfCandidate.ShrincsHypertreeEntry
#print axioms ShrincsGolfCandidate.ShrincsHypertreeEntry.execute_hypertree
