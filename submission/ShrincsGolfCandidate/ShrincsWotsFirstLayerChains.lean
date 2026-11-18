import ShrincsGolfCandidate.ShrincsWotsOuterLoop

/-! First-layer WOTS digit preparation followed by all 35 recovered chains. -/
namespace ShrincsGolfCandidate.ShrincsWotsFirstLayerChains
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsWotsOuterInvariant ShrincsWotsOuterLoop
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def prepared (s : MachineState) : MachineState := ShrincsWotsDecode.prepare.res.toState s

theorem prepared_invariant (s : MachineState) : Invariant 0 (prepared s) := by
  constructor
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change 2480+560 ≤ 6000
    decide
  · change 2480 % 8 = 0
    decide
  · exact ShrincsWotsChecksumDigits.all_digits_bound s

def trace (hash : Hash) (s : MachineState) : Trace :=
  run hash 35 0 (prepared s) (prepared_invariant s)

theorem trace_bounds (hash : Hash) (s : MachineState) :
    (trace hash s).steps ≤ 425145 ∧ (trace hash s).cycles ≤ 582120 ∧ (trace hash s).blocks ≤ 525 :=
  full_bounds hash (prepared s) (prepared_invariant s)

theorem exit_pc (hash : Hash) (s : MachineState) : (trace hash s).state.pc = 5236 :=
  loop_exit hash 35 0 (prepared s) (prepared_invariant s) (by decide) (by decide)

theorem execute_chains (hash : Hash) (s : MachineState) (hp : s.pc = 5196)
    (hsp : s.getReg .x2 = 16776288) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+425347) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+425145-(trace hash s).steps) (trace hash s).state)).charge
        (202+(trace hash s).cycles) (trace hash s).blocks := by
  rw [show fuel+425347 = (fuel+425145)+202 by omega,
    ShrincsWotsDecode.execute_prepare s hp hsp]
  simp only [evalWithAnswerFn_map]
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+425145) (prepared s))).charge 202 0 = _
  rw [execute_all hash (prepared s) (prepared_invariant s) (by rfl) fuel, charge_charge, Nat.zero_add]
  rfl

end ShrincsGolfCandidate.ShrincsWotsFirstLayerChains
#print axioms ShrincsGolfCandidate.ShrincsWotsFirstLayerChains.execute_chains
