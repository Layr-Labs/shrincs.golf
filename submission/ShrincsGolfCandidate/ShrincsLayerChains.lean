import ShrincsGolfCandidate.ShrincsLayerPrepare

/-! WOTS chain execution at every hypertree layer. -/
namespace ShrincsGolfCandidate.ShrincsLayerChains
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsWotsOuterInvariant ShrincsWotsOuterLoop
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def prepared (s : MachineState) (i : Fin 5) : MachineState := (ShrincsLayerPrepare.result i).toState s
def trace (hash : Hash) (s : MachineState) (i : Fin 5) : Trace :=
  run hash 35 0 (prepared s i) (ShrincsLayerPrepare.outer_invariant s i)

theorem bounds (hash : Hash) (s : MachineState) (i : Fin 5) :
    (trace hash s i).steps ≤ 425145 ∧ (trace hash s i).cycles ≤ 582120 ∧ (trace hash s i).blocks ≤ 525 :=
  full_bounds hash (prepared s i) (ShrincsLayerPrepare.outer_invariant s i)

theorem exit_pc (hash : Hash) (s : MachineState) (i : Fin 5) : (trace hash s i).state.pc = 5236 :=
  loop_exit hash 35 0 (prepared s i) (ShrincsLayerPrepare.outer_invariant s i) (by decide) (by decide)

theorem exit_invariant (hash : Hash) (s : MachineState) (i : Fin 5) :
    Invariant 35 (trace hash s i).state :=
  ShrincsWotsCompressEntry.loop_invariant hash 35 0 (prepared s i)
    (ShrincsLayerPrepare.outer_invariant s i) (by decide)

theorem signature_pointer (hash : Hash) (s : MachineState) (i : Fin 5) :
    (trace hash s i).state.getReg .x27 = BitVec.ofNat 64 (2480+704*i.val) := by
  rw [trace, ShrincsWotsSignaturePointer.loop_pointer]
  exact (ShrincsLayerPrepare.parameters s i).2.2.1

theorem execute_chains (hash : Hash) (s : MachineState) (i : Fin 5) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+425337)
      ((ShrincsLayerPrepare.entry i).toState s 5348)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+425145-(trace hash s i).steps) (trace hash s i).state)).charge
        (192+(trace hash s i).cycles) (trace hash s i).blocks := by
  rw [show fuel+425337 = (fuel+425145)+192 by omega, (ShrincsLayerPrepare.prepare_steps s i).execute]
  simp only [evalWithAnswerFn_map]
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+425145) (prepared s i))).charge 192 0 = _
  rw [execute_all hash (prepared s i) (ShrincsLayerPrepare.outer_invariant s i)
    (ShrincsLayerPrepare.parameters s i).1 fuel, charge_charge, Nat.zero_add]
  rfl

end ShrincsGolfCandidate.ShrincsLayerChains
#print axioms ShrincsGolfCandidate.ShrincsLayerChains.execute_chains
