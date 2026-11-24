import ShrincsGolfCandidate.ShrincsSignForsCompressionMessage
import ShrincsGolfCandidate.ShrincsSignXmssFirstPath
import ShrincsGolfCandidate.ShrincsKeygenMemoryFrames
/-! Computing the XMSS authentication path preserves the message subsequently decoded for WOTS. -/
namespace ShrincsGolfCandidate.ShrincsSignForsCompressionWots
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsCompressionMessage (message)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

private theorem store (layer : Fin 5) (height : Fin 9) (s : MachineState) (addr : Word) (ha : 16776128 ≤ addr.toNat) :
    ((ShrincsSignXmssSiblingStore.frame layer height).toState s).getMem addr = s.getMem addr := by
  apply ShrincsKeygenMemoryFrames.preserves 16776128 _ _ s addr ha
  fin_cases layer <;> fin_cases height <;> shrincs_eval

theorem iteration (hash : Hash) (layer : Fin 5) (height : Fin 9) (s : MachineState) :
    message (ShrincsSignXmssSiblingIteration.result hash layer height s) = message s := by
  let t := ShrincsSignXmssSiblingIteration.called hash height s
  have hw (addr : Word) (ha : 16776128 ≤ addr.toNat) :
      (ShrincsSignXmssSiblingIteration.result hash layer height s).getMem addr = s.getMem addr :=
    (store layer height t addr ha).trans ((ShrincsSignXmssSiblingIteration.called_restores hash height s).memory addr ha)
  exact congrArg₂ (fun hi lo : Word => hi ++ lo) (hw 16776152#64 (by decide)) (hw 16776160#64 (by decide))

theorem loop (hash : Hash) (layer : Fin 5) (n i : Nat) (s : MachineState) :
    message (ShrincsSignXmssSiblingLoop.run hash layer n i s) = message s := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    rw [ShrincsSignXmssSiblingLoop.run]
    split
    · rename_i hi
      exact (ih (i+1) _).trans (iteration hash layer ⟨i,hi⟩ s)
    · rfl

theorem first_message (hash : Hash) (s : MachineState) :
    message (ShrincsSignXmssFirstPath.result hash s) = message (ShrincsSignForsRecovery.result hash s) :=
  loop hash 0 9 0 _
end ShrincsGolfCandidate.ShrincsSignForsCompressionWots
#print axioms ShrincsGolfCandidate.ShrincsSignForsCompressionWots.first_message
