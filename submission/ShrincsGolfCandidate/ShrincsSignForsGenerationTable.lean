import ShrincsGolfCandidate.ShrincsSignForsSigningLoop
import ShrincsGolfCandidate.ShrincsKeygenMemoryFrames
/-! The decoded message-index table survives authentication-node generation and PRF calls. -/
namespace ShrincsGolfCandidate.ShrincsSignForsGenerationTable
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsKeygenMemoryFrames (preserves)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem sibling_store (j : Fin 10) (height : Fin 13) (s : MachineState) (addr : Word)
    (ha : 16776208 ≤ addr.toNat) :
    ((ShrincsSignForsSiblingStore.frame j height).toState s).getMem addr = s.getMem addr := by
  apply preserves 16776208 _ _ s addr ha
  fin_cases j <;> fin_cases height <;> shrincs_eval

theorem path (hash : Hash) (j : Fin 10) (n i : Nat) (s : MachineState) (addr : Word)
    (ha : 16776208 ≤ addr.toNat) :
    (ShrincsSignForsSiblingLoop.run hash j n i s).getMem addr = s.getMem addr := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    rw [ShrincsSignForsSiblingLoop.run]
    split
    · rename_i hi
      let h : Fin 13 := ⟨i,hi⟩
      exact (ih (i+1) _).trans ((sibling_store j h _ addr ha).trans
        ((ShrincsSignForsSiblingIteration.called_restores hash h s).memory addr
          (show 16776128 ≤ addr.toNat by omega)))
    · rfl

theorem secret_store (j : Fin 10) (s : MachineState) (addr : Word) (ha : 16776208 ≤ addr.toNat) :
    ((ShrincsSignForsSecretStore.frame j).toState s).getMem addr = s.getMem addr := by
  apply preserves 16776208 _ _ s addr ha
  fin_cases j <;> shrincs_eval

theorem prf_frame (s : MachineState) (addr : Word) (ha : 16776208 ≤ addr.toNat) :
    (ShrincsSignForsSecret.frame.res.toState s).getMem addr = s.getMem addr := by
  apply preserves 16776208 _ _ s addr ha
  shrincs_eval

theorem prf_return (s : MachineState) (addr : Word) (ha : 16776208 ≤ addr.toNat) :
    (ShrincsSignForsSecret.returnFrame.res.toState s).getMem addr = s.getMem addr := by
  apply preserves 16776208 _ _ s addr ha
  shrincs_eval

theorem prf (s : MachineState) (a : BitVec 256) (addr : Word) (ha : 16776208 ≤ addr.toNat) :
    (ShrincsSignForsSecret.returned s a).getMem addr = s.getMem addr := by
  refine (prf_return _ addr ha).trans (Eq.trans ?_ (prf_frame s addr ha))
  have ne (w : Word) (hw : w.toNat < 16776208) : addr ≠ w := by intro h; subst addr; omega
  change (((ShrincsSignForsSecret.frame.res.toState s).setMem 16775448#64 (a.extractLsb' 0 64)).setMem
    16775456#64 (a.extractLsb' 64 64) |>.setMem 16775464#64 (a.extractLsb' 128 64) |>.setMem
    16775472#64 (a.extractLsb' 192 64)).getMem addr = _
  rw [MachineState.getMem_setMem_ne (ne 16775472#64 (by decide)),
    MachineState.getMem_setMem_ne (ne 16775464#64 (by decide)),
    MachineState.getMem_setMem_ne (ne 16775456#64 (by decide)),
    MachineState.getMem_setMem_ne (ne 16775448#64 (by decide))]

theorem iteration (hash : Hash) (j : Fin 10) (s : MachineState) (addr : Word) (ha : 16776208 ≤ addr.toNat) :
    (ShrincsSignForsSigningIteration.result hash j s).getMem addr = s.getMem addr :=
  (secret_store j _ addr ha).trans ((prf _ _ addr ha).trans (path hash j 13 0 s addr ha))

end ShrincsGolfCandidate.ShrincsSignForsGenerationTable
#print axioms ShrincsGolfCandidate.ShrincsSignForsGenerationTable.iteration
