import ShrincsGolfCandidate.ShrincsSignForsStoreMemory
import ShrincsGolfCandidate.ShrincsSignForsSigningLoop
import ShrincsGolfCandidate.ShrincsSignChainResult
/-! Memory preserved by signing one authentication path and by successive FORS trees. -/
namespace ShrincsGolfCandidate.ShrincsSignForsGenerationMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem path_outside (hash : Hash) (j : Fin 10) (n i : Nat) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000) (hb : addr.toNat < 256+224*j.val+16*i ∨
      256+224*j.val+16*(i+n) ≤ addr.toNat) :
    (ShrincsSignForsSiblingLoop.run hash j n i s).getMem addr = s.getMem addr := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    rw [ShrincsSignForsSiblingLoop.run]
    split
    · rename_i hi
      exact (ih (i+1) _ (by omega)).trans
        (ShrincsSignForsStoreMemory.auth_iteration hash j ⟨i,hi⟩ s addr ha (by dsimp; omega))
    · rfl

theorem path_seed (hash : Hash) (j : Fin 10) (s : MachineState) :
    ShrincsSignChainResult.seed (ShrincsSignForsSigningIteration.path hash j s) =
      ShrincsSignChainResult.seed s := by
  unfold ShrincsSignChainResult.seed ShrincsSignForsSigningIteration.path
  rw [path_outside hash j 13 0 s 136#64 (by decide) (Or.inl (by change 136 < _; omega)),
    path_outside hash j 13 0 s 128#64 (by decide) (Or.inl (by change 128 < _; omega))]

theorem iteration_outside (hash : Hash) (j : Fin 10) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000) (hb : addr.toNat < 240+224*j.val ∨ 240+224*(j.val+1) ≤ addr.toNat) :
    (ShrincsSignForsSigningIteration.result hash j s).getMem addr = s.getMem addr := by
  exact (ShrincsSignForsStoreMemory.secret_frame j _ addr ha (by omega)).trans
    ((ShrincsSignForsStoreMemory.prf_returned _ _ addr ha).trans
      (path_outside hash j 13 0 s addr ha (by omega)))

theorem generation_outside (hash : Hash) (n j : Nat) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000) (hb : addr.toNat < 240+224*j ∨ 240+224*(j+n) ≤ addr.toNat) :
    (ShrincsSignForsSigningLoop.run hash n j s).getMem addr = s.getMem addr := by
  induction n generalizing j s with
  | zero => rfl
  | succ n ih =>
    rw [ShrincsSignForsSigningLoop.run]
    split
    · rename_i hj
      exact (ih (j+1) _ (by omega)).trans (iteration_outside hash ⟨j,hj⟩ s addr ha (by dsimp; omega))
    · rfl

end ShrincsGolfCandidate.ShrincsSignForsGenerationMemory
#print axioms ShrincsGolfCandidate.ShrincsSignForsGenerationMemory.generation_outside
