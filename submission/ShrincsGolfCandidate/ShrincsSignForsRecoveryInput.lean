import ShrincsGolfCandidate.ShrincsSignForsRecoveryStores
import ShrincsGolfCandidate.ShrincsSignForsRecovery
import ShrincsGolfCandidate.ShrincsSignForsStoreMemory
/-! The full FORS recovery and compression preserve the signer’s seed and output bytes. -/
namespace ShrincsGolfCandidate.ShrincsSignForsRecoveryInput
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsAuthInputMemory (preserves_input)
open ShrincsSignForsRecovery (recovery completed)
set_option maxRecDepth 65536
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

theorem loop (hash : Hash) (n i : Nat) (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) (hb : i+n ≤ 10) :
    (ShrincsSignForsRecoveryLoop.run hash n i s).state.getMem addr = s.getMem addr := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    have hi : i < 10 := by omega
    rw [ShrincsSignForsRecoveryLoop.run_succ hash n i s hi]
    exact (ih (i+1) _ (by omega)).trans (ShrincsSignForsRecoveryStores.next_mem hash s ⟨i,hi⟩ addr (Or.inl ha))

theorem returned (s : MachineState) (a : BitVec 256) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsSignForsRootCompression.returned s a).getMem addr = s.getMem addr :=
  (preserves_input ShrincsSignForsRootCompression.returnFrame.res (by shrincs_eval) _ addr ha).trans
    ((ShrincsSignForsStoreMemory.hash_saved _ a addr ha rfl).trans
      (preserves_input ShrincsSignForsRootCompression.frame.res (by shrincs_eval) s addr ha))

theorem memory (hash : Hash) (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    (completed hash s).getMem addr = s.getMem addr :=
  (returned (recovery hash s).state _ addr ha).trans ((loop hash 10 0 _ addr ha (by decide)).trans
    (preserves_input ShrincsSignForsRecovery.prepare.res (by shrincs_eval) s addr ha))
end ShrincsGolfCandidate.ShrincsSignForsRecoveryInput
#print axioms ShrincsGolfCandidate.ShrincsSignForsRecoveryInput.memory
