import ShrincsGolfCandidate.ShrincsSignStoreMemory

/-! Hash chains preserve the signing caller's saved memory. -/
namespace ShrincsGolfCandidate.ShrincsSignChainMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignSecretHelper (stack)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem secret_helper (depth : Fin 10) (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat) :
    (ShrincsSignSecretHelper.returned depth s a).getMem addr = s.getMem addr := by
  have hout : ((ShrincsSignSecretHelper.frame depth).toState s).getReg .x12 =
      BitVec.ofNat 64 (stack depth-680) := by fin_cases depth <;> rfl
  exact (ShrincsSignMemoryFrames.secret_return depth _ addr ha).trans
    ((ShrincsSignMemoryFrames.hash_saved depth _ a addr ha hout).trans
      (ShrincsSignMemoryFrames.secret_frame depth s addr ha))

theorem chain_helper (depth : Fin 10) (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat) :
    (ShrincsSignChainHelper.returned depth s a).getMem addr = s.getMem addr := by
  have hout : ((ShrincsSignChainHelper.frame depth).toState s).getReg .x12 =
      BitVec.ofNat 64 (stack depth-680) := by fin_cases depth <;> rfl
  exact (ShrincsSignMemoryFrames.chain_return depth _ addr ha).trans
    ((ShrincsSignMemoryFrames.hash_saved depth _ a addr ha hout).trans
      (ShrincsSignMemoryFrames.chain_frame depth s addr ha))

theorem compress_helper (depth : Fin 10) (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat) :
    (ShrincsSignCompressHelper.returned depth s a).getMem addr = s.getMem addr := by
  have hout : ((ShrincsSignCompressHelper.frame depth).toState s).getReg .x12 =
      BitVec.ofNat 64 (stack depth-680) := by fin_cases depth <;> rfl
  exact (ShrincsSignMemoryFrames.compress_return depth _ addr ha).trans
    ((ShrincsSignMemoryFrames.hash_saved depth _ a addr ha hout).trans
      (ShrincsSignMemoryFrames.compress_frame depth s addr ha))

theorem step (depth : Fin 10) (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat) :
    (ShrincsSignChainStep.next depth s a).getMem addr = s.getMem addr := by
  have hsp : (ShrincsSignChainCall.returned depth s a).getReg .x2 =
      BitVec.ofNat 64 (stack depth) :=
    ShrincsSignChainHelper.returned_stack depth _ a
  exact (ShrincsSignStoreMemory.advance depth _ addr ha hsp).trans
    ((chain_helper depth _ a addr ha).trans (ShrincsSignMemoryFrames.chain_call depth s addr ha))

theorem loop (hash : Hash) (depth : Fin 10) (n i : Nat) (s : MachineState) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat) :
    (ShrincsSignChainLoop.run hash depth n i s).getMem addr = s.getMem addr := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    rw [ShrincsSignChainLoop.run]
    split
    · exact (ih _ _).trans (step depth s _ addr ha)
    · rfl

theorem start (hash : Hash) (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat) :
    (ShrincsSignChainExecution.chainStart hash depth s).getMem addr = s.getMem addr :=
  (ShrincsSignStoreMemory.setup depth _ addr ha
    (ShrincsSignChainExecution.secret_stack hash depth s)).trans
      ((secret_helper depth _ _ addr ha).trans (ShrincsSignMemoryFrames.secret_call depth s addr ha))

theorem result (hash : Hash) (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat) :
    (ShrincsSignChainExecution.result hash depth s).getMem addr = s.getMem addr :=
  (loop hash depth 15 0 _ addr ha).trans (start hash depth s addr ha)

end ShrincsGolfCandidate.ShrincsSignChainMemory
#print axioms ShrincsGolfCandidate.ShrincsSignChainMemory.result
