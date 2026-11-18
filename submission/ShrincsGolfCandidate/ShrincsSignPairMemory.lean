import ShrincsGolfCandidate.ShrincsSignMemoryFrames

/-! Parent-node hashing preserves the saved caller frame. -/
namespace ShrincsGolfCandidate.ShrincsSignPairMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignSecretHelper (stack)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem helper_saved (depth : Fin 10) (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat) :
    (ShrincsSignPairHelper.returned depth s a).getMem addr = s.getMem addr := by
  have hout : ((ShrincsSignPairHelper.frame depth).toState s).getReg .x12 =
      BitVec.ofNat 64 (stack depth-680) := by fin_cases depth <;> rfl
  exact (ShrincsSignMemoryFrames.pair_return depth _ addr ha).trans
    ((ShrincsSignMemoryFrames.hash_saved depth _ a addr ha hout).trans (ShrincsSignMemoryFrames.pair_frame depth s addr ha))

theorem hashed_saved (hash : Hash) (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat) :
    (ShrincsSignPairExecution.hashed hash depth s).getMem addr = s.getMem addr :=
  (helper_saved depth _ _ addr ha).trans (ShrincsSignMemoryFrames.pair_call depth s addr ha)

theorem result_saved (hash : Hash) (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat) :
    (ShrincsSignPairExecution.result hash depth s).getMem addr = s.getMem addr :=
  (ShrincsSignMemoryFrames.epilogue _ addr).trans (hashed_saved hash depth s addr ha)

end ShrincsGolfCandidate.ShrincsSignPairMemory
#print axioms ShrincsGolfCandidate.ShrincsSignPairMemory.result_saved
