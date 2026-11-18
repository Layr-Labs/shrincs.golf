import ShrincsGolfCandidate.ShrincsSignChainMemory

/-! Complete signing XMSS leaves preserve saved caller and ancestor memory. -/
namespace ShrincsGolfCandidate.ShrincsSignLeafMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignSecretHelper (stack)
open ShrincsSignIteration (Invariant)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem iteration (hash : Hash) (depth : Fin 10) (s : MachineState) (i : Fin 35)
    (hs : Invariant depth i.val s) (addr : Word) (ha : stack depth+640 ≤ addr.toNat) :
    (ShrincsSignIteration.result hash depth s).getMem addr = s.getMem addr :=
  (ShrincsSignStoreMemory.endpoint depth i _ addr ha
    ((ShrincsSignIteration.chain_counter hash depth s).trans hs.counter)
    ((ShrincsSignIteration.chain_endpoints hash depth s).trans hs.endpoints)).trans
      (ShrincsSignChainMemory.result hash depth s addr ha)

theorem loop (hash : Hash) (depth : Fin 10) (n i : Nat) (s : MachineState)
    (h : i+n ≤ 35) (hs : Invariant depth i s) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat) :
    (ShrincsSignOuterLoop.run hash depth n i s).getMem addr = s.getMem addr := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    have hi : i < 35 := by omega
    rw [ShrincsSignOuterLoop.run, if_pos hi]
    exact (ih (i+1) _ (by omega) (ShrincsSignIteration.next_invariant hash depth s ⟨i,hi⟩ hs)).trans
      (iteration hash depth s ⟨i,hi⟩ hs addr ha)

theorem chains (hash : Hash) (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat) :
    (ShrincsSignLeafChains.result hash depth s).getMem addr =
      ((ShrincsSignLeafEntry.setup depth).toState s).getMem addr :=
  loop hash depth 35 0 _ (by decide) (ShrincsSignLeafChains.initialized s depth) addr ha

theorem compress (hash : Hash) (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat) :
    (ShrincsSignLeafExecution.compressResult hash depth s).getMem addr = s.getMem addr :=
  (ShrincsSignChainMemory.compress_helper depth _ _ addr ha).trans
    (ShrincsSignMemoryFrames.compress_call depth s addr ha)

theorem compressed (hash : Hash) (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat) :
    (ShrincsSignLeafExecution.compressed hash depth s).getMem addr =
      ((ShrincsSignLeafEntry.setup depth).toState s).getMem addr :=
  (compress hash depth _ addr ha).trans (chains hash depth s addr ha)

theorem saved (hash : Hash) (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat) :
    (ShrincsSignLeafExecution.result hash depth s).getMem addr =
      ((ShrincsSignLeafEntry.setup depth).toState s).getMem addr :=
  (ShrincsSignMemoryFrames.epilogue _ addr).trans (compressed hash depth s addr ha)

theorem ancestor (hash : Hash) (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : stack depth+720 ≤ addr.toNat) :
    (ShrincsSignLeafExecution.result hash depth s).getMem addr = s.getMem addr :=
  (saved hash depth s addr (by omega)).trans (ShrincsSignMemoryFrames.leaf_setup depth s addr ha)

end ShrincsGolfCandidate.ShrincsSignLeafMemory
#print axioms ShrincsGolfCandidate.ShrincsSignLeafMemory.saved
#print axioms ShrincsGolfCandidate.ShrincsSignLeafMemory.ancestor
