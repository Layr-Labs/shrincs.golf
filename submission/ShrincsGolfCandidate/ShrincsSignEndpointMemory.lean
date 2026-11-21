import ShrincsGolfCandidate.ShrincsSignEndpointFrames

/-! Signing hash chains preserve original input memory. -/
namespace ShrincsGolfCandidate.ShrincsSignEndpointMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignSecretHelper (stack)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem secret_helper (depth : Fin 10) (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : ShrincsSignEndpointFrames.Region depth addr.toNat) :
    (ShrincsSignSecretHelper.returned depth s a).getMem addr = s.getMem addr := by
  have hout : ((ShrincsSignSecretHelper.frame depth).toState s).getReg .x12 =
      BitVec.ofNat 64 (stack depth-680) := by fin_cases depth <;> rfl
  exact (ShrincsSignEndpointFrames.secret_return depth _ addr ha).trans
    ((ShrincsSignEndpointFrames.hash_saved depth _ a addr ha hout).trans
      (ShrincsSignEndpointFrames.secret_frame depth s addr ha))

theorem chain_helper (depth : Fin 10) (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : ShrincsSignEndpointFrames.Region depth addr.toNat) :
    (ShrincsSignChainHelper.returned depth s a).getMem addr = s.getMem addr := by
  have hout : ((ShrincsSignChainHelper.frame depth).toState s).getReg .x12 =
      BitVec.ofNat 64 (stack depth-680) := by fin_cases depth <;> rfl
  exact (ShrincsSignEndpointFrames.chain_return depth _ addr ha).trans
    ((ShrincsSignEndpointFrames.hash_saved depth _ a addr ha hout).trans
      (ShrincsSignEndpointFrames.chain_frame depth s addr ha))

theorem step (depth : Fin 10) (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : ShrincsSignEndpointFrames.Region depth addr.toNat) :
    (ShrincsSignChainStep.next depth s a).getMem addr = s.getMem addr := by
  have hsp : (ShrincsSignChainCall.returned depth s a).getReg .x2 =
      BitVec.ofNat 64 (stack depth) :=
    ShrincsSignChainHelper.returned_stack depth _ a
  exact (ShrincsSignEndpointFrames.advance depth _ addr ha hsp).trans
    ((chain_helper depth _ a addr ha).trans (ShrincsSignEndpointFrames.chain_call depth s addr ha))

theorem loop (hash : Hash) (depth : Fin 10) (n i : Nat) (s : MachineState) (addr : Word)
    (ha : ShrincsSignEndpointFrames.Region depth addr.toNat) :
    (ShrincsSignChainLoop.run hash depth n i s).getMem addr = s.getMem addr := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    rw [ShrincsSignChainLoop.run]
    split
    · exact (ih _ _).trans (step depth s _ addr ha)
    · rfl

theorem start (hash : Hash) (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : ShrincsSignEndpointFrames.Region depth addr.toNat) :
    (ShrincsSignChainExecution.chainStart hash depth s).getMem addr = s.getMem addr :=
  (ShrincsSignEndpointFrames.setup depth _ addr ha
    (ShrincsSignChainExecution.secret_stack hash depth s)).trans
      ((secret_helper depth _ _ addr ha).trans (ShrincsSignEndpointFrames.secret_call depth s addr ha))

theorem result (hash : Hash) (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : ShrincsSignEndpointFrames.Region depth addr.toNat) :
    (ShrincsSignChainExecution.result hash depth s).getMem addr = s.getMem addr :=
  (loop hash depth 15 0 _ addr ha).trans (start hash depth s addr ha)

theorem endpoint_result_prefix (depth : Fin 10) (i : Fin 35) (s : MachineState) (addr : Word)
    (ha : addr.toNat < stack depth+32+16*i.val)
    (hi : s.getReg .x19 = BitVec.ofNat 64 i.val)
    (hb : s.getReg .x22 = BitVec.ofNat 64 (stack depth+32)) :
    (ShrincsSignEndpoint.result s).getMem addr = s.getMem addr := by
  have hp := ShrincsSignEndpoint.pointer_value s depth i hi hb
  exact ShrincsSignEndpointFrames.endpoint_prefix depth i
    (ShrincsSignEndpoint.pointer.res.toState s) addr ha hp

theorem iteration_prefix (hash : Hash) (depth : Fin 10) (s : MachineState) (i : Fin 35)
    (hs : ShrincsSignIteration.Invariant depth i.val s) (addr : Word)
    (hlo : stack depth+32 ≤ addr.toNat) (hhi : addr.toNat < stack depth+32+16*i.val) :
    (ShrincsSignIteration.result hash depth s).getMem addr = s.getMem addr := by
  have hc := (ShrincsSignIteration.chain_counter hash depth s).trans hs.counter
  have hb := (ShrincsSignIteration.chain_endpoints hash depth s).trans hs.endpoints
  have hr : ShrincsSignEndpointFrames.Region depth addr.toNat := ⟨hlo, by have := i.isLt; omega⟩
  exact (endpoint_result_prefix depth i (ShrincsSignChainExecution.result hash depth s) addr hhi hc hb).trans
    (result hash depth s addr hr)

end ShrincsGolfCandidate.ShrincsSignEndpointMemory
#print axioms ShrincsGolfCandidate.ShrincsSignEndpointMemory.result
#print axioms ShrincsGolfCandidate.ShrincsSignEndpointMemory.iteration_prefix
