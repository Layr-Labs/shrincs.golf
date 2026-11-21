import ShrincsGolfCandidate.ShrincsSignInputStores
import ShrincsGolfCandidate.ShrincsKeygenMemoryRegions

/-! WOTS endpoint memory survives the signer hash helpers and chain stores. -/
namespace ShrincsGolfCandidate.ShrincsSignEndpointFrames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignSecretHelper (stack)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def Region (depth : Fin 10) (addr : Nat) : Prop :=
  stack depth+32 ≤ addr ∧ addr < stack depth+592
instance (depth : Fin 10) : DecidablePred (Region depth) :=
  fun a => inferInstanceAs (Decidable (stack depth+32 ≤ a ∧ a < stack depth+592))

theorem secret_frame (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : Region depth addr.toNat) :
    ((ShrincsSignSecretHelper.frame depth).toState s).getMem addr = s.getMem addr := by
  apply ShrincsKeygenMemoryRegions.preserves (Region depth) _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem secret_return (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : Region depth addr.toNat) :
    ((ShrincsSignSecretHelper.returnNode depth).toState s).getMem addr = s.getMem addr := by
  apply ShrincsKeygenMemoryRegions.preserves (Region depth) _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem secret_call (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : Region depth addr.toNat) :
    ((ShrincsSignSecretCall.callHash depth).toState s).getMem addr = s.getMem addr := by
  apply ShrincsKeygenMemoryRegions.preserves (Region depth) _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem chain_frame (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : Region depth addr.toNat) :
    ((ShrincsSignChainHelper.frame depth).toState s).getMem addr = s.getMem addr := by
  apply ShrincsKeygenMemoryRegions.preserves (Region depth) _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem chain_return (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : Region depth addr.toNat) :
    ((ShrincsSignChainHelper.returnNode depth).toState s).getMem addr = s.getMem addr := by
  apply ShrincsKeygenMemoryRegions.preserves (Region depth) _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem chain_call (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : Region depth addr.toNat) :
    ((ShrincsSignChainCall.callHash depth).toState s).getMem addr = s.getMem addr := by
  apply ShrincsKeygenMemoryRegions.preserves (Region depth) _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem compress_call (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : Region depth addr.toNat) :
    ((ShrincsSignLeafExecution.callCompress depth).toState s).getMem addr = s.getMem addr := by
  apply ShrincsKeygenMemoryRegions.preserves (Region depth) _ _ s addr ha
  fin_cases depth <;> shrincs_eval

private theorem stack_keys (depth : Fin 10) (s : MachineState)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack depth)) :
    ∀ key ∈ ([⟨some (.reg .x2), 600⟩, ⟨some (.reg .x2), 592⟩] : List Addr),
      stack depth+592 ≤ (key.eval s).toNat := by
  intro key hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;> simp only [Addr.eval, E.eval, hsp]
  all_goals fin_cases depth <;> decide

theorem advance (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : Region depth addr.toNat) (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack depth)) :
    (ShrincsSignChainStep.advance.res.toState s).getMem addr = s.getMem addr :=
  ShrincsSignInputStores.preserves_keys ShrincsSignChainStep.advance.res s
    [⟨some (.reg .x2), 600⟩, ⟨some (.reg .x2), 592⟩] rfl
    (stack depth+592) (stack_keys depth s hsp) addr ha.2

theorem setup (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : Region depth addr.toNat) (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack depth)) :
    (ShrincsSignChainExecution.setup.res.toState s).getMem addr = s.getMem addr :=
  ShrincsSignInputStores.preserves_keys ShrincsSignChainExecution.setup.res s
    [⟨some (.reg .x2), 600⟩, ⟨some (.reg .x2), 592⟩] rfl
    (stack depth+592) (stack_keys depth s hsp) addr ha.2

theorem hash_saved (depth : Fin 10) (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : Region depth addr.toNat) (hout : s.getReg .x12 = BitVec.ofNat 64 (stack depth-680)) :
    (writeHash s a).getMem addr = s.getMem addr := by
  have ne (v : Word) (hv : v.toNat < stack depth+32) : addr ≠ v := by
    intro h
    subst addr
    have := ha.1
    omega
  simp only [writeHash, hout, MachineState.getMem_setPC, MachineState.writeWords]
  fin_cases depth <;>
    simp (disch := (apply ne; decide)) only [MachineState.getMem_setMem_ne]

theorem endpoint_prefix (depth : Fin 10) (i : Fin 35) (s : MachineState) (addr : Word)
    (ha : addr.toNat < stack depth+32+16*i.val)
    (hptr : s.getReg .x12 = BitVec.ofNat 64 (ShrincsSignEndpoint.address depth i)) :
    (ShrincsSignEndpoint.storeEndpoint.res.toState s).getMem addr = s.getMem addr := by
  apply ShrincsSignInputStores.preserves_keys ShrincsSignEndpoint.storeEndpoint.res s
    [⟨some (.reg .x12), 8⟩, ⟨some (.reg .x12), 0⟩] rfl (stack depth+32+16*i.val) _ addr ha
  intro key hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;> simp only [Addr.eval, E.eval, hptr]
  all_goals fin_cases depth <;> fin_cases i <;> decide

end ShrincsGolfCandidate.ShrincsSignEndpointFrames
#print axioms ShrincsGolfCandidate.ShrincsSignEndpointFrames.endpoint_prefix
#print axioms ShrincsGolfCandidate.ShrincsSignEndpointFrames.compress_call
