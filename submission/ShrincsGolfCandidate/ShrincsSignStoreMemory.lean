import ShrincsGolfCandidate.ShrincsSignMemoryFrames

/-! Dynamic signing stores stay below the caller's saved registers. -/
namespace ShrincsGolfCandidate.ShrincsSignStoreMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignSecretHelper (stack)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem preserves_keys (r : Result) (s : MachineState) (keys : List Addr)
    (hk : r.st.mem.map Prod.fst = keys) (bound : Nat)
    (hb : ∀ key ∈ keys, (key.eval s).toNat < bound)
    (addr : Word) (ha : bound ≤ addr.toNat) :
    (r.toState s).getMem addr = s.getMem addr := by
  apply Result.toState_getMem_frame
  intro p hp heq
  have hm : p.1 ∈ keys := hk ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
  have h := hb p.1 hm
  rw [← heq] at h
  omega

private theorem stack_keys (depth : Fin 10) (s : MachineState)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack depth)) :
    ∀ key ∈ ([⟨some (.reg .x2), 600⟩, ⟨some (.reg .x2), 592⟩] : List Addr),
      (key.eval s).toNat < stack depth+640 := by
  intro key hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;> simp only [Addr.eval, E.eval, hsp]
  all_goals fin_cases depth <;> decide

theorem advance (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack depth)) :
    (ShrincsSignChainStep.advance.res.toState s).getMem addr = s.getMem addr :=
  preserves_keys ShrincsSignChainStep.advance.res s
    [⟨some (.reg .x2), 600⟩, ⟨some (.reg .x2), 592⟩] rfl
    (stack depth+640) (stack_keys depth s hsp) addr ha

theorem setup (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack depth)) :
    (ShrincsSignChainExecution.setup.res.toState s).getMem addr = s.getMem addr :=
  preserves_keys ShrincsSignChainExecution.setup.res s
    [⟨some (.reg .x2), 600⟩, ⟨some (.reg .x2), 592⟩] rfl
    (stack depth+640) (stack_keys depth s hsp) addr ha


theorem endpoint_store (depth : Fin 10) (i : Fin 35) (s : MachineState) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat)
    (hptr : s.getReg .x12 = BitVec.ofNat 64 (ShrincsSignEndpoint.address depth i)) :
    (ShrincsSignEndpoint.storeEndpoint.res.toState s).getMem addr = s.getMem addr := by
  apply preserves_keys ShrincsSignEndpoint.storeEndpoint.res s
    [⟨some (.reg .x12), 8⟩, ⟨some (.reg .x12), 0⟩] rfl (stack depth+640) _ addr ha
  intro key hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;> simp only [Addr.eval, E.eval, hptr]
  all_goals fin_cases depth <;> fin_cases i <;> decide

theorem endpoint (depth : Fin 10) (i : Fin 35) (s : MachineState) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat)
    (hi : s.getReg .x19 = BitVec.ofNat 64 i.val)
    (hb : s.getReg .x22 = BitVec.ofNat 64 (stack depth+32)) :
    (ShrincsSignEndpoint.result s).getMem addr = s.getMem addr := by
  exact endpoint_store depth i _ addr ha (ShrincsSignEndpoint.pointer_value s depth i hi hb)

end ShrincsGolfCandidate.ShrincsSignStoreMemory
#print axioms ShrincsGolfCandidate.ShrincsSignStoreMemory.advance
#print axioms ShrincsGolfCandidate.ShrincsSignStoreMemory.setup

#print axioms ShrincsGolfCandidate.ShrincsSignStoreMemory.endpoint
