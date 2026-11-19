import ShrincsGolfCandidate.ShrincsKeygenMemoryRegions

/-! Key-generation hash loops preserve the input seed and stored endpoints. -/
namespace ShrincsGolfCandidate.ShrincsKeygenProtectedMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsKeygenMemoryRegions
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

private theorem hash_memory (s : MachineState) (a : BitVec 256) (addr : Word)
    (h : Protected addr.toNat) :
    ((((s.setMem 16769320#64 (a.extractLsb' 0 64)).setMem 16769328#64
      (a.extractLsb' 64 64)).setMem 16769336#64 (a.extractLsb' 128 64)).setMem
      16769344#64 (a.extractLsb' 192 64)).getMem addr = s.getMem addr := by
  have ne (a : Word) (ha : ¬ Protected a.toNat) : addr ≠ a := by
    intro he
    subst addr
    exact ha h
  simp (disch := (apply ne; decide)) only [MachineState.getMem_setMem_ne]

theorem secret_hash (s : MachineState) (a : BitVec 256) (addr : Word) (h : Protected addr.toNat) :
    (ShrincsKeygenLeafHash.afterHash s a).getMem addr = s.getMem addr := by
  change (((((ShrincsKeygenLeafHash.frame.res.toState s).setMem 16769320#64
    (a.extractLsb' 0 64)).setMem 16769328#64 (a.extractLsb' 64 64)).setMem
    16769336#64 (a.extractLsb' 128 64)).setMem
    16769344#64 (a.extractLsb' 192 64)).getMem addr = _
  exact (hash_memory _ a addr h).trans (secret_frame s addr h)

theorem secret_helper (s : MachineState) (a : BitVec 256) (addr : Word) (h : Protected addr.toNat) :
    (ShrincsKeygenLeafHash.returned s a).getMem addr = s.getMem addr :=
  (secret_return _ addr h).trans (secret_hash s a addr h)

theorem chain_hash (s : MachineState) (a : BitVec 256) (addr : Word) (h : Protected addr.toNat) :
    (ShrincsKeygenChainHelper.afterHash s a).getMem addr = s.getMem addr := by
  change (((((ShrincsKeygenChainHelper.frame.res.toState s).setMem 16769320#64
    (a.extractLsb' 0 64)).setMem 16769328#64 (a.extractLsb' 64 64)).setMem
    16769336#64 (a.extractLsb' 128 64)).setMem
    16769344#64 (a.extractLsb' 192 64)).getMem addr = _
  exact (hash_memory _ a addr h).trans (chain_frame s addr h)

theorem chain_helper (s : MachineState) (a : BitVec 256) (addr : Word) (h : Protected addr.toNat) :
    (ShrincsKeygenChainHelper.returned s a).getMem addr = s.getMem addr :=
  (chain_return _ addr h).trans (chain_hash s a addr h)

theorem compress_hash (s : MachineState) (a : BitVec 256) (addr : Word) (h : Protected addr.toNat) :
    (ShrincsKeygenCompressHelper.afterHash s a).getMem addr = s.getMem addr := by
  change (((((ShrincsKeygenCompressHelper.frame.res.toState s).setMem 16769320#64
    (a.extractLsb' 0 64)).setMem 16769328#64 (a.extractLsb' 64 64)).setMem
    16769336#64 (a.extractLsb' 128 64)).setMem
    16769344#64 (a.extractLsb' 192 64)).getMem addr = _
  exact (hash_memory _ a addr h).trans (compress_frame s addr h)

theorem compress_helper (s : MachineState) (a : BitVec 256) (addr : Word) (h : Protected addr.toNat) :
    (ShrincsKeygenCompressHelper.returned s a).getMem addr = s.getMem addr :=
  (compress_return _ addr h).trans (compress_hash s a addr h)

theorem chain_step (s : MachineState) (i : Fin 15) (a : BitVec 256)
    (addr : Word) (h : Protected addr.toNat) :
    (ShrincsKeygenChainStep.next s i a).getMem addr = s.getMem addr :=
  (chain_advance _ i addr h).trans ((chain_helper _ a addr h).trans (chain_call s addr h))

theorem chain_loop (hash : Hash) (n i : Nat) (s : MachineState)
    (addr : Word) (h : Protected addr.toNat) :
    (ShrincsKeygenChainLoop.run hash n i s).getMem addr = s.getMem addr := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    by_cases hi : i < 15
    · rw [ShrincsKeygenChainLoop.run, dif_pos hi]
      exact (ih (i+1) _).trans (chain_step s ⟨i, hi⟩ _ addr h)
    · rw [ShrincsKeygenChainLoop.run, dif_neg hi]

theorem chain_start (hash : Hash) (s : MachineState) (addr : Word) (h : Protected addr.toNat) :
    (ShrincsKeygenChainExecution.chainStart hash s).getMem addr = s.getMem addr :=
  (chain_setup _ addr h).trans ((secret_helper _ _ addr h).trans (secret_call s addr h))

theorem chain_result (hash : Hash) (s : MachineState) (addr : Word) (h : Protected addr.toNat) :
    (ShrincsKeygenChainExecution.result hash s).getMem addr = s.getMem addr :=
  (chain_loop hash 15 0 _ addr h).trans (chain_start hash s addr h)

theorem iteration_input (hash : Hash) (s : MachineState) (i : Fin 35)
    (addr : Word) (h : addr.toNat < 1024) :
    (ShrincsKeygenIteration.next hash s i).getMem addr = s.getMem addr :=
  (endpoint_input _ i addr h).trans (chain_result hash s addr (Or.inl h))

theorem iteration_prefix (hash : Hash) (s : MachineState) (i : Fin 35)
    (addr : Word) (hlo : 16770040 ≤ addr.toNat) (hhi : addr.toNat < 16770040+16*i.val) :
    (ShrincsKeygenIteration.next hash s i).getMem addr = s.getMem addr := by
  have hf : Protected addr.toNat := Or.inr ⟨hlo, by have := i.isLt; omega⟩
  exact (endpoint_prefix _ i addr hhi).trans (chain_result hash s addr hf)

theorem outer_input (hash : Hash) (n i : Nat) (s : MachineState)
    (addr : Word) (h : addr.toNat < 1024) :
    (ShrincsKeygenOuterLoop.run hash n i s).getMem addr = s.getMem addr := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    by_cases hi : i < 35
    · rw [ShrincsKeygenOuterLoop.run, dif_pos hi]
      exact (ih (i+1) _).trans (iteration_input hash s ⟨i, hi⟩ addr h)
    · rw [ShrincsKeygenOuterLoop.run, dif_neg hi]

theorem compressed_input (hash : Hash) (s : MachineState) (addr : Word) (h : addr.toNat < 1024) :
    (ShrincsKeygenLeafExecution.compressed hash s).getMem addr = s.getMem addr :=
  (compress_helper _ _ addr (Or.inl h)).trans
    ((compress_call _ addr (Or.inl h)).trans
      ((outer_input hash 35 0 _ addr h).trans (setup s addr (Or.inl h))))

theorem input_memory (hash : Hash) (s : MachineState) (addr : Word) (h : addr.toNat < 1024) :
    (ShrincsKeygenLeafExecution.result hash s).getMem addr = s.getMem addr := by
  have he (t : MachineState) :
      (ShrincsKeygenLeafExecution.epilogue.res.toState t).getMem addr = t.getMem addr := rfl
  exact (he _).trans (compressed_input hash s addr h)

end ShrincsGolfCandidate.ShrincsKeygenProtectedMemory
#print axioms ShrincsGolfCandidate.ShrincsKeygenProtectedMemory.chain_result
#print axioms ShrincsGolfCandidate.ShrincsKeygenProtectedMemory.iteration_prefix
#print axioms ShrincsGolfCandidate.ShrincsKeygenProtectedMemory.input_memory
