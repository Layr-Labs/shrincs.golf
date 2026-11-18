import ShrincsGolfCandidate.ShrincsKeygenMemoryFrames

/-! Leaf execution preserves saved registers and all ancestor stack frames. -/
namespace ShrincsGolfCandidate.ShrincsKeygenLeafMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsKeygenMemoryFrames
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

private theorem hash_memory (s : MachineState) (a : BitVec 256) (addr : Word)
    (h : 16770648 ≤ addr.toNat) :
    ((((s.setMem 16769320#64 (a.extractLsb' 0 64)).setMem 16769328#64
      (a.extractLsb' 64 64)).setMem 16769336#64 (a.extractLsb' 128 64)).setMem
      16769344#64 (a.extractLsb' 192 64)).getMem addr = s.getMem addr := by
  have ne (a : Word) (ha : a.toNat < 16770648) : addr ≠ a := by
    intro he
    subst addr
    omega
  simp (disch := (apply ne; decide)) only [MachineState.getMem_setMem_ne]

theorem secret_hash (s : MachineState) (a : BitVec 256) (addr : Word) (h : 16770648 ≤ addr.toNat) :
    (ShrincsKeygenLeafHash.afterHash s a).getMem addr = s.getMem addr := by
  change (((((ShrincsKeygenLeafHash.frame.res.toState s).setMem 16769320#64
    (a.extractLsb' 0 64)).setMem 16769328#64 (a.extractLsb' 64 64)).setMem
    16769336#64 (a.extractLsb' 128 64)).setMem
    16769344#64 (a.extractLsb' 192 64)).getMem addr = _
  exact (hash_memory _ a addr h).trans (secret_frame s addr h)

theorem secret_helper (s : MachineState) (a : BitVec 256) (addr : Word) (h : 16770648 ≤ addr.toNat) :
    (ShrincsKeygenLeafHash.returned s a).getMem addr = s.getMem addr :=
  (secret_return _ addr h).trans (secret_hash s a addr h)

theorem chain_hash (s : MachineState) (a : BitVec 256) (addr : Word) (h : 16770648 ≤ addr.toNat) :
    (ShrincsKeygenChainHelper.afterHash s a).getMem addr = s.getMem addr := by
  change (((((ShrincsKeygenChainHelper.frame.res.toState s).setMem 16769320#64
    (a.extractLsb' 0 64)).setMem 16769328#64 (a.extractLsb' 64 64)).setMem
    16769336#64 (a.extractLsb' 128 64)).setMem
    16769344#64 (a.extractLsb' 192 64)).getMem addr = _
  exact (hash_memory _ a addr h).trans (chain_frame s addr h)

theorem chain_helper (s : MachineState) (a : BitVec 256) (addr : Word) (h : 16770648 ≤ addr.toNat) :
    (ShrincsKeygenChainHelper.returned s a).getMem addr = s.getMem addr :=
  (chain_return _ addr h).trans (chain_hash s a addr h)

theorem compress_hash (s : MachineState) (a : BitVec 256) (addr : Word) (h : 16770648 ≤ addr.toNat) :
    (ShrincsKeygenCompressHelper.afterHash s a).getMem addr = s.getMem addr := by
  change (((((ShrincsKeygenCompressHelper.frame.res.toState s).setMem 16769320#64
    (a.extractLsb' 0 64)).setMem 16769328#64 (a.extractLsb' 64 64)).setMem
    16769336#64 (a.extractLsb' 128 64)).setMem
    16769344#64 (a.extractLsb' 192 64)).getMem addr = _
  exact (hash_memory _ a addr h).trans (compress_frame s addr h)

theorem compress_helper (s : MachineState) (a : BitVec 256) (addr : Word) (h : 16770648 ≤ addr.toNat) :
    (ShrincsKeygenCompressHelper.returned s a).getMem addr = s.getMem addr :=
  (compress_return _ addr h).trans (compress_hash s a addr h)

theorem chain_step (s : MachineState) (i : Fin 15) (a : BitVec 256)
    (addr : Word) (h : 16770648 ≤ addr.toNat) :
    (ShrincsKeygenChainStep.next s i a).getMem addr = s.getMem addr :=
  (chain_advance _ i addr h).trans ((chain_helper _ a addr h).trans (chain_call s addr h))

theorem chain_loop (hash : Hash) (n i : Nat) (s : MachineState)
    (addr : Word) (h : 16770648 ≤ addr.toNat) :
    (ShrincsKeygenChainLoop.run hash n i s).getMem addr = s.getMem addr := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    by_cases hi : i < 15
    · rw [ShrincsKeygenChainLoop.run, dif_pos hi]
      exact (ih (i+1) _).trans (chain_step s ⟨i, hi⟩ _ addr h)
    · rw [ShrincsKeygenChainLoop.run, dif_neg hi]

theorem chain_start (hash : Hash) (s : MachineState) (addr : Word) (h : 16770648 ≤ addr.toNat) :
    (ShrincsKeygenChainExecution.chainStart hash s).getMem addr = s.getMem addr :=
  (chain_setup _ addr h).trans ((secret_helper _ _ addr h).trans (secret_call s addr h))

theorem chain_result (hash : Hash) (s : MachineState) (addr : Word) (h : 16770648 ≤ addr.toNat) :
    (ShrincsKeygenChainExecution.result hash s).getMem addr = s.getMem addr :=
  (chain_loop hash 15 0 _ addr h).trans (chain_start hash s addr h)

theorem iteration (hash : Hash) (s : MachineState) (i : Fin 35)
    (addr : Word) (h : 16770648 ≤ addr.toNat) :
    (ShrincsKeygenIteration.next hash s i).getMem addr = s.getMem addr :=
  (endpoint _ i addr h).trans (chain_result hash s addr h)

theorem outer_loop (hash : Hash) (n i : Nat) (s : MachineState)
    (addr : Word) (h : 16770648 ≤ addr.toNat) :
    (ShrincsKeygenOuterLoop.run hash n i s).getMem addr = s.getMem addr := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    by_cases hi : i < 35
    · rw [ShrincsKeygenOuterLoop.run, dif_pos hi]
      exact (ih (i+1) _).trans (iteration hash s ⟨i, hi⟩ addr h)
    · rw [ShrincsKeygenOuterLoop.run, dif_neg hi]

theorem compressed (hash : Hash) (s : MachineState) (addr : Word) (h : 16770648 ≤ addr.toNat) :
    (ShrincsKeygenLeafExecution.compressed hash s).getMem addr =
      (ShrincsKeygenLeafExecution.setup.res.toState s).getMem addr :=
  (compress_helper _ _ addr h).trans ((compress_call _ addr h).trans (outer_loop hash 35 0 _ addr h))

theorem epilogue (s : MachineState) (addr : Word) :
    (ShrincsKeygenLeafExecution.epilogue.res.toState s).getMem addr = s.getMem addr := rfl

theorem ancestor_memory (hash : Hash) (s : MachineState) (addr : Word) (h : 16770720 ≤ addr.toNat) :
    (ShrincsKeygenLeafExecution.result hash s).getMem addr = s.getMem addr :=
  (epilogue _ addr).trans ((compressed hash s addr (by omega)).trans (setup s addr h))

end ShrincsGolfCandidate.ShrincsKeygenLeafMemory
#print axioms ShrincsGolfCandidate.ShrincsKeygenLeafMemory.ancestor_memory
#print axioms ShrincsGolfCandidate.ShrincsKeygenLeafMemory.compressed
