import ShrincsGolfCandidate.ShrincsWotsInputMemory
import ShrincsGolfCandidate.ShrincsKeygenMemoryRegions

/-! WOTS recovery preserves previously stored chain endpoints. -/
namespace ShrincsGolfCandidate.ShrincsWotsEndpointMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsKeygenMemoryRegions (writesOutside preserves)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def Protected (addr : Nat) : Prop := 16776424 ≤ addr ∧ addr < 16776984
instance : DecidablePred Protected := fun a => inferInstanceAs (Decidable (16776424 ≤ a ∧ a < 16776984))

private theorem helper_writes : writesOutside Protected (ShrincsWotsChainHelper.frame.res) = true := by
  shrincs_eval

theorem helper_memory (s : MachineState) (addr : Word) (ha : Protected addr.toNat) :
    ((ShrincsWotsChainHelper.frame.res).toState s).getMem addr = s.getMem addr :=
  preserves Protected _ (helper_writes) s addr ha

private theorem call_writes : writesOutside Protected (ShrincsWotsChainCall.callHash.res) = true := by
  shrincs_eval

theorem call_memory (s : MachineState) (addr : Word) (ha : Protected addr.toNat) :
    ((ShrincsWotsChainCall.callHash.res).toState s).getMem addr = s.getMem addr :=
  preserves Protected _ (call_writes) s addr ha

private theorem returnNode_writes : writesOutside Protected (ShrincsWotsChainReturn.returnNode.res) = true := by
  shrincs_eval

theorem returnNode_memory (s : MachineState) (addr : Word) (ha : Protected addr.toNat) :
    ((ShrincsWotsChainReturn.returnNode.res).toState s).getMem addr = s.getMem addr :=
  preserves Protected _ (returnNode_writes) s addr ha

private theorem advance_writes (i : Fin 15) : writesOutside Protected (ShrincsWotsChainAdvance.result i) = true := by
  fin_cases i <;> shrincs_eval

theorem advance_memory (s : MachineState) (i : Fin 15) (addr : Word) (ha : Protected addr.toNat) :
    ((ShrincsWotsChainAdvance.result i).toState s).getMem addr = s.getMem addr :=
  preserves Protected _ (advance_writes i) s addr ha

private theorem loaded_writes (i : Fin 35) : writesOutside Protected (ShrincsWotsChainLoad.result i) = true := by
  fin_cases i <;> shrincs_eval

theorem loaded_memory (s : MachineState) (i : Fin 35) (addr : Word) (ha : Protected addr.toNat) :
    ((ShrincsWotsChainLoad.result i).toState s).getMem addr = s.getMem addr :=
  preserves Protected _ (loaded_writes i) s addr ha

private theorem branch_writes (i : Fin 16) : writesOutside Protected (ShrincsWotsChainBranch.result i) = true := by
  fin_cases i <;> shrincs_eval

theorem branch_memory (s : MachineState) (i : Fin 16) (addr : Word) (ha : Protected addr.toNat) :
    ((ShrincsWotsChainBranch.result i).toState s).getMem addr = s.getMem addr :=
  preserves Protected _ (branch_writes i) s addr ha

private theorem compress_call_writes : writesOutside Protected (ShrincsWotsCompressCall.callHash.res) = true := by
  shrincs_eval

theorem compress_call_memory (s : MachineState) (addr : Word) (ha : Protected addr.toNat) :
    ((ShrincsWotsCompressCall.callHash.res).toState s).getMem addr = s.getMem addr :=
  preserves Protected _ (compress_call_writes) s addr ha

private theorem write_answer (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : Protected addr.toNat) :
    ((((s.setMem 16775608#64 (a.extractLsb' 0 64)).setMem 16775616#64
      (a.extractLsb' 64 64)).setMem 16775624#64 (a.extractLsb' 128 64)).setMem
      16775632#64 (a.extractLsb' 192 64)).getMem addr = s.getMem addr := by
  have ne (v : Word) (hv : ¬ Protected v.toNat) : addr ≠ v := by
    intro he
    subst addr
    exact hv ha
  simp (disch := (apply ne; decide)) only [MachineState.getMem_setMem_ne]

theorem chain_hash_memory (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : Protected addr.toNat) :
    (ShrincsWotsChainReturn.afterHash s a).getMem addr = s.getMem addr :=
  (write_answer _ a addr ha).trans (helper_memory s addr ha)

theorem step_memory (s : MachineState) (i : Fin 15) (a : BitVec 256) (addr : Word)
    (ha : Protected addr.toNat) :
    (ShrincsWotsChainStep.next s i a).getMem addr = s.getMem addr :=
  (advance_memory _ i addr ha).trans ((returnNode_memory _ addr ha).trans
    ((chain_hash_memory _ a addr ha).trans (call_memory (ShrincsWotsChainStep.start s i) addr ha)))

theorem chain_memory (hash : Hash) (n i : Nat) (s : MachineState) (addr : Word)
    (ha : Protected addr.toNat) :
    (ShrincsWotsChainLoop.run hash n i s).state.getMem addr = s.getMem addr := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    by_cases hi : i < 15
    · simp only [ShrincsWotsChainLoop.run, dif_pos hi]
      exact (ih (i+1) _).trans (step_memory s ⟨i, hi⟩ _ addr ha)
    · simp only [ShrincsWotsChainLoop.run, dif_neg hi]

theorem endpoint_prefix (s : MachineState) (i : Fin 35) (addr : Word)
    (h : addr.toNat < 16776424+16*i.val) :
    ((ShrincsWotsEndpoint.result i).toState s).getMem addr = s.getMem addr := by
  apply preserves (fun n => n < 16776424+16*i.val) _ _ s addr h
  fin_cases i <;> shrincs_eval

theorem iteration_prefix (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15)
    (addr : Word) (hlo : 16776424 ≤ addr.toNat) (hhi : addr.toNat < 16776424+16*i.val) :
    (ShrincsWotsIteration.next hash s i hd).getMem addr = s.getMem addr := by
  have hp : Protected addr.toNat := ⟨hlo, by have := i.isLt; omega⟩
  exact (endpoint_prefix _ i addr hhi).trans ((chain_memory hash _ _ _ addr hp).trans
    ((branch_memory _ _ addr hp).trans (loaded_memory s i addr hp)))

end ShrincsGolfCandidate.ShrincsWotsEndpointMemory
#print axioms ShrincsGolfCandidate.ShrincsWotsEndpointMemory.iteration_prefix
