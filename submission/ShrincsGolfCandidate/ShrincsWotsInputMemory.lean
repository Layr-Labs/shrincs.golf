import ShrincsGolfCandidate.ShrincsWotsReturnAddress
import ShrincsGolfCandidate.ShrincsForsAuthInputMemory

/-! The WOTS verifier preserves the loaded input buffers. -/
namespace ShrincsGolfCandidate.ShrincsWotsInputMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsAuthInputMemory
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem helper_writes : stackWrites (ShrincsWotsChainHelper.frame.res).st.mem = true := by
  shrincs_eval

theorem helper_input (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsWotsChainHelper.frame.res).toState s).getMem addr = s.getMem addr :=
  preserves_input _ (helper_writes) s addr ha

private theorem call_writes : stackWrites (ShrincsWotsChainCall.callHash.res).st.mem = true := by
  shrincs_eval

theorem call_input (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsWotsChainCall.callHash.res).toState s).getMem addr = s.getMem addr :=
  preserves_input _ (call_writes) s addr ha

private theorem returnNode_writes : stackWrites (ShrincsWotsChainReturn.returnNode.res).st.mem = true := by
  shrincs_eval

theorem returnNode_input (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsWotsChainReturn.returnNode.res).toState s).getMem addr = s.getMem addr :=
  preserves_input _ (returnNode_writes) s addr ha

private theorem advance_writes (i : Fin 15) : stackWrites (ShrincsWotsChainAdvance.result i).st.mem = true := by
  fin_cases i <;> shrincs_eval

theorem advance_input (s : MachineState) (i : Fin 15) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsWotsChainAdvance.result i).toState s).getMem addr = s.getMem addr :=
  preserves_input _ (advance_writes i) s addr ha

private theorem loaded_writes (i : Fin 35) : stackWrites (ShrincsWotsChainLoad.result i).st.mem = true := by
  fin_cases i <;> shrincs_eval

theorem loaded_input (s : MachineState) (i : Fin 35) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsWotsChainLoad.result i).toState s).getMem addr = s.getMem addr :=
  preserves_input _ (loaded_writes i) s addr ha

private theorem branch_writes (i : Fin 16) : stackWrites (ShrincsWotsChainBranch.result i).st.mem = true := by
  fin_cases i <;> shrincs_eval

theorem branch_input (s : MachineState) (i : Fin 16) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsWotsChainBranch.result i).toState s).getMem addr = s.getMem addr :=
  preserves_input _ (branch_writes i) s addr ha

private theorem endpoint_writes (i : Fin 35) : stackWrites (ShrincsWotsEndpoint.result i).st.mem = true := by
  fin_cases i <;> shrincs_eval

theorem endpoint_input (s : MachineState) (i : Fin 35) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsWotsEndpoint.result i).toState s).getMem addr = s.getMem addr :=
  preserves_input _ (endpoint_writes i) s addr ha

private theorem compress_frame_writes : stackWrites (ShrincsWotsCompressHelper.frame.res).st.mem = true := by
  shrincs_eval

theorem compress_frame_input (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsWotsCompressHelper.frame.res).toState s).getMem addr = s.getMem addr :=
  preserves_input _ (compress_frame_writes) s addr ha

private theorem compress_call_writes : stackWrites (ShrincsWotsCompressCall.callHash.res).st.mem = true := by
  shrincs_eval

theorem compress_call_input (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsWotsCompressCall.callHash.res).toState s).getMem addr = s.getMem addr :=
  preserves_input _ (compress_call_writes) s addr ha

private theorem compress_return_writes : stackWrites (ShrincsWotsCompressReturn.returnNode.res).st.mem = true := by
  shrincs_eval

theorem compress_return_input (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsWotsCompressReturn.returnNode.res).toState s).getMem addr = s.getMem addr :=
  preserves_input _ (compress_return_writes) s addr ha

private theorem prepared_writes (i : Fin 5) : stackWrites (ShrincsLayerPrepare.result i).st.mem = true := by
  fin_cases i <;> shrincs_eval

theorem prepared_input (s : MachineState) (i : Fin 5) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsLayerPrepare.result i).toState s).getMem addr = s.getMem addr :=
  preserves_input _ (prepared_writes i) s addr ha

private theorem write_answer (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : addr.toNat < 6000) :
    ((((s.setMem 16775608#64 (a.extractLsb' 0 64)).setMem 16775616#64
      (a.extractLsb' 64 64)).setMem 16775624#64 (a.extractLsb' 128 64)).setMem
      16775632#64 (a.extractLsb' 192 64)).getMem addr = s.getMem addr := by
  have ne (v : Word) (hv : 6000 ≤ v.toNat) : addr ≠ v := by
    intro he
    rw [he] at ha
    omega
  simp only [MachineState.getMem_setMem_ne (ne 16775632#64 (by decide)),
    MachineState.getMem_setMem_ne (ne 16775624#64 (by decide)),
    MachineState.getMem_setMem_ne (ne 16775616#64 (by decide)),
    MachineState.getMem_setMem_ne (ne 16775608#64 (by decide))]

theorem chain_hash_input (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : addr.toNat < 6000) :
    (ShrincsWotsChainReturn.afterHash s a).getMem addr = s.getMem addr :=
  (write_answer _ a addr ha).trans (helper_input s addr ha)

theorem compress_hash_input (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : addr.toNat < 6000) :
    (ShrincsWotsCompressReturn.afterHash s a).getMem addr = s.getMem addr :=
  (write_answer _ a addr ha).trans (compress_frame_input s addr ha)

theorem step_input (s : MachineState) (i : Fin 15) (a : BitVec 256) (addr : Word)
    (ha : addr.toNat < 6000) :
    (ShrincsWotsChainStep.next s i a).getMem addr = s.getMem addr :=
  (advance_input _ i addr ha).trans ((returnNode_input _ addr ha).trans
    ((chain_hash_input _ a addr ha).trans (call_input (ShrincsWotsChainStep.start s i) addr ha)))

theorem chain_input (hash : Hash) (n i : Nat) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000) :
    (ShrincsWotsChainLoop.run hash n i s).state.getMem addr = s.getMem addr := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    by_cases hi : i < 15
    · simp only [ShrincsWotsChainLoop.run, dif_pos hi]
      exact (ih (i+1) _).trans (step_input s ⟨i, hi⟩ _ addr ha)
    · simp only [ShrincsWotsChainLoop.run, dif_neg hi]

theorem iteration_input (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15)
    (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsWotsIteration.next hash s i hd).getMem addr = s.getMem addr :=
  (endpoint_input _ i addr ha).trans ((chain_input hash _ _ _ addr ha).trans
    ((branch_input _ _ addr ha).trans (loaded_input s i addr ha)))

theorem outer_input (hash : Hash) (n i : Nat) (s : MachineState)
    (hs : ShrincsWotsOuterInvariant.Invariant i s) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsWotsOuterLoop.run hash n i s hs).state.getMem addr = s.getMem addr := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    by_cases hi : i < 35
    · simp only [ShrincsWotsOuterLoop.run, dif_pos hi]
      exact (ih (i+1) _ (ShrincsWotsOuterInvariant.next_invariant hash s ⟨i, hi⟩ hs)).trans
        (iteration_input hash s ⟨i, hi⟩ (hs.digits ⟨i, hi⟩) addr ha)
    · simp only [ShrincsWotsOuterLoop.run, dif_neg hi]

theorem compressed_input (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : addr.toNat < 6000) :
    (ShrincsWotsCompressExecution.returned s a).getMem addr = s.getMem addr :=
  (compress_return_input _ addr ha).trans
    ((compress_hash_input _ a addr ha).trans (compress_call_input s addr ha))

theorem layer_compressed_input (hash : Hash) (s : MachineState) (i : Fin 5)
    (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsLayerExecution.compressed hash s i).getMem addr = s.getMem addr := by
  rw [ShrincsLayerExecution.compressed, compressed_input _ _ addr ha,
    ShrincsLayerChains.trace, outer_input _ _ _ _ _ addr ha]
  exact prepared_input s i addr ha

end ShrincsGolfCandidate.ShrincsWotsInputMemory
#print axioms ShrincsGolfCandidate.ShrincsWotsInputMemory.layer_compressed_input
