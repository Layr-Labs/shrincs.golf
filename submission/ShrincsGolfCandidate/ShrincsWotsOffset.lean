import ShrincsGolfCandidate.ShrincsLayerExecution

/-! Preservation of the saved signature offset through WOTS recovery. -/
namespace ShrincsGolfCandidate.ShrincsWotsOffset
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem of_read (res : Result) (s : MachineState)
    (h : readMem {} ⟨none, 16776296⟩ res.st.mem = some (.ld (.c 16776296), [])) :
    (res.toState s).getMem 16776296#64 = s.getMem 16776296#64 :=
  Result.toState_getMem_of_read res s h (by simp [Oblig.all])

theorem helper_saved (s : MachineState) :
    (ShrincsWotsChainHelper.frame.res.toState s).getMem 16776296#64 = s.getMem 16776296#64 := by
  apply of_read
  rfl

theorem call_saved (s : MachineState) :
    (ShrincsWotsChainCall.callHash.res.toState s).getMem 16776296#64 = s.getMem 16776296#64 := by
  apply of_read
  rfl

theorem returnNode_saved (s : MachineState) :
    (ShrincsWotsChainReturn.returnNode.res.toState s).getMem 16776296#64 = s.getMem 16776296#64 := by
  apply of_read
  rfl

theorem advance_saved (s : MachineState) (i : Fin 15) :
    ((ShrincsWotsChainAdvance.result i).toState s).getMem 16776296#64 = s.getMem 16776296#64 := by
  apply of_read
  fin_cases i <;> rfl

theorem loaded_saved (s : MachineState) (i : Fin 35) :
    ((ShrincsWotsChainLoad.result i).toState s).getMem 16776296#64 = s.getMem 16776296#64 := by
  apply of_read
  fin_cases i <;> rfl

theorem branch_saved (s : MachineState) (i : Fin 16) :
    ((ShrincsWotsChainBranch.result i).toState s).getMem 16776296#64 = s.getMem 16776296#64 := by
  apply of_read
  fin_cases i <;> rfl

theorem endpoint_saved (s : MachineState) (i : Fin 35) :
    ((ShrincsWotsEndpoint.result i).toState s).getMem 16776296#64 = s.getMem 16776296#64 := by
  apply of_read
  fin_cases i <;> rfl

theorem compress_frame_saved (s : MachineState) :
    (ShrincsWotsCompressHelper.frame.res.toState s).getMem 16776296#64 = s.getMem 16776296#64 := by
  apply of_read
  rfl

theorem compress_call_saved (s : MachineState) :
    (ShrincsWotsCompressCall.callHash.res.toState s).getMem 16776296#64 = s.getMem 16776296#64 := by
  apply of_read
  rfl

theorem compress_return_saved (s : MachineState) :
    (ShrincsWotsCompressReturn.returnNode.res.toState s).getMem 16776296#64 = s.getMem 16776296#64 := by
  apply of_read
  rfl

theorem chain_hash_saved (s : MachineState) (a : BitVec 256) :
    (ShrincsWotsChainReturn.afterHash s a).getMem 16776296#64 = s.getMem 16776296#64 := by
  have h := helper_saved s
  change ((((ShrincsWotsChainHelper.frame.res.toState s).setMem 16775608#64
    (a.extractLsb' 0 64)).setMem 16775616#64 (a.extractLsb' 64 64)).setMem
    16775624#64 (a.extractLsb' 128 64) |>.setMem
    16775632#64 (a.extractLsb' 192 64)).getMem 16776296#64 = _
  simpa (disch := decide) only [MachineState.getMem_setMem_ne] using h

theorem compress_hash_saved (s : MachineState) (a : BitVec 256) :
    (ShrincsWotsCompressReturn.afterHash s a).getMem 16776296#64 = s.getMem 16776296#64 := by
  have h := compress_frame_saved s
  change ((((ShrincsWotsCompressHelper.frame.res.toState s).setMem 16775608#64
    (a.extractLsb' 0 64)).setMem 16775616#64 (a.extractLsb' 64 64)).setMem
    16775624#64 (a.extractLsb' 128 64) |>.setMem
    16775632#64 (a.extractLsb' 192 64)).getMem 16776296#64 = _
  simpa (disch := decide) only [MachineState.getMem_setMem_ne] using h

theorem step_saved (s : MachineState) (i : Fin 15) (a : BitVec 256) :
    (ShrincsWotsChainStep.next s i a).getMem 16776296#64 = s.getMem 16776296#64 :=
  (advance_saved _ i).trans ((returnNode_saved _).trans
    ((chain_hash_saved _ a).trans (call_saved (ShrincsWotsChainStep.start s i))))

theorem chain_saved (hash : Hash) (n i : Nat) (s : MachineState) :
    (ShrincsWotsChainLoop.run hash n i s).state.getMem 16776296#64 = s.getMem 16776296#64 := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    by_cases hi : i < 15
    · simp only [ShrincsWotsChainLoop.run, dif_pos hi]
      exact (ih (i+1) _).trans (step_saved s ⟨i, hi⟩ _)
    · simp only [ShrincsWotsChainLoop.run, dif_neg hi]

theorem iteration_saved (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) :
    (ShrincsWotsIteration.next hash s i hd).getMem 16776296#64 = s.getMem 16776296#64 :=
  (endpoint_saved _ i).trans ((chain_saved hash _ _ _).trans
    ((branch_saved _ _).trans (loaded_saved s i)))

theorem outer_saved (hash : Hash) (n i : Nat) (s : MachineState)
    (hs : ShrincsWotsOuterInvariant.Invariant i s) :
    (ShrincsWotsOuterLoop.run hash n i s hs).state.getMem 16776296#64 = s.getMem 16776296#64 := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    by_cases hi : i < 35
    · simp only [ShrincsWotsOuterLoop.run, dif_pos hi]
      exact (ih (i+1) _ (ShrincsWotsOuterInvariant.next_invariant hash s ⟨i, hi⟩ hs)).trans
        (iteration_saved hash s ⟨i, hi⟩ (hs.digits ⟨i, hi⟩))
    · simp only [ShrincsWotsOuterLoop.run, dif_neg hi]

theorem compressed_saved (s : MachineState) (a : BitVec 256) :
    (ShrincsWotsCompressExecution.returned s a).getMem 16776296#64 = s.getMem 16776296#64 :=
  (compress_return_saved _).trans ((compress_hash_saved _ a).trans (compress_call_saved s))

theorem layer_compressed_offset (hash : Hash) (s : MachineState) (i : Fin 5) :
    (ShrincsLayerExecution.compressed hash s i).getMem 16776296#64 =
      BitVec.ofNat 64 (2256+704*i.val) := by
  rw [ShrincsLayerExecution.compressed, compressed_saved, ShrincsLayerChains.trace, outer_saved]
  exact (ShrincsLayerPrepare.parameters s i).2.2.2

end ShrincsGolfCandidate.ShrincsWotsOffset
#print axioms ShrincsGolfCandidate.ShrincsWotsOffset.layer_compressed_offset
