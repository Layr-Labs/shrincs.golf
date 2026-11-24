import ShrincsGolfCandidate.ShrincsSignWotsInputMemory
import ShrincsGolfCandidate.ShrincsSignAuthInputMemory
import ShrincsGolfCandidate.ShrincsSignLayerTermination
/-! WOTS and XMSS recovery preserve the already-written wire signature and the signing input. -/
namespace ShrincsGolfCandidate.ShrincsSignLayerRecoveryInput
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsAuthInputMemory (preserves_input)
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem chain_hash (s : MachineState) (a : BitVec 256) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsSignWotsRecoveryChainHash.returned s a).getMem addr = s.getMem addr :=
  (preserves_input ShrincsSignWotsRecoveryChainHash.returnFrame.res (by shrincs_eval) _ addr ha).trans
    ((ShrincsSignForsStoreMemory.hash_saved _ a addr ha rfl).trans (preserves_input ShrincsSignWotsRecoveryChainHash.frame.res (by shrincs_eval) s addr ha))

theorem advance (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) (hsp : s.getReg .x2 = 16776128) :
    (ShrincsSignWotsRecoveryChainStep.advance.res.toState s).getMem addr = s.getMem addr :=
  ShrincsSignWotsInputMemory.advance s addr ha hsp

theorem chain (hash : Hash) (n : Nat) (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsSignWotsRecoveryChainLoop.run hash n s).getMem addr = s.getMem addr := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact (ih _).trans ((advance _ addr ha (ShrincsSignWotsRecoveryChainHash.returned_stack s _)).trans (chain_hash s _ addr ha))

theorem body (hash : Hash) (s : MachineState) (d : Fin 16) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsSignWotsRecoveryChainBody.result hash s d).getMem addr = s.getMem addr := by
  unfold ShrincsSignWotsRecoveryChainBody.result
  split
  · exact ShrincsSignWotsRecoveryMemory.branch s d addr
  · exact (chain hash (15-d.val) _ addr ha).trans (ShrincsSignWotsRecoveryMemory.branch s d addr)

theorem iteration (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsSignWotsRecoveryIteration.result hash s i hd).getMem addr = s.getMem addr := by
  have store (t : MachineState) : ((ShrincsSignWotsRecoveryStore.result i).toState t).getMem addr = t.getMem addr := by
    apply preserves_input _ _ t addr ha
    fin_cases i <;> shrincs_eval
  have load : ((ShrincsSignWotsRecoveryLoad.result i).toState s).getMem addr = s.getMem addr := by
    apply preserves_input _ _ s addr ha
    fin_cases i <;> shrincs_eval
  exact (store _).trans ((body hash _ _ addr ha).trans load)

theorem loop (hash : Hash) (n i : Nat) (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsSignWotsRecoveryLoop.run hash n i s).state.getMem addr = s.getMem addr := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    rw [ShrincsSignWotsRecoveryLoop.run]
    split
    · rename_i hi
      dsimp only
      split
      · rename_i hd
        exact (ih (i+1) _).trans (iteration hash s ⟨i,hi⟩ hd addr ha)
      · rfl
    · rfl

theorem called (hash : Hash) (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsSignXmssRecovery.called hash s).getMem addr = s.getMem addr :=
  (preserves_input ShrincsSignWotsRootCompression.returnFrame.res (by shrincs_eval) _ addr ha).trans
    ((ShrincsSignForsStoreMemory.hash_saved _ _ addr ha rfl).trans
      (preserves_input ShrincsSignWotsRootCompression.frame.res (by shrincs_eval) s addr ha))

theorem xmss (hash : Hash) (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsSignXmssRecovery.result hash s).getMem addr = s.getMem addr :=
  (ShrincsSignAuthHighMemory.epilogue (ShrincsSignXmssRecovery.trace hash s).state addr).trans
    ((ShrincsSignAuthInputMemory.walk_input hash 9 (ShrincsSignXmssAuthSetup.setup.res.toState (ShrincsSignXmssRecovery.called hash s)) addr ha).trans
      ((preserves_input ShrincsSignXmssAuthSetup.setup.res (by shrincs_eval) (ShrincsSignXmssRecovery.called hash s) addr ha).trans (called hash s addr ha)))

theorem prepared (l : Fin 4) (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsSignLayerRecovery.prepared l s).getMem addr = s.getMem addr := by
  have hb : (ShrincsSignLayerRecovery.branched l s).getMem addr = s.getMem addr := by fin_cases l <;> rfl
  exact (preserves_input ShrincsSignWotsRecoveryDecode.prepare.res (by shrincs_eval) _ addr ha).trans hb

theorem memory (hash : Hash) (l : Fin 4) (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsSignLayerRecovery.result hash l s).getMem addr = s.getMem addr :=
  (preserves_input ShrincsSignLayerControl.advance.res (by shrincs_eval)
    (ShrincsSignXmssRecovery.result hash (ShrincsSignLayerRecovery.wots hash l s).state) addr ha).trans
    ((xmss hash (ShrincsSignLayerRecovery.wots hash l s).state addr ha).trans
      ((loop hash 35 0 (ShrincsSignLayerRecovery.prepared l s) addr ha).trans (prepared l s addr ha)))

theorem terminal (s : MachineState) (addr : Word) :
    (ShrincsSignLayerTermination.terminal s).getMem addr = s.getMem addr := rfl
end ShrincsGolfCandidate.ShrincsSignLayerRecoveryInput
#print axioms ShrincsGolfCandidate.ShrincsSignLayerRecoveryInput.memory
