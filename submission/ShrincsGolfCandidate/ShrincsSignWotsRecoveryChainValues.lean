import ShrincsGolfCandidate.ShrincsSignWotsChainNodes
import ShrincsGolfCandidate.ShrincsSignWotsRecoveryStepQuery
import ShrincsGolfCandidate.ShrincsSignWotsRecoveryPreserved
/-! The recovery loop applies F from the decoded digit through the end of its WOTS chain. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsRecoveryChainValues
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignWotsPublicContext (current)
open ShrincsSignWotsPublicValue (outputBits)
open ShrincsSignWotsChainNodes (AddressRegs)
open ShrincsSignWotsRecoveryChainStep (afterHash next advance)
open ShrincsSignWotsRecoveryChainLoop (run nextState)
open ShrincsBoundedAddress (address)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem returned (s : MachineState) (a : BitVec 256) : outputBits (afterHash s a) = a.extractLsb' 0 128 := by
  let t := writeHash (ShrincsSignWotsRecoveryChainHash.frame.res.toState s) a
  have same (u : MachineState) :
      (ShrincsSignWotsRecoveryChainHash.returnFrame.res.toState u).getReg .x11 =
        (ShrincsSignForsSecret.returnFrame.res.toState u).getReg .x11 ∧
      (ShrincsSignWotsRecoveryChainHash.returnFrame.res.toState u).getReg .x10 =
        (ShrincsSignForsSecret.returnFrame.res.toState u).getReg .x10 := ⟨rfl,rfl⟩
  exact (congrArg₂ BitVec.append (same t).1 (same t).2).trans
    (ShrincsSignForsSelectedValues.returned_node (ShrincsSignWotsRecoveryChainHash.frame.res.toState s) a rfl)

theorem advance_value (s : MachineState) (hsp : s.getReg .x2 = 16776128#64) :
    current (advance.res.toState s) = outputBits s := by
  have low : (advance.res.toState s).getMem (s.getReg .x2+968) = s.getReg .x10 := by
    have hr : readMem {} ⟨some (.reg .x2),968⟩ advance.res.st.mem = some (.reg .x10, []) := rfl
    exact Result.toState_getMem_of_read _ s hr (by simp [Oblig.all])
  have high : (advance.res.toState s).getMem (s.getReg .x2+976) = s.getReg .x11 := by
    have hr : readMem {} ⟨some (.reg .x2),976⟩ advance.res.st.mem = some (.reg .x11, []) := rfl
    exact Result.toState_getMem_of_read _ s hr (by simp [Oblig.all])
  rw [hsp] at low high
  exact congrArg₂ BitVec.append high low

theorem next_bits (s : MachineState) (a : BitVec 256) : current (next s a) = a.extractLsb' 0 128 :=
  (advance_value (afterHash s a) (ShrincsSignWotsRecoveryChainHash.returned_stack s a)).trans (returned s a)

theorem output_current (s : MachineState) (a : BitVec 256) : outputBits (next s a) = current (next s a) := by
  have adv (t : MachineState) : outputBits (advance.res.toState t) = outputBits t := rfl
  exact (adv (afterHash s a)).trans ((returned s a).trans (next_bits s a).symm)

theorem step (hash : Hash) (s : MachineState) (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (chain : BitVec 6) (k : Fin 15) (h : AddressRegs layer tree leaf chain s)
    (hc : s.getReg .x25 = BitVec.ofNat 64 k.val) :
    ShrincsBytes.unpack (current (nextState hash s)) = SLHDSA.chain (ShrincsWotsSecurity.rawPrimitives hash)
      ShrincsMachine.publicSeed (address layer tree 0 leaf chain 0) (ShrincsBytes.unpack (current s)) k.val 1 := by
  let t := ShrincsSignWotsRecoveryStepQuery.view s
  have he : current (nextState hash s) = current (ShrincsSignWotsChainLoop.nextState hash t) := by
    apply (next_bits s _).trans
    apply Eq.trans _ (ShrincsSignWotsPublicValue.next_bits t _).symm
    exact congrArg (fun q => (hash q).extractLsb' 0 128) (ShrincsSignWotsRecoveryStepQuery.same s)
  have wide : BitVec.ofNat 64 k.val = (BitVec.ofNat 17 k.val).setWidth 64 := by fin_cases k <;> rfl
  have hstep := ShrincsSignWotsPublicValue.step hash t layer tree leaf chain (BitVec.ofNat 17 k.val)
    h.layerReg h.treeReg h.leafReg h.chainReg (hc.trans wide)
  have hm : k.val % 131072 = k.val := Nat.mod_eq_of_lt (by have := k.isLt; omega)
  have ha : (address layer tree 0 leaf chain 0).setHashAddress k.val = address layer tree 0 leaf chain (BitVec.ofNat 17 k.val) := by
    simp [address,SLHDSA.Adrs.setHashAddress,BitVec.toNat_ofNat,hm]
  rw [he,SLHDSA.chain_succ,SLHDSA.chain_zero,Nat.add_zero,ha]
  exact hstep

theorem next_regs (hash : Hash) (s : MachineState) (layer : BitVec 3) (tree : BitVec 36)
    (leaf : BitVec 9) (chain : BitVec 6) (h : AddressRegs layer tree leaf chain s) :
    AddressRegs layer tree leaf chain (nextState hash s) :=
  ⟨(ShrincsSignWotsRecoveryPreserved.step s _ 2).trans h.layerReg,
   (ShrincsSignWotsRecoveryPreserved.step s _ 0).trans h.treeReg,
   (ShrincsSignWotsRecoveryPreserved.step s _ 1).trans h.leafReg,
   (ShrincsSignWotsRecoveryPreserved.step s _ 3).trans h.chainReg⟩

theorem loop (hash : Hash) (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (chain : BitVec 6)
    (n k : Nat) (hb : k+n ≤ 15) (s : MachineState) (h : AddressRegs layer tree leaf chain s)
    (hc : s.getReg .x25 = BitVec.ofNat 64 k) :
    ShrincsBytes.unpack (current (run hash n s)) = SLHDSA.chain (ShrincsWotsSecurity.rawPrimitives hash)
      ShrincsMachine.publicSeed (address layer tree 0 leaf chain 0) (ShrincsBytes.unpack (current s)) k n := by
  induction n generalizing k s with
  | zero => rfl
  | succ n ih =>
    have hk : k < 15 := by omega
    rw [run, ih (k+1) (by omega) _ (next_regs hash s _ _ _ _ h)
      (ShrincsSignWotsRecoveryChainStep.next_counter s _ ⟨k,hk⟩ hc), step hash s _ _ _ _ ⟨k,hk⟩ h hc]
    simpa only [Nat.add_comm] using SLHDSA.chain_compose (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed
      (address layer tree 0 leaf chain 0) (ShrincsBytes.unpack (current s)) k 1 n

theorem run_output (hash : Hash) (n : Nat) (s : MachineState) (h : outputBits s = current s) :
    outputBits (run hash n s) = current (run hash n s) := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih => exact ih _ (output_current s _)
end ShrincsGolfCandidate.ShrincsSignWotsRecoveryChainValues
#print axioms ShrincsGolfCandidate.ShrincsSignWotsRecoveryChainValues.loop
