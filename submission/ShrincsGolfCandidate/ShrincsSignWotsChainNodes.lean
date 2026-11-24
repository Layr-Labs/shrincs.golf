import ShrincsGolfCandidate.ShrincsSignWotsPublicValue
import ShrincsGolfCandidate.ShrincsSignWotsPreserved
/-! The signing chain iterates the addressed reference F exactly once per selected step. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsChainNodes
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsSignWotsPublicContext (current)
open ShrincsSignWotsPublicValue (outputBits)
open ShrincsSignWotsChainLoop (run nextState)
open ShrincsBoundedAddress (address)
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

structure AddressRegs (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (chain : BitVec 6) (s : MachineState) : Prop where
  layerReg : s.getReg .x18 = layer.setWidth 64
  treeReg : s.getReg .x8 = tree.setWidth 64
  leafReg : s.getReg .x9 = leaf.setWidth 64
  chainReg : s.getReg .x19 = chain.setWidth 64

theorem next_regs (hash : Hash) (s : MachineState) (layer : BitVec 3) (tree : BitVec 36)
    (leaf : BitVec 9) (chain : BitVec 6) (h : AddressRegs layer tree leaf chain s) :
    AddressRegs layer tree leaf chain (nextState hash s) :=
  ⟨(ShrincsSignWotsPreserved.step_register s _ 2).trans h.layerReg,
   (ShrincsSignWotsPreserved.step_register s _ 0).trans h.treeReg,
   (ShrincsSignWotsPreserved.step_register s _ 1).trans h.leafReg,
   (ShrincsSignWotsPreserved.step_register s _ 3).trans h.chainReg⟩

theorem loop (hash : Hash) (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (chain : BitVec 6)
    (start : ShrincsSha2.Node) (n k : Nat) (hb : k+n ≤ 15) (s : MachineState)
    (hr : AddressRegs layer tree leaf chain s) (hc : s.getReg .x25 = BitVec.ofNat 64 k)
    (hv : ShrincsBytes.unpack (current s) = SLHDSA.chain (ShrincsWotsSecurity.rawPrimitives hash)
      ShrincsMachine.publicSeed (address layer tree 0 leaf chain 0) start 0 k) :
    ShrincsBytes.unpack (current (run hash n s)) = SLHDSA.chain (ShrincsWotsSecurity.rawPrimitives hash)
      ShrincsMachine.publicSeed (address layer tree 0 leaf chain 0) start 0 (k+n) := by
  induction n generalizing k s with
  | zero => exact hv
  | succ n ih =>
    have hk : k < 15 := by omega
    let step := BitVec.ofNat 17 k
    have hstep : step.toNat = k := Nat.mod_eq_of_lt (by omega)
    have wide : step.setWidth 64 = BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth_of_le (by decide : 17 ≤ 64),hstep,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have addr : (address layer tree 0 leaf chain 0).setHashAddress k = address layer tree 0 leaf chain step := by
      simp only [address, SLHDSA.Adrs.setHashAddress, hstep]
    have next := ShrincsSignWotsPublicValue.step hash s layer tree leaf chain step hr.layerReg hr.treeReg hr.leafReg hr.chainReg (hc.trans wide.symm)
    have nv : ShrincsBytes.unpack (current (nextState hash s)) = SLHDSA.chain (ShrincsWotsSecurity.rawPrimitives hash)
        ShrincsMachine.publicSeed (address layer tree 0 leaf chain 0) start 0 (k+1) := by
      rw [SLHDSA.chain_succ, Nat.zero_add, addr, ← hv]
      exact next
    have h := ih (k+1) (by omega) (nextState hash s) (next_regs hash s layer tree leaf chain hr)
      (ShrincsSignWotsChainStep.next_counter s _ ⟨k,hk⟩ hc) nv
    simpa only [run, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

theorem output_after_loop (hash : Hash) (n : Nat) (s : MachineState) (h : outputBits s = current s) :
    outputBits (run hash n s) = current (run hash n s) := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih => exact ih _ (ShrincsSignWotsPublicValue.output_current s _)
end ShrincsGolfCandidate.ShrincsSignWotsChainNodes
#print axioms ShrincsGolfCandidate.ShrincsSignWotsChainNodes.loop
