import ShrincsGolfCandidate.ShrincsSignWotsStoreValues
import ShrincsGolfCandidate.ShrincsSignWotsInputMemory
import ShrincsGolfCandidate.ShrincsSignWotsLoopPreserved
/-! A compiled WOTS iteration writes its corresponding reference signature node. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsSignatureElement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsBoundedAddress (address)
open ShrincsSignChainResult (seed)
open ShrincsSignWotsIteration (result)
open ShrincsForsAuthRoot (inputNode)
set_option maxRecDepth 65536
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

structure Context (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (msg sk : ShrincsSha2.Node) (base : Nat) (s : MachineState) : Prop where
  layerReg : s.getReg .x18 = layer.setWidth 64
  treeReg : s.getReg .x8 = tree.setWidth 64
  leafReg : s.getReg .x9 = leaf.setWidth 64
  kind : s.getReg .x22 = 5
  pointer : s.getReg .x21 = BitVec.ofNat 64 base
  secret : seed s = sk
  digits : ∀ j : Fin 35, (s.getByte (BitVec.ofNat 64 (16776424+j.val))).toNat =
    SLHDSA.chainStepsCore ShrincsSha2.primitives.core msg j.val

def signature (hash : Hash) (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (msg sk : ShrincsSha2.Node) :=
  SLHDSA.wotsSign (ShrincsWotsSecurity.rawPrimitives hash) msg sk ShrincsMachine.publicSeed (address layer tree 0 leaf 0 0)

private theorem addresses (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (i : Fin 35) :
    let idx := BitVec.ofNat 6 i.val
    SLHDSA.wotsChainAdrs (address layer tree 0 leaf 0 0) i.val = address layer tree 0 leaf idx 0 ∧
    SLHDSA.wotsSkAdrs (address layer tree 0 leaf 0 0) i.val = address layer tree 5 leaf idx 0 := by
  have hi : i.val < 64 := by have := i.isLt; omega
  simp [SLHDSA.wotsChainAdrs,SLHDSA.wotsSkAdrs,SLHDSA.Adrs.setTypeAndClear,SLHDSA.Adrs.setKeyPairAddress,
    SLHDSA.Adrs.getKeyPairAddress,SLHDSA.Adrs.setChainAddress,address,SLHDSA.AddrType.toCode,BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]

theorem element (hash : Hash) (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (msg sk : ShrincsSha2.Node)
    (base : Nat) (s : MachineState) (i : Fin 35) (hs : ShrincsSignWotsInvariant.Invariant i.val s)
    (hc : Context layer tree leaf msg sk base s) :
    ShrincsBytes.unpack (inputNode (result hash s i (hs.digits i)) base i.val) =
      (signature hash layer tree leaf msg sk)[i.val]'i.isLt := by
  let idx := BitVec.ofNat 6 i.val
  have hidx : BitVec.ofNat 64 i.val = idx.setWidth 64 := by fin_cases i <;> rfl
  have regs : ShrincsSignWotsChainNodes.AddressRegs layer tree leaf idx s := ⟨hc.layerReg,hc.treeReg,hc.leafReg,hs.counter.trans hidx⟩
  have h := ShrincsSignWotsElementValue.element hash s i (hs.digits i) layer tree leaf idx regs hc.kind hs.counter hs.base
  rw [hc.secret] at h
  have hd : (ShrincsSignWotsSigningChain.digit s i (hs.digits i)).val = SLHDSA.chainStepsCore ShrincsSha2.primitives.core msg i.val := hc.digits i
  rw [hd] at h
  have hw := ShrincsSignWotsStoreValues.written hash s i (hs.digits i) hs base hc.pointer
  rw [hw,signature,SLHDSA.wotsSign_eq_ofFn,Vector.getElem_ofFn,(addresses layer tree leaf i).1,(addresses layer tree leaf i).2]
  exact h

theorem next (hash : Hash) (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (msg sk : ShrincsSha2.Node)
    (base : Nat) (hlo : 224 ≤ base) (hhi : base+560 ≤ 6000) (s : MachineState) (i : Fin 35)
    (hs : ShrincsSignWotsInvariant.Invariant i.val s) (hc : Context layer tree leaf msg sk base s) :
    Context layer tree leaf msg sk base (result hash s i (hs.digits i)) := by
  have reg (r : Fin 9) := ShrincsSignWotsLoopPreserved.signing_iteration hash s i (hs.digits i) hs r
  refine ⟨(reg 2).trans hc.layerReg,(reg 0).trans hc.treeReg,(reg 1).trans hc.leafReg,(reg 4).trans hc.kind,
    (reg 3).trans hc.pointer,?_,?_⟩
  · refine Eq.trans ?_ hc.secret
    unfold seed
    rw [ShrincsSignWotsInputMemory.iteration hash s i (hs.digits i) hs base hc.pointer hhi 136#64 (by decide)
      (Or.inl (by change 136 < _; omega)), ShrincsSignWotsInputMemory.iteration hash s i (hs.digits i) hs base hc.pointer hhi 128#64
      (by decide) (Or.inl (by change 128 < _; omega))]
  · intro j
    rw [ShrincsSignWotsInvariant.bytes hash s i (hs.digits i) hs j]
    exact hc.digits j
end ShrincsGolfCandidate.ShrincsSignWotsSignatureElement
#print axioms ShrincsGolfCandidate.ShrincsSignWotsSignatureElement.element
