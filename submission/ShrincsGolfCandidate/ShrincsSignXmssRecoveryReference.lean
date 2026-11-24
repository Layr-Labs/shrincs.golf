import ShrincsGolfCandidate.ShrincsSignWotsCompressionReference
import ShrincsGolfCandidate.ShrincsSignXmssRecoveryValue
import ShrincsGolfCandidate.ShrincsSignForsCompressionMessage
import ShrincsGolfCandidate.ShrincsSignLayerNext

/-! Each signing layer passes the reference XMSS root recovered from its wire signature to the next layer. -/
namespace ShrincsGolfCandidate.ShrincsSignXmssRecoveryReference
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsBoundedAddress (address)
open ShrincsSignWotsCompressionReference (Endpoints)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

theorem reference_root (hash : Hash) (s : MachineState) (j : Fin 5)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (message : ShrincsSha2.Node)
    (hb : s.getReg .x21 = BitVec.ofNat 64 (2480+704*j.val))
    (hl : s.getReg .x18 = layer.setWidth 64) (ht : s.getReg .x8 = tree.setWidth 64)
    (hk : s.getReg .x9 = leaf.setWidth 64) (hend : Endpoints hash s j layer tree leaf message) :
    ShrincsBytes.unpack (ShrincsForsAuthStep.currentNode (ShrincsSignXmssRecovery.result hash s)) =
      SLHDSA.xmssPkFromSig (ShrincsWotsSecurity.rawPrimitives hash) leaf.toNat
        ⟨(ShrincsSignatureMemory.xmss s j).wots, (ShrincsSignatureMemory.xmss s j).auth⟩
        message ShrincsMachine.publicSeed (address layer tree 0 0 0 0) := by
  have ha : SLHDSA.wotsLeafAdrs (address layer tree 0 0 0 0) leaf.toNat = address layer tree 0 leaf 0 0 := by
    simp [SLHDSA.wotsLeafAdrs, SLHDSA.Adrs.setTypeAndClear, SLHDSA.Adrs.setKeyPairAddress,
      SLHDSA.AddrType.toCode, address]
  rw [ShrincsSignXmssRecoveryValue.returned_root hash s j layer tree leaf hb hl ht hk,
    ShrincsSignWotsCompressionReference.compressed_leaf hash s j layer tree leaf message hl ht hk hend,
    SLHDSA.xmssPkFromSig_eq_climb, ha]

theorem next_message (hash : Hash) (s : MachineState) (j : Fin 5)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (message : ShrincsSha2.Node)
    (hb : s.getReg .x21 = BitVec.ofNat 64 (2480+704*j.val))
    (hl : s.getReg .x18 = layer.setWidth 64) (ht : s.getReg .x8 = tree.setWidth 64)
    (hk : s.getReg .x9 = leaf.setWidth 64) (hend : Endpoints hash s j layer tree leaf message) :
    ShrincsBytes.unpack (ShrincsSignForsCompressionMessage.message
      (ShrincsSignLayerNext.result (ShrincsSignXmssRecovery.result hash s))) =
      SLHDSA.xmssPkFromSig (ShrincsFullOracle.FixedAnswer.publicPrimitives ShrincsSha2.primitives.core (ShrincsRawOracle.answers hash))
        leaf.toNat (ShrincsSignatureMemory.xmss s j)
        message ShrincsMachine.publicSeed (address layer tree 0 0 0 0) := by
  have h := reference_root hash s j layer tree leaf message hb hl ht hk hend
  have hc := ShrincsFullOracle.FixedAnswer.recover_originalXmss ShrincsSha2.primitives.core (ShrincsRawOracle.answers hash)
    leaf.toNat ⟨(ShrincsSignatureMemory.xmss s j).wots, (ShrincsSignatureMemory.xmss s j).auth⟩
    message ShrincsMachine.publicSeed (address layer tree 0 0 0 0)
  have hm (u : MachineState) : ShrincsSignForsCompressionMessage.message (ShrincsSignLayerNext.result u) =
      ShrincsForsAuthStep.currentNode u := rfl
  rw [hm]
  exact h.trans hc.symm

end ShrincsGolfCandidate.ShrincsSignXmssRecoveryReference
#print axioms ShrincsGolfCandidate.ShrincsSignXmssRecoveryReference.next_message
