import ShrincsGolfCandidate.ShrincsSignWotsRootCompressionQuery
import ShrincsGolfCandidate.ShrincsSignXmssRecovery
import ShrincsGolfCandidate.ShrincsSignatureMemory

/-! Compressing the signing recovery endpoints produces the WOTS public key of the signature in memory. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsCompressionReference
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsBoundedAddress (address)
set_option backward.isDefEq.respectTransparency false

def Endpoints (hash : Hash) (s : MachineState) (j : Fin 5)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (message : ShrincsSha2.Node) : Prop :=
  ∀ i : Fin 35, ShrincsBytes.unpack (ShrincsWotsRecoveredEndpoints.node s i) =
    (SLHDSA.wotsPkFromSigTops (ShrincsWotsSecurity.rawPrimitives hash) (ShrincsSignatureMemory.xmss s j).wots
      message ShrincsMachine.publicSeed (address layer tree 0 leaf 0 0)).get i

theorem compressed_leaf (hash : Hash) (s : MachineState) (j : Fin 5)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (message : ShrincsSha2.Node)
    (hl : s.getReg .x18 = layer.setWidth 64) (ht : s.getReg .x8 = tree.setWidth 64)
    (hk : s.getReg .x9 = leaf.setWidth 64) (hend : Endpoints hash s j layer tree leaf message) :
    ShrincsBytes.unpack ((ShrincsSignXmssRecovery.answer hash s).extractLsb' 0 128) =
      SLHDSA.wotsPkFromSig (ShrincsWotsSecurity.rawPrimitives hash) (ShrincsSignatureMemory.xmss s j).wots
        message ShrincsMachine.publicSeed (address layer tree 0 leaf 0 0) := by
  let tops := SLHDSA.wotsPkFromSigTops (ShrincsWotsSecurity.rawPrimitives hash) (ShrincsSignatureMemory.xmss s j).wots
    message ShrincsMachine.publicSeed (address layer tree 0 leaf 0 0)
  have hv : Vector.ofFn (fun i : Fin 35 => tops.get i) = tops := Vector.ofFn_getElem
  have hn : List.ofFn (fun i : Fin 35 => ShrincsBytes.unpack (ShrincsWotsRecoveredEndpoints.node s i)) =
      tops.toList := (congrArg List.ofFn (funext hend)).trans (Vector.toList_ofFn.symm.trans (congrArg Vector.toList hv))
  have ha : SLHDSA.wotsPkAdrs (address layer tree 0 leaf 0 0) = address layer tree 1 leaf 0 0 := by
    simp [SLHDSA.wotsPkAdrs, SLHDSA.Adrs.setTypeAndClear, SLHDSA.Adrs.setKeyPairAddress,
      SLHDSA.Adrs.getKeyPairAddress, address, SLHDSA.AddrType.toCode]
  rw [SLHDSA.wotsPkFromSig_eq_tl, ha]
  exact (ShrincsSignWotsRootCompressionQuery.value hash s layer tree leaf hl ht hk).trans
    (congrArg ((ShrincsWotsSecurity.rawPrimitives hash).Tl ShrincsMachine.publicSeed (address layer tree 1 leaf 0 0)) hn)

end ShrincsGolfCandidate.ShrincsSignWotsCompressionReference
#print axioms ShrincsGolfCandidate.ShrincsSignWotsCompressionReference.compressed_leaf
