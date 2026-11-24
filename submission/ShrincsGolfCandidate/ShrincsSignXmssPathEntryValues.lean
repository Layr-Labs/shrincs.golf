import ShrincsGolfCandidate.ShrincsSignXmssSiblingPathValues
import ShrincsGolfCandidate.ShrincsSignLayerControl
import ShrincsGolfCandidate.ShrincsSignForsRootCompression
import ShrincsGolfCandidate.ShrincsHypertreePosition
/-! Each actual layer-entry frame supplies the first authentication subtree call. -/
namespace ShrincsGolfCandidate.ShrincsSignXmssPathEntryValues
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignXmssSiblingPathValues (Context Arguments)
open ShrincsHypertreePosition (Position layerBits treeBits)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

structure Entry (s : MachineState) : Prop where
  layer : s.getReg .x10 = s.getReg .x18
  tree : s.getReg .x11 = s.getReg .x8
  sibling : s.getReg .x13 = ((s.getReg .x9).setWidth 32 >>> 0).signExtend 64 ^^^ 1

theorem first (s : MachineState) (a : BitVec 256) : Entry (ShrincsSignForsRootCompression.returned s a) := ⟨rfl,rfl,rfl⟩
theorem next (s : MachineState) : Entry (ShrincsSignLayerControl.advance.res.toState s) := ⟨rfl,rfl,rfl⟩

theorem values (s : MachineState) (pos : Position) (h : Entry s)
    (hl : s.getReg .x18 = BitVec.ofNat 64 pos.layer.val)
    (ht : s.getReg .x8 = BitVec.ofNat 64 pos.tree.val)
    (hk : s.getReg .x9 = BitVec.ofNat 64 pos.leaf.val) :
    Context (layerBits pos) (treeBits pos) pos.leaf.val s ∧
      Arguments (layerBits pos) (treeBits pos) pos.leaf.val 0 s := by
  have hLayer : s.getReg .x18 = (layerBits pos).setWidth 64 := by
    rw [hl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth_of_le (by decide : 3 ≤ 64),ShrincsHypertreePosition.layer_val,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := pos.layer.isLt; change _ < 5 at this; omega)]
  have hTree := ht.trans (ShrincsHypertreePosition.tree_word pos).symm
  refine ⟨⟨hLayer,hTree,hk⟩,⟨h.layer.trans hLayer,h.tree.trans hTree,?_⟩⟩
  rw [h.sibling,hk]
  exact ShrincsSignForsSiblingArguments.sibling_word _ 0 (by have := pos.leaf.isLt; change _ < 512 at this; omega) (by decide)

theorem signature_auth (hash : Hash) (s : MachineState) (pos : Position) (msg : ShrincsSha2.Node) (h : Entry s)
    (hl : s.getReg .x18 = BitVec.ofNat 64 pos.layer.val)
    (ht : s.getReg .x8 = BitVec.ofNat 64 pos.tree.val)
    (hk : s.getReg .x9 = BitVec.ofNat 64 pos.leaf.val) :
    (ShrincsSignatureMemory.xmss (ShrincsSignXmssSiblingLoop.run hash pos.layer 9 0 s) pos.layer).auth =
      (SLHDSA.xmssSign (ShrincsWotsSecurity.rawPrimitives hash) msg (ShrincsSignChainResult.seed s)
        ShrincsMachine.publicSeed (ShrincsSignTreeIndices.baseAddress (layerBits pos) (treeBits pos)) pos.leaf.val).auth := by
  have hc := values s pos h hl ht hk
  exact ShrincsSignXmssSiblingPathValues.signature_auth hash pos.layer _ _ _ pos.leaf.isLt s msg hc.1 hc.2

end ShrincsGolfCandidate.ShrincsSignXmssPathEntryValues
#print axioms ShrincsGolfCandidate.ShrincsSignXmssPathEntryValues.signature_auth
