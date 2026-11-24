import ShrincsGolfCandidate.ShrincsSignLayerRecoveryReference
import ShrincsGolfCandidate.ShrincsSignLayerSemanticSignature
import ShrincsGolfCandidate.ShrincsSignRawXmssRecovery

/-! Recovering each nonterminal generated layer supplies exactly the next raw reference message. -/
namespace ShrincsGolfCandidate.ShrincsSignLayerSemanticMessage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsSignLayerNext (current next)
open ShrincsSignLayerSemanticEntry (Entry)
open ShrincsHypertreePosition (layerBits treeBits leafBits)
open ShrincsSignRawXmssField (position)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

theorem next_message (hash : Hash) (sk : SecretKey) (msg : Message) (k : Fin 4) (s : MachineState)
    (hs : ShrincsSignLayerInvariant.Invariant (current k) s) (h : Entry hash sk msg (current k) s) :
    ShrincsBytes.unpack (ShrincsSignForsCompressionMessage.message
      (ShrincsSignLayerRecovery.result hash k (ShrincsSignLayerSigning.trace hash (current k) s).state)) =
      ShrincsSignRawXmssField.message hash sk msg (next k) := by
  let t := (ShrincsSignLayerSigning.trace hash (current k) s).state
  let pos := position hash sk msg (current k)
  have hf := (ShrincsSignXmssPathEntryValues.values s pos h.entry h.regs.layer h.regs.tree h.regs.leaf).1
  have keep := ShrincsSignLayerRegisterFrames.signed hash (current k) s hs
  have recovered := ShrincsSignLayerRecoveryReference.message hash k t
    (ShrincsSignLayerSigning.result_signed hash (current k) s hs) (layerBits pos) (treeBits pos) (leafBits pos)
    ((keep 0).trans hf.layerReg) ((keep 1).trans hf.treeReg)
    ((keep 2).trans (h.regs.leaf.trans (ShrincsHypertreePosition.leaf_word pos).symm))
  have hm : ShrincsBytes.unpack (ShrincsSignForsCompressionMessage.message t) = ShrincsSignRawXmssField.message hash sk msg (current k) :=
    (congrArg (fun v : Bytes 16 => ShrincsBytes.unpack v) (ShrincsSignLayerRegisterFrames.signed_message hash (current k) s hs)).trans h.message
  have hsig : ShrincsSignatureMemory.xmss t (current k) = _ :=
    ShrincsSignLayerSemanticEntry.signed_layer hash sk msg (current k) s hs h
  rw [hm,hsig] at recovered
  exact recovered.trans (ShrincsSignRawXmssRecovery.next_message hash sk msg k)

end ShrincsGolfCandidate.ShrincsSignLayerSemanticMessage
#print axioms ShrincsGolfCandidate.ShrincsSignLayerSemanticMessage.next_message
